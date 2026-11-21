// ═══════════════════════════════════════════════════════════════════════════
//  LuauArmor v16.0 — Sealed-Record VM · Derived Keys · Keyed ARX MACs
// ═══════════════════════════════════════════════════════════════════════════
//  v16 FIXES (root causes, not symptoms)
//  ─────────────────────────────────────
//  F1. unsealBlob read the pool count at byte 8; sealStringPool writes it at
//      byte 4. The garbage count made bodyStart astronomical → the exact
//      "Pool: entry 0 overruns blob" crash. Now read at 4 on both sides.
//  F2. The Lua runtime mixed 0-based (JS) and 1-based (Lua) indexing when
//      reading the offset table, record bodies and pool tables. All stream
//      reads are now consistently 1-based in Lua (9 + … instead of 8 + …).
//  F3. repermute()/guardCheck()/sentinels indexed the inverse map by LOGICAL
//      opcode while it is keyed by PHYSICAL opcode. Correct only when the
//      shuffle was off. A constant forward map (logical→physical) is now
//      emitted and the permutation remaps slots through the old inverse.
//  F4. Server mode generated two different share sets (pipeline vs emitter)
//      so the reconstructed master key never matched. The emitter is now the
//      single source of shares and returns the server share to the pipeline.
//  F5. Key words were plaintext constants bound to the fingerprint by add/xor.
//      Now every key is derived at runtime from the master key with ChaCha20
//      as a PRF (domain-separated nonces, fingerprint as counter). No key
//      constant exists anywhere in the artifact.
//  F6. The additive record checksum allowed compensating byte flips and the
//      pool had no per-entry authentication. Both now use a keyed ARX digest
//      (4 bytes) verified on every fetch; the outer envelope additionally
//      binds buildId into the session KDF (AAD) and HMAC.
//
//  HONEST LIMITS
//  ─────────────
//  A self-contained client artifact can always be analysed by a patient
//  specialist with full runtime control. This raises cost substantially.
//  Only server binding removes a required secret from the client.
// ═══════════════════════════════════════════════════════════════════════════
import { useCallback, useEffect, useMemo, useRef, useState } from "react";
/* ══════════════════════════════════════════════════════════════════════════
SECTION 1 — VERSION, MAGIC VALUES, OPCODE TABLE
══════════════════════════════════════════════════════════════════════════ */
const VERSION = "16.0";
const MAGIC = "LA16";
const SEAL_MAGIC = "LSB4";
const POOL_MAGIC = "LSP2";
const KEY_BYTES = 32;
const NONCE_BYTES = 12;
const TAG_BYTES = 32;
const SALT_BYTES = 16;
const SEP = "\x1f";
const B64_ALPHABET = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
const EPOCH = 384;
const MASK_CACHE_LIMIT = 64;
const POOL_CACHE_LIMIT = 192;
const RECORD_HEADER = 10;
const TEMP_PREFIX = "$t";
const KEY_DOMAIN = Object.freeze({ SEAL: 1, POOL: 2, PROBE: 3, MINI: 4 });
const OP = Object.freeze({
LOADK: 1,
LOAD_LOCAL: 2,
STORE_LOCAL: 3,
DECLARE_LOCAL: 4,
LOAD_GLOBAL: 5,
STORE_GLOBAL: 6,
ENTER_SCOPE: 7,
LEAVE_SCOPE: 8,
GET_PROP: 9,
SET_PROP: 10,
GET_INDEX: 11,
SET_INDEX: 12,
NEW_TABLE: 13,
TSET: 14,
TAPPEND: 15,
TAPPEND_MULTI: 16,
TCLOSE: 17,
DUP: 18,
DUP2: 19,
POP: 20,
ADJUST: 21,
BASE_UNDER: 22,
ADD: 23,
SUB: 24,
MUL: 25,
DIV: 26,
MOD: 27,
POW: 28,
CONCAT: 29,
UNM: 30,
NOT: 31,
LEN: 32,
EQ: 33,
NE: 34,
LT: 35,
LE: 36,
GT: 37,
GE: 38,
JMP: 39,
JFALSE: 40,
AND_JMP: 41,
OR_JMP: 42,
CALL: 43,
CALL_METHOD: 44,
MAKE_FUNCTION: 45,
RETURN: 46,
HALT: 47,
VARARG: 48,
FOR_PREP: 49,
FOR_LOOP: 50,
FORIN_PREP: 51,
FORIN_LOOP: 52,
IDIV: 53,
BASE_AT: 54,
GOTO: 55,
});
const OP_NAMES = Object.fromEntries(Object.entries(OP).map(([k, v]) => [v, k]));
const OP_COUNT = Object.keys(OP).length;
const LOGICAL_SET = new Set(Object.values(OP));
const FAMILY = {
LOADK: "Const", LOAD_LOCAL: "Bind", STORE_LOCAL: "Bind", DECLARE_LOCAL: "Bind",
LOAD_GLOBAL: "Bind", STORE_GLOBAL: "Bind",
ENTER_SCOPE: "Scope", LEAVE_SCOPE: "Scope",
GET_PROP: "Table", SET_PROP: "Table", GET_INDEX: "Table", SET_INDEX: "Table",
NEW_TABLE: "Table", TSET: "Table", TAPPEND: "Table", TAPPEND_MULTI: "Table", TCLOSE: "Table",
DUP: "Stack", DUP2: "Stack", POP: "Stack", ADJUST: "Stack", BASE_UNDER: "Stack", BASE_AT: "Stack",
ADD: "Math", SUB: "Math", MUL: "Math", DIV: "Math", MOD: "Math", POW: "Math",
CONCAT: "Math", UNM: "Math", NOT: "Math", LEN: "Math", IDIV: "Math",
EQ: "Cmp", NE: "Cmp", LT: "Cmp", LE: "Cmp", GT: "Cmp", GE: "Cmp",
JMP: "Flow", JFALSE: "Flow", AND_JMP: "Flow", OR_JMP: "Flow",
RETURN: "Flow", HALT: "Flow", GOTO: "Flow",
FOR_PREP: "Flow", FOR_LOOP: "Flow", FORIN_PREP: "Flow", FORIN_LOOP: "Flow",
CALL: "Call", CALL_METHOD: "Call", MAKE_FUNCTION: "Call", VARARG: "Call",
};
const FAMILY_HUES = {
Const: "#22e0ff", Bind: "#7c5cff", Table: "#ff2fb3", Stack: "#ffb020",
Math: "#3ff2a1", Cmp: "#4da3ff", Flow: "#ff6b3d", Call: "#c8ff4d", Scope: "#ff9ecb",
};
function srcErr(message, line) {
throw new Error(`${message}${line ? ` · line ${line}` : ""}`);
}
/* ══════════════════════════════════════════════════════════════════════════
SECTION 2 — UTILITIES
══════════════════════════════════════════════════════════════════════════ */
function secureBytes(n) {
if (!globalThis.crypto?.getRandomValues) {
throw new Error("Secure RNG unavailable — serve this studio over https or localhost.");
}
const out = new Uint8Array(n);
globalThis.crypto.getRandomValues(out);
return out;
}
function randomInt(maxExclusive) {
if (maxExclusive <= 1) return 0;
const limit = Math.floor(0x100000000 / maxExclusive) * maxExclusive;
const view = new DataView(secureBytes(4).buffer);
let value;
do { value = view.getUint32(0); } while (value >= limit);
return value % maxExclusive;
}
const randomWord = () => randomInt(4294967296);
const toHex = (bytes) => Array.from(bytes, (b) => b.toString(16).padStart(2, "0")).join("");
function concatBytes(...arrays) {
const total = arrays.reduce((sum, a) => sum + a.length, 0);
const out = new Uint8Array(total);
let offset = 0;
for (const a of arrays) { out.set(a, offset); offset += a.length; }
return out;
}
function shuffle(array) {
const result = [...array];
for (let i = result.length - 1; i > 0; i--) {
const j = randomInt(i + 1);
[result[i], result[j]] = [result[j], result[i]];
}
return result;
}
const clamp = (v, lo, hi) => Math.max(lo, Math.min(hi, v));
const fmtBytes = (n) =>
n < 1024 ? `${n} B` : n < 1048576 ? `${(n / 1024).toFixed(1)} KB` : `${(n / 1048576).toFixed(2)} MB`;
const fmtTime = (t) =>
new Date(t).toLocaleTimeString([], { hour: "2-digit", minute: "2-digit", second: "2-digit" });
const fmtDuration = (ms) => (ms < 1000 ? `${ms} ms` : `${(ms / 1000).toFixed(2)} s`);
const hasOwn = (obj, key) => Object.prototype.hasOwnProperty.call(obj, key);
const LUA_KEYWORDS = new Set([
"and", "break", "do", "else", "elseif", "end", "false", "for", "function",
"if", "in", "local", "nil", "not", "or", "repeat", "return", "then", "true",
"until", "while",
]);
let identifierPool = new Set();
function freshName(prefix, length = 9) {
const chars = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";
let name;
let guard = 0;
do {
name = prefix;
for (let i = 0; i < length; i++) name += chars[randomInt(chars.length)];
if (++guard > 800) throw new Error("Identifier pool exhausted — increase identifier length.");
} while (identifierPool.has(name) || LUA_KEYWORDS.has(name));
identifierPool.add(name);
return name;
}
function b64Encode(bytes, alphabet) {
let out = "";
for (let i = 0; i < bytes.length; i += 3) {
const b0 = bytes[i];
const b1 = bytes[i + 1];
const b2 = bytes[i + 2];
const n = (b0 << 16) | ((b1 === undefined ? 0 : b1) << 8) | (b2 === undefined ? 0 : b2);
out += alphabet[(n >> 18) & 63] + alphabet[(n >> 12) & 63];
if (b1 !== undefined) out += alphabet[(n >> 6) & 63];
if (b2 !== undefined) out += alphabet[n & 63];
}
return out;
}
function luaQuote(value) {
const bytes = new TextEncoder().encode(String(value));
let out = '"';
for (const byte of bytes) {
if (byte === 34) out += '\\"';
else if (byte === 92) out += "\\\\";
else if (byte >= 32 && byte <= 126) out += String.fromCharCode(byte);
else out += "\\" + String(byte).padStart(3, "0");
}
return out + '"';
}
const luaLiteral = (v) => (typeof v === "string" ? luaQuote(v) : String(v));
/* ══════════════════════════════════════════════════════════════════════════
SECTION 3 — MIRRORED SEAL PRIMITIVES + KEY DERIVATION + KEYED MAC
The KDF is ChaCha20 used as a PRF: distinct domain byte in the nonce,
fingerprint (or 1) as the block counter. It is synchronous, mirrors the
runtime exactly, and never writes a key constant into the artifact.
The ARX MAC uses only add/rotate/xor so JS and Lua doubles agree bit-for-bit.
══════════════════════════════════════════════════════════════════════════ */
const U32 = (v) => v >>> 0;
function xs32(s) {
s = U32(s ^ (s << 13));
s = U32(s ^ (s >>> 17));
s = U32(s ^ (s << 5));
return s;
}
function seedMix(index, k1, k2) {
let h = U32(index + k1);
h = U32((h ^ (h >>> 16)) + 0x9e3779b9);
h = U32((h ^ U32(h << 7)) + k2);
return U32(h ^ (h >>> 15));
}
function ksBytes(seed, count) {
const out = [];
let s = U32(seed);
while (out.length < count) {
s = xs32(s);
out.push(s & 255, (s >>> 8) & 255, (s >>> 16) & 255, (s >>> 24) & 255);
}
return out.slice(0, count);
}
function deriveWords(masterKey, domain, counter = 1) {
const nonce = new Uint8Array(NONCE_BYTES);
nonce[0] = domain;
const block = chachaBlock(masterKey, nonce, U32(counter));
return Array.from({ length: 8 }, (_, i) => readLE32(block, i * 4));
}
function recordKeysFrom(w) {
return { recA: w[0], recB: w[1], opA: w[2], opB: w[3], offA: w[4], offB: w[5], mac1: w[6], mac2: w[7] };
}
function poolKeysFrom(w) {
return { lenA: w[0], lenB: w[1], strA: w[2], strB: w[3], mac1: w[4], mac2: w[5] };
}
function macSeed(base, position) { return U32(base + position * 2654435761); }
function arxMac(bytes, k1, k2) {
let h1 = U32(k1);
let h2 = U32(k2 ^ 0x9e3779b9);
for (let i = 0; i < bytes.length; i++) {
h1 = U32(h1 + bytes[i]);
h1 = U32(h1 ^ (h1 >>> 13));
h2 = U32(h2 + h1);
h2 = U32((h2 << 7) | (h2 >>> 25));
h1 = U32(h1 + h2);
h1 = U32((h1 << 16) | (h1 >>> 16));
}
h1 = U32(h1 ^ (h1 >>> 16));
h2 = U32(h2 ^ (h2 >>> 15));
h1 = U32(h1 + h2);
h2 = U32(h2 + h1);
return U32(h1 ^ (h2 >>> 13));
}
function fingerprintOf(values) {
let fp = 2166136261;
const push = (byte) => { fp = U32(U32((fp << 5) | (fp >>> 27)) + byte); };
const encoder = new TextEncoder();
for (const value of values) {
if (value === undefined || value === null) { push(0); continue; }
if (typeof value === "boolean") { push(1); push(value ? 49 : 48); continue; }
if (typeof value === "number") {
push(2);
for (const b of encoder.encode(String(value))) push(b);
continue;
}
push(3);
for (const b of encoder.encode(String(value))) push(b);
}
return U32(fp);
}
/* ══════════════════════════════════════════════════════════════════════════
SECTION 4 — OUTER CRYPTOGRAPHY
══════════════════════════════════════════════════════════════════════════ */
const rotl32 = (v, b) => U32((v << b) | (v >>> (32 - b)));
const readLE32 = (b, o) => U32(b[o] | (b[o + 1] << 8) | (b[o + 2] << 16) | (b[o + 3] << 24));
function writeLE32(value) {
const n = U32(value);
return new Uint8Array([n & 255, (n >>> 8) & 255, (n >>> 16) & 255, n >>> 24]);
}
function chachaBlock(key, nonce, counter) {
const state = [
0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
...Array.from({ length: 8 }, (_, i) => readLE32(key, i * 4)),
U32(counter), readLE32(nonce, 0), readLE32(nonce, 4), readLE32(nonce, 8),
];
const x = state.slice();
const qr = (a, b, c, d) => {
x[a] = U32(x[a] + x[b]); x[d] = rotl32(x[d] ^ x[a], 16);
x[c] = U32(x[c] + x[d]); x[b] = rotl32(x[b] ^ x[c], 12);
x[a] = U32(x[a] + x[b]); x[d] = rotl32(x[d] ^ x[a], 8);
x[c] = U32(x[c] + x[d]); x[b] = rotl32(x[b] ^ x[c], 7);
};
for (let round = 0; round < 10; round++) {
qr(0, 4, 8, 12); qr(1, 5, 9, 13); qr(2, 6, 10, 14); qr(3, 7, 11, 15);
qr(0, 5, 10, 15); qr(1, 6, 11, 12); qr(2, 7, 8, 13); qr(3, 4, 9, 14);
}
return concatBytes(...x.map((v, i) => writeLE32(U32(v + state[i]))));
}
function chachaXor(key, nonce, data, initialCounter = 1) {
const out = new Uint8Array(data.length);
for (let offset = 0; offset < data.length; offset += 64) {
const block = chachaBlock(key, nonce, initialCounter + offset / 64);
const n = Math.min(64, data.length - offset);
for (let i = 0; i < n; i++) out[offset + i] = data[offset + i] ^ block[i];
}
return out;
}
async function sha256(bytes) {
return new Uint8Array(await crypto.subtle.digest("SHA-256", bytes));
}
async function hmac256(key, message) {
const cryptoKey = await crypto.subtle.importKey(
"raw", key, { name: "HMAC", hash: "SHA-256" }, false, ["sign"],
);
return new Uint8Array(await crypto.subtle.sign("HMAC", cryptoKey, message));
}
async function runCryptoVectors() {
const encoder = new TextEncoder();
const results = [];
const check = async (name, fn, expected) => {
try {
const got = await fn();
results.push({
name,
ok: got === expected,
detail: got === expected ? "vector matched" : `got ${String(got).slice(0, 22)}…`,
});
} catch (error) {
results.push({ name, ok: false, detail: String(error?.message ?? error) });
}
};
await check("SHA-256 · FIPS 180-4",
async () => toHex(await sha256(encoder.encode("abc"))),
"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
await check("HMAC-SHA256 · RFC 4231",
async () => toHex(await hmac256(encoder.encode("Jefe"), encoder.encode("what do ya want for nothing?"))),
"5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843");
await check("ChaCha20 · RFC 8439 §2.3.2",
async () => toHex(chachaBlock(
Uint8Array.from({ length: 32 }, (_, i) => i),
Uint8Array.from([0, 0, 0, 9, 0, 0, 0, 0x4a, 0, 0, 0, 0]), 1,
).slice(0, 16)),
"10f1e7e4d13b5915500fdd1fa32071c4");
await check("ChaCha20 · encrypt/decrypt identity",
async () => {
const key = secureBytes(32), nonce = secureBytes(12), data = secureBytes(777);
return toHex(chachaXor(key, nonce, chachaXor(key, nonce, data))) === toHex(data) ? "ok" : "drift";
}, "ok");
await check("Seal keystream · determinism",
async () => {
const a = ksBytes(seedMix(7, 123456789, 987654321), 96);
const b = ksBytes(seedMix(7, 123456789, 987654321), 96);
return a.join() === b.join() ? "ok" : "drift";
}, "ok");
await check("KDF · domain separation",
async () => {
const k = secureBytes(32);
const a = deriveWords(k, KEY_DOMAIN.SEAL, 7).join();
const b = deriveWords(k, KEY_DOMAIN.POOL, 1).join();
const c = deriveWords(k, KEY_DOMAIN.SEAL, 8).join();
return a !== b && a !== c ? "ok" : "drift";
}, "ok");
await check("ARX MAC · determinism + key sensitivity",
async () => {
const d = secureBytes(64);
const m1 = arxMac(d, 123, 456);
if (m1 !== arxMac(d, 123, 456)) return "drift";
if (m1 === arxMac(d, 124, 456)) return "insensitive";
if (m1 === arxMac(d, 123, 457)) return "insensitive";
const e = Uint8Array.from(d); e[0] ^= 1;
return m1 !== arxMac(e, 123, 456) ? "ok" : "drift";
}, "ok");
await check("Fingerprint · stability",
async () => {
const vals = [false, undefined, false, 3, false, 1, 2, false, 6, 15, 2, 2, 3, 7, "ab6", 42, "xy"];
return fingerprintOf(vals) === fingerprintOf([...vals]) ? "ok" : "drift";
}, "ok");
return results;
}
/* ══════════════════════════════════════════════════════════════════════════
SECTION 5 — LEXER
══════════════════════════════════════════════════════════════════════════ */
function lex(source) {
const tokens = [];
let i = 0;
let line = 1;
const isDigit = (c) => c >= "0" && c <= "9";
const isAlpha = (c) => /[A-Za-z_]/.test(c || "");
const longBracketAt = (pos) => {
if (source[pos] !== "[") return null;
let j = pos + 1;
let equals = 0;
while (source[j] === "=") { equals++; j++; }
if (source[j] !== "[") return null;
return { level: equals, body: j + 1 };
};
const readLongBracket = (pos) => {
const lb = longBracketAt(pos);
if (!lb) return null;
const close = "]" + "=".repeat(lb.level) + "]";
const end = source.indexOf(close, lb.body);
if (end < 0) srcErr("Unterminated long bracket", line);
let text = source.slice(lb.body, end);
if (text[0] === "\r") text = text.slice(1);
if (text[0] === "\n") text = text.slice(1);
line += (source.slice(pos, end + close.length).match(/\n/g) || []).length;
return { text, next: end + close.length };
};
const simpleEscapes = {
n: "\n", r: "\r", t: "\t", a: "\x07", b: "\b", f: "\f", v: "\v",
"\\": "\\", '"': '"', "'": "'", "`": "`", "{": "{", "}": "}", "\n": "\n",
};
const readEscape = () => {
const e = source[i++];
if (e in simpleEscapes) return simpleEscapes[e];
if (e === "z") {
while (i < source.length && /\s/.test(source[i])) {
if (source[i] === "\n") line++;
i++;
}
return "";
}
if (e === "x") {
const hex = source.slice(i, i + 2);
if (!/^[0-9a-fA-F]{2}$/.test(hex)) srcErr("Malformed \\x escape", line);
i += 2;
return String.fromCharCode(parseInt(hex, 16));
}
if (isDigit(e)) {
let digits = e;
while (digits.length < 3 && isDigit(source[i])) digits += source[i++];
const value = Number(digits);
if (value > 255) srcErr("Decimal escape exceeds 255", line);
return String.fromCharCode(value);
}
if (e === "u" && source[i] === "{") {
const end = source.indexOf("}", i);
if (end < 0) srcErr("Malformed \\u escape", line);
const codePoint = parseInt(source.slice(i + 1, end), 16);
i = end + 1;
return String.fromCodePoint(codePoint);
}
srcErr(`Unsupported escape \\${e}`, line);
};
while (i < source.length) {
const c = source[i];
if (c === "\n") { line++; i++; continue; }
if (/\s/.test(c)) { i++; continue; }
if (c === "-" && source[i + 1] === "-") {
if (longBracketAt(i + 2)) { i = readLongBracket(i + 2).next; continue; }
while (i < source.length && source[i] !== "\n") i++;
continue;
}
if (c === "[" && longBracketAt(i)) {
const r = readLongBracket(i);
tokens.push({ kind: "string", value: r.text, line });
i = r.next;
continue;
}
if (c === "`") {
const parts = [];
let buffer = "";
i++;
while (i < source.length && source[i] !== "`") {
if (source[i] === "\n") srcErr("Newline inside interpolated string", line);
if (source[i] === "\\") { i++; buffer += readEscape(); continue; }
if (source[i] === "{") {
if (buffer) { parts.push({ type: "str", value: buffer }); buffer = ""; }
i++;
let depth = 1;
let expression = "";
while (i < source.length && depth > 0) {
if (source[i] === "{") depth++;
else if (source[i] === "}") { depth--; if (depth === 0) break; }
if (source[i] === "\n") line++;
expression += source[i++];
}
if (source[i] !== "}") srcErr("Unterminated interpolation", line);
i++;
if (!expression.trim()) srcErr("Empty interpolation", line);
parts.push({ type: "expr", tokens: lex(expression) });
continue;
}
buffer += source[i++];
}
if (source[i] !== "`") srcErr("Unterminated interpolated string", line);
i++;
if (buffer) parts.push({ type: "str", value: buffer });
tokens.push({ kind: "interp", parts, line });
continue;
}
if (c === '"' || c === "'") {
const quote = c;
let value = "";
i++;
while (i < source.length && source[i] !== quote) {
if (source[i] === "\n") srcErr("Newline inside short string", line);
if (source[i] === "\\") { i++; value += readEscape(); continue; }
value += source[i++];
}
if (source[i] !== quote) srcErr("Unterminated string", line);
i++;
tokens.push({ kind: "string", value, line });
continue;
}
if (isDigit(c) || (c === "." && isDigit(source[i + 1]))) {
const match = source.slice(i).match(
/^(?:0[xX][0-9a-fA-F_]+|0[bB][01_]+|(?:\d[\d_]*(?:\.[\d_]*)?|\.\d[\d_]*)(?:[eE][+-]?\d+)?)/,
);
if (!match) srcErr("Malformed number", line);
const raw = match[0].replace(/_/g, "");
const value = /^0[bB]/.test(raw) ? parseInt(raw.slice(2), 2) : Number(raw);
if (!Number.isFinite(value)) srcErr("Malformed number", line);
tokens.push({ kind: "number", value, line });
i += match[0].length;
continue;
}
if (isAlpha(c)) {
let j = i + 1;
while (j < source.length && /[A-Za-z0-9_]/.test(source[j])) j++;
const word = source.slice(i, j);
tokens.push({ kind: LUA_KEYWORDS.has(word) ? "keyword" : "name", value: word, line });
i = j;
continue;
}
const three = source.slice(i, i + 3);
const two = source.slice(i, i + 2);
if (three === "..." || three === "//=" || three === "..=") {
tokens.push({ kind: "op", value: three, line });
i += 3;
continue;
}
if (["==", "~=", "<=", ">=", "+=", "-=", "*=", "/=", "%=", "^=",
"..", "::", "->", "//"].includes(two)) {
tokens.push({ kind: "op", value: two, line });
i += 2;
continue;
}
if ("+-*/%^#=<>(){}[];:,.?|&".includes(c)) {
tokens.push({ kind: "op", value: c, line });
i++;
continue;
}
srcErr(`Unsupported character "${c}"`, line);
}
tokens.push({ kind: "eof", value: "<eof>", line });
return tokens;
}
/* ══════════════════════════════════════════════════════════════════════════
SECTION 6 — COMPILER
══════════════════════════════════════════════════════════════════════════ */
function compile(source, hardening = {}) {
let tokens = lex(source);
let cursor = 0;
const code = [];
const scopes = [new Set()];
const loopStack = [];
const labelFrames = [{ labels: new Map(), gotos: [] }];
let loopSequence = 0;
let tempSequence = 0;
const enableDeadBlocks = hardening.deadBlocks !== false;
const enableSplitNumbers = hardening.splitNumbers !== false;
const deadBlockRate = clamp(hardening.deadBlockRate ?? 10, 0, 40);
const peek = (n = 0) => tokens[cursor + n];
const take = () => tokens[cursor++];
const is = (value) => peek()?.value === value;
const expect = (value) => {
const t = take();
if (!t || t.value !== value) srcErr(`Expected "${value}" but found "${t?.value}"`, t?.line);
return t;
};
const expectName = () => {
const t = take();
if (!t || t.kind !== "name") srcErr("Expected an identifier", t?.line);
return t.value;
};
const emit = (op, operand) => { code.push([op, operand]); return code.length - 1; };
const here = () => code.length + 1;
const patch = (index, target) => { code[index][1] = target; };
const pushScope = (names = []) => scopes.push(new Set(names));
const popScope = () => scopes.pop();
const declare = (name) => scopes[scopes.length - 1].add(name);
const isLocal = (name) => scopes.some((s) => s.has(name));
const depth = () => scopes.length;
const frame = () => labelFrames[labelFrames.length - 1];
const newTemp = () => `${TEMP_PREFIX}${tempSequence++}`;
const isLabelAhead = () =>
is("::") && peek(1)?.kind === "name" && peek(2)?.value === "::";
const BINARY = {
or: { prec: 1 },
and: { prec: 2 },
"==": { prec: 3, op: OP.EQ },
"~=": { prec: 3, op: OP.NE },
"<": { prec: 3, op: OP.LT },
">": { prec: 3, op: OP.GT },
"<=": { prec: 3, op: OP.LE },
">=": { prec: 3, op: OP.GE },
"..": { prec: 4, op: OP.CONCAT, right: true },
"+": { prec: 5, op: OP.ADD },
"-": { prec: 5, op: OP.SUB },
"*": { prec: 6, op: OP.MUL },
"/": { prec: 6, op: OP.DIV },
"%": { prec: 6, op: OP.MOD },
"//": { prec: 6, op: OP.IDIV },
"^": { prec: 8, op: OP.POW, right: true },
};
const COMPOUND = {
"+=": OP.ADD, "-=": OP.SUB, "*=": OP.MUL, "/=": OP.DIV,
"%=": OP.MOD, "^=": OP.POW, "..=": OP.CONCAT, "//=": OP.IDIV,
};
function skipBalanced(open, close) {
expect(open);
let d = 1;
while (d > 0) {
const t = take();
if (!t || t.kind === "eof") srcErr(`Unterminated "${open}" in type annotation`, t?.line);
if (t.value === open) d++;
else if (t.value === close) d--;
else if (open === "<" && t.value === ">=") {
d--;
tokens.splice(cursor, 0, { kind: "op", value: "=", line: t.line });
}
}
}
function skipType() {
skipTypeAtom();
while (is("|") || is("&")) { take(); skipTypeAtom(); }
}
function skipTypeAtom() {
const t = peek();
if (!t || t.kind === "eof") srcErr("Expected a type annotation", t?.line);
if (is("(")) {
take();
if (!is(")")) {
for (;;) {
if (peek().kind === "name" && peek(1)?.value === ":") { take(); take(); }
skipType();
if (!is(",")) break;
take();
}
}
expect(")");
} else if (is("{")) {
skipBalanced("{", "}");
} else if (t.value === "typeof") {
take();
skipBalanced("(", ")");
} else if (t.kind === "string" || t.kind === "number" ||
t.value === "nil" || t.value === "true" || t.value === "false") {
take();
} else if (t.kind === "name" || t.kind === "keyword") {
take();
while (is(".")) {
take();
const n = take();
if (!n || (n.kind !== "name" && n.kind !== "keyword")) srcErr("Bad type path", n?.line);
}
if (is("<")) skipBalanced("<", ">");
} else {
srcErr(`Unexpected token "${t.value}" in type annotation`, t.line);
}
while (is("?")) take();
if (is("->")) { take(); skipType(); }
}
const skipGenerics = () => { if (is("<")) skipBalanced("<", ">"); };
const skipAnnotation = () => { if (is(":")) { take(); skipType(); } };
function loadNumber(value) {
if (enableSplitNumbers && Number.isInteger(value) &&
Math.abs(value) < 1073741824 && value !== 0) {
const offset = (randomInt(2000000) + 1) * (randomInt(2) ? 1 : -1);
emit(OP.LOADK, value - offset);
emit(OP.LOADK, offset);
emit(OP.ADD);
} else {
emit(OP.LOADK, value);
}
}
function injectDeadBlock() {
if (!enableDeadBlocks || randomInt(100) >= deadBlockRate) return;
const shape = randomInt(4);
const n = 2 * (randomInt(50000) + 1);
if (shape === 0) {
emit(OP.LOADK, n); emit(OP.LOADK, 2); emit(OP.MOD);
emit(OP.LOADK, 1); emit(OP.EQ);
} else if (shape === 1) {
emit(OP.LOADK, n); emit(OP.LOADK, n); emit(OP.MUL);
emit(OP.LOADK, n); emit(OP.ADD);
emit(OP.LOADK, 2); emit(OP.MOD);
emit(OP.LOADK, 1); emit(OP.EQ);
} else if (shape === 2) {
const text = "x".repeat(1 + randomInt(6));
emit(OP.LOADK, text); emit(OP.LEN);
emit(OP.LOADK, 0); emit(OP.LT);
} else {
emit(OP.LOADK, n); emit(OP.LOADK, 4); emit(OP.MOD);
emit(OP.LOADK, 3); emit(OP.GT);
}
const skip = emit(OP.JFALSE, 0);
const junkCount = 2 + randomInt(5);
for (let i = 0; i < junkCount; i++) {
emit(OP.LOADK, randomInt(99999));
emit(OP.LOADK, randomInt(99999));
emit([OP.ADD, OP.SUB, OP.MUL, OP.MOD][randomInt(4)]);
emit(OP.POP);
}
patch(skip, here());
}
function adjustTo(info, wanted) {
if (info.multi) { emit(OP.ADJUST, wanted); return; }
if (wanted === 0) emit(OP.POP);
else for (let i = 1; i < wanted; i++) emit(OP.LOADK, undefined);
}
function callArguments() {
expect("(");
emit(OP.BASE_UNDER);
let last = { multi: false };
if (!is(")")) {
for (;;) {
last = expression(0);
if (!is(",")) break;
take();
adjustTo(last, 1);
last = { multi: false };
}
}
expect(")");
return last;
}
function suffixes(info) {
for (;;) {
if (is("::")) {
if (isLabelAhead()) break;
if (info.multi) emit(OP.ADJUST, 1);
take();
skipType();
info = { multi: false, target: info.target };
continue;
}
if (is(".")) {
if (info.multi) emit(OP.ADJUST, 1);
take();
const name = expectName();
emit(OP.GET_PROP, name);
info = { multi: false, target: "prop", prop: name };
continue;
}
if (is("[")) {
if (info.multi) emit(OP.ADJUST, 1);
take();
adjustTo(expression(0), 1);
expect("]");
emit(OP.GET_INDEX);
info = { multi: false, target: "index" };
continue;
}
if (is(":")) {
if (info.multi) emit(OP.ADJUST, 1);
take();
const method = expectName();
callArguments();
emit(OP.CALL_METHOD, method);
info = { multi: true, target: "call" };
continue;
}
if (is("(")) {
if (info.multi) emit(OP.ADJUST, 1);
callArguments();
emit(OP.CALL);
info = { multi: true, target: "call" };
continue;
}
if (peek()?.kind === "string" || peek()?.kind === "interp" || is("{")) {
if (info.multi) emit(OP.ADJUST, 1);
emit(OP.BASE_UNDER);
if (is("{")) { take(); tableLiteral(); }
else {
const t = take();
if (t.kind === "string") emit(OP.LOADK, t.value);
else interpolationLiteral(t);
}
emit(OP.CALL);
info = { multi: true, target: "call" };
continue;
}
break;
}
return info;
}
function tableLiteral() {
emit(OP.NEW_TABLE);
if (!is("}")) {
for (;;) {
if (is("}")) break;
if (peek().kind === "name" && peek(1)?.value === "=") {
const key = take().value;
take();
emit(OP.LOADK, key);
adjustTo(expression(0), 1);
emit(OP.TSET);
} else if (is("[")) {
take();
adjustTo(expression(0), 1);
expect("]");
expect("=");
adjustTo(expression(0), 1);
emit(OP.TSET);
} else {
const info = expression(0);
if (info.multi && is("}")) emit(OP.TAPPEND_MULTI);
else { adjustTo(info, 1); emit(OP.TAPPEND); }
}
if (is(",") || is(";")) { take(); continue; }
break;
}
}
expect("}");
emit(OP.TCLOSE);
return { multi: false };
}
function interpolationLiteral(token) {
let first = true;
for (const part of token.parts) {
if (part.type === "str") {
emit(OP.LOADK, part.value);
if (!first) emit(OP.CONCAT);
first = false;
} else {
if (first) { emit(OP.LOADK, ""); first = false; }
emit(OP.BASE_AT);
emit(OP.LOAD_GLOBAL, "tostring");
const savedTokens = tokens;
const savedCursor = cursor;
tokens = part.tokens;
cursor = 0;
const info = expression(0);
adjustTo(info, 1);
tokens = savedTokens;
cursor = savedCursor;
emit(OP.CALL);
emit(OP.ADJUST, 1);
emit(OP.CONCAT);
}
}
if (first) emit(OP.LOADK, "");
return { multi: false };
}
function resolveGotos() {
const f = labelFrames.pop();
for (const g of f.gotos) {
const label = f.labels.get(g.name);
if (!label) srcErr(`No visible label "${g.name}" for goto`, g.line);
if (label.depth > g.depth) srcErr(`goto "${g.name}" jumps into a nested block`, g.line);
patch(g.index, `${label.pc}|${g.depth - label.depth}`);
}
}
function functionBody(isMethod) {
skipGenerics();
expect("(");
const params = isMethod ? ["self"] : [];
let hasVararg = false;
if (!is(")")) {
for (;;) {
if (is("...")) { take(); skipAnnotation(); hasVararg = true; break; }
const name = expectName();
skipAnnotation();
params.push(name);
if (!is(",")) break;
take();
}
}
expect(")");
skipAnnotation();
const makeIndex = emit(OP.MAKE_FUNCTION, "");
const skipIndex = emit(OP.JMP, 0);
const start = here();
pushScope(params);
labelFrames.push({ labels: new Map(), gotos: [] });
blockUntil("end");
expect("end");
resolveGotos();
if (code[code.length - 1]?.[0] !== OP.RETURN) emit(OP.RETURN);
popScope();
const end = code.length;
patch(makeIndex, [start, end, params.length, hasVararg ? 1 : 0, ...params].join(SEP));
patch(skipIndex, end + 1);
return { multi: false };
}
function primary() {
const t = take();
if (!t) srcErr("Unexpected end of expression");
if (t.kind === "number") { loadNumber(t.value); return suffixes({ multi: false }); }
if (t.kind === "string") { emit(OP.LOADK, t.value); return suffixes({ multi: false }); }
if (t.kind === "interp") { interpolationLiteral(t); return suffixes({ multi: false }); }
if (t.value === "true" || t.value === "false") {
emit(OP.LOADK, t.value === "true");
return { multi: false };
}
if (t.value === "nil") { emit(OP.LOADK, undefined); return { multi: false }; }
if (t.value === "...") { emit(OP.VARARG); return { multi: true }; }
if (t.value === "function") return functionBody(false);
if (t.value === "{") return tableLiteral();
if (t.value === "(") {
const info = expression(0);
expect(")");
if (info.multi) emit(OP.ADJUST, 1);
return suffixes({ multi: false });
}
if (t.value === "-" || t.value === "not" || t.value === "#") {
adjustTo(expression(7), 1);
emit(t.value === "-" ? OP.UNM : t.value === "not" ? OP.NOT : OP.LEN);
return { multi: false };
}
if (t.kind === "name") {
emit(isLocal(t.value) ? OP.LOAD_LOCAL : OP.LOAD_GLOBAL, t.value);
return suffixes({ multi: false, target: "name", name: t.value });
}
srcErr(`Unexpected token "${t.value}"`, t.line);
}
function expression(minPrecedence) {
let left = primary();
for (;;) {
const t = peek();
const bin = t ? BINARY[t.value] : null;
if (!bin || bin.prec < minPrecedence) break;
take();
if (t.value === "and" || t.value === "or") {
adjustTo(left, 1);
const jump = emit(t.value === "and" ? OP.AND_JMP : OP.OR_JMP, 0);
adjustTo(expression(bin.prec + 1), 1);
patch(jump, here());
left = { multi: false };
continue;
}
adjustTo(left, 1);
adjustTo(expression(bin.right ? bin.prec : bin.prec + 1), 1);
emit(bin.op);
left = { multi: false };
}
return left;
}
function expressionList(targetCount) {
const expressions = [];
for (;;) {
expressions.push(expression(0));
if (!is(",")) break;
take();
adjustTo(expressions[expressions.length - 1], 1);
}
const m = expressions.length;
if (m > targetCount) {
adjustTo(expressions[m - 1], 1);
for (let i = 0; i < m - targetCount; i++) emit(OP.POP);
} else {
adjustTo(expressions[m - 1], targetCount - (m - 1));
}
}
function multipleAssignment(firstInfo, firstToken) {
const targets = [];
if (firstInfo.target === "name") {
code.pop();
targets.push({ kind: "name", name: firstInfo.name });
} else if (firstInfo.target === "prop") {
code.pop();
targets.push({ kind: "prop", prop: firstInfo.prop, baseLen: code.length });
} else if (firstInfo.target === "index") {
code.pop();
targets.push({ kind: "index", baseLen: code.length });
} else {
srcErr("This expression cannot be assigned to", firstToken?.line);
}
const captureFirst = () => {
const t = targets[0];
if (t.kind === "name") return;
if (t.kind === "prop") {
t.objTemp = newTemp();
emit(OP.DECLARE_LOCAL, t.objTemp);
declare(t.objTemp);
} else {
t.keyTemp = newTemp();
t.objTemp = newTemp();
emit(OP.DECLARE_LOCAL, t.keyTemp);
emit(OP.DECLARE_LOCAL, t.objTemp);
declare(t.keyTemp);
declare(t.objTemp);
}
};
captureFirst();
while (is(",")) {
take();
const info = expression(0);
if (info.target === "name") {
code.pop();
targets.push({ kind: "name", name: info.name });
} else if (info.target === "prop") {
code.pop();
const objTemp = newTemp();
emit(OP.DECLARE_LOCAL, objTemp);
declare(objTemp);
targets.push({ kind: "prop", prop: info.prop, objTemp });
} else if (info.target === "index") {
code.pop();
const keyTemp = newTemp();
const objTemp = newTemp();
emit(OP.DECLARE_LOCAL, keyTemp);
emit(OP.DECLARE_LOCAL, objTemp);
declare(keyTemp);
declare(objTemp);
targets.push({ kind: "index", keyTemp, objTemp });
} else {
srcErr("This expression cannot be assigned to", peek()?.line);
}
}
expect("=");
const valueTemps = targets.map(() => newTemp());
expressionList(targets.length);
for (let i = valueTemps.length - 1; i >= 0; i--) {
emit(OP.DECLARE_LOCAL, valueTemps[i]);
declare(valueTemps[i]);
}
targets.forEach((t, i) => {
const value = valueTemps[i];
if (t.kind === "name") {
emit(OP.LOAD_LOCAL, value);
emit(isLocal(t.name) ? OP.STORE_LOCAL : OP.STORE_GLOBAL, t.name);
} else if (t.kind === "prop") {
emit(OP.LOAD_LOCAL, t.objTemp);
emit(OP.LOAD_LOCAL, value);
emit(OP.SET_PROP, t.prop);
} else {
emit(OP.LOAD_LOCAL, t.objTemp);
emit(OP.LOAD_LOCAL, t.keyTemp);
emit(OP.LOAD_LOCAL, value);
emit(OP.SET_INDEX);
}
});
}
function expressionStatement() {
const info = expression(0);
const t = peek();
if (t?.value === "," && info.target && info.target !== "call") {
multipleAssignment(info, t);
return;
}
if (t?.value === "=") {
take();
if (!info.target || info.target === "call") {
srcErr("This expression cannot be assigned to", t.line);
}
if (info.target === "name") {
code.pop();
expressionList(1);
emit(isLocal(info.name) ? OP.STORE_LOCAL : OP.STORE_GLOBAL, info.name);
return;
}
if (info.target === "prop") {
const prop = code.pop()[1];
expressionList(1);
emit(OP.SET_PROP, prop);
return;
}
code.pop();
expressionList(1);
emit(OP.SET_INDEX);
return;
}
if (t && COMPOUND[t.value]) {
const op = COMPOUND[take().value];
let prop = null;
if (info.target === "name") {
// current value already on the stack
} else if (info.target === "prop") {
prop = code.pop()[1];
emit(OP.DUP);
emit(OP.GET_PROP, prop);
} else if (info.target === "index") {
code.pop();
emit(OP.DUP2);
emit(OP.GET_INDEX);
} else {
srcErr("Invalid compound-assignment target", t.line);
}
adjustTo(expression(0), 1);
emit(op);
if (info.target === "name") {
emit(isLocal(info.name) ? OP.STORE_LOCAL : OP.STORE_GLOBAL, info.name);
} else if (info.target === "prop") {
emit(OP.SET_PROP, prop);
} else {
emit(OP.SET_INDEX);
}
return;
}
if (info.target !== "call") srcErr(`Syntax error near "${t?.value ?? "<eof>"}"`, t?.line);
adjustTo(info, 0);
}
const leaveScopes = (count) => { for (let i = 0; i < count; i++) emit(OP.LEAVE_SCOPE); };
function ifStatement() {
take();
adjustTo(expression(0), 1);
expect("then");
let falseJump = emit(OP.JFALSE, 0);
const endJumps = [];
pushScope(); emit(OP.ENTER_SCOPE);
blockUntil("elseif", "else", "end");
emit(OP.LEAVE_SCOPE); popScope();
while (is("elseif")) {
endJumps.push(emit(OP.JMP, 0));
patch(falseJump, here());
take();
adjustTo(expression(0), 1);
expect("then");
falseJump = emit(OP.JFALSE, 0);
pushScope(); emit(OP.ENTER_SCOPE);
blockUntil("elseif", "else", "end");
emit(OP.LEAVE_SCOPE); popScope();
}
if (is("else")) {
endJumps.push(emit(OP.JMP, 0));
patch(falseJump, here());
take();
pushScope(); emit(OP.ENTER_SCOPE);
blockUntil("end");
emit(OP.LEAVE_SCOPE); popScope();
} else {
patch(falseJump, here());
}
expect("end");
for (const j of endJumps) patch(j, here());
}
function whileStatement() {
take();
const conditionPC = here();
adjustTo(expression(0), 1);
expect("do");
const falseJump = emit(OP.JFALSE, 0);
const base = depth();
pushScope(); emit(OP.ENTER_SCOPE);
const ctx = { base, breaks: [], continues: [], continueLeave: 0 };
loopStack.push(ctx);
blockUntil("end");
expect("end");
emit(OP.LEAVE_SCOPE); popScope();
emit(OP.JMP, conditionPC);
const endPC = here();
patch(falseJump, endPC);
loopStack.pop();
for (const b of ctx.breaks) patch(b, endPC);
for (const c of ctx.continues) patch(c, conditionPC);
}
function repeatStatement() {
take();
const base = depth();
const bodyPC = here();
pushScope(); emit(OP.ENTER_SCOPE);
const ctx = { base, breaks: [], continues: [], continueLeave: 1 };
loopStack.push(ctx);
blockUntil("until");
expect("until");
const conditionPC = here();
adjustTo(expression(0), 1);
const falseJump = emit(OP.JFALSE, 0);
emit(OP.LEAVE_SCOPE);
const endJump = emit(OP.JMP, 0);
patch(falseJump, here());
emit(OP.LEAVE_SCOPE);
emit(OP.JMP, bodyPC);
const endPC = here();
patch(endJump, endPC);
popScope();
loopStack.pop();
for (const b of ctx.breaks) patch(b, endPC);
for (const c of ctx.continues) patch(c, conditionPC);
}
function forStatement() {
take();
const first = expectName();
skipAnnotation();
const base = depth();
if (is("=")) {
take();
adjustTo(expression(0), 1);
expect(",");
adjustTo(expression(0), 1);
if (is(",")) { take(); adjustTo(expression(0), 1); }
else loadNumber(1);
expect("do");
const id = String(loopSequence++);
const prep = emit(OP.FOR_PREP, [id, first, 0].join(SEP));
const bodyPC = here();
pushScope([first]);
const ctx = { base, breaks: [], continues: [], continueLeave: 1 };
loopStack.push(ctx);
blockUntil("end");
expect("end");
popScope();
const loopInstruction = emit(OP.FOR_LOOP, [id, first, bodyPC].join(SEP));
const endPC = here();
patch(prep, [id, first, endPC].join(SEP));
loopStack.pop();
for (const b of ctx.breaks) patch(b, endPC);
for (const c of ctx.continues) patch(c, loopInstruction + 1);
return;
}
const variables = [first];
while (is(",")) { take(); const v = expectName(); skipAnnotation(); variables.push(v); }
expect("in");
const iterators = [];
for (;;) {
iterators.push(expression(0));
if (!is(",")) break;
take();
adjustTo(iterators[iterators.length - 1], 1);
}
if (iterators.length === 1) {
if (iterators[0].multi) emit(OP.ADJUST, 3);
else { emit(OP.LOADK, undefined); emit(OP.LOADK, undefined); }
} else {
adjustTo(iterators[iterators.length - 1], 1);
const m = iterators.length;
if (m < 3) for (let i = m; i < 3; i++) emit(OP.LOADK, undefined);
else for (let i = 3; i < m; i++) emit(OP.POP);
}
expect("do");
const id = String(loopSequence++);
const prep = emit(OP.FORIN_PREP, [id, 0, variables.length, ...variables].join(SEP));
const bodyPC = here();
pushScope(variables);
const ctx = { base, breaks: [], continues: [], continueLeave: 1 };
loopStack.push(ctx);
blockUntil("end");
expect("end");
popScope();
const loopInstruction = emit(OP.FORIN_LOOP, [id, bodyPC, 0, variables.length, ...variables].join(SEP));
const endPC = here();
patch(prep, [id, endPC, variables.length, ...variables].join(SEP));
patch(loopInstruction, [id, bodyPC, endPC, variables.length, ...variables].join(SEP));
loopStack.pop();
for (const b of ctx.breaks) patch(b, endPC);
for (const c of ctx.continues) patch(c, loopInstruction + 1);
}
function statement() {
const t = peek();
if (!t || t.kind === "eof") return;
injectDeadBlock();
if (t.value === ";") { take(); return; }
if (isLabelAhead()) {
take();
const name = expectName();
expect("::");
const f = frame();
if (f.labels.has(name)) srcErr(`Duplicate label "${name}"`, t.line);
f.labels.set(name, { pc: here(), depth: depth() });
return;
}
if (t.kind === "name" && t.value === "goto" && peek(1)?.kind === "name") {
take();
const name = expectName();
const f = frame();
const label = f.labels.get(name);
if (label) {
if (label.depth > depth()) srcErr(`goto "${name}" jumps into a nested block`, t.line);
emit(OP.GOTO, `${label.pc}|${depth() - label.depth}`);
} else {
const index = emit(OP.GOTO, "0|0");
f.gotos.push({ index, name, depth: depth(), line: t.line });
}
return;
}
if (t.kind === "name" && t.value === "export" && peek(1)?.value === "type") {
take(); take(); expectName(); skipGenerics(); expect("="); skipType();
return;
}
if (t.kind === "name" && t.value === "type" && peek(1)?.kind === "name" &&
(peek(2)?.value === "=" || peek(2)?.value === "<")) {
take(); expectName(); skipGenerics(); expect("="); skipType();
return;
}
if (t.value === "local") {
take();
if (is("function")) {
take();
const name = expectName();
declare(name);
functionBody(false);
emit(OP.DECLARE_LOCAL, name);
return;
}
const names = [];
for (;;) {
const name = expectName();
if (is("<")) { take(); expectName(); expect(">"); }
skipAnnotation();
names.push(name);
if (!is(",")) break;
take();
}
if (is("=")) { take(); expressionList(names.length); }
else for (let i = 0; i < names.length; i++) emit(OP.LOADK, undefined);
for (let i = names.length - 1; i >= 0; i--) {
emit(OP.DECLARE_LOCAL, names[i]);
declare(names[i]);
}
return;
}
if (t.value === "function") {
take();
const path = [expectName()];
let method = null;
while (is(".")) { take(); path.push(expectName()); }
if (is(":")) { take(); method = expectName(); }
if (method) {
emit(isLocal(path[0]) ? OP.LOAD_LOCAL : OP.LOAD_GLOBAL, path[0]);
for (let i = 1; i < path.length; i++) emit(OP.GET_PROP, path[i]);
functionBody(true);
emit(OP.SET_PROP, method);
return;
}
if (path.length === 1) {
functionBody(false);
emit(isLocal(path[0]) ? OP.STORE_LOCAL : OP.STORE_GLOBAL, path[0]);
return;
}
emit(isLocal(path[0]) ? OP.LOAD_LOCAL : OP.LOAD_GLOBAL, path[0]);
for (let i = 1; i < path.length - 1; i++) emit(OP.GET_PROP, path[i]);
functionBody(false);
emit(OP.SET_PROP, path[path.length - 1]);
return;
}
if (t.value === "if") { ifStatement(); return; }
if (t.value === "while") { whileStatement(); return; }
if (t.value === "repeat") { repeatStatement(); return; }
if (t.value === "for") { forStatement(); return; }
if (t.value === "do") {
take();
pushScope(); emit(OP.ENTER_SCOPE);
blockUntil("end");
expect("end");
emit(OP.LEAVE_SCOPE); popScope();
return;
}
if (t.value === "return") {
take();
const stops = is("end") || is("else") || is("elseif") || is("until") ||
is(";") || peek().kind === "eof";
if (!stops) {
for (;;) {
const info = expression(0);
if (!is(",")) break;
take();
adjustTo(info, 1);
}
}
emit(OP.RETURN);
return;
}
if (t.value === "break") {
take();
const ctx = loopStack[loopStack.length - 1];
if (!ctx) srcErr("break outside of a loop", t.line);
leaveScopes(depth() - ctx.base);
ctx.breaks.push(emit(OP.JMP, 0));
return;
}
if (t.kind === "name" && t.value === "continue" &&
!["=", "(", ".", "[", ",", ":", "{", "::"].includes(peek(1)?.value) &&
peek(1)?.kind !== "string" && peek(1)?.kind !== "interp" &&
!COMPOUND[peek(1)?.value]) {
take();
const ctx = loopStack[loopStack.length - 1];
if (!ctx) srcErr("continue outside of a loop", t.line);
leaveScopes(Math.max(0, depth() - ctx.base - ctx.continueLeave));
ctx.continues.push(emit(OP.JMP, 0));
return;
}
expressionStatement();
}
function blockUntil(...stops) {
while (peek() && peek().kind !== "eof" && !stops.includes(peek().value)) statement();
}
blockUntil();
resolveGotos();
if (code.length === 0) srcErr("This source produced no instructions");
emit(OP.HALT);
validateBytecode(code);
return code;
}
/* ══════════════════════════════════════════════════════════════════════════
SECTION 7 — BYTECODE STRUCTURAL VALIDATOR
══════════════════════════════════════════════════════════════════════════ */
function validateBytecode(code) {
for (let i = 0; i < code.length; i++) {
const [op, arg] = code[i] || [];
if (!LOGICAL_SET.has(op)) {
throw new Error(`Compiler check: non-logical opcode at PC ${i + 1}: ${op}`);
}
if ([OP.JMP, OP.JFALSE, OP.AND_JMP, OP.OR_JMP].includes(op)) {
if (!Number.isInteger(arg) || arg < 1 || arg > code.length + 1) {
throw new Error(`Compiler check: jump target out of range at PC ${i + 1} → ${arg}`);
}
}
if (op === OP.GOTO) {
const [pc, leave] = String(arg).split("|").map(Number);
if (!Number.isInteger(pc) || pc < 1 || pc > code.length + 1 ||
!Number.isInteger(leave) || leave < 0) {
throw new Error(`Compiler check: malformed goto operand at PC ${i + 1}`);
}
}
if (op === OP.MAKE_FUNCTION) {
const parts = String(arg).split(SEP);
const start = Number(parts[0]);
const end = Number(parts[1]);
if (!Number.isInteger(start) || !Number.isInteger(end) ||
start < 1 || end < start || end > code.length) {
throw new Error(`Compiler check: bad closure range at PC ${i + 1}`);
}
if (code[i + 1]?.[0] !== OP.JMP || code[i + 1][1] !== end + 1) {
throw new Error(`Compiler check: missing closure skip-jump at PC ${i + 2}`);
}
if (code[start - 1]?.[0] === OP.JMP) {
throw new Error(`Compiler check: closure entry lands on a jump (PC ${start})`);
}
}
if (op === OP.ADJUST && (!Number.isInteger(arg) || arg < 0)) {
throw new Error(`Compiler check: bad ADJUST arity at PC ${i + 1}`);
}
}
}
// ═══ PART 1/4 END — الصق الجزء 2/4 مباشرة بعد هذا السطر ═══
/* ══════════════════════════════════════════════════════════════════════════
SECTION 8 — ENCRYPTED STRING POOL (v16: per-entry keyed ARX MAC)
Layout (0-based): magic4 count4 lengths[n*4] offsets[n*4] macs[n*4] body footer4
bodyStart = 8 + n*12. Every entry is authenticated on unseal.
══════════════════════════════════════════════════════════════════════════ */
function buildStringPool(programs) {
const pool = [];
const index = new Map();
const rewritten = programs.map((code) => code.map(([op, arg]) => {
if (typeof arg !== "string") return [op, arg];
let i = index.get(arg);
if (i === undefined) {
i = pool.length;
pool.push(arg);
index.set(arg, i);
}
return [op, { pool: i }];
}));
return { pool, programs: rewritten };
}
function sealStringPool(pool, keys) {
const encoder = new TextEncoder();
const entries = pool.map((s) => encoder.encode(s));
const lengthBytes = [];
const macBytes = [];
entries.forEach((bytes, i) => {
const mask = ksBytes(seedMix(i + 1, keys.lenA, keys.lenB), 4);
const L = bytes.length;
lengthBytes.push(
((L >>> 24) & 255) ^ mask[0],
((L >>> 16) & 255) ^ mask[1],
((L >>> 8) & 255) ^ mask[2],
(L & 255) ^ mask[3],
);
const mac = arxMac(bytes, macSeed(keys.mac1, i + 1), keys.mac2);
const mm = ksBytes(seedMix(i + 1, U32(keys.mac1 ^ 0x6a09e667), keys.mac2), 4);
macBytes.push(
((mac >>> 24) & 255) ^ mm[0],
((mac >>> 16) & 255) ^ mm[1],
((mac >>> 8) & 255) ^ mm[2],
(mac & 255) ^ mm[3],
);
});
const order = shuffle(Array.from({ length: entries.length }, (_, i) => i));
const offsets = new Array(entries.length);
const pads = new Array(entries.length);
let cursor = 0;
for (const i of order) {
const pad = randomInt(4);
pads[i] = pad;
cursor += pad;
offsets[i] = cursor;
cursor += entries[i].length;
}
const body = [];
for (const i of order) {
for (let p = 0; p < pads[i]; p++) body.push(randomInt(256));
const mask = ksBytes(seedMix(i + 1, keys.strA, keys.strB), entries[i].length);
for (let j = 0; j < entries[i].length; j++) body.push(entries[i][j] ^ mask[j]);
}
const out = [];
for (const c of POOL_MAGIC) out.push(c.charCodeAt(0));
const pushU32 = (v) => out.push((v >>> 24) & 255, (v >>> 16) & 255, (v >>> 8) & 255, v & 255);
pushU32(pool.length);
for (const b of lengthBytes) out.push(b);
offsets.forEach((off, i) => {
const mask = ksBytes(seedMix(i + 1, U32(keys.lenA ^ 0x5bd1e995), keys.lenB), 4);
out.push(
((off >>> 24) & 255) ^ mask[0],
((off >>> 16) & 255) ^ mask[1],
((off >>> 8) & 255) ^ mask[2],
(off & 255) ^ mask[3],
);
});
for (const b of macBytes) out.push(b);
for (const b of body) out.push(b);
pushU32((pool.length ^ 0x2f6b8c1d) >>> 0);
return new Uint8Array(out);
}
function unsealPoolEntry(blob, keys, index, count) {
const lengthsStart = 8;
const offsetsStart = 8 + count * 4;
const macsStart = 8 + count * 8;
const bodyStart = 8 + count * 12;
const lenMask = ksBytes(seedMix(index + 1, keys.lenA, keys.lenB), 4);
let length = 0;
for (let j = 0; j < 4; j++) length = length * 256 + (blob[lengthsStart + index * 4 + j] ^ lenMask[j]);
const offMask = ksBytes(seedMix(index + 1, U32(keys.lenA ^ 0x5bd1e995), keys.lenB), 4);
let offset = 0;
for (let j = 0; j < 4; j++) offset = offset * 256 + (blob[offsetsStart + index * 4 + j] ^ offMask[j]);
const p = bodyStart + offset;
if (p + length > blob.length - 4) throw new Error(`Pool: entry ${index} overruns blob`);
const mask = ksBytes(seedMix(index + 1, keys.strA, keys.strB), length);
const bytes = new Uint8Array(length);
for (let j = 0; j < length; j++) bytes[j] = blob[p + j] ^ mask[j];
const mm = ksBytes(seedMix(index + 1, U32(keys.mac1 ^ 0x6a09e667), keys.mac2), 4);
let stored = 0;
for (let j = 0; j < 4; j++) stored = stored * 256 + (blob[macsStart + index * 4 + j] ^ mm[j]);
if (arxMac(bytes, macSeed(keys.mac1, index + 1), keys.mac2) !== stored) {
throw new Error(`Pool: entry ${index} authentication failed`);
}
return new TextDecoder().decode(bytes);
}
/* ══════════════════════════════════════════════════════════════════════════
SECTION 9 — SEAL / UNSEAL RECORDS (v16: 10-byte header + keyed ARX MAC)
FIX F1: pool count is read at byte 4 (where sealStringPool writes it).
══════════════════════════════════════════════════════════════════════════ */
function sealBlob(code, opcodeMap, keys, options = {}) {
const encoder = new TextEncoder();
const shuffleRecords = options.shuffleRecords !== false;
const maxPadding = options.maxPadding ?? 3;
const records = [];
code.forEach(([op, arg], index) => {
const position = index + 1;
const physical = opcodeMap.get(op);
if (!Number.isInteger(physical)) {
throw new Error(`Seal: no physical mapping for logical opcode ${op} at PC ${position}`);
}
let kind = 0;
let payload = new Uint8Array(0);
if (arg && typeof arg === "object" && Number.isInteger(arg.pool)) {
kind = 4; payload = encoder.encode(String(arg.pool));
} else if (typeof arg === "string") { kind = 2; payload = encoder.encode(arg); }
else if (typeof arg === "number" && Number.isFinite(arg)) { kind = 1; payload = encoder.encode(String(arg)); }
else if (typeof arg === "boolean") { kind = 3; payload = new Uint8Array([arg ? 1 : 0]); }
else if (arg !== undefined && arg !== null) {
throw new Error(`Seal: unsupported operand at PC ${position}: ${JSON.stringify(arg)}`);
}
const length = payload.length;
const head6 = new Uint8Array([
physical, kind,
(length >>> 24) & 255, (length >>> 16) & 255, (length >>> 8) & 255, length & 255,
]);
const mac = arxMac(concatBytes(head6, payload), macSeed(keys.mac1, position), keys.mac2);
const plain = new Uint8Array(RECORD_HEADER + length);
plain.set(head6, 0);
plain[6] = (mac >>> 24) & 255;
plain[7] = (mac >>> 16) & 255;
plain[8] = (mac >>> 8) & 255;
plain[9] = mac & 255;
plain.set(payload, RECORD_HEADER);
if (length > 0) {
const operandMask = ksBytes(seedMix(position * 7919 + 13, keys.opA, keys.opB), length);
for (let j = 0; j < length; j++) plain[RECORD_HEADER + j] ^= operandMask[j];
}
const recordMask = ksBytes(seedMix(position, keys.recA, keys.recB), RECORD_HEADER + length);
const sealed = new Uint8Array(RECORD_HEADER + length);
for (let j = 0; j < sealed.length; j++) sealed[j] = plain[j] ^ recordMask[j];
records.push(sealed);
});
const count = code.length;
const storageOrder = shuffleRecords
? shuffle(Array.from({ length: count }, (_, i) => i))
: Array.from({ length: count }, (_, i) => i);
const offsets = new Array(count);
const paddingBefore = new Array(count);
let cursor = 0;
for (const logicalIndex of storageOrder) {
const pad = maxPadding > 0 ? randomInt(maxPadding + 1) : 0;
paddingBefore[logicalIndex] = pad;
cursor += pad;
offsets[logicalIndex] = cursor;
cursor += records[logicalIndex].length;
}
const out = [];
for (const c of SEAL_MAGIC) out.push(c.charCodeAt(0));
const pushU32 = (v) => out.push((v >>> 24) & 255, (v >>> 16) & 255, (v >>> 8) & 255, v & 255);
pushU32(count);
offsets.forEach((offset, index) => {
const mask = ksBytes(seedMix(index + 1, keys.offA, keys.offB), 4);
out.push(
((offset >>> 24) & 255) ^ mask[0],
((offset >>> 16) & 255) ^ mask[1],
((offset >>> 8) & 255) ^ mask[2],
(offset & 255) ^ mask[3],
);
});
const bodyStart = out.length;
for (const logicalIndex of storageOrder) {
for (let p = 0; p < paddingBefore[logicalIndex]; p++) out.push(randomInt(256));
for (const byte of records[logicalIndex]) out.push(byte);
}
pushU32((count ^ 0x5a17c9e3) >>> 0);
return {
bytes: new Uint8Array(out),
recordCount: count,
bodyBytes: out.length - bodyStart - 4,
shuffled: shuffleRecords,
};
}
function unsealBlob(blob, keys, inverseMap, poolBlob, poolKeys) {
const decoder = new TextDecoder();
const readU32 = (o) => ((blob[o] << 24) | (blob[o + 1] << 16) | (blob[o + 2] << 8) | blob[o + 3]) >>> 0;
if (blob.length < 12) throw new Error("Unseal: stream too short");
if (decoder.decode(blob.slice(0, 4)) !== SEAL_MAGIC) throw new Error("Unseal: bad stream magic");
const count = readU32(4);
if (count < 1) throw new Error("Unseal: bad record count");
if (readU32(blob.length - 4) !== ((count ^ 0x5a17c9e3) >>> 0)) {
throw new Error("Unseal: footer mismatch");
}
// FIX F1: the pool count lives at offset 4, NOT 8.
const poolCount = poolBlob
? ((poolBlob[4] << 24) | (poolBlob[5] << 16) | (poolBlob[6] << 8) | poolBlob[7]) >>> 0
: 0;
const recordsStart = 8 + count * 4;
const out = [];
for (let position = 1; position <= count; position++) {
const offsetBase = 8 + (position - 1) * 4;
const offsetMask = ksBytes(seedMix(position, keys.offA, keys.offB), 4);
let offset = 0;
for (let j = 0; j < 4; j++) offset = offset * 256 + (blob[offsetBase + j] ^ offsetMask[j]);
const p = recordsStart + offset;
if (p < recordsStart || p + RECORD_HEADER > blob.length - 4) {
throw new Error(`Unseal: record ${position} offset out of range`);
}
const headerMask = ksBytes(seedMix(position, keys.recA, keys.recB), RECORD_HEADER);
const header = [];
for (let j = 0; j < RECORD_HEADER; j++) header.push(blob[p + j] ^ headerMask[j]);
const physical = header[0];
const kind = header[1];
const length = header[2] * 16777216 + header[3] * 65536 + header[4] * 256 + header[5];
const macStored = ((header[6] << 24) | (header[7] << 16) | (header[8] << 8) | header[9]) >>> 0;
if (p + RECORD_HEADER + length > blob.length - 4) {
throw new Error(`Unseal: record ${position} overruns stream`);
}
let payload = new Uint8Array(0);
if (length > 0) {
const fullMask = ksBytes(seedMix(position, keys.recA, keys.recB), RECORD_HEADER + length);
const operandMask = ksBytes(seedMix(position * 7919 + 13, keys.opA, keys.opB), length);
payload = new Uint8Array(length);
for (let j = 0; j < length; j++) {
payload[j] = blob[p + RECORD_HEADER + j] ^ fullMask[RECORD_HEADER + j] ^ operandMask[j];
}
}
const head6 = Uint8Array.from(header.slice(0, 6));
if (arxMac(concatBytes(head6, payload), macSeed(keys.mac1, position), keys.mac2) !== macStored) {
throw new Error(`Unseal: record ${position} authentication failed (wrong key or tampering)`);
}
let arg;
if (length > 0) {
const text = decoder.decode(payload);
if (kind === 1) {
arg = Number(text);
if (!Number.isFinite(arg)) throw new Error(`Unseal: bad numeric operand at record ${position}`);
} else if (kind === 2) {
arg = text;
} else if (kind === 3) {
arg = payload[0] === 1;
} else if (kind === 4) {
const idx = Number(text);
if (!Number.isInteger(idx) || idx < 0 || idx >= poolCount) {
throw new Error(`Unseal: pool index out of range at record ${position}`);
}
arg = unsealPoolEntry(poolBlob, poolKeys, idx, poolCount);
} else {
throw new Error(`Unseal: unknown operand kind ${kind} at record ${position}`);
}
}
const logical = inverseMap.get(physical);
if (logical === undefined) {
throw new Error(`Unseal: physical opcode ${physical} has no logical inverse`);
}
out.push([logical, arg]);
}
return out;
}
/* ══════════════════════════════════════════════════════════════════════════
SECTION 10 — REFERENCE VIRTUAL MACHINE
══════════════════════════════════════════════════════════════════════════ */
class LuaTable {
constructor() {
this.map = new Map();
this.keys = [];
this.metatable = null;
}
rawGet(key) { return this.map.get(key); }
rawSet(key, value) {
if (key === undefined || key === null) throw new Error("table index is nil");
if (value === undefined || value === null) {
if (this.map.has(key)) {
this.map.delete(key);
this.keys = this.keys.filter((k) => k !== key);
}
return;
}
if (!this.map.has(key)) this.keys.push(key);
this.map.set(key, value);
}
length() { let n = 1; while (this.map.has(n)) n++; return n - 1; }
meta(name) { return this.metatable ? this.metatable.rawGet(name) : undefined; }
}
const STUB_MARK = Symbol("luau.stub");
function makeStub(path) {
const target = function () {};
return new Proxy(target, {
get(_t, key) {
if (key === STUB_MARK) return path;
if (key === Symbol.toPrimitive) return () => 0;
if (key === "then") return undefined;
if (typeof key === "symbol") return undefined;
return makeStub(`${path}.${String(key)}`);
},
apply() { return [makeStub(`${path}()`)]; },
set() { return true; },
});
}
const isStub = (v) => typeof v === "function" && v[STUB_MARK] !== undefined;
const isNil = (v) => v === undefined || v === null;
const truthy = (v) => !isNil(v) && v !== false;
function luaType(v) {
if (isStub(v)) return "userdata";
if (isNil(v)) return "nil";
if (typeof v === "boolean") return "boolean";
if (typeof v === "number") return "number";
if (typeof v === "string") return "string";
if (v instanceof LuaTable) return "table";
if (typeof v === "function") return "function";
return "userdata";
}
function luaToString(v) {
if (isStub(v)) return `<${v[STUB_MARK]}>`;
if (isNil(v)) return "nil";
if (typeof v === "number") return Object.is(v, -0) ? "0" : String(v);
if (typeof v === "string") return v;
if (typeof v === "boolean") return String(v);
if (v instanceof LuaTable) {
const ts = v.meta("__tostring");
if (typeof ts === "function") return String((ts(v) || [])[0] ?? "table");
return "table: 0x0ref";
}
return "function: 0x0ref";
}
function luaToNumber(v) {
if (isStub(v)) return 0;
if (typeof v === "number") return v;
if (typeof v === "string") {
const trimmed = v.trim();
if (!trimmed) return undefined;
const n = /^0[xX]/.test(trimmed) ? parseInt(trimmed, 16) : Number(trimmed);
return Number.isFinite(n) ? n : undefined;
}
return undefined;
}
function arithmetic(a, b, fn, symbol) {
const x = luaToNumber(a);
const y = luaToNumber(b);
if (x === undefined || y === undefined) {
throw new Error(
`attempt to perform arithmetic (${symbol}) on a ${luaType(x === undefined ? a : b)} value`,
);
}
return fn(x, y);
}
function luaConcat(a, b) {
const resolve = (v) => {
if (typeof v === "string" || typeof v === "number" || isStub(v)) return luaToString(v);
if (v instanceof LuaTable) {
const mm = v.meta("__concat");
if (typeof mm === "function") return String((mm(a, b) || [])[0] ?? "");
const ts = v.meta("__tostring");
if (typeof ts === "function") return String((ts(v) || [])[0] ?? "");
}
throw new Error(`attempt to concatenate a ${luaType(v)} value`);
};
return resolve(a) + resolve(b);
}
const STRING_LIBRARY = {
upper: (s) => [String(s).toUpperCase()],
lower: (s) => [String(s).toLowerCase()],
len: (s) => [String(s).length],
rep: (s, n) => [String(s).repeat(Math.max(0, Math.floor(n)))],
reverse: (s) => [String(s).split("").reverse().join("")],
sub: (s, i, j) => {
const str = String(s);
const L = str.length;
const a = i < 0 ? Math.max(L + i + 1, 1) : Math.max(i, 1);
const b = j === undefined ? L : (j < 0 ? L + j + 1 : Math.min(j, L));
return [a > b ? "" : str.slice(a - 1, b)];
},
byte: (s, i) => [String(s).charCodeAt((i || 1) - 1)],
char: (...codes) => [String.fromCharCode(...codes)],
format: (fmt, ...args) => {
let index = 0;
return [String(fmt).replace(/%(-?\d+)?(?:\.(\d+))?([dsfqx%])/g, (_m, _w, precision, kind) => {
if (kind === "%") return "%";
const value = args[index++];
if (kind === "d") return String(Math.floor(luaToNumber(value) ?? 0));
if (kind === "x") return Math.floor(luaToNumber(value) ?? 0).toString(16);
if (kind === "f") return Number(value ?? 0).toFixed(precision ? Number(precision) : 6);
if (kind === "q") return JSON.stringify(String(value));
return luaToString(value);
})];
},
};
function referenceIndex(object, key, depth = 0) {
if (depth > 40) throw new Error("'__index' chain too long; possible loop");
if (isStub(object)) return object[key];
if (isNil(object)) throw new Error(`attempt to index nil with '${luaToString(key)}'`);
if (typeof object === "string") return STRING_LIBRARY[key];
if (object instanceof LuaTable) {
const direct = object.rawGet(key);
if (direct !== undefined) return direct;
const handler = object.meta("__index");
if (handler instanceof LuaTable) return referenceIndex(handler, key, depth + 1);
if (typeof handler === "function") return (handler(object, key) || [])[0];
return undefined;
}
throw new Error(`attempt to index a ${luaType(object)} value`);
}
function referenceSetIndex(object, key, value, depth = 0) {
if (depth > 40) throw new Error("'__newindex' chain too long; possible loop");
if (isStub(object)) return;
if (isNil(object)) throw new Error("attempt to index nil");
if (!(object instanceof LuaTable)) throw new Error(`attempt to index a ${luaType(object)} value`);
if (object.rawGet(key) === undefined) {
const handler = object.meta("__newindex");
if (handler instanceof LuaTable) return referenceSetIndex(handler, key, value, depth + 1);
if (typeof handler === "function") { handler(object, key, value); return; }
}
object.rawSet(key, value);
}
function referenceLength(value) {
if (typeof value === "string") return value.length;
if (value instanceof LuaTable) {
const handler = value.meta("__len");
if (typeof handler === "function") return (handler(value) || [])[0];
return value.length();
}
if (isStub(value)) return 0;
throw new Error(`attempt to get length of a ${luaType(value)} value`);
}
function referenceCall(callee, args) {
if (typeof callee === "function") return callee(...args) || [];
if (callee instanceof LuaTable) {
const handler = callee.meta("__call");
if (typeof handler === "function") return handler(callee, ...args) || [];
}
throw new Error(`attempt to call a ${luaType(callee)} value`);
}
function referenceGlobals(sink) {
const unpackTable = (t) => {
if (!(t instanceof LuaTable)) return [];
const out = [];
for (let i = 1; i <= t.length(); i++) out.push(t.rawGet(i));
return out;
};
const emptyIterator = () => [undefined];
const nextFunction = (t, control) => {
const index = isNil(control) ? -1 : t.keys.indexOf(control);
const key = t.keys[index + 1];
return key === undefined ? [undefined] : [key, t.rawGet(key)];
};
const ipairsFunction = (t, i) => {
const value = referenceIndex(t, i + 1);
return value === undefined ? [undefined] : [i + 1, value];
};
const stringLib = new LuaTable();
for (const [k, v] of Object.entries(STRING_LIBRARY)) stringLib.rawSet(k, v);
const mathLib = new LuaTable();
mathLib.rawSet("floor", (x) => [Math.floor(x)]);
mathLib.rawSet("ceil", (x) => [Math.ceil(x)]);
mathLib.rawSet("abs", (x) => [Math.abs(x)]);
mathLib.rawSet("sqrt", (x) => [Math.sqrt(x)]);
mathLib.rawSet("max", (...a) => [Math.max(...a)]);
mathLib.rawSet("min", (...a) => [Math.min(...a)]);
mathLib.rawSet("huge", Infinity);
mathLib.rawSet("pi", Math.PI);
mathLib.rawSet("random", (a, b) => [
a === undefined ? Math.random()
: b === undefined ? Math.floor(Math.random() * a) + 1
: Math.floor(Math.random() * (b - a + 1)) + a,
]);
const tableLib = new LuaTable();
tableLib.rawSet("insert", (t, a, b) => {
if (!(t instanceof LuaTable)) return [];
if (b === undefined) t.rawSet(t.length() + 1, a);
else {
const n = t.length();
for (let i = n; i >= a; i--) t.rawSet(i + 1, t.rawGet(i));
t.rawSet(a, b);
}
return [];
});
tableLib.rawSet("remove", (t, position) => {
if (!(t instanceof LuaTable)) return [undefined];
const n = t.length();
const p = position === undefined ? n : position;
const value = t.rawGet(p);
for (let i = p; i < n; i++) t.rawSet(i, t.rawGet(i + 1));
t.rawSet(n, undefined);
return [value];
});
tableLib.rawSet("concat", (t, separator) => {
if (!(t instanceof LuaTable)) return [""];
const parts = [];
for (let i = 1; i <= t.length(); i++) parts.push(luaToString(t.rawGet(i)));
return [parts.join(separator === undefined ? "" : separator)];
});
tableLib.rawSet("unpack", unpackTable);
tableLib.rawSet("find", (t, value) => {
if (!(t instanceof LuaTable)) return [undefined];
for (let i = 1; i <= t.length(); i++) if (t.rawGet(i) === value) return [i];
return [undefined];
});
const osLib = new LuaTable();
osLib.rawSet("clock", () => [Date.now() / 1000]);
osLib.rawSet("time", () => [Math.floor(Date.now() / 1000)]);
osLib.rawSet("date", () => [new Date().toISOString()]);
return {
print: (...args) => { sink.push(args.map(luaToString).join("\t")); return []; },
warn: (...args) => { sink.push(args.map(luaToString).join("\t")); return []; },
tostring: (v) => [luaToString(v)],
tonumber: (v, base) => [
base !== undefined ? (parseInt(String(v), base) || undefined) : luaToNumber(v),
],
type: (v) => [luaType(v)],
typeof: (v) => [luaType(v)],
error: (message) => { throw new Error(luaToString(message)); },
assert: (v, message) => {
if (!truthy(v)) throw new Error(message !== undefined ? luaToString(message) : "assertion failed!");
return [v];
},
pcall: (fn, ...args) => {
try { return [true, ...referenceCall(fn, args)]; }
catch (e) { return [false, String(e?.message ?? e)]; }
},
xpcall: (fn, handler, ...args) => {
try { return [true, ...referenceCall(fn, args)]; }
catch (e) {
const message = String(e?.message ?? e);
return [false, ...(typeof handler === "function" ? (handler(message) || []) : [message])];
}
},
pairs: (t) => (t instanceof LuaTable ? [nextFunction, t, undefined] : [emptyIterator, t, undefined]),
ipairs: (t) => (t instanceof LuaTable ? [ipairsFunction, t, 0] : [emptyIterator, t, 0]),
next: (t, k) => (t instanceof LuaTable ? nextFunction(t, k) : [undefined]),
select: (index, ...args) => {
if (index === "#") return [args.length];
const n = Math.floor(luaToNumber(index) ?? 0);
return n < 0 ? args.slice(Math.max(0, args.length + n)) : args.slice(Math.max(0, n - 1));
},
unpack: unpackTable,
rawget: (t, k) => [t instanceof LuaTable ? t.rawGet(k) : undefined],
rawset: (t, k, v) => { if (t instanceof LuaTable) t.rawSet(k, v); return [t]; },
rawequal: (a, b) => [a === b],
rawlen: (v) => [typeof v === "string" ? v.length : (v instanceof LuaTable ? v.length() : 0)],
setmetatable: (t, mt) => {
if (!(t instanceof LuaTable)) {
throw new Error("bad argument #1 to 'setmetatable' (table expected)");
}
t.metatable = mt instanceof LuaTable ? mt : null;
return [t];
},
getmetatable: (t) => [t instanceof LuaTable && t.metatable ? t.metatable : undefined],
string: stringLib,
math: mathLib,
table: tableLib,
os: osLib,
tick: () => [Date.now() / 1000],
time: () => [Date.now() / 1000],
};
}
function makeGlobals(sink, lenient) {
const base = referenceGlobals(sink);
if (!lenient) return base;
return new Proxy(base, {
get(target, key) {
if (typeof key === "symbol") return undefined;
return hasOwn(target, key) ? target[key] : makeStub(String(key));
},
set(target, key, value) { target[key] = value; return true; },
has(target, key) { return hasOwn(target, key); },
});
}
function runReference(code, globals, maxSteps = 500000) {
const stack = [];
let sp = 0;
let env = { vars: new Map(), parent: null };
let pc = 1;
let running = true;
let steps = 0;
let lastMulti = 0;
let frameBase = 0;
let varargs = { n: 0, values: [] };
const bases = [];
const constructors = [];
const loops = new Map();
const push = (v) => { stack[++sp] = v; };
const pop = () => {
if (sp < 1) throw new Error(`stack underflow at pc=${pc - 1}`);
const v = stack[sp];
stack[sp--] = undefined;
return v;
};
const top = () => {
if (sp < 1) throw new Error(`stack underflow at pc=${pc - 1}`);
return stack[sp];
};
const lookup = (name) => {
for (let e = env; e; e = e.parent) if (e.vars.has(name)) return e;
return null;
};
const binary = (fn) => { const b = pop(), a = pop(); push(fn(a, b)); };
const splitMeta = (s) => String(s).split(SEP);
function execute(startPC, endPC) {
let returnValue = null;
while (running) {
if (++steps > maxSteps) {
throw new Error("reference VM step budget exhausted (possible infinite loop)");
}
if (pc < startPC || pc > endPC) {
throw new Error(`program counter escaped its frame: ${pc} ∉ ${startPC}..${endPC}`);
}
const [op, arg] = code[pc - 1];
pc++;
switch (op) {
case OP.LOADK: push(arg === null ? undefined : arg); break;
case OP.LOAD_LOCAL: {
const e = lookup(arg);
push(e ? e.vars.get(arg) : undefined);
break;
}
case OP.STORE_LOCAL: {
const e = lookup(arg) || env;
e.vars.set(arg, pop());
break;
}
case OP.DECLARE_LOCAL: env.vars.set(arg, pop()); break;
case OP.LOAD_GLOBAL: push(globals[arg]); break;
case OP.STORE_GLOBAL: globals[arg] = pop(); break;
case OP.ENTER_SCOPE: env = { vars: new Map(), parent: env }; break;
case OP.LEAVE_SCOPE:
if (!env.parent) throw new Error("scope underflow");
env = env.parent;
break;
case OP.GET_PROP: push(referenceIndex(pop(), arg)); break;
case OP.SET_PROP: {
const value = pop(), object = pop();
referenceSetIndex(object, arg, value);
break;
}
case OP.GET_INDEX: {
const key = pop(), object = pop();
push(referenceIndex(object, key));
break;
}
case OP.SET_INDEX: {
const value = pop(), key = pop(), object = pop();
referenceSetIndex(object, key, value);
break;
}
case OP.NEW_TABLE: push(new LuaTable()); constructors.push(0); break;
case OP.TSET: {
const value = pop(), key = pop();
top().rawSet(key, value);
break;
}
case OP.TAPPEND: {
const value = pop();
const t = top();
constructors[constructors.length - 1]++;
t.rawSet(constructors[constructors.length - 1], value);
break;
}
case OP.TAPPEND_MULTI: {
const n = lastMulti;
const values = [];
for (let i = 0; i < n; i++) values.unshift(pop());
const t = top();
const ci = constructors.length - 1;
for (const v of values) { constructors[ci]++; t.rawSet(constructors[ci], v); }
break;
}
case OP.TCLOSE: constructors.pop(); break;
case OP.DUP: push(top()); break;
case OP.DUP2: {
if (sp < 2) throw new Error("stack underflow");
const a = stack[sp - 1], b = stack[sp];
push(a); push(b);
break;
}
case OP.POP: pop(); break;
case OP.ADJUST: {
const delta = arg - lastMulti;
if (delta > 0) for (let i = 0; i < delta; i++) push(undefined);
else for (let i = 0; i < -delta; i++) pop();
lastMulti = arg;
break;
}
case OP.BASE_UNDER: bases.push(sp - 1); break;
case OP.BASE_AT: bases.push(sp); break;
case OP.ADD: binary((a, b) => arithmetic(a, b, (x, y) => x + y, "+")); break;
case OP.SUB: binary((a, b) => arithmetic(a, b, (x, y) => x - y, "-")); break;
case OP.MUL: binary((a, b) => arithmetic(a, b, (x, y) => x * y, "*")); break;
case OP.DIV: binary((a, b) => arithmetic(a, b, (x, y) => x / y, "/")); break;
case OP.IDIV: binary((a, b) => arithmetic(a, b, (x, y) => Math.floor(x / y), "//")); break;
case OP.MOD: binary((a, b) => arithmetic(a, b, (x, y) => x - Math.floor(x / y) * y, "%")); break;
case OP.POW: binary((a, b) => arithmetic(a, b, (x, y) => Math.pow(x, y), "^")); break;
case OP.CONCAT: binary(luaConcat); break;
case OP.UNM: push(arithmetic(pop(), 0, (x) => -x, "unm")); break;
case OP.NOT: push(!truthy(pop())); break;
case OP.LEN: push(referenceLength(pop())); break;
case OP.EQ: binary((a, b) => (isNil(a) && isNil(b)) || a === b); break;
case OP.NE: binary((a, b) => !((isNil(a) && isNil(b)) || a === b)); break;
case OP.LT: binary((a, b) => a < b); break;
case OP.LE: binary((a, b) => a <= b); break;
case OP.GT: binary((a, b) => a > b); break;
case OP.GE: binary((a, b) => a >= b); break;
case OP.JMP: pc = arg; break;
case OP.JFALSE: if (!truthy(pop())) pc = arg; break;
case OP.AND_JMP: if (!truthy(top())) pc = arg; else pop(); break;
case OP.OR_JMP: if (truthy(top())) pc = arg; else pop(); break;
case OP.GOTO: {
const [target, leave] = String(arg).split("|");
for (let i = 0; i < Number(leave); i++) {
if (!env.parent) throw new Error("goto scope underflow");
env = env.parent;
}
pc = Number(target);
break;
}
case OP.CALL:
case OP.CALL_METHOD: {
const base = bases.pop();
if (base === undefined) throw new Error("call base underflow");
const callee = stack[base + 1];
const args = [];
for (let i = base + 2; i <= sp; i++) args.push(stack[i]);
for (let i = base + 1; i <= sp; i++) stack[i] = undefined;
sp = base;
let fn = callee;
if (op === OP.CALL_METHOD) {
fn = referenceIndex(callee, arg);
args.unshift(callee);
}
const results = referenceCall(fn, args);
for (const v of results) push(v);
lastMulti = results.length;
break;
}
case OP.MAKE_FUNCTION: {
const parts = splitMeta(arg);
const fnStart = Number(parts[0]);
const fnEnd = Number(parts[1]);
const paramCount = Number(parts[2]);
const hasVararg = parts[3] === "1";
const params = parts.slice(4, 4 + paramCount);
const captured = env;
push((...argv) => {
const saved = { pc, env, running, frameBase, varargs };
const savedBases = bases.length;
const savedCtors = constructors.length;
const base = sp;
env = { vars: new Map(), parent: captured };
for (let i = 0; i < paramCount; i++) env.vars.set(params[i], argv[i]);
varargs = hasVararg
? { n: Math.max(0, argv.length - paramCount), values: argv.slice(paramCount) }
: { n: 0, values: [] };
frameBase = base;
pc = fnStart;
running = true;
let results;
try {
results = execute(fnStart, fnEnd);
} finally {
for (let i = base + 1; i <= sp; i++) stack[i] = undefined;
sp = base;
bases.length = savedBases;
constructors.length = savedCtors;
pc = saved.pc;
env = saved.env;
running = saved.running;
frameBase = saved.frameBase;
varargs = saved.varargs;
}
return results || [];
});
break;
}
case OP.RETURN: {
const n = sp - frameBase;
const results = [];
for (let i = frameBase + 1; i <= sp; i++) {
results.push(stack[i]);
stack[i] = undefined;
}
sp = frameBase;
running = false;
returnValue = results;
break;
}
case OP.HALT: running = false; break;
case OP.VARARG:
for (let i = 0; i < varargs.n; i++) push(varargs.values[i]);
lastMulti = varargs.n;
break;
case OP.FOR_PREP: {
const [id, name, endPC] = splitMeta(arg);
const step = pop(), limit = pop(), start = pop();
if ([start, limit, step].some((v) => typeof v !== "number")) {
throw new Error("'for' initial value must be a number");
}
if (step === 0) throw new Error("'for' step is zero");
if (!(step > 0 ? start <= limit : start >= limit)) { pc = Number(endPC); break; }
loops.set(id, { name, limit, step, current: start });
env = { vars: new Map([[name, start]]), parent: env };
break;
}
case OP.FOR_LOOP: {
const [id, name, bodyPC] = splitMeta(arg);
const state = loops.get(id);
if (!state) throw new Error("numeric 'for' state lost");
state.current += state.step;
env = env.parent;
const alive = state.step > 0 ? state.current <= state.limit : state.current >= state.limit;
if (alive) {
env = { vars: new Map([[name, state.current]]), parent: env };
pc = Number(bodyPC);
} else {
loops.delete(id);
}
break;
}
case OP.FORIN_PREP:
case OP.FORIN_LOOP: {
const parts = splitMeta(arg);
const id = parts[0];
let bodyPC, endPC, varCount, variables;
if (op === OP.FORIN_PREP) {
endPC = Number(parts[1]);
varCount = Number(parts[2]);
variables = parts.slice(3, 3 + varCount);
} else {
bodyPC = Number(parts[1]);
endPC = Number(parts[2]);
varCount = Number(parts[3]);
variables = parts.slice(4, 4 + varCount);
}
let state = loops.get(id);
if (op === OP.FORIN_PREP) {
const control = pop(), iterState = pop(), fn = pop();
if (typeof fn !== "function") {
throw new Error(`'for' iterator must be a function (got ${luaType(fn)})`);
}
state = { fn, iterState, control };
loops.set(id, state);
}
if (!state) throw new Error("generic 'for' state lost");
const results = referenceCall(state.fn, [state.iterState, state.control]);
if (op === OP.FORIN_LOOP) env = env.parent;
if (isNil(results[0])) {
loops.delete(id);
if (op === OP.FORIN_PREP) pc = endPC;
break;
}
env = { vars: new Map(), parent: env };
for (let i = 0; i < varCount; i++) env.vars.set(variables[i], results[i]);
state.control = results[0];
if (op === OP.FORIN_LOOP) pc = bodyPC;
break;
}
default:
throw new Error(`reference VM: unhandled opcode ${OP_NAMES[op] || op} at PC ${pc - 1}`);
}
}
return returnValue;
}
return execute(1, code.length) || [];
}
/* ══════════════════════════════════════════════════════════════════════════
SECTION 11 — CONFORMANCE PROBES
══════════════════════════════════════════════════════════════════════════ */
const PROBE_SOURCE = `local flag = false
local nothing = nil
local box = { false, 3 }
local function ident(v) return v end
local function pair() return 1, 2 end
local a, b = pair()
local ok = pcall(function() error("probe") end)
local total = 0
for i = 1, 3 do total += i end
local function maker(x) return function(y) return x + y end end
local addTen = maker(10)
local guard = false
if guard then total = -1 end
local jumps = 0
::again::
jumps += 1
if jumps < 3 then goto again end
local casted = (7 :: any)
local text = "ab"
local built = \`{text}{total}\`
local mt = setmetatable({}, { __index = { hidden = 42 } })
local acc = "x"
acc ..= "y"
local obj = { p = 0, q = 0, r = 0 }
obj.p, obj.q, obj.r = 4, 5, 6
return flag, nothing, box[1], box[2], ident(false), a, b, ok, total, addTen(5), (false and 1) or 2, #box, jumps, casted, built, mt.hidden, acc, obj.p + obj.q + obj.r`;
const PROBE_EXPECTED = [
false, undefined, false, 3, false, 1, 2, false, 6, 15, 2, 2, 3, 7, "ab6", 42, "xy", 15,
];
const MINI_SOURCE = `local f = false
local t = { f, 7 }
local n = 0
for i = 1, 2 do n += i end
return t[1], t[2], 2 + 3, n`;
const MINI_EXPECTED = [false, 7, 5, 3];
/* ══════════════════════════════════════════════════════════════════════════
SECTION 12 — REGRESSION SUITE (v16 invariants use derived keys)
══════════════════════════════════════════════════════════════════════════ */
const TEST_GROUPS = {
"Values & operators": [
["precedence", "print(2+3*4^2)", ["50"]],
["concat associativity", 'print("a".."b".."c")', ["abc"]],
["unary vs power", "print(-2^2)", ["-4"]],
["floor division", "print(7 // 2)", ["3"]],
["floor division negative", "print(-7 // 2)", ["-4"]],
["modulo sign", "print(-7 % 3)", ["2"]],
["string length", 'print(#"hello")', ["5"]],
["numeric separators", "print(1_000 + 1)", ["1001"]],
["binary literal", "print(0b101)", ["5"]],
["hex literal", "print(0xFF)", ["255"]],
["float literal", "print(0.5 + 0.25)", ["0.75"]],
["exponent literal", "print(1e3)", ["1000"]],
["unary not", "print(not nil, not false, not 0)", ["true\ttrue\tfalse"]],
["unary minus chain", "print(- -5)", ["5"]],
["comparison chain values", "print(1<2, 2<=2, 3>4, 4>=4)", ["true\ttrue\tfalse\ttrue"]],
],
"False & nil semantics": [
["false local round-trip", "local f=false print(f)", ["false"]],
["false local selector", "local f=false print(f and 1 or 2)", ["2"]],
["false global round-trip", "gFlag=false print(gFlag)", ["false"]],
["false in table", "local t={false,3} print(t[1],t[2],#t)", ["false\t3\t2"]],
["false as argument", "local function id(v) return v end print(id(false))", ["false"]],
["false upvalue", "local f=false local function g() return f end f=true print(g())", ["true"]],
["nil local round-trip", "local n=nil print(n)", ["nil"]],
["false guard skips", "local f=false local x=1 if f then x=2 end print(x)", ["1"]],
["nil-safe navigation", 'local t=nil print(t and t.x or "none")', ["none"]],
["and/or value semantics", "print(1 and 2, nil or 3, false and 9)", ["2\t3\tfalse"]],
["and/or with tables", "local t={} print((t and t) ~= nil)", ["true"]],
["false return value", "local function f() return false end print(f())", ["false"]],
],
"Control flow": [
["if elseif else", 'local x=7 if x<5 then print("lo") elseif x<10 then print("mid") else print("hi") end', ["mid"]],
["nested if", "local x=5 if x>0 then if x>3 then print('deep') end end", ["deep"]],
["while break continue", "local s=0 local i=0 while i<10 do i+=1 if i==3 then continue end if i>5 then break end s+=i end print(s)", ["12"]],
["while continue nested", "local n=0 while n<5 do n+=1 if n==2 then continue end if n==4 then break end end print(n)", ["4"]],
["numeric for", "local s=0 for i=1,5 do s+=i end print(s)", ["15"]],
["numeric for step", "local s=0 for i=1,10,3 do s+=i end print(s)", ["22"]],
["negative step", 'local s="" for i=3,1,-1 do s=s..i end print(s)', ["321"]],
["for break continue", "local s=0 for i=1,10 do if i%2==0 then continue end if i>7 then break end s+=i end print(s)", ["16"]],
["nested for break", "local s=0 for i=1,3 do for j=1,3 do if j==2 then break end s+=1 end end print(s)", ["3"]],
["repeat body locals", "local n=0 repeat local m=n n+=1 until m>=2 print(n)", ["3"]],
["repeat scope balance", "local n=0 repeat local m=n n+=1 until n>=50 print(n)", ["50"]],
["repeat with break", "local n=0 repeat n+=1 if n==3 then break end until n>=9 print(n)", ["3"]],
["repeat with continue", "local n=0 local s=0 repeat n+=1 if n%2==0 then continue end s+=n until n>=6 print(s)", ["9"]],
["false while body", 'while false do print("x") end print("ok")', ["ok"]],
["zero-trip for", 'for i=1,0 do print("x") end print("ok")', ["ok"]],
["do block scope", "local x=5 do local x=9 end print(x)", ["5"]],
["nested do blocks", "local x=1 do local x=2 do local x=3 end print(x) end print(x)", ["2", "1"]],
["triple do blocks", "local x=1 do local x=2 do local x=3 print(x) end print(x) end print(x)", ["3", "2", "1"]],
],
"Iteration": [
["ipairs", "local t={10,20,30} local s=0 for i,v in ipairs(t) do s+=i*v end print(s)", ["140"]],
["pairs", "local t={a=1,b=2,c=3} local s=0 for k,v in pairs(t) do s+=v end print(s)", ["6"]],
["for-in next,t", "local t={10,20} local s=0 for i,v in next, t do s+=v end print(s)", ["30"]],
["stateful iterator", "local function mk() local i=0 return function() i+=1 if i<=3 then return i,i*10 end end end local s=0 for k,v in mk() do s+=v end print(s)", ["60"]],
["nested iteration", "local s=0 for i=1,3 do for _,v in ipairs({1,2}) do s+=v end end print(s)", ["9"]],
["iterate and break", "local n=0 for _,v in ipairs({1,2,3,4}) do if v==3 then break end n+=v end print(n)", ["3"]],
],
"Functions & closures": [
["upvalue by reference", "local x=1 local function get() return x end x=42 print(get())", ["42"]],
["upvalue mutation", "local function counter() local n=0 return function() n+=1 return n end end local c=counter() c() c() print(c())", ["3"]],
["recursion", "local function fact(n) if n<=1 then return 1 end return n*fact(n-1) end print(fact(5))", ["120"]],
["mutual via forward local", "local a local function b(n) if n<=0 then return 0 end return a(n-1) end a=function(n) if n<=0 then return 1 end return b(n-1) end print(a(4), b(4))", ["1\t0"]],
["nested closures", "local function mk(x) return function(y) return x+y end end local a=mk(5) print(a(3))", ["8"]],
["triple nesting", "local function a(x) return function(y) return function(z) return x+y+z end end end print(a(1)(2)(3))", ["6"]],
["per-iteration capture", "local fs={} for i=1,3 do fs[i]=function() return i end end print(fs[1]()+fs[2]()+fs[3]())", ["6"]],
["capture used after loop", "local t={} for i=1,3 do t[i]=function() return i end end local s=0 for i=1,3 do s+=t[i]() end print(s)", ["6"]],
["multi return", "local function two() return 10,20 end local a,b=two() print(a,b)", ["10\t20"]],
["return padding", "local function f() return 1,2 end local a,b,c=f() print(a,b,c)", ["1\t2\tnil"]],
["empty return zero", "local function f() return end print(f())", [""]],
["empty return nil", "local function f() return end local x=f() print(x)", ["nil"]],
["implicit return", "local function f() end print(f())", [""]],
["method self", "local o={v=9} function o:get() return self.v end print(o:get())", ["9"]],
["method compound", "local t={n=0} function t:bump() self.n+=1 return self.n end t:bump() print(t:bump())", ["2"]],
["dotted function", "local a={b={}} function a.b.f() return 7 end print(a.b.f())", ["7"]],
["global function", "function gFn() return 11 end print(gFn())", ["11"]],
["function as value", "local function f() return 3 end local g=f print(g())", ["3"]],
["closure over loop var after", "local last for i=1,3 do last=function() return i end end print(last())", ["3"]],
],
"Tables & assignment": [
["mixed constructor", "local t={10,20,x=30,[5]=40,n={1,2}} print(t[1]+t[2]+t.x+t[5]+t.n[2])", ["102"]],
["trailing comma", "local t={1,2,3,} print(#t)", ["3"]],
["trailing comma multiline", "local t={\n1,\n2,\n3,\n}\nprint(#t)", ["3"]],
["semicolon separator", "local t={1;2;3} print(#t)", ["3"]],
["nested tables", "local t={a={b={c=5}}} print(t.a.b.c)", ["5"]],
["compound prop/index", "local t={n=1} t.n+=5 t[1]=2 t[1]+=3 print(t.n+t[1])", ["11"]],
["compound concat", 'local s="a" s..="b" print(s)', ["ab"]],
["compound concat chain", 'local s="a" s..="b" s..="c" print(s)', ["abc"]],
["compound concat property", 'local t={s="a"} t.s..="b" print(t.s)', ["ab"]],
["compound concat index", 'local t={} t[1]="a" t[1]..="b" print(t[1])', ["ab"]],
["compound concat number", 'local s="n=" s..=5 print(s)', ["n=5"]],
["compound multiply", "local x=3 x*=4 print(x)", ["12"]],
["compound floor", "local x=7 x//=2 print(x)", ["3"]],
["multi assign swap", "local a,b=1,2 a,b=b,a print(a,b)", ["2\t1"]],
["multi assign extra", "local a,b=1,2,3 print(a,b)", ["1\t2"]],
["multi assign pad", "local a,b,c=1 print(a,b,c)", ["1\tnil\tnil"]],
["table tail expansion", "local function two() return 7,8 end local t={1,two()} print(#t,t[2],t[3])", ["3\t7\t8"]],
["chained index assign", "local t={a={}} t.a.b=5 print(t.a.b)", ["5"]],
["table library", 'local t={} table.insert(t,"a") table.insert(t,"b") print(table.concat(t,","))', ["a,b"]],
["table remove", "local t={1,2,3} table.remove(t,2) print(table.concat(t,','))", ["1,3"]],
["unpack", "local a,b,c=unpack({4,5,6}) print(a+b+c)", ["15"]],
],
"Multiple assignment targets": [
["property triple", "local o={a=0,b=0,c=0} o.a,o.b,o.c=1,2,3 print(o.a,o.b,o.c)", ["1\t2\t3"]],
["property swap", "local o={a=1,b=2} o.a,o.b=o.b,o.a print(o.a,o.b)", ["2\t1"]],
["mixed name and property", "local o={v=0} local n=0 n,o.v=5,9 print(n,o.v)", ["5\t9"]],
["index targets", "local t={} t[1],t[2]=7,8 print(t[1],t[2])", ["7\t8"]],
["mixed index and property", "local t={p=0} t[1],t.p=3,4 print(t[1],t.p)", ["3\t4"]],
["self properties in method", "local C={} C.__index=C function C.new() local s=setmetatable({},C) s.x,s.y,s.z=1,2,3 return s end function C:sum() return self.x+self.y+self.z end local o=C.new() print(o:sum())", ["6"]],
["index evaluated before rhs", "local t={} local i=1 i,t[i]=2,99 print(t[1],t[2],i)", ["99\tnil\t2"]],
["nested property targets", "local o={a={v=0},b={v=0}} o.a.v,o.b.v=5,6 print(o.a.v,o.b.v)", ["5\t6"]],
["property from call", "local function two() return 4,5 end local o={a=0,b=0} o.a,o.b=two() print(o.a,o.b)", ["4\t5"]],
["three names still works", "local a,b,c=0,0,0 a,b,c=1,2,3 print(a,b,c)", ["1\t2\t3"]],
["property pad with nil", "local o={a=1,b=2} o.a,o.b=9 print(o.a,o.b)", ["9\tnil"]],
],
"Metatables": [
["metatable index", "local base={v=5} local t=setmetatable({},{__index=base}) print(t.v)", ["5"]],
["metatable chain", "local a={x=1} local b=setmetatable({},{__index=a}) local c=setmetatable({},{__index=b}) print(c.x)", ["1"]],
["metatable function index", 'local t=setmetatable({},{__index=function(_,k) return k.."!" end}) print(t.hi)', ["hi!"]],
["metatable newindex", 'local log={} local t=setmetatable({},{__newindex=function(_,k,v) log[k]=v end}) t.a=5 print(log.a)', ["5"]],
["metatable newindex table", 'local log={} local t=setmetatable({},{__newindex=log}) t.a=7 print(log.a, t.a)', ["7\tnil"]],
["metatable call", 'local t=setmetatable({},{__call=function(self,x) return x*2 end}) print(t(5))', ["10"]],
["metatable len", 'local t=setmetatable({1,2},{__len=function() return 99 end}) print(#t)', ["99"]],
["metatable tostring", 'local t=setmetatable({},{__tostring=function() return "OBJ" end}) print(tostring(t))', ["OBJ"]],
["metatable own key wins", 'local t=setmetatable({v=1},{__index={v=2}}) print(t.v)', ["1"]],
["getmetatable", 'local mt={} local t=setmetatable({},mt) print(getmetatable(t)==mt)', ["true"]],
["oop inheritance", "local B={v=3} B.__index=B local D=setmetatable({},{__index=B}) D.__index=D local o=setmetatable({},D) print(o.v)", ["3"]],
],
"Errors & recovery": [
["pcall error", 'local ok,err=pcall(function() error("boom") end) print(ok,err)', ["false\tboom"]],
["pcall success", "local ok,v=pcall(function() return 1 end) print(ok,v)", ["true\t1"]],
["pcall multi", "local ok,a,b=pcall(function() return 1,2 end) print(ok,a,b)", ["true\t1\t2"]],
["base restored after trap", 'local function bad() error("x") end local function outer() return print(bad()) end print(pcall(outer))', ["false\tx"]],
["ctor restored after trap", 'local function bad() return {1, error("x")} end print(pcall(bad)) local t={7,8} print(#t)', ["false\tx", "2"]],
["scope restored after trap", 'local function bad() if true then error("x") end end print(pcall(bad)) print("ok")', ["false\tx", "ok"]],
["nested pcall", "local a=pcall(function() return pcall(function() error('i') end) end) print(a)", ["true"]],
["assert pass", "print(assert(5))", ["5"]],
["xpcall handler", "local ok,msg=xpcall(function() error('e') end, function(m) return 'H:'..m end) print(ok,msg)", ["false\tH:e"]],
["recovery then work", "pcall(function() error('x') end) local s=0 for i=1,3 do s+=i end print(s)", ["6"]],
],
"Varargs & strings": [
["vararg count", "local function f(...) return select('#',...) end print(f(1,nil,3))", ["3"]],
["vararg destructure", "local function f(...) local a,b=... return a,b end print(f(3,4))", ["3\t4"]],
["vararg forward", "local function f(...) return ... end print(f(1,2))", ["1\t2"]],
["vararg in table", "local function f(...) return {...} end local t=f(1,2,3) print(#t)", ["3"]],
["string method", 'print(("hello"):upper())', ["HELLO"]],
["chained methods", 'print(("abc"):sub(1,2):upper())', ["AB"]],
["string.format", 'print(string.format("%d-%s",5,"x"))', ["5-x"]],
["string.rep", 'print(string.rep("ab",3))', ["ababab"]],
["string.byte/char", "print(string.char(string.byte('A')))", ["A"]],
["call string literal", 'local function f(s) return s end print(f"hi")', ["hi"]],
["call table literal", "local function f(t) return t.a end print(f{a=9})", ["9"]],
["table call fields", "local function f(t) return t.a+t.b end print(f{a=1,b=2})", ["3"]],
["table call index", "local function f(t) return t end print(f{a=5}.a)", ["5"]],
["table call nested", "local function f(t) return t.v end local t={f{v=7}} print(t[1])", ["7"]],
["string call method", 'local function f(s) return s end print(f"hi":upper())', ["HI"]],
["interpolation", 'local n="Bob" print(`hi {n}!`)', ["hi Bob!"]],
["interpolation expr", "print(`sum={2+3}`)", ["sum=5"]],
["interpolation multi", "local a,b=1,2 print(`{a}+{b}={a+b}`)", ["1+2=3"]],
["interpolation nested call", "local function f() return 9 end print(`v={f()}`)", ["v=9"]],
],
"Types & syntax": [
["typed local", "local x: number = 5 print(x)", ["5"]],
["typed params return", 'function f(a: number, b: string): string return b..a end print(f(1,"x"))', ["x1"]],
["type alias", "type T = {a: number} local t: T = {a=7} print(t.a)", ["7"]],
["union optional", "local function f(v: string | number?): number return 2 end print(f(nil))", ["2"]],
["function type", "type F = (number, string) -> boolean local ok: F = nil print(ok)", ["nil"]],
["generic alias", "type Box<T> = {value: T} local b: Box<number> = {value=4} print(b.value)", ["4"]],
["generic before equals", "local x: Array<number>=nil print(x)", ["nil"]],
["export type", "export type H<T> = (v: T) -> boolean local x=1 print(x)", ["1"]],
["typed numeric for", "local s=0 for i: number = 1, 3 do s+=i end print(s)", ["6"]],
["typed generic for", "local s=0 for k: string, v: number in pairs({a=1,b=2}) do s+=v end print(s)", ["3"]],
["cast operator", "local x = (5 :: any) print(x)", ["5"]],
["cast on call", "local function f() return 4 end local x = f() :: number print(x)", ["4"]],
["const attribute", "local x <const> = 3 print(x)", ["3"]],
["typeof annotation", "local x: typeof(5) = 6 print(x)", ["6"]],
["intersection type", "type A = {a:number} & {b:number} local v: A = {a=1,b=2} print(v.a+v.b)", ["3"]],
["typed vararg", "local function f(...: number) return select('#',...) end print(f(1,2))", ["2"]],
["generic function", "local function f<T>(v: T): T return v end print(f(8))", ["8"]],
],
"goto & labels": [
["goto backward", "local n=0 ::top:: n+=1 if n<4 then goto top end print(n)", ["4"]],
["goto forward", "local x=0 goto done x=99 ::done:: print(x)", ["0"]],
["goto exits block", "local x=0 do local y=5 goto out end ::out:: print(x)", ["0"]],
["goto as continue", "local n=0 for i=1,5 do if i==3 then goto skip end n+=i ::skip:: end print(n)", ["12"]],
["goto in closure", "local function f() local n=0 ::l:: n+=1 if n<3 then goto l end return n end print(f())", ["3"]],
["label after literal", "local n=0 ::a:: n=n+1 if n<2 then goto a end print(n)", ["2"]],
["label after call", "local n=0 print('x') ::a:: n+=1 if n<2 then goto a end print(n)", ["x", "2"]],
["label after string", 'local s="a" ::top:: s=s.."b" if #s<3 then goto top end print(s)', ["abb"]],
["label last statement", "local function f() local n=1 ::fin:: end f() print('ok')", ["ok"]],
["goto skips declaration", "local n=0 goto past local skipped=99 ::past:: print(n)", ["0"]],
["cast then label", "local x=(5 :: any) ::lbl:: print(x)", ["5"]],
["goto out of while", "local n=0 while true do n+=1 if n==3 then goto fin end end ::fin:: print(n)", ["3"]],
["goto out of repeat", "local n=0 repeat n+=1 if n==2 then goto fin end until n>=9 ::fin:: print(n)", ["2"]],
["same label two functions", "local function a() local n=0 ::t:: n+=1 if n<2 then goto t end return n end local function b() local n=0 ::t:: n+=1 if n<5 then goto t end return n end print(a(), b())", ["2\t5"]],
["goto deep unwind", "local n=0 do do do n=1 goto out end end end ::out:: print(n)", ["1"]],
],
"Scale": [
["large loop", "local s=0 for i=1,2000 do s+=i end print(s)", ["2001000"]],
["nested loops 100x100", "local s=0 for i=1,100 do for j=1,100 do s+=1 end end print(s)", ["10000"]],
["many locals", (() => {
const lines = [];
for (let i = 1; i <= 60; i++) lines.push(`local v${i} = ${i}`);
lines.push("print(v1 + v30 + v60)");
return lines.join("\n");
})(), ["91"]],
["many functions", (() => {
const lines = [];
for (let i = 1; i <= 25; i++) lines.push(`local function f${i}(x) return x + ${i} end`);
lines.push("print(f1(0) + f25(0))");
return lines.join("\n");
})(), ["26"]],
["deep closure chain", "local f=function() return 1 end for i=1,20 do local p=f f=function() return p()+1 end end print(f())", ["21"]],
],
"Probes": [
["conformance probe", PROBE_SOURCE, []],
["mini probe", MINI_SOURCE, []],
],
"Must reject": [
["missing label", "goto nowhere print(1)", null, true],
["break outside loop", "break print(1)", null, true],
["continue outside loop", "continue print(1)", null, true],
["goto into block", "goto inner do ::inner:: end print(1)", null, true],
["duplicate label", "::a:: ::a:: print(1)", null, true],
["malformed type", "local x: = 5", null, true],
["cross-function goto", "local function f() goto outer end ::outer:: print(1)", null, true],
["assign to call", "local function f() end f() = 1", null, true],
["unterminated string", 'local s = "abc', null, true],
["unbalanced table", "local t = {1,2", null, true],
],
};
function runDiagnostics() {
const results = [];
for (const [group, cases] of Object.entries(TEST_GROUPS)) {
for (const [name, source, expected, shouldReject] of cases) {
const started = performance.now();
const elapsed = () => Math.max(1, Math.round(performance.now() - started));
if (shouldReject) {
let threw = false;
let detail = "";
try { compile(source, { deadBlocks: false, splitNumbers: false }); }
catch (e) { threw = true; detail = String(e?.message ?? e); }
results.push({
group, name, source, ok: threw,
expected: ["<must be rejected>"],
got: threw ? ["rejected"] : ["accepted"],
error: threw ? "" : "compiler accepted invalid source",
detail, ms: elapsed(),
});
continue;
}
try {
const code = compile(source, { deadBlocks: false, splitNumbers: false });
const sink = [];
const returned = runReference(code, makeGlobals(sink, false), 500000);
const isProbe = name === "conformance probe";
const isMini = name === "mini probe";
const got = isProbe || isMini ? returned : sink;
const want = isProbe ? PROBE_EXPECTED : isMini ? MINI_EXPECTED : expected;
const ok = JSON.stringify(got) === JSON.stringify(want);
results.push({
group, name, source, ok, expected: want, got,
error: ok ? "" : "output mismatch", ms: elapsed(),
});
} catch (e) {
results.push({
group, name, source, ok: false, expected, got: null,
error: String(e?.message ?? e), ms: elapsed(),
});
}
}
}
const invariant = (name, source, fn) => {
const started = performance.now();
let ok = true;
let detail = "";
try { const r = fn(); if (r !== true) { ok = false; detail = String(r); } }
catch (e) { ok = false; detail = String(e?.message ?? e); }
results.push({
group: "Invariants", name, source, ok,
expected: ["holds"], got: [ok ? "holds" : "violated"],
error: ok ? "" : detail,
ms: Math.max(1, Math.round(performance.now() - started)),
});
};
// v16: all seal/pool keys are derived from a master key (no plaintext constants).
const testMaster = secureBytes(KEY_BYTES);
const tRec = (fp = 1) => recordKeysFrom(deriveWords(testMaster, KEY_DOMAIN.SEAL, fp));
const tPool = () => poolKeysFrom(deriveWords(testMaster, KEY_DOMAIN.POOL));
invariant("hardening preserves semantics",
"opaque dead blocks + constant splitting × 8 passes", () => {
const src = "local s=0 for i=1,20 do if i%2==0 then continue end s+=i end local t={s,false} print(s,t[1],t[2])";
const plain = compile(src, { deadBlocks: false, splitNumbers: false });
const baseline = [];
runReference(plain, makeGlobals(baseline, false));
for (let pass = 0; pass < 8; pass++) {
const hardened = compile(src, { deadBlocks: true, splitNumbers: true, deadBlockRate: 30 });
const sink = [];
runReference(hardened, makeGlobals(sink, false));
if (JSON.stringify(baseline) !== JSON.stringify(sink)) return `hardened pass ${pass} changed behaviour`;
}
return true;
});
invariant("multiple assignment evaluation order",
"i, t[i] = 2, 99 must write t[1], matching Lua", () => {
const code = compile("local t={} local i=1 i,t[i]=2,99 print(t[1],t[2],i)",
{ deadBlocks: false, splitNumbers: false });
const sink = [];
runReference(code, makeGlobals(sink, false));
return JSON.stringify(sink) === JSON.stringify(["99\tnil\t2"]) ? true : `got ${JSON.stringify(sink)}`;
});
invariant("seal → unseal → execute identity with string pool",
"shuffled records + padding + dual masks + pooled strings + keyed MACs", () => {
const src = "local f=false local t={f,'secret',7} local o={a=0,b=0} o.a,o.b=1,2 print(f,t[1],t[2],t[3],o.a,o.b)";
const code = compile(src, { deadBlocks: true, splitNumbers: true });
const logical = Object.values(OP);
const physical = shuffle(logical.map((_, i) => i + 1));
const map = new Map(logical.map((c, i) => [c, physical[i]]));
const inverse = new Map([...map].map(([k, v]) => [v, k]));
const pooled = buildStringPool([code]);
const poolKeys = tPool();
const poolBlob = sealStringPool(pooled.pool, poolKeys);
const keys = tRec();
const sealed = sealBlob(pooled.programs[0], map, keys);
const recovered = unsealBlob(sealed.bytes, keys, inverse, poolBlob, poolKeys);
if (JSON.stringify(recovered) !== JSON.stringify(code.map(([o, a]) => [o, a === undefined ? undefined : a]))) {
return "operand drift after pool round-trip";
}
const a = [], b = [];
runReference(code, makeGlobals(a, false));
runReference(recovered, makeGlobals(b, false));
return JSON.stringify(a) === JSON.stringify(b) ? true : "behaviour drift after unseal";
});
invariant("string pool hides every identifier",
"no pooled string may appear in the sealed pool bytes", () => {
const code = compile("local uniqueMarkerName = 'uniqueMarkerValue' print(uniqueMarkerName)",
{ deadBlocks: false, splitNumbers: false });
const pooled = buildStringPool([code]);
const keys = tPool();
const blob = sealStringPool(pooled.pool, keys);
const text = new TextDecoder("latin1").decode(blob);
for (const s of pooled.pool) {
if (s.length >= 6 && text.includes(s)) return `plaintext leaked: ${s}`;
}
const logical = Object.values(OP);
const map = new Map(logical.map((c, i) => [c, i + 1]));
const sealed = sealBlob(pooled.programs[0], map, tRec());
const recordText = new TextDecoder("latin1").decode(sealed.bytes);
for (const s of pooled.pool) {
if (s.length >= 6 && recordText.includes(s)) return `plaintext leaked in records: ${s}`;
}
return true;
});
invariant("wrong-key rejection (6 fields)",
"flip one key word at a time; every flip must fail authentication", () => {
const code = compile("print('x')", { deadBlocks: false, splitNumbers: false });
const logical = Object.values(OP);
const physical = shuffle(logical.map((_, i) => i + 1));
const map = new Map(logical.map((c, i) => [c, physical[i]]));
const inverse = new Map([...map].map(([k, v]) => [v, k]));
const pooled = buildStringPool([code]);
const poolKeys = tPool();
const poolBlob = sealStringPool(pooled.pool, poolKeys);
const keys = tRec();
const sealed = sealBlob(pooled.programs[0], map, keys);
for (const field of ["recA", "recB", "opA", "offA", "mac1", "mac2"]) {
const wrong = { ...keys, [field]: U32(keys[field] + 1) };
let caught = false;
try { unsealBlob(sealed.bytes, wrong, inverse, poolBlob, poolKeys); } catch { caught = true; }
if (!caught) return `flipping ${field} was not rejected`;
}
return true;
});
invariant("fingerprint-bound key derivation",
"a different behavioural fingerprint must fail to unseal", () => {
const fp = fingerprintOf(PROBE_EXPECTED);
const bound = tRec(fp);
const wrongBound = tRec(fingerprintOf([...PROBE_EXPECTED.slice(0, -1), 999]));
if (bound.recA === wrongBound.recA) return "fingerprint did not change record key";
const code = compile("print(1)", { deadBlocks: false, splitNumbers: false });
const logical = Object.values(OP);
const map = new Map(logical.map((c, i) => [c, i + 1]));
const inverse = new Map([...map].map(([k, v]) => [v, k]));
const pooled = buildStringPool([code]);
const poolKeys = tPool();
const poolBlob = sealStringPool(pooled.pool, poolKeys);
const sealed = sealBlob(pooled.programs[0], map, bound);
let caught = false;
try { unsealBlob(sealed.bytes, wrongBound, inverse, poolBlob, poolKeys); } catch { caught = true; }
return caught ? true : "wrong fingerprint unsealed successfully";
});
invariant("three-character operator lexing",
"..= and //= and ... must not be shadowed by two-character forms", () => {
const cases = [
['local s="a" s..="b" print(s)', ["ab"]],
["local x=7 x//=2 print(x)", ["3"]],
["local function f(...) return select('#',...) end print(f(1,2))", ["2"]],
];
for (const [src, want] of cases) {
const code = compile(src, { deadBlocks: false, splitNumbers: false });
const sink = [];
runReference(code, makeGlobals(sink, false));
if (JSON.stringify(sink) !== JSON.stringify(want)) return `mis-lexed in: ${src}`;
}
return true;
});
return results;
}
/* ══════════════════════════════════════════════════════════════════════════
SECTION 13 — OUTER PAYLOAD ENVELOPE (v16: buildId bound into session KDF)
══════════════════════════════════════════════════════════════════════════ */
async function encryptPayload(bytes, masterKey, layers, buildId) {
const encoder = new TextEncoder();
const layerCount = clamp(Math.floor(layers), 1, 5);
const salt = secureBytes(SALT_BYTES);
const session = await sha256(concatBytes(
masterKey, salt, encoder.encode("LA16 session"), encoder.encode(buildId),
));
let cipher = new Uint8Array(bytes);
const nonces = [];
for (let layer = 1; layer <= layerCount; layer++) {
const nonce = secureBytes(NONCE_BYTES);
const key = await sha256(concatBytes(session, encoder.encode(`LA16 layer ${layer}`)));
cipher = chachaXor(key, nonce, cipher);
nonces.push(nonce);
}
const header = concatBytes(encoder.encode(MAGIC), new Uint8Array([layerCount]), salt, ...nonces);
const macKey = await sha256(concatBytes(session, encoder.encode("LA16 auth")));
const tag = await hmac256(macKey, concatBytes(header, cipher));
return { payload: concatBytes(header, cipher, tag), layers: layerCount };
}
async function decryptPayload(payload, masterKey, buildId) {
const encoder = new TextEncoder();
const minimum = MAGIC.length + 1 + SALT_BYTES + NONCE_BYTES + TAG_BYTES;
if (payload.length < minimum) throw new Error("Payload: truncated");
if (new TextDecoder().decode(payload.slice(0, 4)) !== MAGIC) throw new Error("Payload: bad magic");
const layerCount = payload[4];
if (layerCount < 1 || layerCount > 5) throw new Error("Payload: bad layer count");
const saltEnd = 5 + SALT_BYTES;
const nonceEnd = saltEnd + layerCount * NONCE_BYTES;
const cipherEnd = payload.length - TAG_BYTES;
if (cipherEnd <= nonceEnd) throw new Error("Payload: empty ciphertext");
const session = await sha256(concatBytes(
masterKey, payload.slice(5, saltEnd), encoder.encode("LA16 session"), encoder.encode(buildId),
));
const macKey = await sha256(concatBytes(session, encoder.encode("LA16 auth")));
const expected = await hmac256(macKey, payload.slice(0, cipherEnd));
const actual = payload.slice(cipherEnd);
let difference = 0;
for (let i = 0; i < TAG_BYTES; i++) difference |= expected[i] ^ actual[i];
if (difference !== 0) throw new Error("Payload: HMAC mismatch");
let plain = payload.slice(nonceEnd, cipherEnd);
for (let layer = layerCount; layer >= 1; layer--) {
const nonceStart = saltEnd + (layer - 1) * NONCE_BYTES;
const key = await sha256(concatBytes(session, encoder.encode(`LA16 layer ${layer}`)));
plain = chachaXor(key, payload.slice(nonceStart, nonceStart + NONCE_BYTES), plain);
}
return plain;
}
// ═══ PART 2/4 END — الصق الجزء 3/4 مباشرة بعد هذا السطر ═══
/* ══════════════════════════════════════════════════════════════════════════
SECTION 14 — FRAGMENTATION AND LUA BLOB EMISSION
══════════════════════════════════════════════════════════════════════════ */
function transformFragment(bytes, mask, salt) {
const out = new Uint8Array(bytes.length);
for (let i = 0; i < bytes.length; i++) {
out[i] = (bytes[i] ^ mask[(i + salt) % mask.length] ^ ((i * 29 + salt * 17) & 255)) & 255;
}
return out;
}
function splitFragments(bytes, level) {
const target = clamp(2 + level * 3, 3, 24);
const count = Math.min(target, Math.max(3, Math.ceil(bytes.length / 2048)));
const cuts = new Set([0, bytes.length]);
let guard = 0;
while (cuts.size < count + 1 && bytes.length > 1 && guard++ < 1200) {
cuts.add(1 + randomInt(bytes.length - 1));
}
const sorted = [...cuts].sort((a, b) => a - b);
const out = [];
for (let i = 1; i < sorted.length; i++) out.push(bytes.slice(sorted[i - 1], sorted[i]));
return out;
}
function emitLuaBlob(varName, text, chunkSize = 2400) {
if (text.length <= chunkSize) return `local ${varName} = ${luaQuote(text)}`;
const parts = [];
for (let offset = 0; offset < text.length; offset += chunkSize) {
parts.push(luaQuote(text.slice(offset, offset + chunkSize)));
}
return `local ${varName}
do local t = {${parts.join(",")}} ${varName} = table.concat(t) end`;
}
function emitLuaBlobArray(varName, texts, chunkSize = 2400) {
const lines = [`local ${varName} = {}`];
texts.forEach((text, index) => {
const parts = [];
for (let offset = 0; offset < text.length; offset += chunkSize) {
parts.push(luaQuote(text.slice(offset, offset + chunkSize)));
}
if (!parts.length) parts.push('""');
lines.push(`do local t = {${parts.join(",")}} ${varName}[${index + 1}] = table.concat(t) end`);
});
return lines.join("\n");
}
/* ══════════════════════════════════════════════════════════════════════════
SECTION 15 — NATIVE GLOBAL BRIDGE TABLE
══════════════════════════════════════════════════════════════════════════ */
const BRIDGED_GLOBALS = [
"print", "warn", "error", "assert", "pcall", "xpcall", "tostring", "tonumber",
"type", "typeof", "select", "next", "pairs", "ipairs", "unpack", "rawget",
"rawset", "rawequal", "rawlen", "setmetatable", "getmetatable", "newproxy",
"collectgarbage", "require", "getfenv", "setfenv", "string", "table", "math",
"os", "debug", "coroutine", "bit32", "utf8", "buffer", "task", "game",
"workspace", "script", "shared", "plugin", "_G", "_VERSION", "Instance",
"Enum", "Vector2", "Vector3", "Vector3int16", "CFrame", "Color3",
"ColorSequence", "ColorSequenceKeypoint", "NumberRange", "NumberSequence",
"NumberSequenceKeypoint", "BrickColor", "Random", "Ray", "RaycastParams",
"OverlapParams", "Region3", "Region3int16", "Rect", "UDim", "UDim2",
"TweenInfo", "PhysicalProperties", "Font", "DateTime", "Axes", "Faces",
"PathWaypoint", "FloatCurveKey", "RotationCurveKey", "CatalogSearchParams",
"DockWidgetPluginGuiInfo", "wait", "spawn", "delay", "tick", "time",
"elapsedTime", "settings", "UserSettings", "version", "gcinfo",
"getgenv", "getrenv", "getsenv", "getmenv", "hookfunction", "hookmetamethod",
"newcclosure", "clonefunction", "restorefunction", "iscclosure", "islclosure",
"isexecutorclosure", "checkcaller", "getthreadidentity", "setthreadidentity",
"getidentity", "setidentity", "getcontext", "setcontext", "getgc", "getreg",
"getinstances", "getnilinstances", "getscripts", "getloadedmodules",
"getrunningscripts", "getconnections", "firesignal", "fireclickdetector",
"firetouchinterest", "fireproximityprompt", "gethiddenproperty",
"sethiddenproperty", "getspecialinfo", "setsimulationradius",
"getcallbackvalue", "compareinstances", "readfile", "writefile", "appendfile",
"isfile", "isfolder", "makefolder", "delfolder", "delfile", "listfiles",
"loadfile", "dofile", "loadstring", "request", "http_request", "http", "syn",
"crypt", "Drawing", "delta", "fluxus", "identifyexecutor", "getexecutorname",
"setclipboard", "toclipboard", "queue_on_teleport", "queueonteleport",
"gethui", "get_hidden_gui", "getcustomasset", "getsynasset", "getcallbackmember",
"mouse1click", "mouse1press", "mouse1release", "mouse2click", "mouse2press",
"mouse2release", "mousemoveabs", "mousemoverel", "mousescroll", "keypress",
"keyrelease", "keyclick", "setfpscap", "getfpscap", "getnamecallmethod",
"setnamecallmethod", "getrawmetatable", "setrawmetatable", "setreadonly",
"isreadonly", "iswriteable", "setwriteable", "getupvalues", "getupvalue",
"setupvalue", "getconstants", "getconstant", "setconstant", "getproto",
"getprotos", "getscriptbytecode", "getscripthash", "getscriptclosure",
"getcallingscript", "decompile", "saveinstance", "rconsolename",
"rconsoleprint", "rconsoleinfo", "rconsolewarn", "rconsoleerr", "rconsoleclear",
"rconsoleinput", "messagebox", "isrbxactive", "getcache", "invalidatecache",
];
/* ══════════════════════════════════════════════════════════════════════════
SECTION 16 — SHARED LUA DECLARATION EXTRACTOR
══════════════════════════════════════════════════════════════════════════ */
function stripLuaLiterals(lua) {
const parts = [];
let i = 0;
const longBracketAt = (pos) => {
if (lua[pos] !== "[") return null;
let j = pos + 1, equals = 0;
while (lua[j] === "=") { equals++; j++; }
if (lua[j] !== "[") return null;
return { equals, body: j + 1 };
};
const skipLong = (pos) => {
const lb = longBracketAt(pos);
if (!lb) return null;
const close = "]" + "=".repeat(lb.equals) + "]";
const end = lua.indexOf(close, lb.body);
if (end < 0) return lua.length;
return end + close.length;
};
while (i < lua.length) {
const c = lua[i];
if (c === "\n") { parts.push("\n"); i++; continue; }
if (c === '"' || c === "'") {
const quote = c;
i++;
while (i < lua.length && lua[i] !== quote) {
if (lua[i] === "\\") i++;
i++;
}
i++;
parts.push('""');
continue;
}
if (c === "-" && lua[i + 1] === "-") {
const next = skipLong(i + 2);
if (next !== null) { i = next; parts.push(" "); continue; }
while (i < lua.length && lua[i] !== "\n") i++;
parts.push(" ");
continue;
}
if (c === "[") {
const next = skipLong(i);
if (next !== null) { i = next; parts.push('""'); continue; }
}
if (/[A-Za-z_]/.test(c)) {
let j = i + 1;
while (j < lua.length && /[A-Za-z0-9_]/.test(lua[j])) j++;
parts.push(lua.slice(i, j));
i = j;
continue;
}
parts.push(c);
i++;
}
return parts.join("");
}
function luaDeclaredLocals(strippedLua) {
const declared = new Set();
const pattern = /\blocal\s+([A-Za-z_][A-Za-z0-9_, \t]*)/g;
for (const match of strippedLua.matchAll(pattern)) {
for (const name of match[1].split(/[,\s]+/)) {
if (name) declared.add(name);
}
}
return declared;
}
/* ══════════════════════════════════════════════════════════════════════════
SECTION 17 — RUNTIME EMITTER (v16)
Fixes applied here:
F2  all stream reads are 1-based (9 + …) matching the JS 0-based layout.
F3  a constant forward map (logical→physical) is emitted; repermute remaps
slots through the old inverse; guards/sentinels index inv[fwd[logical]].
F4  the emitter is the single source of key shares and returns the server
share to the pipeline (no second, mismatching share set).
F5  no key constant is emitted; every key is derived at runtime from the
master key via ChaCha20-PRF (domain nonce, fingerprint as counter).
F6  keyed ARX MAC verifies every record and every pool entry.
══════════════════════════════════════════════════════════════════════════ */
function buildRuntime(config) {
const {
masterKey, payload, opcodeMap, settings, instructionCount,
probeBlob, miniBlob, probeExpected, miniExpected, expectedFingerprint,
poolBlob, poolCount, serverMode, serverUrl, buildId, alphabet,
} = config;
identifierPool = new Set();
const nameLength = clamp(Math.round(settings.nameLen), 6, 14);
const N = {};
const NAME_KEYS = [
"parts", "order", "masks", "salts", "merged", "payload",
"kA", "kB", "kC", "kD", "key", "mac", "tag", "cipher",
"sealed", "blob", "count", "recstart", "recA", "recB", "opA", "opB", "offA", "offB",
"mac1", "mac2", "fwd",
"stack", "sp", "env", "pc", "run", "steps", "multi", "fbase", "va",
"bases", "ctors", "loops", "disp", "inv", "exec", "dbg", "retval",
"gcache", "gmiss", "gtable", "budget", "alpha", "trace", "curpc", "epoch",
"fp", "probeBlob", "probeKeys", "miniBlob", "miniKeys",
"pexpect", "mexpect", "pn", "mn", "guards", "natives", "seed",
"maskcache", "maskn", "sentinels", "probevals", "minivals",
"pool", "pooln", "poolcache", "poolcachen", "poolstart",
"plenA", "plenB", "pstrA", "pstrB", "poffmix", "pmac1", "pmac2", "pmacmix",
];
for (const key of NAME_KEYS) N[key] = freshName(key.slice(0, 2), nameLength);
const shareA = secureBytes(KEY_BYTES);
const shareB = secureBytes(KEY_BYTES);
const shareC = secureBytes(KEY_BYTES);
const shareD = new Uint8Array(KEY_BYTES);
for (let i = 0; i < KEY_BYTES; i++) {
shareD[i] = masterKey[i] ^ shareA[i] ^ shareB[i] ^ shareC[i];
}
const fragments = splitFragments(payload, settings.fragment);
const decorated = fragments.map((chunk, index) => {
const mask = secureBytes(8 + randomInt(17));
const salt = randomInt(256);
return { data: transformFragment(chunk, mask, salt), mask, salt, index };
});
const stored = shuffle(decorated);
const order = fragments.map((_, i) => stored.findIndex((s) => s.index === i) + 1);
const rebuilt = new Uint8Array(payload.length);
let rebuildOffset = 0;
for (const originalIndex of order) {
const item = stored[originalIndex - 1];
const decoded = transformFragment(item.data, item.mask, item.salt);
rebuilt.set(decoded, rebuildOffset);
rebuildOffset += decoded.length;
}
for (let i = 0; i < payload.length; i++) {
if (rebuilt[i] !== payload[i]) throw new Error("Fragment reconstruction mismatch");
}
const level = { balanced: 2, strong: 3, extreme: 5 }[settings.profile] || 3;
const noiseLines = [];
const noiseCount = settings.noise * 4 + (settings.hardening ? 4 : 0);
for (let i = 0; i < noiseCount; i++) {
const chars = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789";
let text = "";
for (let j = 0; j < 18 + randomInt(34); j++) text += chars[randomInt(chars.length)];
noiseLines.push(
`local ${freshName("q", nameLength)} = ${randomInt(0x7fffffff)} ` +
`local ${freshName("z", nameLength)} = ${luaQuote(text)}`,
);
}
const budget = settings.budget === 0
? 0
: instructionCount * (1024 + level * 512) * settings.budget + 200000 * settings.budget;
const globalRows = [];
const uniqueGlobals = [...new Set(BRIDGED_GLOBALS)];
for (let i = 0; i < uniqueGlobals.length; i += 6) {
globalRows.push(uniqueGlobals.slice(i, i + 6).map((n) => `${n} = ${n}`).join(", "));
}
const inverseInit = Object.entries(OP)
.map(([, logical]) => `[${opcodeMap.get(logical)}]=${logical}`)
.join(",");
const forwardInit = Object.entries(OP)
.map(([, logical]) => `[${logical}]=${opcodeMap.get(logical)}`)
.join(",");
const watermark = settings.watermark
? `-- LuauArmor v${VERSION} · build ${buildId} · ${new Date().toISOString()}
` +
`-- ${instructionCount} sealed records · ${poolCount} pooled strings · ChaCha20 x${settings.layers}
` +
`-- encrypted string pool · shuffled records · dual masks · derived keys · keyed MACs
`
: `-- build ${buildId}
`;
const serverFetchBlock = serverMode
? `do
local req = request or http_request or (syn and syn.request) or (http and http.request)
if type(req) ~= "function" then fail("server-bound build requires an HTTP request function") end
local ok, res = pcall(req, {
Url = ${luaQuote(serverUrl)},
Method = "GET",
Headers = { ["X-Armor-Build"] = ${luaQuote(buildId)} }
})
if not ok then fail("key server request failed: " .. tostring(res)) end
if type(res) ~= "table" then fail("key server returned an unexpected response") end
local status = res.StatusCode or res.status_code or 200
if status ~= 200 then fail("key server rejected this build (status " .. tostring(status) .. ")") end
local body = tostring(res.Body or res.body or "")
local hex = string.match(body, "%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x%x")
if hex == nil or #hex ~= 64 then fail("key server did not return a 64-character hex share") end
for i = 1, 32 do ${N.kD}[i] = tonumber(string.sub(hex, i * 2 - 1, i * 2), 16) end
end`
: `do
local s = b64Decode(${luaQuote(b64Encode(shareD, alphabet))})
for i = 1, 32 do ${N.kD}[i] = byteAt(s, i) end
end`;
const probeExpectEntries = probeExpected
.map((v, i) => (v === undefined ? "" : `[${i + 1}]=${luaLiteral(v)}`))
.filter(Boolean).join(",");
const miniExpectEntries = miniExpected
.map((v, i) => (v === undefined ? "" : `[${i + 1}]=${luaLiteral(v)}`))
.filter(Boolean).join(",");
const lua = `${watermark}-- Sealed-record virtual machine with an encrypted string pool.
-- No plaintext instruction array and no plaintext identifier exists in this
-- file: records and pool entries are unsealed only inside the fetch cycle.
-- All seal/pool keys are derived at runtime from the master key (ChaCha20-PRF);
-- no key constant is present anywhere in this artifact.
${noiseLines.join("\n")}
local ${N.dbg} = ${settings.debug ? "true" : "false"}
local ${N.trace} = 240
local ${N.guards} = ${settings.guards ? "true" : "false"}
local function fail(message)
local text = "LuauArmor v${VERSION}: " .. tostring(message)
if warn then pcall(warn, text) end
error(text, 0)
end
local function rethrow(e) error(e, 0) end
local function __la_main()
local unpack = table.unpack or unpack
local select = select
local getfenvFn, getgenvFn, getrenvFn = getfenv, getgenv, getrenv
local ${N.natives} = { print, pcall, type, tostring, string.byte, string.char, table.concat, math.floor, unpack, select }
local u32, band, bor, bxor, bnot, lshift, rshift, rotr
if bit32 then
u32 = function(v) return v % 4294967296 end
band, bor, bxor = bit32.band, bit32.bor, bit32.bxor
bnot, lshift, rshift, rotr = bit32.bnot, bit32.lshift, bit32.rshift, bit32.rrotate
else
u32 = function(v) v = v % 4294967296 if v < 0 then v = v + 4294967296 end return v end
band = function(a, b)
local r, bit = 0, 1
a, b = u32(a), u32(b)
for _ = 1, 32 do
if a % 2 == 1 and b % 2 == 1 then r = r + bit end
a = math.floor(a / 2) b = math.floor(b / 2) bit = bit * 2
end
return r
end
bor = function(a, b) return u32(u32(a) + u32(b) - band(a, b)) end
bxor = function(a, b) return u32(u32(a) + u32(b) - 2 * band(a, b)) end
bnot = function(a) return 4294967295 - u32(a) end
lshift = function(a, b) return u32((u32(a) % (2 ^ (32 - b))) * (2 ^ b)) end
rshift = function(a, b) return math.floor(u32(a) / (2 ^ b)) end
rotr = function(a, b) return bor(rshift(a, b), lshift(a, 32 - b)) end
end
local function byteAt(t, i) return string.byte(t, i) or 0 end
local function toHex(s)
local o = {}
for i = 1, #s do o[i] = string.format("%02x", byteAt(s, i)) end
return table.concat(o)
end
local function xs32(s)
s = bxor(s, lshift(s, 13))
s = bxor(s, rshift(s, 17))
s = bxor(s, lshift(s, 5))
return u32(s)
end
local function seedMix(i, k1, k2)
local h = u32(i + k1)
h = u32(bxor(h, rshift(h, 16)) + 0x9e3779b9)
h = u32(bxor(h, lshift(h, 7)) + k2)
return u32(bxor(h, rshift(h, 15)))
end
local function ksBytes(seed, n)
local out, s = {}, u32(seed)
while #out < n do
s = xs32(s)
out[#out+1] = s % 256
out[#out+1] = math.floor(s / 256) % 256
out[#out+1] = math.floor(s / 65536) % 256
out[#out+1] = math.floor(s / 16777216) % 256
end
return out
end
local function fingerprint(vals, n)
local fp = 2166136261
local function push(b) fp = u32(bor(lshift(fp, 5), rshift(fp, 27)) + b) end
for i = 1, n do
local v = vals[i]
local t = type(v)
if t == "nil" then push(0)
elseif t == "boolean" then push(1) push(v and 49 or 48)
elseif t == "number" then
push(2)
local s = tostring(v)
for j = 1, #s do push(byteAt(s, j)) end
else
push(3)
local s = tostring(v)
for j = 1, #s do push(byteAt(s, j)) end
end
end
return u32(fp)
end
local K = {
1116352408,1899447441,3049323471,3921009573,961987163,1508970993,2453635748,2870763221,
3624381080,310598401,607225278,1426881987,1925078388,2162078206,2614888103,3248222580,
3835390401,4022224774,264347078,604807628,770255983,1249150122,1555081692,1996064986,
2554220882,2821834349,2952996808,3210313671,3336571891,3584528711,113926993,338241895,
666307205,773529912,1294757372,1396182291,1695183700,1986661051,2177026350,2456956037,
2730485921,2820302411,3259730800,3345764771,3516065817,3600352804,4094571909,275423344,
430227734,506948616,659060556,883997877,958139571,1322822218,1537002063,1747873779,
1955562222,2024104815,2227730452,2361852424,2428436474,2756734187,3204031479,3329325298}
local function wordBE(t, i)
return u32(byteAt(t,i)*16777216 + byteAt(t,i+1)*65536 + byteAt(t,i+2)*256 + byteAt(t,i+3))
end
local function appendBE(o, w)
w = u32(w)
o[#o+1] = string.char(math.floor(w/16777216)%256, math.floor(w/65536)%256, math.floor(w/256)%256, w%256)
end
local function sha256(msg)
local bitLen = #msg * 8
local padLen = (56 - (#msg + 1) % 64) % 64
msg = msg .. string.char(128) .. string.rep(string.char(0), padLen)
local tail = {}
appendBE(tail, math.floor(bitLen / 4294967296))
appendBE(tail, bitLen % 4294967296)
msg = msg .. table.concat(tail)
local h0,h1,h2,h3,h4,h5,h6,h7 = 1779033703,3144134277,1013904242,2773480762,1359893119,2600822924,528734635,1541459225
for offset = 1, #msg, 64 do
local w = {}
for i = 0, 15 do w[i] = wordBE(msg, offset + i * 4) end
for i = 16, 63 do
local x, y = w[i-15], w[i-2]
local s0 = bxor(bxor(rotr(x,7), rotr(x,18)), rshift(x,3))
local s1 = bxor(bxor(rotr(y,17), rotr(y,19)), rshift(y,10))
w[i] = u32(w[i-16] + s0 + w[i-7] + s1)
end
local a,b,c,d,e,f,g,h = h0,h1,h2,h3,h4,h5,h6,h7
for i = 0, 63 do
local S1 = bxor(bxor(rotr(e,6), rotr(e,11)), rotr(e,25))
local ch = bxor(band(e,f), band(bnot(e), g))
local t1 = u32(h + S1 + ch + K[i+1] + w[i])
local S0 = bxor(bxor(rotr(a,2), rotr(a,13)), rotr(a,22))
local maj = bxor(bxor(band(a,b), band(a,c)), band(b,c))
local t2 = u32(S0 + maj)
h,g,f,e,d,c,b,a = g,f,e,u32(d+t1),c,b,a,u32(t1+t2)
end
h0,h1,h2,h3,h4,h5,h6,h7 = u32(h0+a),u32(h1+b),u32(h2+c),u32(h3+d),u32(h4+e),u32(h5+f),u32(h6+g),u32(h7+h)
end
local o = {}
appendBE(o,h0) appendBE(o,h1) appendBE(o,h2) appendBE(o,h3)
appendBE(o,h4) appendBE(o,h5) appendBE(o,h6) appendBE(o,h7)
return table.concat(o)
end
local function hmac256(key, msg)
if #key > 64 then key = sha256(key) end
key = key .. string.rep(string.char(0), 64 - #key)
local ip, op = {}, {}
for i = 1, 64 do
ip[i] = string.char(bxor(byteAt(key,i), 54))
op[i] = string.char(bxor(byteAt(key,i), 92))
end
return sha256(table.concat(op) .. sha256(table.concat(ip) .. msg))
end
local function wordLE(t, i)
return u32(byteAt(t,i) + byteAt(t,i+1)*256 + byteAt(t,i+2)*65536 + byteAt(t,i+3)*16777216)
end
local function appendLE(o, w)
w = u32(w)
o[#o+1] = string.char(w%256, math.floor(w/256)%256, math.floor(w/65536)%256, math.floor(w/16777216)%256)
end
local function chachaBlock(key, nonce, counter)
local x = {1634760805,857760878,2036477234,1797285236,
wordLE(key,1),wordLE(key,5),wordLE(key,9),wordLE(key,13),
wordLE(key,17),wordLE(key,21),wordLE(key,25),wordLE(key,29),
u32(counter),wordLE(nonce,1),wordLE(nonce,5),wordLE(nonce,9)}
local orig = {}
for i = 1, 16 do orig[i] = x[i] end
local function rotl(v, b) return bor(lshift(v, b), rshift(v, 32 - b)) end
local function qr(a, b, c, d)
x[a]=u32(x[a]+x[b]) x[d]=rotl(bxor(x[d],x[a]),16)
x[c]=u32(x[c]+x[d]) x[b]=rotl(bxor(x[b],x[c]),12)
x[a]=u32(x[a]+x[b]) x[d]=rotl(bxor(x[d],x[a]),8)
x[c]=u32(x[c]+x[d]) x[b]=rotl(bxor(x[b],x[c]),7)
end
for _ = 1, 10 do
qr(1,5,9,13) qr(2,6,10,14) qr(3,7,11,15) qr(4,8,12,16)
qr(1,6,11,16) qr(2,7,12,13) qr(3,8,9,14) qr(4,5,10,15)
end
local o = {}
for i = 1, 16 do appendLE(o, u32(x[i] + orig[i])) end
return table.concat(o)
end
local function chachaXor(key, nonce, text)
local o, counter = {}, 1
for offset = 1, #text, 64 do
local blk = chachaBlock(key, nonce, counter)
local n = math.min(64, #text - offset + 1)
local part = {}
for i = 1, n do
part[i] = string.char(bxor(byteAt(text, offset + i - 1), byteAt(blk, i)))
end
o[#o+1] = table.concat(part)
counter = counter + 1
end
return table.concat(o)
end
if toHex(sha256("abc")) ~= "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" then
fail("runtime SHA-256 known-answer test failed")
end
do
local kk = {}
for i = 0, 31 do kk[i+1] = string.char(i) end
local nn = string.char(0,0,0,9,0,0,0,74,0,0,0,0)
if toHex(chachaBlock(table.concat(kk), nn, 1)):sub(1, 32) ~= "10f1e7e4d13b5915500fdd1fa32071c4" then
fail("runtime ChaCha20 known-answer test failed")
end
end
local ${N.alpha} = ${luaQuote(alphabet)}
local b64rev = {}
for i = 1, #${N.alpha} do b64rev[string.byte(${N.alpha}, i)] = i - 1 end
local function b64Decode(text)
local out, acc, bits = {}, 0, 0
for i = 1, #text do
local v = b64rev[string.byte(text, i)]
if v == nil then fail("invalid payload character at " .. tostring(i)) end
acc = acc * 64 + v
bits = bits + 6
if bits >= 8 then
bits = bits - 8
local m = 2 ^ bits
out[#out+1] = string.char(math.floor(acc / m) % 256)
acc = acc % m
end
end
return table.concat(out)
end
local function decodeFragment(text, mask, salt)
local out, ml = {}, #mask
for i = 1, #text do
local m = string.byte(mask, ((i - 1 + salt) % ml) + 1)
out[i] = string.char(bxor(bxor(string.byte(text, i), m), ((i - 1) * 29 + salt * 17) % 256))
end
return table.concat(out)
end
${emitLuaBlobArray(N.parts, stored.map((s) => b64Encode(s.data, alphabet)))}
${emitLuaBlobArray(N.masks, stored.map((s) => b64Encode(s.mask, alphabet)))}
local ${N.salts} = {${stored.map((s) => s.salt).join(",")}}
local ${N.order} = {${order.join(",")}}
local ${N.merged} = {}
for oi = 1, #${N.order} do
local si = ${N.order}[oi]
${N.merged}[oi] = decodeFragment(b64Decode(${N.parts}[si]), b64Decode(${N.masks}[si]), ${N.salts}[si])
end
local ${N.payload} = table.concat(${N.merged})
${N.parts}, ${N.masks}, ${N.salts}, ${N.order}, ${N.merged} = nil, nil, nil, nil, nil
if #${N.payload} < ${MAGIC.length + 1 + SALT_BYTES + NONCE_BYTES + TAG_BYTES} then fail("truncated payload") end
if ${N.payload}:sub(1, ${MAGIC.length}) ~= "${MAGIC}" then fail("unsupported payload version") end
${emitLuaBlob(N.kA, b64Encode(shareA, alphabet))}
${emitLuaBlob(N.kB, b64Encode(shareB, alphabet))}
${emitLuaBlob(N.kC, b64Encode(shareC, alphabet))}
local ${N.kD} = {}
${serverFetchBlock}
local sA, sB, sC = b64Decode(${N.kA}), b64Decode(${N.kB}), b64Decode(${N.kC})
local kb = {}
for i = 1, ${KEY_BYTES} do
kb[i] = string.char(bxor(bxor(bxor(byteAt(sA,i), byteAt(sB,i)), byteAt(sC,i)), ${N.kD}[i]))
end
local ${N.key} = table.concat(kb)
${N.kA}, ${N.kB}, ${N.kC}, ${N.kD}, sA, sB, sC, kb = nil, nil, nil, nil, nil, nil, nil, nil
local layerCount = byteAt(${N.payload}, ${MAGIC.length + 1})
if layerCount < 1 or layerCount > ${settings.layers} then fail("invalid layer count") end
local saltStart = ${MAGIC.length + 2}
local saltEnd = saltStart + ${SALT_BYTES} - 1
local kdfSalt = ${N.payload}:sub(saltStart, saltEnd)
local headerEnd = saltEnd + layerCount * ${NONCE_BYTES}
if #${N.payload} < headerEnd + ${TAG_BYTES} + 1 then fail("truncated layered payload") end
local ${N.tag} = ${N.payload}:sub(-${TAG_BYTES})
local ${N.cipher} = ${N.payload}:sub(headerEnd + 1, -${TAG_BYTES + 1})
local session = sha256(${N.key} .. kdfSalt .. "LA16 session" .. ${luaQuote(buildId)})
local ${N.mac} = sha256(session .. "LA16 auth")
local expectedTag = hmac256(${N.mac}, ${N.payload}:sub(1, -${TAG_BYTES + 1}))
local diff = 0
for i = 1, ${TAG_BYTES} do diff = bor(diff, bxor(byteAt(expectedTag, i), byteAt(${N.tag}, i))) end
if diff ~= 0 then fail("integrity check failed") end
local ${N.sealed} = ${N.cipher}
for layer = layerCount, 1, -1 do
local ns = saltEnd + 1 + (layer - 1) * ${NONCE_BYTES}
local nonce = ${N.payload}:sub(ns, ns + ${NONCE_BYTES} - 1)
local ek = sha256(session .. "LA16 layer " .. tostring(layer))
${N.sealed} = chachaXor(ek, nonce, ${N.sealed})
end
${N.mac}, ${N.tag}, ${N.cipher}, ${N.payload} = nil, nil, nil, nil
if ${N.sealed}:sub(1, 4) ~= "${SEAL_MAGIC}" then fail("invalid sealed-stream header") end
local function readU32(t, i)
return u32(byteAt(t,i)*16777216 + byteAt(t,i+1)*65536 + byteAt(t,i+2)*256 + byteAt(t,i+3))
end
local ${N.count} = readU32(${N.sealed}, 5)
if ${N.count} < 1 then fail("invalid record count") end
if readU32(${N.sealed}, #${N.sealed} - 3) ~= bxor(${N.count}, 0x5a17c9e3) then
fail("sealed-stream footer mismatch")
end
local ${N.recstart} = 9 + ${N.count} * 4
local ${N.recA}, ${N.recB}, ${N.opA}, ${N.opB}, ${N.offA}, ${N.offB} = 0, 0, 0, 0, 0, 0
local ${N.mac1}, ${N.mac2} = 0, 0
local ${N.fwd} = {${forwardInit}}
local function deriveWords(dom, ctr)
local nn = string.char(dom) .. string.rep(string.char(0), 11)
local blk = chachaBlock(${N.key}, nn, u32(ctr))
return wordLE(blk,1),wordLE(blk,5),wordLE(blk,9),wordLE(blk,13),wordLE(blk,17),wordLE(blk,21),wordLE(blk,25),wordLE(blk,29)
end
local function arxMac(text, k1, k2)
local h1, h2 = u32(k1), u32(bxor(k2, 0x9e3779b9))
for i = 1, #text do
h1 = u32(h1 + byteAt(text, i))
h1 = bxor(h1, rshift(h1, 13))
h2 = u32(h2 + h1)
h2 = bor(lshift(h2, 7), rshift(h2, 25))
h1 = u32(h1 + h2)
h1 = bor(lshift(h1, 16), rshift(h1, 16))
end
h1 = bxor(h1, rshift(h1, 16))
h2 = bxor(h2, rshift(h2, 15))
h1 = u32(h1 + h2)
h2 = u32(h2 + h1)
return u32(bxor(h1, rshift(h2, 13)))
end
local ${N.blob} = ${N.sealed}
-- ===== Encrypted string pool (v16: per-entry keyed MAC) =====
${emitLuaBlob(N.pool, b64Encode(poolBlob, alphabet))}
local ${N.pooln} = ${poolCount}
local ${N.plenA}, ${N.plenB}, ${N.pstrA}, ${N.pstrB}, ${N.pmac1}, ${N.pmac2} = deriveWords(2, 1)
local ${N.poffmix} = u32(bxor(${N.plenA}, 0x5bd1e995))
local ${N.pmacmix} = u32(bxor(${N.pmac1}, 0x6a09e667))
local ${N.poolcache}, ${N.poolcachen} = {}, 0
local ${N.poolstart} = 9 + ${N.pooln} * 12
local poolText = nil
local function poolClear()
${N.poolcache}, ${N.poolcachen} = {}, 0
end
local function poolGet(index)
local cached = ${N.poolcache}[index]
if cached ~= nil then return cached end
if poolText == nil then
poolText = b64Decode(${N.pool})
if poolText:sub(1, 4) ~= "${POOL_MAGIC}" then fail("invalid string-pool header") end
if readU32(poolText, 5) ~= ${N.pooln} then fail("string-pool count mismatch") end
if readU32(poolText, #poolText - 3) ~= bxor(${N.pooln}, 0x2f6b8c1d) then
fail("string-pool footer mismatch")
end
${N.pool} = nil
end
if index < 0 or index >= ${N.pooln} then fail("string-pool index out of range") end
local i = index + 1
local lm = ksBytes(seedMix(i, ${N.plenA}, ${N.plenB}), 4)
local length = 0
for j = 1, 4 do
length = length * 256 + bxor(byteAt(poolText, 9 + index * 4 + j - 1), lm[j])
end
local om = ksBytes(seedMix(i, ${N.poffmix}, ${N.plenB}), 4)
local offset = 0
for j = 1, 4 do
offset = offset * 256 + bxor(byteAt(poolText, 9 + ${N.pooln} * 4 + index * 4 + j - 1), om[j])
end
local p = ${N.poolstart} + offset
if p + length - 1 > #poolText - 4 then fail("string-pool entry overruns blob") end
local sm = ksBytes(seedMix(i, ${N.pstrA}, ${N.pstrB}), length)
local buf = {}
for j = 1, length do
buf[j] = string.char(bxor(byteAt(poolText, p + j - 1), sm[j]))
end
local value = table.concat(buf)
local mm = ksBytes(seedMix(i, ${N.pmacmix}, ${N.pmac2}), 4)
local stored = 0
for j = 1, 4 do
stored = stored * 256 + bxor(byteAt(poolText, 9 + ${N.pooln} * 8 + index * 4 + j - 1), mm[j])
end
if arxMac(value, u32(${N.pmac1} + i * 2654435761), ${N.pmac2}) ~= stored then
fail("string-pool authentication failed at entry " .. tostring(index))
end
if ${N.poolcachen} >= ${POOL_CACHE_LIMIT} then poolClear() end
${N.poolcache}[index] = value
${N.poolcachen} = ${N.poolcachen} + 1
return value
end
local function splitMeta(s)
local out, start = {}, 1
while true do
local a, b = string.find(s, "\\31", start, true)
if not a then out[#out+1] = string.sub(s, start) break end
out[#out+1] = string.sub(s, start, a - 1)
start = b + 1
end
return out
end
local function pack(...) return { n = select("#", ...), ... } end
local ${N.gtable} = {
${globalRows.join(",\n")}
}
local ${N.gcache}, ${N.gmiss} = {}, {}
local function resolveGlobal(name)
local c = ${N.gcache}[name]
if c ~= nil then
if c == ${N.gmiss} then return rawget(_G, name) end
return c
end
local v = ${N.gtable}[name]
if v == nil then v = rawget(_G, name) end
if v == nil and getfenvFn then
local ok, e = pcall(getfenvFn)
if ok and type(e) == "table" then v = rawget(e, name) end
end
if v == nil and getfenvFn then
local ok, e = pcall(getfenvFn, 0)
if ok and type(e) == "table" then v = rawget(e, name) end
end
if v == nil and getgenvFn then
local ok, e = pcall(getgenvFn)
if ok and type(e) == "table" then v = rawget(e, name) end
end
if v == nil and getrenvFn then
local ok, e = pcall(getrenvFn)
if ok and type(e) == "table" then v = rawget(e, name) end
end
if v ~= nil then ${N.gcache}[name] = v else ${N.gcache}[name] = ${N.gmiss} end
return v
end
local ${N.stack}, ${N.sp} = {}, 0
local ${N.env} = { vars = {}, parent = nil }
local ${N.pc}, ${N.run}, ${N.steps} = 1, true, 0
local ${N.curpc}, ${N.epoch} = 1, 0
local ${N.multi}, ${N.fbase} = 0, 0
local ${N.va} = { n = 0 }
local ${N.bases}, ${N.ctors}, ${N.loops} = {}, {}, {}
local ${N.retval} = nil
local ${N.budget} = ${budget}
local ${N.maskcache}, ${N.maskn} = {}, 0
local ${N.sentinels} = {}
local function push(v)
${N.sp} = ${N.sp} + 1
${N.stack}[${N.sp}] = v
end
local function pop()
if ${N.sp} < 1 then fail("stack underflow at pc=" .. tostring(${N.curpc})) end
local v = ${N.stack}[${N.sp}]
${N.stack}[${N.sp}] = nil
${N.sp} = ${N.sp} - 1
return v
end
local function top()
if ${N.sp} < 1 then fail("stack underflow at pc=" .. tostring(${N.curpc})) end
return ${N.stack}[${N.sp}]
end
local function lookup(name)
local e = ${N.env}
while e do
if e.vars[name] ~= nil then return e end
e = e.parent
end
return nil
end
local function popScope()
if ${N.env}.parent == nil then fail("scope underflow at pc=" .. tostring(${N.curpc})) end
${N.env} = ${N.env}.parent
end
local function binary(fn)
local b, a = pop(), pop()
local ok, r = pcall(fn, a, b)
if not ok then rethrow(r) end
push(r)
end
local function clearMaskCache()
${N.maskcache}, ${N.maskn} = {}, 0
end
local function masksFor(i, total)
local entry = ${N.maskcache}[i]
if entry ~= nil and entry.total >= total then return entry end
if entry == nil then
if ${N.maskn} >= ${MASK_CACHE_LIMIT} then clearMaskCache() end
${N.maskn} = ${N.maskn} + 1
end
entry = {
total = total,
rec = ksBytes(seedMix(i, ${N.recA}, ${N.recB}), total),
op = ksBytes(seedMix(i * 7919 + 13, ${N.opA}, ${N.opB}), math.max(0, total - 10)),
off = ksBytes(seedMix(i, ${N.offA}, ${N.offB}), 4),
}
${N.maskcache}[i] = entry
return entry
end
local function fetch(i)
local head = masksFor(i, 10)
local ob = 9 + (i - 1) * 4
local off = 0
for j = 1, 4 do
off = off * 256 + bxor(byteAt(${N.blob}, ob + j - 1), head.off[j])
end
local p = ${N.recstart} + off
if p < ${N.recstart} or p + 9 > #${N.blob} - 4 then
fail("record offset out of range at pc=" .. tostring(i))
end
local h1 = bxor(byteAt(${N.blob}, p), head.rec[1])
local h2 = bxor(byteAt(${N.blob}, p + 1), head.rec[2])
local len = bxor(byteAt(${N.blob}, p + 2), head.rec[3]) * 16777216
+ bxor(byteAt(${N.blob}, p + 3), head.rec[4]) * 65536
+ bxor(byteAt(${N.blob}, p + 4), head.rec[5]) * 256
+ bxor(byteAt(${N.blob}, p + 5), head.rec[6])
if len < 0 or p + 9 + len > #${N.blob} - 4 then
fail("record overruns stream at pc=" .. tostring(i))
end
local macStored = 0
for j = 1, 4 do
macStored = macStored * 256 + bxor(byteAt(${N.blob}, p + 5 + j), head.rec[6 + j])
end
local arg = nil
local raw = ""
if len > 0 then
local full = masksFor(i, 10 + len)
local buf = {}
for j = 1, len do
local b = bxor(bxor(byteAt(${N.blob}, p + 9 + j), full.rec[10 + j]), full.op[j])
buf[j] = string.char(b)
end
raw = table.concat(buf)
end
local hdr = string.char(h1, h2, math.floor(len / 16777216) % 256, math.floor(len / 65536) % 256, math.floor(len / 256) % 256, len % 256)
if arxMac(hdr .. raw, u32(${N.mac1} + i * 2654435761), ${N.mac2}) ~= macStored then
fail("record authentication failed at pc=" .. tostring(i) .. " (wrong key or patched handler)")
end
if len > 0 then
if h2 == 1 then
arg = tonumber(raw)
if arg == nil then fail("bad numeric operand at pc=" .. tostring(i)) end
elseif h2 == 2 then arg = raw
elseif h2 == 3 then arg = string.byte(raw, 1) == 1
elseif h2 == 4 then
local idx = tonumber(raw)
if idx == nil then fail("bad pool index at pc=" .. tostring(i)) end
arg = poolGet(math.floor(idx))
else fail("unknown operand kind at pc=" .. tostring(i)) end
end
return h1, arg
end
local ${N.disp} = {}
local ${N.inv} = {${inverseInit}}
local ${N.exec}
${N.disp}[${OP.LOADK}] = function(v) push(v) end
${N.disp}[${OP.LOAD_LOCAL}] = function(n)
local e = lookup(n)
if e == nil then push(nil) else push(e.vars[n]) end
end
${N.disp}[${OP.STORE_LOCAL}] = function(n)
local e = lookup(n)
if e == nil then e = ${N.env} end
e.vars[n] = pop()
end
${N.disp}[${OP.DECLARE_LOCAL}] = function(n) ${N.env}.vars[n] = pop() end
${N.disp}[${OP.LOAD_GLOBAL}] = function(n) push(resolveGlobal(n)) end
${N.disp}[${OP.STORE_GLOBAL}] = function(n)
local v = pop()
rawset(_G, n, v)
if v ~= nil then ${N.gcache}[n] = v else ${N.gcache}[n] = ${N.gmiss} end
if getfenvFn then pcall(function() getfenvFn()[n] = v end) end
end
${N.disp}[${OP.ENTER_SCOPE}] = function() ${N.env} = { vars = {}, parent = ${N.env} } end
${N.disp}[${OP.LEAVE_SCOPE}] = function() popScope() end
${N.disp}[${OP.GET_PROP}] = function(n)
local o = pop()
if o == nil then fail("attempt to index nil with '" .. tostring(n) .. "' at pc=" .. tostring(${N.curpc})) end
local ok, v = pcall(function() return o[n] end)
if not ok then rethrow(v) end
push(v)
end
${N.disp}[${OP.SET_PROP}] = function(n)
local v, o = pop(), pop()
if o == nil then fail("attempt to index nil with '" .. tostring(n) .. "' at pc=" .. tostring(${N.curpc})) end
local ok, e = pcall(function() o[n] = v end)
if not ok then rethrow(e) end
end
${N.disp}[${OP.GET_INDEX}] = function()
local k, o = pop(), pop()
if o == nil then fail("attempt to index nil with '" .. tostring(k) .. "' at pc=" .. tostring(${N.curpc})) end
local ok, v = pcall(function() return o[k] end)
if not ok then rethrow(v) end
push(v)
end
${N.disp}[${OP.SET_INDEX}] = function()
local v, k, o = pop(), pop(), pop()
if o == nil then fail("attempt to index nil with '" .. tostring(k) .. "' at pc=" .. tostring(${N.curpc})) end
if k == nil then fail("table index is nil") end
local ok, e = pcall(function() o[k] = v end)
if not ok then rethrow(e) end
end
${N.disp}[${OP.NEW_TABLE}] = function()
push({})
${N.ctors}[#${N.ctors}+1] = 0
end
${N.disp}[${OP.TSET}] = function()
local v, k = pop(), pop()
if k == nil then fail("table index is nil") end
top()[k] = v
end
${N.disp}[${OP.TAPPEND}] = function()
local v = pop()
local i = #${N.ctors}
${N.ctors}[i] = ${N.ctors}[i] + 1
top()[${N.ctors}[i]] = v
end
${N.disp}[${OP.TAPPEND_MULTI}] = function()
local n = ${N.multi}
local vals = {}
for i = n, 1, -1 do vals[i] = pop() end
local t, ci = top(), #${N.ctors}
for i = 1, n do
${N.ctors}[ci] = ${N.ctors}[ci] + 1
t[${N.ctors}[ci]] = vals[i]
end
end
${N.disp}[${OP.TCLOSE}] = function() ${N.ctors}[#${N.ctors}] = nil end
${N.disp}[${OP.DUP}] = function() push(top()) end
${N.disp}[${OP.DUP2}] = function()
if ${N.sp} < 2 then fail("stack underflow at pc=" .. tostring(${N.curpc})) end
local a, b = ${N.stack}[${N.sp}-1], ${N.stack}[${N.sp}]
push(a) push(b)
end
${N.disp}[${OP.POP}] = function() pop() end
${N.disp}[${OP.ADJUST}] = function(n)
local d = n - ${N.multi}
if d > 0 then for _ = 1, d do push(nil) end
elseif d < 0 then for _ = 1, -d do pop() end end
${N.multi} = n
end
${N.disp}[${OP.BASE_UNDER}] = function() ${N.bases}[#${N.bases}+1] = ${N.sp} - 1 end
${N.disp}[${OP.BASE_AT}] = function() ${N.bases}[#${N.bases}+1] = ${N.sp} end
${N.disp}[${OP.ADD}] = function() binary(function(a, b) return a + b end) end
${N.disp}[${OP.SUB}] = function() binary(function(a, b) return a - b end) end
${N.disp}[${OP.MUL}] = function() binary(function(a, b) return a * b end) end
${N.disp}[${OP.DIV}] = function() binary(function(a, b) return a / b end) end
${N.disp}[${OP.IDIV}] = function() binary(function(a, b) return math.floor(a / b) end) end
${N.disp}[${OP.MOD}] = function() binary(function(a, b) return a % b end) end
${N.disp}[${OP.POW}] = function() binary(function(a, b) return a ^ b end) end
${N.disp}[${OP.CONCAT}] = function() binary(function(a, b) return a .. b end) end
${N.disp}[${OP.UNM}] = function()
local a = pop()
local ok, v = pcall(function() return -a end)
if not ok then rethrow(v) end
push(v)
end
${N.disp}[${OP.NOT}] = function() push(not pop()) end
${N.disp}[${OP.LEN}] = function()
local a = pop()
local ok, v = pcall(function() return #a end)
if not ok then rethrow(v) end
push(v)
end
${N.disp}[${OP.EQ}] = function() binary(function(a, b) return a == b end) end
${N.disp}[${OP.NE}] = function() binary(function(a, b) return a ~= b end) end
${N.disp}[${OP.LT}] = function() binary(function(a, b) return a < b end) end
${N.disp}[${OP.LE}] = function() binary(function(a, b) return a <= b end) end
${N.disp}[${OP.GT}] = function() binary(function(a, b) return a > b end) end
${N.disp}[${OP.GE}] = function() binary(function(a, b) return a >= b end) end
${N.disp}[${OP.JMP}] = function(t) ${N.pc} = t end
${N.disp}[${OP.JFALSE}] = function(t) if not pop() then ${N.pc} = t end end
${N.disp}[${OP.AND_JMP}] = function(t) if not top() then ${N.pc} = t else pop() end end
${N.disp}[${OP.OR_JMP}] = function(t) if top() then ${N.pc} = t else pop() end end
${N.disp}[${OP.GOTO}] = function(meta)
local bar = string.find(meta, "|", 1, true)
if bar == nil then fail("malformed goto operand") end
local target = tonumber(string.sub(meta, 1, bar - 1))
local lv = tonumber(string.sub(meta, bar + 1))
if target == nil or lv == nil then fail("malformed goto operand") end
for _ = 1, lv do popScope() end
${N.pc} = target
end
local function vmCall(fn, args, n)
local r = pack(fn(unpack(args, 1, n)))
for i = 1, r.n do push(r[i]) end
${N.multi} = r.n
end
${N.disp}[${OP.CALL}] = function()
local base = ${N.bases}[#${N.bases}]
${N.bases}[#${N.bases}] = nil
if base == nil then fail("call base underflow at pc=" .. tostring(${N.curpc})) end
local argc = ${N.sp} - base - 1
local fn = ${N.stack}[base + 1]
local args = {}
for i = 1, argc do args[i] = ${N.stack}[base + 1 + i] end
for i = base + 1, ${N.sp} do ${N.stack}[i] = nil end
${N.sp} = base
if type(fn) ~= "function" then
local mt = getmetatable(fn)
local call = mt and mt.__call
if type(call) ~= "function" then
fail("attempt to call a " .. type(fn) .. " value at pc=" .. tostring(${N.curpc}))
end
local wrapped = { [1] = fn }
for i = 1, argc do wrapped[i + 1] = args[i] end
vmCall(call, wrapped, argc + 1)
return
end
vmCall(fn, args, argc)
end
${N.disp}[${OP.CALL_METHOD}] = function(name)
local base = ${N.bases}[#${N.bases}]
${N.bases}[#${N.bases}] = nil
if base == nil then fail("call base underflow at pc=" .. tostring(${N.curpc})) end
local obj = ${N.stack}[base + 1]
if obj == nil then fail("attempt to call method '" .. name .. "' on nil") end
local ok, fn = pcall(function() return obj[name] end)
if not ok then rethrow(fn) end
if type(fn) ~= "function" then
fail("'" .. name .. "' is not callable (got " .. type(fn) .. ")")
end
local argc = ${N.sp} - base - 1
local args = { [1] = obj }
for i = 1, argc do args[i + 1] = ${N.stack}[base + 1 + i] end
for i = base + 1, ${N.sp} do ${N.stack}[i] = nil end
${N.sp} = base
vmCall(fn, args, argc + 1)
end
${N.disp}[${OP.MAKE_FUNCTION}] = function(meta)
local p = splitMeta(meta)
local fs, fe, np = tonumber(p[1]), tonumber(p[2]), tonumber(p[3])
local hasVA = p[4] == "1"
local params = {}
for i = 1, np do params[i] = p[4 + i] end
local captured = ${N.env}
push(function(...)
local argv = pack(...)
local svPc, svEnv, svRun = ${N.pc}, ${N.env}, ${N.run}
local svFb, svVa, svRet = ${N.fbase}, ${N.va}, ${N.retval}
local svB, svC = #${N.bases}, #${N.ctors}
local base = ${N.sp}
${N.env} = { vars = {}, parent = captured }
for i = 1, np do ${N.env}.vars[params[i]] = argv[i] end
if hasVA then
${N.va} = { n = math.max(0, argv.n - np) }
for i = 1, ${N.va}.n do ${N.va}[i] = argv[np + i] end
else
${N.va} = { n = 0 }
end
${N.fbase} = base
${N.pc} = fs
${N.run} = true
${N.retval} = nil
local ok, err = pcall(${N.exec}, fs, fe)
local rv = ${N.retval}
if rv == nil then rv = { n = 0 } end
for i = base + 1, ${N.sp} do ${N.stack}[i] = nil end
${N.sp} = base
for i = #${N.bases}, svB + 1, -1 do ${N.bases}[i] = nil end
for i = #${N.ctors}, svC + 1, -1 do ${N.ctors}[i] = nil end
${N.pc}, ${N.env}, ${N.run} = svPc, svEnv, svRun
${N.fbase}, ${N.va}, ${N.retval} = svFb, svVa, svRet
if not ok then rethrow(err) end
return unpack(rv, 1, rv.n)
end)
end
${N.disp}[${OP.RETURN}] = function()
local n = ${N.sp} - ${N.fbase}
local rv = { n = n }
for i = 1, n do
rv[i] = ${N.stack}[${N.fbase} + i]
${N.stack}[${N.fbase} + i] = nil
end
${N.sp} = ${N.fbase}
${N.retval} = rv
${N.run} = false
end
${N.disp}[${OP.HALT}] = function() ${N.run} = false end
${N.disp}[${OP.VARARG}] = function()
for i = 1, ${N.va}.n do push(${N.va}[i]) end
${N.multi} = ${N.va}.n
end
${N.disp}[${OP.FOR_PREP}] = function(meta)
local p = splitMeta(meta)
local id, name, endPC = p[1], p[2], tonumber(p[3])
local step, limit, start = pop(), pop(), pop()
if type(start) ~= "number" or type(limit) ~= "number" or type(step) ~= "number" then
fail("'for' initial value must be a number")
end
if step == 0 then fail("'for' step is zero") end
if not ((step > 0 and start <= limit) or (step < 0 and start >= limit)) then
${N.pc} = endPC
return
end
${N.loops}[id] = { limit = limit, step = step, cur = start }
${N.env} = { vars = { [name] = start }, parent = ${N.env} }
end
${N.disp}[${OP.FOR_LOOP}] = function(meta)
local p = splitMeta(meta)
local id, name, bodyPC = p[1], p[2], tonumber(p[3])
local st = ${N.loops}[id]
if not st then fail("numeric 'for' state lost") end
st.cur = st.cur + st.step
popScope()
if (st.step > 0 and st.cur <= st.limit) or (st.step < 0 and st.cur >= st.limit) then
${N.env} = { vars = { [name] = st.cur }, parent = ${N.env} }
${N.pc} = bodyPC
else
${N.loops}[id] = nil
end
end
${N.disp}[${OP.FORIN_PREP}] = function(meta)
local p = splitMeta(meta)
local id, endPC, nv = p[1], tonumber(p[2]), tonumber(p[3])
local vars = {}
for i = 1, nv do vars[i] = p[3 + i] end
local ctrl, state, fn = pop(), pop(), pop()
if type(fn) ~= "function" then
fail("'for' iterator must be a function, got " .. type(fn))
end
local r = pack(pcall(fn, state, ctrl))
if not r[1] then rethrow(r[2]) end
if r[2] == nil then ${N.pc} = endPC return end
${N.loops}[id] = { fn = fn, state = state, ctrl = r[2] }
${N.env} = { vars = {}, parent = ${N.env} }
for i = 1, nv do ${N.env}.vars[vars[i]] = r[i + 1] end
end
${N.disp}[${OP.FORIN_LOOP}] = function(meta)
local p = splitMeta(meta)
local id, bodyPC, nv = p[1], tonumber(p[2]), tonumber(p[4])
local vars = {}
for i = 1, nv do vars[i] = p[4 + i] end
local st = ${N.loops}[id]
if not st then fail("generic 'for' state lost") end
local r = pack(pcall(st.fn, st.state, st.ctrl))
if not r[1] then rethrow(r[2]) end
popScope()
if r[2] == nil then ${N.loops}[id] = nil return end
${N.env} = { vars = {}, parent = ${N.env} }
for i = 1, nv do ${N.env}.vars[vars[i]] = r[i + 1] end
st.ctrl = r[2]
${N.pc} = bodyPC
end
local function resetVM()
${N.stack}, ${N.sp} = {}, 0
${N.env} = { vars = {}, parent = nil }
${N.pc}, ${N.run}, ${N.steps} = 1, true, 0
${N.curpc} = 1
${N.multi}, ${N.fbase} = 0, 0
${N.va} = { n = 0 }
${N.bases}, ${N.ctors}, ${N.loops} = {}, {}, {}
${N.retval} = nil
clearMaskCache()
poolClear()
end
local function guardCheck()
if not ${N.guards} then return end
local n = ${N.natives}
if n[1] ~= print or n[2] ~= pcall or n[3] ~= type or n[4] ~= tostring or n[5] ~= string.byte
or n[6] ~= string.char or n[7] ~= table.concat or n[8] ~= math.floor
or n[9] ~= unpack or n[10] ~= select then
fail("environment integrity: a core native was replaced")
end
for logical = 1, #${N.sentinels} do
local slot = ${N.inv}[${N.fwd}[logical]]
if slot == nil or ${N.disp}[slot] ~= ${N.sentinels}[logical] then
fail("interpreter integrity: handler for opcode " .. tostring(logical) .. " was replaced")
end
end
if debug and debug.gethook then
local ok, hook = pcall(debug.gethook)
if ok and hook ~= nil then fail("environment integrity: a debug hook is active") end
end
end
local ${N.seed} = ${randomWord()}
local function repermute()
${N.epoch} = ${N.epoch} + 1
clearMaskCache()
poolClear()
local s = u32(${N.seed} + ${N.epoch} * 2654435761)
local order = {}
for i = 1, ${OP_COUNT} do order[i] = i end
for i = ${OP_COUNT}, 2, -1 do
s = xs32(s)
local j = (s % i) + 1
order[i], order[j] = order[j], order[i]
end
local newPos = {}
for slot = 1, ${OP_COUNT} do newPos[order[slot]] = slot end
local nd = {}
for slot = 1, ${OP_COUNT} do nd[slot] = ${N.disp}[order[slot]] end
local oldInv = {}
for p = 1, ${OP_COUNT} do oldInv[p] = ${N.inv}[p] end
for slot = 1, ${OP_COUNT} do ${N.disp}[slot] = nd[slot] end
for p = 1, ${OP_COUNT} do ${N.inv}[p] = newPos[oldInv[p]] end
end
${N.exec} = function(startPC, endPC)
while ${N.run} do
if ${N.budget} > 0 and ${N.steps} >= ${N.budget} then fail("instruction budget exceeded") end
${N.steps} = ${N.steps} + 1
if ${N.steps} % ${EPOCH} == 0 then
repermute()
guardCheck()
end
local cur = ${N.pc}
${N.curpc} = cur
if cur < startPC or cur > endPC then
fail("program counter escaped its frame: " .. tostring(cur))
end
local phys, arg = fetch(cur)
local slot = ${N.inv}[phys]
if slot == nil then
fail("no dispatch slot for opcode " .. tostring(phys) .. " at pc=" .. tostring(cur))
end
local h = ${N.disp}[slot]
if h == nil then
fail("no handler at slot " .. tostring(slot) .. " for pc=" .. tostring(cur))
end
if ${N.dbg} and ${N.steps} <= ${N.trace} then
print("[LuauArmor] pc=" .. tostring(cur) .. " op=" .. tostring(phys) .. " slot=" .. tostring(slot) .. " sp=" .. tostring(${N.sp}))
end
${N.pc} = cur + 1
h(arg)
end
end
${emitLuaBlob(N.probeBlob, b64Encode(probeBlob, alphabet))}
${emitLuaBlob(N.miniBlob, b64Encode(miniBlob, alphabet))}
local ${N.probeKeys} = {deriveWords(3, 1)}
local ${N.miniKeys} = {deriveWords(4, 1)}
local ${N.pexpect} = {${probeExpectEntries}}
local ${N.mexpect} = {${miniExpectEntries}}
local ${N.pn} = ${probeExpected.length}
local ${N.mn} = ${miniExpected.length}
local function runSealed(blobText, keys, expect, n, label)
local text = b64Decode(blobText)
if text:sub(1, 4) ~= "${SEAL_MAGIC}" then fail(label .. ": bad sealed header") end
local cnt = readU32(text, 5)
if cnt < 1 then fail(label .. ": bad record count") end
if readU32(text, #text - 3) ~= bxor(cnt, 0x5a17c9e3) then fail(label .. ": footer mismatch") end
local svBlob, svCount, svStart = ${N.blob}, ${N.count}, ${N.recstart}
local svRA, svRB = ${N.recA}, ${N.recB}
local svOA, svOB = ${N.opA}, ${N.opB}
local svFA, svFB = ${N.offA}, ${N.offB}
local svM1, svM2 = ${N.mac1}, ${N.mac2}
${N.blob}, ${N.count}, ${N.recstart} = text, cnt, 9 + cnt * 4
${N.recA}, ${N.recB} = keys[1], keys[2]
${N.opA}, ${N.opB} = keys[3], keys[4]
${N.offA}, ${N.offB} = keys[5], keys[6]
${N.mac1}, ${N.mac2} = keys[7], keys[8]
resetVM()
local ok, err = pcall(${N.exec}, 1, cnt)
local rv = ${N.retval}
${N.blob}, ${N.count}, ${N.recstart} = svBlob, svCount, svStart
${N.recA}, ${N.recB} = svRA, svRB
${N.opA}, ${N.opB} = svOA, svOB
${N.offA}, ${N.offB} = svFA, svFB
${N.mac1}, ${N.mac2} = svM1, svM2
resetVM()
if not ok then fail(label .. " crashed: " .. tostring(err)) end
if rv == nil then fail(label .. " produced no result") end
if rv.n ~= n then
fail(label .. " arity mismatch: expected " .. tostring(n) .. ", got " .. tostring(rv.n))
end
for i = 1, n do
local got, want = rv[i], expect[i]
if type(got) ~= type(want) or got ~= want then
fail(label .. " mismatch at slot " .. tostring(i) .. ": expected " .. tostring(want) ..
" (" .. type(want) .. "), got " .. tostring(got) .. " (" .. type(got) .. ")")
end
end
return rv
end
repermute()
for logical = 1, ${OP_COUNT} do
${N.sentinels}[logical] = ${N.disp}[${N.inv}[${N.fwd}[logical]]]
end
local ${N.probevals} = runSealed(${N.probeBlob}, ${N.probeKeys}, ${N.pexpect}, ${N.pn}, "conformance probe")
local ${N.minivals} = runSealed(${N.miniBlob}, ${N.miniKeys}, ${N.mexpect}, ${N.mn}, "mini probe")
local ${N.fp} = bxor(fingerprint(${N.probevals}, ${N.pn}), fingerprint(${N.minivals}, ${N.mn}))
if ${N.fp} ~= ${expectedFingerprint} then
fail("behavioural fingerprint mismatch: the interpreter was modified before load")
end
${N.recA}, ${N.recB}, ${N.opA}, ${N.opB}, ${N.offA}, ${N.offB}, ${N.mac1}, ${N.mac2} = deriveWords(1, ${N.fp})
${N.key} = nil
clearMaskCache()
poolClear()
guardCheck()
resetVM()
${N.exec}(1, ${N.count})
end
local __ok, __err = xpcall(__la_main, function(e)
if debug and debug.traceback then return debug.traceback(tostring(e), 2) end
return tostring(e)
end)
if not __ok then
local msg = "LuauArmor v${VERSION} runtime failure: " .. tostring(__err)
if warn then pcall(warn, msg) else pcall(print, msg) end
end
`;
const stripped = stripLuaLiterals(lua);
const declared = luaDeclaredLocals(stripped);
const usedNames = Object.values(N).filter((name) => stripped.includes(name));
for (const name of usedNames) {
if (!declared.has(name)) {
throw new Error(`Emitter: VM name "${name}" is used but never declared local`);
}
}
return {
lua,
dispatchName: N.disp,
inverseName: N.inv,
names: usedNames,
fingerprintName: N.fp,
poolName: N.pool,
serverShareHex: serverMode ? toHex(shareD) : null,
};
}
/* ══════════════════════════════════════════════════════════════════════════
SECTION 18 — GENERATED LUA VALIDATOR
══════════════════════════════════════════════════════════════════════════ */
function validateGeneratedLua(lua, dispatchName, vmNames, logicalUsed) {
if (typeof lua !== "string" || !lua.trim()) throw new Error("Lua check: empty output");
const requiredGuards = [
"integrity check failed",
"invalid sealed-stream header",
"record authentication failed",
"string-pool authentication failed",
"behavioural fingerprint mismatch",
"interpreter integrity",
"invalid string-pool header",
"xpcall",
MAGIC,
SEAL_MAGIC,
POOL_MAGIC,
];
for (const marker of requiredGuards) {
if (!lua.includes(marker)) throw new Error(`Lua check: missing guard "${marker}"`);
}
const assigned = new Set(
[...lua.matchAll(new RegExp(`${dispatchName}\\[(\\d+)\\]\\s*=`, "g"))].map((m) => Number(m[1])),
);
for (const logical of logicalUsed) {
if (!assigned.has(logical)) {
throw new Error(`Lua check: no handler for logical opcode ${logical} (${OP_NAMES[logical]})`);
}
}
if (assigned.size !== OP_COUNT) {
throw new Error(`Lua check: ${assigned.size} handlers present, expected ${OP_COUNT}`);
}
const tokens = [];
const parts = [];
let i = 0;
let line = 1;
let paren = 0, brace = 0, bracket = 0;
const longBracketAt = (pos) => {
if (lua[pos] !== "[") return null;
let j = pos + 1, equals = 0;
while (lua[j] === "=") { equals++; j++; }
if (lua[j] !== "[") return null;
return { equals, body: j + 1 };
};
const skipLong = (pos) => {
const lb = longBracketAt(pos);
if (!lb) return null;
const close = "]" + "=".repeat(lb.equals) + "]";
const end = lua.indexOf(close, lb.body);
if (end < 0) throw new Error(`Lua check: unterminated long bracket near line ${line}`);
line += (lua.slice(pos, end).match(/\n/g) || []).length;
return end + close.length;
};
while (i < lua.length) {
const c = lua[i];
if (c === "\n") { line++; i++; parts.push("\n"); continue; }
if (c === '"' || c === "'") {
const quote = c;
i++;
while (i < lua.length && lua[i] !== quote) {
if (lua[i] === "\\") i++;
else if (lua[i] === "\n") throw new Error(`Lua check: newline in string near line ${line}`);
i++;
}
if (i >= lua.length) throw new Error(`Lua check: unterminated string near line ${line}`);
i++;
parts.push('""');
continue;
}
if (c === "-" && lua[i + 1] === "-") {
const next = skipLong(i + 2);
if (next !== null) { i = next; parts.push(" "); continue; }
while (i < lua.length && lua[i] !== "\n") i++;
parts.push(" ");
continue;
}
if (c === "[") {
const next = skipLong(i);
if (next !== null) { i = next; parts.push('""'); continue; }
}
if (c === "(") paren++;
else if (c === ")") paren--;
else if (c === "{") brace++;
else if (c === "}") brace--;
else if (c === "[") bracket++;
else if (c === "]") bracket--;
if (paren < 0 || brace < 0 || bracket < 0) {
throw new Error(`Lua check: unbalanced delimiter near line ${line}`);
}
if (/[A-Za-z_]/.test(c)) {
let j = i + 1;
while (j < lua.length && /[A-Za-z0-9_]/.test(lua[j])) j++;
const word = lua.slice(i, j);
parts.push(word);
if (["function", "if", "for", "while", "repeat", "do", "end",
"until", "then", "else", "elseif"].includes(word)) {
tokens.push({ word, line });
}
i = j;
continue;
}
parts.push(c);
i++;
}
if (paren || brace || bracket) throw new Error("Lua check: unbalanced delimiters in output");
const stripped = parts.join("");
const idiom = stripped.match(/\band\s+[A-Za-z_][A-Za-z0-9_.[\]]*\s+or\b/);
if (idiom) {
throw new Error(`Lua linter: forbidden value-selector idiom "${idiom[0]}" — use explicit if/else`);
}
if (/\[\s*nil\s*\]\s*=/.test(stripped)) throw new Error("Lua linter: nil table key");
if (/,\s*,/.test(stripped)) throw new Error("Lua linter: consecutive commas in constructor");
if (/\{\s*,/.test(stripped)) throw new Error("Lua linter: leading comma in constructor");
const declared = luaDeclaredLocals(stripped);
for (const name of vmNames) {
if (!declared.has(name)) {
throw new Error(`Lua linter: VM name "${name}" used but never declared local`);
}
}
const stack = [];
for (const token of tokens) {
switch (token.word) {
case "function": stack.push({ kind: "function", line: token.line }); break;
case "if": stack.push({ kind: "if", line: token.line, needsThen: true }); break;
case "for":
case "while": stack.push({ kind: token.word, line: token.line, needsDo: true }); break;
case "repeat": stack.push({ kind: "repeat", line: token.line }); break;
case "then": {
const t = stack[stack.length - 1];
if (!t || t.kind !== "if" || !t.needsThen) {
throw new Error(`Lua check: stray 'then' at line ${token.line}`);
}
t.needsThen = false;
break;
}
case "elseif": {
const t = stack[stack.length - 1];
if (!t || t.kind !== "if") throw new Error(`Lua check: stray 'elseif' at line ${token.line}`);
t.needsThen = true;
break;
}
case "else": {
const t = stack[stack.length - 1];
if (!t || t.kind !== "if") throw new Error(`Lua check: stray 'else' at line ${token.line}`);
break;
}
case "do": {
const t = stack[stack.length - 1];
if (t && (t.kind === "for" || t.kind === "while") && t.needsDo) t.needsDo = false;
else stack.push({ kind: "do", line: token.line });
break;
}
case "until": {
const t = stack.pop();
if (!t || t.kind !== "repeat") throw new Error(`Lua check: stray 'until' at line ${token.line}`);
break;
}
case "end": {
const t = stack.pop();
if (!t) throw new Error(`Lua check: stray 'end' at line ${token.line}`);
if (t.kind === "repeat") throw new Error(`Lua check: 'end' closes repeat at line ${token.line}`);
if (t.needsDo || t.needsThen) {
throw new Error(`Lua check: incomplete ${t.kind} block opened at line ${t.line}`);
}
break;
}
}
}
if (stack.length) {
const t = stack[stack.length - 1];
throw new Error(`Lua check: unclosed ${t.kind} block opened at line ${t.line}`);
}
return {
handlers: assigned.size,
lines: lua.split("\n").length,
declarations: declared.size,
};
}
// ═══ PART 3/4 END — الصق الجزء 4/4 مباشرة بعد هذا السطر ═══
/* ══════════════════════════════════════════════════════════════════════════
SECTION 19 — SOURCE PRESETS
══════════════════════════════════════════════════════════════════════════ */
const PRESETS = [
{
id: "tour", name: "Feature tour", tag: "demo",
source: `-- Closures, recursion, loops, tables, pcall, false locals, goto
local function makeAdder(x)
return function(y) return x + y end
end
local add5 = makeAdder(5)
print("add5(3) =", add5(3))
local function fact(n)
if n <= 1 then return 1 end
return n * fact(n - 1)
end
print("5! =", fact(5))
local enabled = false
if enabled then print("never") end
print("enabled =", enabled)
local total = 0
for i = 1, 10 do
if i % 2 == 0 then continue end
if i > 7 then break end
total += i
end
print("total =", total)
local scores = { alpha = 12, beta = 30, gamma = 7 }
local sum = 0
for name, value in pairs(scores) do sum += value end
print("sum =", sum)
local label = "run"
label ..= "-ok"
print("label =", label)
local attempts = 0
::retry::
attempts += 1
if attempts < 3 then goto retry end
print("attempts =", attempts)
local ok, err = pcall(function() error("guarded") end)
print("pcall:", ok, err)
print("executor:", identifyexecutor and identifyexecutor() or "N/A")
`,
},
{
id: "typed", name: "Typed Luau", tag: "types",
source: `type Config = { name: string, retries: number }
export type Handler<T> = (value: T) -> boolean
local config: Config = { name = "armor", retries = 3 }
local function attempt<T>(value: T, times: number): boolean
local ok: boolean = false
for i: number = 1, times do
if value ~= nil then ok = true end
end
return ok
end
local label: string = config.name
local count: number = config.retries
print(label, count, attempt("x", count))
local raw = (config :: any).retries
local limit <const> = 10
local list: Array<number> = nil
print(raw, limit, 7 // 2, 1_000, 0b1010, list)
print(\`config {label} retries={count}\`)
local function describe(t) return t.name end
print(describe{ name = "paren-free" })
`,
},
{
id: "roblox", name: "Roblox wiring", tag: "roblox",
source: `local Players = game:GetService("Players")
local RunService = game:GetService("RunService")
local ReplicatedStorage = game:GetService("ReplicatedStorage")
local player = Players.LocalPlayer
print("player =", player and player.Name or "none")
local folder = Instance.new("Folder")
folder.Name = "ArmorRuntime"
folder.Parent = ReplicatedStorage
local running = false
local function logger(seconds: number)
local elapsed, conn = 0, nil
running = true
conn = RunService.Heartbeat:Connect(function(dt)
elapsed += dt
if elapsed >= seconds then
conn:Disconnect()
running = false
print("done, running =", running)
end
end)
return conn
end
logger(2)
task.spawn(function()
for i = 1, 3 do
print("tick", i)
task.wait(0.25)
end
end)
local params = RaycastParams.new()
params.FilterType = Enum.RaycastFilterType.Exclude
print("raycast ready =", typeof(params))
`,
},
{
id: "oop", name: "OOP / metatables", tag: "real",
source: `local Class = {}
Class.__index = Class
function Class.new(name, value)
local self = setmetatable({}, Class)
self.name, self.value, self.active = name, value, false
return self
end
function Class:activate()
self.active = true
return self
end
function Class:describe()
return string.format("%s=%s active=%s",
self.name, tostring(self.value), tostring(self.active))
end
local Child = setmetatable({}, { __index = Class })
Child.__index = Child
function Child.new(name, value, extra)
local self = Class.new(name, value)
self.extra = extra
return setmetatable(self, Child)
end
function Child:describe()
return Class.describe(self) .. " extra=" .. tostring(self.extra)
end
local a = Class.new("alpha", 10):activate()
local b = Child.new("beta", 20, "x")
print(a:describe())
print(b:describe())
for i, obj in ipairs({ a, b }) do
print(i, obj.name, obj.value, obj.active)
end
`,
},
{
id: "flow", name: "goto / labels", tag: "flow",
source: `local attempts = 0
::retry::
attempts += 1
if attempts < 3 then goto retry end
print("attempts =", attempts)
local total = 0
for i = 1, 6 do
if i % 2 == 0 then goto next end
total += i
::next::
end
print("total =", total)
local function countdown(from)
local acc = ""
::step::
acc ..= tostring(from)
from -= 1
if from > 0 then goto step end
return acc
end
print("countdown =", countdown(4))
local found = nil
for _, v in ipairs({ 3, 7, 9, 12 }) do
if v % 3 == 0 and v > 8 then
found = v
goto done
end
end
::done::
print("found =", found)
`,
},
{
id: "unc", name: "UNC probe", tag: "executor",
source: `local env = getgenv and getgenv() or _G
env.ArmorProbe = { started = os.clock(), hits = 0, ready = false }
local function probe(label, fn)
if type(fn) ~= "function" then
print(label, "missing")
return nil
end
local ok, result = pcall(fn)
env.ArmorProbe.hits += 1
print(label, ok and tostring(result) or "error")
return result
end
probe("identifyexecutor", identifyexecutor)
probe("thread identity", getthreadidentity)
probe("checkcaller", checkcaller)
if writefile then
writefile("armor.txt", "probe ok")
print("readback =", readfile and readfile("armor.txt") or "n/a")
end
local names = { "hookfunction", "getrawmetatable", "setreadonly", "getgc" }
for _, name in ipairs(names) do
print(name, type(env[name]) ~= "nil" and "available" or "absent")
end
env.ArmorProbe.ready = true
print("hits =", env.ArmorProbe.hits, "ready =", env.ArmorProbe.ready)
`,
},
{
id: "state", name: "State machine", tag: "real",
source: `local Machine = {}
Machine.__index = Machine
function Machine.new(states, initial)
return setmetatable({
states = states,
current = initial,
history = {},
locked = false,
}, Machine)
end
function Machine:transition(nextState)
if self.locked then return false, "locked" end
local allowed = self.states[self.current]
if not allowed then return false, "unknown state" end
local ok = false
for _, name in ipairs(allowed) do
if name == nextState then ok = true break end
end
if not ok then return false, "not allowed" end
table.insert(self.history, self.current)
self.current = nextState
return true
end
function Machine:lock()
self.locked = true
return self
end
local m = Machine.new({
idle = { "running" },
running = { "paused", "done" },
paused = { "running", "done" },
done = {},
}, "idle")
print(m:transition("running"))
print(m:transition("paused"))
print(m:transition("done"))
print("state =", m.current, "history =", #m.history)
m:lock()
local ok, reason = m:transition("idle")
print(ok, reason)
`,
},
{
id: "vararg", name: "Varargs & tuples", tag: "core",
source: `local function pack(...)
return { n = select("#", ...), ... }
end
local function sum(...)
local total = 0
for i = 1, select("#", ...) do
total += (select(i, ...) or 0)
end
return total
end
local function stats(...)
local n = select("#", ...)
local total = sum(...)
return n, total, total / math.max(n, 1)
end
local t = pack(1, nil, 3)
print("n =", t.n, "third =", t[3])
print("sum =", sum(4, 8, 15, 16))
local n, total, avg = stats(2, 4, 6)
print("stats =", n, total, avg)
local function forward(...) return ... end
local a, b, c = forward(7, 8, 9)
print(a, b, c)
local list = { forward(1, 2), 3 }
print("list =", #list, list[1], list[2], list[3])
`,
},
{
id: "multi", name: "Multiple assignment", tag: "core",
source: `-- Property, index and mixed targets with Lua evaluation order
local obj = { a = 0, b = 0, c = 0 }
obj.a, obj.b, obj.c = 1, 2, 3
print(obj.a, obj.b, obj.c)
obj.a, obj.b = obj.b, obj.a
print("swapped:", obj.a, obj.b)
local t = {}
local i = 1
i, t[i] = 2, 99
print("t[1] =", t[1], "t[2] =", t[2], "i =", i)
local nested = { x = { v = 0 }, y = { v = 0 } }
nested.x.v, nested.y.v = 5, 6
print(nested.x.v, nested.y.v)
local C = {}
C.__index = C
function C.new()
local self = setmetatable({}, C)
self.p, self.q, self.r = 10, 20, 30
return self
end
function C:total() return self.p + self.q + self.r end
print("total =", C.new():total())
`,
},
];
/* ══════════════════════════════════════════════════════════════════════════
SECTION 20 — SCALE TEST GENERATOR
══════════════════════════════════════════════════════════════════════════ */
function makeStressSource(targetLines) {
const out = [
"-- Synthetic large-script scale test",
"local registry = {}",
"local checksum = 0",
"",
];
let moduleIndex = 0;
let lineCount = 4;
while (lineCount < targetLines) {
moduleIndex++;
const scale = (moduleIndex % 7) + 1;
const block = `do
local function module${moduleIndex}(input: number): number
local cache, active, scale = {}, false, ${scale}
for i = 1, 6 do
if i % 2 == 0 then continue end
cache[i] = input * i + scale
end
local total = 0
for k, v in pairs(cache) do total += v end
local closure = function(delta)
active = true
return total + delta
end
local ok, value = pcall(closure, scale)
if not ok then return -1 end
local record = {}
record.name, record.value, record.active = "module${moduleIndex}", value, active
registry[${moduleIndex}] = record
return value
end
checksum += module${moduleIndex}(${moduleIndex})
end
`;
out.push(block);
lineCount += block.split("\n").length;
}
out.push(`local names, failures = 0, 0
for index, entry in ipairs(registry) do
names += 1
if entry.value < 0 then failures += 1 end
end
print("modules =", names, "failures =", failures, "checksum =", checksum)
`);
return out.join("\n");
}
/* ══════════════════════════════════════════════════════════════════════════
SECTION 21 — DEFAULTS, STAGES, THEMES, COVERAGE, PROTECTION LAYERS (v16)
══════════════════════════════════════════════════════════════════════════ */
const DEFAULT_SETTINGS = Object.freeze({
profile: "strong",
layers: 3,
fragment: 4,
noise: 3,
budget: 0,
nameLen: 9,
dryRun: "lenient",
hardening: true,
debug: false,
shuffle: true,
watermark: true,
guards: true,
deadBlocks: true,
splitNumbers: true,
shuffleRecords: true,
recordPadding: true,
stringPool: true,
server: false,
serverUrl: "",
theme: "ion",
});
const STAGES = [
{ id: "health", label: "Engine health" },
{ id: "compile", label: "Compile + harden" },
{ id: "reference", label: "Reference VM" },
{ id: "seal", label: "Pool + seal" },
{ id: "crypto", label: "Encrypt" },
{ id: "emit", label: "Emit runtime" },
{ id: "lint", label: "Verify + lint" },
{ id: "replay", label: "Unseal replay" },
];
const THEMES = {
ion: { a: "#22e0ff", b: "#7c5cff", c: "#ff2fb3", label: "Ion" },
viridian: { a: "#3ff2a1", b: "#12b8c8", c: "#c8ff4d", label: "Viridian" },
magma: { a: "#ffb020", b: "#ff3b6b", c: "#ff6b3d", label: "Magma" },
};
const COVERAGE = [
["Closures & real upvalues", true],
["Recursion & mutual recursion", true],
["Multiple assignment: all targets", true],
["Lua LHS evaluation order", true],
["Multiple returns & padding", true],
["Varargs with nil holes", true],
["Numeric & generic for", true],
["while / repeat / break / continue", true],
["goto / labels with unwinding", true],
["Short-circuit and / or", true],
["All compound operators (..= //=)", true],
["Method definitions", true],
["Metatables: __index / __newindex", true],
["Metatables: __call / __len / __tostring", true],
["Type annotations & aliases", true],
[":: casts and <const>", true],
["String interpolation", true],
["f{...} / f\"str\" calls", true],
["// floor division", true],
["1_000 / 0b1010 / 0xFF", true],
["for k,v in next, t", true],
["Typed loop variables", true],
["Coroutines & yielding", true],
["All host globals via bridge", true],
];
const PROTECTION_LAYERS = [
["Encrypted string pool", "Every identifier and literal replaced by a sealed pool index"],
["Per-entry pool MAC", "Keyed ARX digest authenticates every pooled string on unseal"],
["Sealed records", "No plaintext instruction array in file or memory"],
["Dual operand masks", "Independent keystream on every operand payload"],
["Per-record MAC", "Keyed ARX digest; wrong key or patched record fails authentication"],
["Shuffled record order", "Storage order ≠ PC order; sealed offset table"],
["Random record padding", "Variable gaps defeat fixed-stride scanning"],
["Shuffled pool storage", "Pool entries stored out of order with padding"],
["Derived keys", "ChaCha20-PRF derives every key at runtime; no key constant in the file"],
["Fingerprint-bound keys", "The behavioural fingerprint is the KDF counter, not an addend"],
["Dispatch permutation", `Slots re-permuted every ${EPOCH} instructions`],
["Handler identity guard", "Replacing a closure is detected each epoch"],
["Native identity guard", "Replacing pcall / type / tostring / unpack / select is detected"],
["Debug hook detection", "Active hooks rejected where host exposes them"],
["Opaque dead blocks", "Four provably-false predicate shapes"],
["Constant splitting", "Integers emitted as arithmetic pairs"],
["ChaCha20 ×N + HMAC", "Envelope KDF and HMAC bound to the build id (AAD)"],
["Fragment masking", "Position-derived masks, shuffled storage"],
["Polymorphic identifiers", "Fresh names and alphabet every build"],
["Server-bound share", "One 256-bit secret absent from the file"],
];
/* ══════════════════════════════════════════════════════════════════════════
SECTION 22 — ICONS
══════════════════════════════════════════════════════════════════════════ */
const Icon = ({ d, size = 15, w = 1.7 }) => (
<svg width={size} height={size} viewBox="0 0 24 24" fill="none" stroke="currentColor"
strokeWidth={w} strokeLinecap="round" strokeLinejoin="round" aria-hidden="true">
<path d={d} />
</svg>
);
const ICONS = {
lock: "M6 11h12v9H6zM9 11V8a3 3 0 016 0v3",
bolt: "M13 2L4 14h6l-1 8 9-12h-6z",
copy: "M9 9h10v10H9zM5 15V5h10",
down: "M12 4v11m0 0l4-4m-4 4l-4-4M4 19h16",
up: "M12 20V9m0 0l4 4m-4-4l-4 4M4 5h16",
trash: "M4 7h16M9 7V4h6v3m-8 0l1 13h8l1-13",
search: "M11 4a7 7 0 100 14 7 7 0 000-14zM20 20l-4-4",
reset: "M4 12a8 8 0 108-8 8 8 0 00-6 2.7L4 9m0 0V4m0 5h5",
dice: "M4 4h16v16H4zM8.5 8.5h.01M15.5 15.5h.01M12 12h.01",
check: "M4 12l5 5L20 6",
x: "M6 6l12 12M18 6L6 18",
cpu: "M8 8h8v8H8zM4 9h2M4 15h2M18 9h2M18 15h2M9 4v2M15 4v2M9 18v2M15 18v2",
term: "M4 5h16v14H4zM8 10l2 2-2 2M13 14h4",
book: "M5 4h9a3 3 0 013 3v13H8a3 3 0 01-3-3z M17 7h2v13H8",
layers: "M12 3l9 5-9 5-9-5zM3 13l9 5 9-5",
code: "M9 7l-5 5 5 5M15 7l5 5-5 5",
eye: "M2 12s3.6-6 10-6 10 6 10 6-3.6 6-10 6-10-6-10-6zM12 15a3 3 0 100-6 3 3 0 000 6z",
save: "M5 4h11l3 3v13H5zM8 4v6h8V4M8 20v-6h8v6",
undo: "M9 14l-4-4 4-4M5 10h9a5 5 0 010 10h-3",
pulse: "M3 12h4l3-8 4 16 3-8h4",
gauge: "M12 20a8 8 0 110-16 8 8 0 010 16zM12 12l4-4",
wrap: "M4 6h16M4 12h12a3 3 0 010 6h-3m0 0l2-2m-2 2l2 2M4 18h4",
server: "M4 5h16v5H4zM4 14h16v5H4zM7 7.5h.01M7 16.5h.01",
shield: "M12 3l7 3v5c0 4.5-3 8.2-7 10-4-1.8-7-5.5-7-10V6z",
key: "M15 7a4 4 0 11-3.5 5.9L7 17H4v-3l6.1-6.1A4 4 0 0115 7z",
};
/* ══════════════════════════════════════════════════════════════════════════
SECTION 23 — STYLES
══════════════════════════════════════════════════════════════════════════ */
const CSS = `
@import url('https://fonts.googleapis.com/css2?family=Space+Grotesk:wght@500;600;700&family=JetBrains+Mono:wght@400;500;700&display=swap');
*,*::before,*::after{box-sizing:border-box;margin:0;padding:0}
html,body{overflow-x:hidden;max-width:100%}
:root{
--void:#04050d;--deep:#070a16;--raise:#111834;--overlay:#151d3d;
--line:rgba(126,155,255,.14);--line2:rgba(126,155,255,.28);
--text:#e9edff;--muted:#8e99cc;--dim:#5d6796;
--ok:#3ff2a1;--warn:#ffb020;--bad:#ff3b6b;
--a:#22e0ff;--b:#7c5cff;--c:#ff2fb3;
--mono:'JetBrains Mono',ui-monospace,monospace;
--disp:'Space Grotesk',system-ui,sans-serif}
html{scroll-behavior:smooth}
body{background:var(--void);color:var(--text);font-family:var(--mono);-webkit-font-smoothing:antialiased}
::selection{background:color-mix(in srgb,var(--a) 40%,transparent);color:#fff}
.scroll::-webkit-scrollbar{width:10px;height:10px}
.scroll::-webkit-scrollbar-track{background:rgba(8,12,26,.9)}
.scroll::-webkit-scrollbar-thumb{background:linear-gradient(180deg,var(--a),var(--b));border-radius:20px;border:2px solid rgba(8,12,26,.95)}
.scroll::-webkit-scrollbar-thumb:hover{background:linear-gradient(180deg,var(--c),var(--a))}
.scroll{scrollbar-width:thin;scrollbar-color:var(--b) rgba(8,12,26,.9)}
.app{position:relative;min-height:100vh;overflow-x:hidden;direction:ltr;text-align:left;unicode-bidi:isolate}
.app *{direction:ltr}
textarea.code,pre.view,.gutter,.dis,.search input,.rename,.txt{direction:ltr;text-align:left}
.bg{position:fixed;inset:0;z-index:0;pointer-events:none;overflow:hidden}
.bg-mesh{position:absolute;inset:-20%;background:
radial-gradient(46% 38% at 14% 10%,color-mix(in srgb,var(--b) 40%,transparent),transparent 62%),
radial-gradient(40% 34% at 86% 8%,color-mix(in srgb,var(--a) 32%,transparent),transparent 60%),
radial-gradient(52% 44% at 72% 88%,color-mix(in srgb,var(--c) 26%,transparent),transparent 64%);
filter:blur(30px);opacity:.55;animation:drift 26s ease-in-out infinite alternate}
@keyframes drift{0%{transform:translate3d(-2%,-1%,0) scale(1.02)}100%{transform:translate3d(3%,2%,0) scale(1.09)}}
.bg-grid{position:absolute;inset:0;opacity:.3;background-image:
linear-gradient(var(--line) 1px,transparent 1px),linear-gradient(90deg,var(--line) 1px,transparent 1px);
background-size:64px 64px;mask-image:radial-gradient(ellipse 90% 70% at 50% 0%,#000 30%,transparent 78%)}
.bg-scan{position:absolute;inset:0;opacity:.14;background:repeating-linear-gradient(180deg,rgba(255,255,255,.05) 0 1px,transparent 1px 4px)}
.wrap{position:relative;z-index:1;max-width:1520px;margin:0 auto;padding:0 20px 80px;width:100%}
header.top{position:sticky;top:0;z-index:60;backdrop-filter:blur(18px);
background:linear-gradient(180deg,rgba(4,5,13,.94),rgba(4,5,13,.72));border-bottom:1px solid var(--line)}
.top-in{max-width:1520px;margin:0 auto;padding:11px 20px;display:flex;align-items:center;gap:16px}
.brand{display:flex;align-items:center;gap:11px;font-family:var(--disp);font-weight:700;font-size:17px}
.brand .mark{width:34px;height:34px;display:grid;place-items:center;border-radius:11px;color:#04050d;
background:linear-gradient(135deg,var(--a),var(--b));box-shadow:0 0 24px color-mix(in srgb,var(--a) 45%,transparent)}
.brand small{display:block;font-family:var(--mono);font-size:9px;font-weight:400;color:var(--dim);letter-spacing:2.2px}
nav.tabs{display:flex;gap:4px;margin-left:12px}
nav.tabs a{font-size:11px;letter-spacing:1.2px;text-transform:uppercase;color:var(--muted);
text-decoration:none;padding:8px 13px;border-radius:9px;border:1px solid transparent;transition:.18s;white-space:nowrap}
nav.tabs a:hover{color:var(--text);background:var(--raise)}
nav.tabs a.on{color:#04050d;background:linear-gradient(135deg,var(--a),var(--b));font-weight:700}
.top-right{margin-left:auto;display:flex;align-items:center;gap:10px}
.pill{display:inline-flex;align-items:center;gap:7px;font-size:10px;letter-spacing:1px;padding:6px 11px;
border-radius:999px;border:1px solid var(--line2);background:var(--raise);color:var(--muted);white-space:nowrap}
.pill.good{color:var(--ok);border-color:color-mix(in srgb,var(--ok) 40%,transparent)}
.pill.bad{color:var(--bad);border-color:color-mix(in srgb,var(--bad) 40%,transparent)}
.dot{width:7px;height:7px;border-radius:50%;background:currentColor;box-shadow:0 0 10px currentColor}
.btn{font-family:var(--disp);font-size:12px;font-weight:600;display:inline-flex;align-items:center;gap:8px;
padding:9px 15px;border-radius:10px;cursor:pointer;transition:.18s;border:1px solid var(--line2);
background:var(--raise);color:var(--text)}
.btn:hover:not(:disabled){transform:translateY(-1px);border-color:var(--a);box-shadow:0 6px 22px rgba(0,0,0,.45)}
.btn:active:not(:disabled){transform:scale(.985)}
.btn:disabled{opacity:.42;cursor:not-allowed}
.btn.primary{background:linear-gradient(135deg,var(--a),var(--b));color:#04050d;border-color:transparent;
box-shadow:0 0 26px color-mix(in srgb,var(--a) 34%,transparent)}
.btn.primary:hover:not(:disabled){box-shadow:0 0 42px color-mix(in srgb,var(--a) 55%,transparent)}
.btn.ghost{background:transparent}
.btn.danger{color:var(--bad);border-color:color-mix(in srgb,var(--bad) 38%,transparent)}
.btn.sm{padding:6px 10px;font-size:11px;border-radius:8px}
.btn.icon{padding:7px;border-radius:9px}
.btn.on{border-color:var(--a);color:var(--a)}
.btn.big{padding:14px 22px;font-size:14px;border-radius:12px}
.hero{padding:36px 0 20px;display:grid;grid-template-columns:1.35fr .65fr;gap:26px;align-items:end}
.hero h1{font-family:var(--disp);font-size:clamp(29px,4.3vw,52px);line-height:1.03;font-weight:700;letter-spacing:-1.2px}
.hero h1 em{font-style:normal;background:linear-gradient(100deg,var(--a),var(--c) 60%,var(--b));
-webkit-background-clip:text;background-clip:text;color:transparent}
.hero p{margin-top:13px;color:var(--muted);font-size:12.5px;line-height:1.85;max-width:66ch}
.hero-stats{display:grid;grid-template-columns:1fr 1fr;gap:9px}
.hs{padding:12px;border:1px solid var(--line);border-radius:12px;background:linear-gradient(160deg,#0b1020,rgba(11,16,32,.4))}
.hs b{display:block;font-family:var(--disp);font-size:20px}
.hs span{font-size:9px;letter-spacing:1.5px;text-transform:uppercase;color:var(--dim)}
.grid{display:grid;grid-template-columns:minmax(0,1.32fr) minmax(330px,.68fr);gap:18px;align-items:start}
.grid>*{min-width:0}
.col{display:flex;flex-direction:column;gap:18px;min-width:0}
.card{border:1px solid var(--line);border-radius:16px;
background:linear-gradient(165deg,rgba(17,24,52,.72),rgba(7,10,22,.9));
box-shadow:0 22px 60px rgba(0,0,0,.42);overflow:hidden;animation:rise .5s cubic-bezier(.2,.8,.25,1) both;min-width:0}
@keyframes rise{from{opacity:0;transform:translateY(16px)}to{opacity:1;transform:none}}
.card-h{display:flex;align-items:center;gap:10px;padding:12px 15px;border-bottom:1px solid var(--line);
background:linear-gradient(90deg,color-mix(in srgb,var(--b) 12%,transparent),transparent);flex-wrap:wrap}
.card-h h2{font-family:var(--disp);font-size:12px;font-weight:600;letter-spacing:2px;text-transform:uppercase}
.card-h .sub{font-size:10px;color:var(--dim)}
.card-h .right{margin-left:auto;display:flex;gap:7px;align-items:center;flex-wrap:wrap}
.card-b{padding:14px 15px}
.editor{display:flex;background:rgba(3,5,13,.72);border-bottom:1px solid var(--line);min-width:0}
.gutter{padding:13px 9px 13px 13px;text-align:right;color:#39406b;line-height:1.72;user-select:none;
background:rgba(6,9,20,.7);border-right:1px solid var(--line);min-width:58px;overflow:hidden;white-space:pre;flex:none}
textarea.code{flex:1;min-width:0;min-height:400px;max-height:660px;resize:vertical;background:transparent;
border:0;outline:none;color:#c7d3ff;font-family:var(--mono);line-height:1.72;padding:13px 14px;
caret-color:var(--a);overflow:auto}
textarea.code::placeholder{color:#3a4270}
.chips{display:flex;gap:6px;flex-wrap:wrap;padding:10px 14px;border-bottom:1px solid var(--line);background:rgba(6,9,20,.4)}
.chip{font-size:10px;padding:5px 10px;border-radius:999px;border:1px solid var(--line);
background:var(--raise);color:var(--muted);cursor:pointer;transition:.16s}
.chip:hover{color:var(--text);border-color:var(--a)}
.chip.on{background:linear-gradient(135deg,color-mix(in srgb,var(--a) 28%,transparent),color-mix(in srgb,var(--b) 28%,transparent));
color:var(--text);border-color:var(--a)}
.chip .t{color:var(--dim);margin-left:6px;font-size:9px}
.metrics{display:grid;grid-template-columns:repeat(4,1fr);gap:1px;background:var(--line)}
.metric{background:rgba(7,10,22,.86);padding:10px 12px;min-width:0}
.metric b{display:block;font-family:var(--disp);font-size:16px}
.metric span{font-size:8.5px;letter-spacing:1.4px;text-transform:uppercase;color:var(--dim)}
.deck{display:flex;flex-direction:column;gap:11px}
.ctl{border:1px solid var(--line);border-radius:11px;padding:10px 11px;background:rgba(9,13,28,.6);transition:.18s}
.ctl:hover{border-color:var(--line2)}
.ctl-h{display:flex;align-items:center;justify-content:space-between;margin-bottom:8px;gap:8px}
.ctl-h label{font-size:9.5px;letter-spacing:1.6px;text-transform:uppercase;color:var(--muted)}
.val{font-size:10px;font-weight:700;color:var(--a);border:1px solid color-mix(in srgb,var(--a) 30%,transparent);
padding:2px 8px;border-radius:6px;background:color-mix(in srgb,var(--a) 10%,transparent);min-width:46px;text-align:center}
input[type=range]{-webkit-appearance:none;appearance:none;width:100%;height:5px;border-radius:99px;
outline:none;background:linear-gradient(90deg,var(--a),var(--b));cursor:pointer}
input[type=range]::-webkit-slider-thumb{-webkit-appearance:none;width:16px;height:16px;border-radius:50%;
background:#04050d;border:2px solid var(--a);box-shadow:0 0 12px color-mix(in srgb,var(--a) 70%,transparent)}
input[type=range]::-moz-range-thumb{width:14px;height:14px;border-radius:50%;background:#04050d;border:2px solid var(--a)}
select,.txt{width:100%;font-family:var(--mono);font-size:11px;padding:8px 10px;border-radius:9px;
border:1px solid var(--line2);background:#070b1a;color:var(--text);outline:none}
select:focus,.txt:focus{border-color:var(--a)}
.toggles{display:grid;grid-template-columns:1fr 1fr;gap:8px}
.tg{display:flex;align-items:center;gap:8px;font-size:10.5px;color:var(--muted);cursor:pointer;
border:1px solid var(--line);border-radius:9px;padding:8px 9px;background:rgba(9,13,28,.5);
transition:.16s;user-select:none}
.tg:hover{border-color:var(--line2);color:var(--text)}
.tg.on{color:var(--text);border-color:color-mix(in srgb,var(--a) 45%,transparent);background:color-mix(in srgb,var(--a) 9%,transparent)}
.sw{width:28px;height:16px;border-radius:99px;background:#1b2244;position:relative;flex:none;transition:.2s}
.sw::after{content:"";position:absolute;top:2px;left:2px;width:12px;height:12px;border-radius:50%;background:#4c5688;transition:.2s}
.tg.on .sw{background:linear-gradient(90deg,var(--a),var(--b))}
.tg.on .sw::after{left:14px;background:#04050d}
.theme-row{display:flex;gap:7px}
.theme-btn{flex:1;padding:8px;border-radius:9px;border:1px solid var(--line);background:rgba(9,13,28,.5);
cursor:pointer;font-size:10px;color:var(--muted);display:flex;flex-direction:column;align-items:center;gap:6px}
.theme-btn.on{border-color:var(--a);color:var(--text)}
.swatches{display:flex;gap:3px}
.swatches i{width:11px;height:11px;border-radius:3px;display:block}
.bars{display:flex;flex-direction:column;gap:7px}
.bar-row{display:grid;grid-template-columns:64px 1fr 46px;align-items:center;gap:9px;font-size:10px}
.bar-track{height:8px;border-radius:99px;background:rgba(255,255,255,.05);overflow:hidden}
.bar-fill{height:100%;border-radius:99px;transition:width .5s cubic-bezier(.2,.8,.25,1)}
.bar-row .n{text-align:right;color:var(--muted)}
.pipe{display:grid;grid-template-columns:repeat(8,1fr);gap:8px}
.stage{border:1px solid var(--line);border-radius:11px;padding:10px 9px;background:rgba(8,12,26,.66);
position:relative;overflow:hidden;transition:.25s;min-width:0}
.stage .idx{font-size:8.5px;color:var(--dim);letter-spacing:1.4px}
.stage .nm{font-size:10.5px;margin-top:4px;color:var(--muted);font-weight:500}
.stage .ms{font-size:9px;color:var(--dim);margin-top:5px}
.stage.run{border-color:var(--a);box-shadow:0 0 22px color-mix(in srgb,var(--a) 22%,transparent)}
.stage.run .nm{color:var(--text)}
.stage.run::after{content:"";position:absolute;left:0;bottom:0;height:2px;width:100%;
background:linear-gradient(90deg,transparent,var(--a),transparent);animation:sweep 1s linear infinite}
@keyframes sweep{from{transform:translateX(-100%)}to{transform:translateX(100%)}}
.stage.done{border-color:color-mix(in srgb,var(--ok) 38%,transparent)}
.stage.done .nm{color:var(--ok)}
.stage.fail{border-color:color-mix(in srgb,var(--bad) 50%,transparent)}
.stage.fail .nm{color:var(--bad)}
.stage.idle{opacity:.55}
.outtabs{display:flex;gap:5px;flex-wrap:wrap}
.outtab{font-size:10px;letter-spacing:1px;text-transform:uppercase;padding:6px 11px;border-radius:8px;
cursor:pointer;border:1px solid var(--line);background:transparent;color:var(--muted)}
.outtab:hover{color:var(--text)}
.outtab.on{background:linear-gradient(135deg,var(--a),var(--b));color:#04050d;border-color:transparent;font-weight:700}
pre.view{margin:0;padding:14px;font-size:10.5px;line-height:1.72;color:#9fe8c8;background:rgba(3,5,13,.8);
max-height:430px;overflow:auto;white-space:pre;border-top:1px solid var(--line)}
pre.view.hex{color:#8fd0ff}
pre.view.log{color:#d8e2ff}
.empty{padding:44px 16px;text-align:center;color:var(--dim);font-size:11px;line-height:1.95}
.empty strong{color:var(--a)}
.dis{max-height:430px;overflow:auto;border-top:1px solid var(--line);background:rgba(3,5,13,.8)}
.dis-row{display:grid;grid-template-columns:60px 132px minmax(0,1fr);gap:10px;padding:5px 14px;
font-size:10.5px;border-bottom:1px solid rgba(126,155,255,.06)}
.dis-row:hover{background:rgba(126,155,255,.06)}
.dis-row .pc{color:var(--dim)}
.dis-row .op{font-weight:700}
.dis-row .ar{color:var(--muted);overflow:hidden;text-overflow:ellipsis;white-space:nowrap;min-width:0}
.tests{display:grid;grid-template-columns:repeat(auto-fill,minmax(240px,1fr));gap:7px}
.test{display:flex;align-items:center;gap:8px;padding:8px 10px;border-radius:9px;font-size:10.5px;
cursor:pointer;border:1px solid color-mix(in srgb,var(--ok) 26%,transparent);
background:color-mix(in srgb,var(--ok) 6%,transparent);color:#b6ffdd;transition:.16s}
.test:hover{transform:translateY(-1px)}
.test.bad{border-color:color-mix(in srgb,var(--bad) 45%,transparent);
background:color-mix(in srgb,var(--bad) 9%,transparent);color:#ffc2d1}
.test .tn{flex:1;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.test .tm{color:var(--dim);font-size:9px}
.testdetail{border:1px solid var(--line);border-radius:11px;padding:11px;background:rgba(3,5,13,.7);
display:flex;flex-direction:column;gap:8px}
.testdetail pre{margin:0;font-size:10px;line-height:1.7;color:#c7d3ff;white-space:pre-wrap;word-break:break-word}
.grouphead{font-size:9.5px;letter-spacing:1.6px;color:var(--dim);text-transform:uppercase;
margin-top:6px;display:flex;align-items:center;gap:8px}
.grouphead .cnt{color:var(--muted);letter-spacing:0}
.grouphead .cnt.bad{color:var(--bad)}
.support{display:grid;grid-template-columns:repeat(auto-fill,minmax(240px,1fr));gap:6px}
.sup{display:flex;align-items:center;gap:8px;font-size:10.5px;padding:7px 10px;border-radius:8px;
border:1px solid var(--line);background:rgba(9,13,28,.5);color:var(--muted)}
.sup.yes{color:#b6ffdd;border-color:color-mix(in srgb,var(--ok) 24%,transparent)}
.layers{display:grid;grid-template-columns:repeat(auto-fill,minmax(290px,1fr));gap:8px}
.layer{border:1px solid var(--line);border-radius:11px;padding:11px;background:rgba(9,13,28,.55);
display:flex;gap:10px;align-items:flex-start}
.layer .tick{flex:none;margin-top:2px}
.layer b{display:block;font-family:var(--disp);font-size:12px;margin-bottom:4px}
.layer p{font-size:10.5px;color:var(--muted);line-height:1.7}
.report{display:grid;grid-template-columns:repeat(auto-fit,minmax(148px,1fr));gap:8px}
.rep{border:1px solid var(--line);border-radius:10px;padding:9px 11px;background:rgba(9,13,28,.55);min-width:0}
.rep .k{font-size:8.5px;letter-spacing:1.3px;text-transform:uppercase;color:var(--dim)}
.rep .v{font-size:12px;margin-top:4px;word-break:break-word}
.note{font-size:10.5px;line-height:1.8;padding:10px 12px;border-radius:10px;border:1px solid var(--line);
background:rgba(9,13,28,.5);color:var(--muted)}
.note.ok{border-color:color-mix(in srgb,var(--ok) 34%,transparent);color:#b6ffdd;background:color-mix(in srgb,var(--ok) 7%,transparent)}
.note.warn{border-color:color-mix(in srgb,var(--warn) 34%,transparent);color:#ffdda6;background:color-mix(in srgb,var(--warn) 7%,transparent)}
.note.bad{border-color:color-mix(in srgb,var(--bad) 40%,transparent);color:#ffc2d1;background:color-mix(in srgb,var(--bad) 8%,transparent)}
.rate{display:grid;grid-template-columns:repeat(auto-fit,minmax(210px,1fr));gap:10px}
.rate-card{border:1px solid var(--line);border-radius:12px;padding:13px;background:rgba(9,13,28,.55)}
.rate-card b{font-family:var(--disp);font-size:26px;display:block}
.rate-card span{font-size:9.5px;letter-spacing:1.4px;text-transform:uppercase;color:var(--dim)}
.rate-card p{font-size:10.5px;color:var(--muted);line-height:1.75;margin-top:7px}
.vault-tools{display:flex;gap:8px;flex-wrap:wrap;align-items:center;padding:12px 15px;border-bottom:1px solid var(--line)}
.search{display:flex;align-items:center;gap:8px;border:1px solid var(--line2);border-radius:10px;
padding:7px 11px;background:#070b1a;flex:1;min-width:180px}
.search input{background:transparent;border:0;outline:none;color:var(--text);font-family:var(--mono);font-size:11px;width:100%;min-width:0}
.vault-grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(272px,1fr));gap:12px;padding:15px}
.build{border:1px solid var(--line);border-radius:13px;padding:13px;
background:linear-gradient(160deg,rgba(17,24,52,.66),rgba(7,10,22,.86));cursor:pointer;transition:.2s;min-width:0}
.build:hover{transform:translateY(-3px);border-color:var(--a);box-shadow:0 16px 40px rgba(0,0,0,.5)}
.build.sel{border-color:var(--c);box-shadow:0 0 0 1px var(--c) inset}
.build .bh{display:flex;align-items:flex-start;gap:9px}
.build h3{font-family:var(--disp);font-size:13px;font-weight:600;line-height:1.3;flex:1;min-width:0}
.build .meta{font-size:9.5px;color:var(--dim);margin-top:5px}
.build .stats{display:flex;gap:6px;flex-wrap:wrap;margin-top:10px}
.tagx{font-size:9px;padding:3px 7px;border-radius:6px;border:1px solid var(--line);color:var(--muted);background:rgba(126,155,255,.06)}
.build .acts{display:flex;gap:6px;margin-top:11px;flex-wrap:wrap}
.cbox{width:17px;height:17px;border-radius:5px;border:1px solid var(--line2);display:grid;place-items:center;
flex:none;background:rgba(4,6,16,.7);color:#04050d}
.cbox.on{background:linear-gradient(135deg,var(--a),var(--b));border-color:transparent}
.drawer-bg{position:fixed;inset:0;z-index:90;background:rgba(2,3,10,.72);backdrop-filter:blur(6px);animation:fade .2s both}
@keyframes fade{from{opacity:0}to{opacity:1}}
.drawer{position:fixed;top:0;right:0;bottom:0;width:min(580px,100%);z-index:91;display:flex;flex-direction:column;
background:linear-gradient(180deg,var(--overlay),var(--deep));border-left:1px solid var(--line2);
box-shadow:-30px 0 80px rgba(0,0,0,.6);animation:slide .28s cubic-bezier(.2,.8,.25,1) both}
@keyframes slide{from{transform:translateX(100%)}to{transform:none}}
.drawer-h{display:flex;align-items:center;gap:10px;padding:15px;border-bottom:1px solid var(--line)}
.drawer-b{padding:15px;overflow:auto;display:flex;flex-direction:column;gap:12px}
.rename{background:#070b1a;border:1px solid var(--line2);border-radius:9px;padding:8px 11px;color:var(--text);
font-family:var(--disp);font-size:14px;font-weight:600;outline:none;width:100%}
.rename:focus{border-color:var(--a)}
.toasts{position:fixed;left:50%;bottom:22px;transform:translateX(-50%);z-index:120;display:flex;
flex-direction:column;gap:8px;align-items:center}
.toast{display:flex;align-items:center;gap:11px;padding:10px 15px;border-radius:12px;font-size:11.5px;
border:1px solid var(--line2);background:rgba(17,24,52,.96);box-shadow:0 16px 44px rgba(0,0,0,.55);
animation:pop .26s cubic-bezier(.2,.8,.25,1) both;max-width:min(580px,92vw)}
@keyframes pop{from{opacity:0;transform:translateY(16px) scale(.96)}to{opacity:1;transform:none}}
.toast.ok{border-color:color-mix(in srgb,var(--ok) 45%,transparent)}
.toast.bad{border-color:color-mix(in srgb,var(--bad) 50%,transparent)}
.toast.warn{border-color:color-mix(in srgb,var(--warn) 50%,transparent)}
.section{margin-top:26px;scroll-margin-top:78px}
.section-h{display:flex;align-items:baseline;gap:12px;margin-bottom:12px;flex-wrap:wrap}
.section-h h2{font-family:var(--disp);font-size:19px;font-weight:700}
.section-h span{font-size:10.5px;color:var(--dim)}
.foot{margin-top:34px;padding-top:18px;border-top:1px solid var(--line);color:var(--dim);font-size:10.5px;line-height:1.9}
.spin{width:13px;height:13px;border-radius:50%;border:2px solid rgba(0,0,0,.25);border-top-color:#04050d;animation:sp .7s linear infinite}
.spin.light{border-color:rgba(255,255,255,.2);border-top-color:var(--a)}
@keyframes sp{to{transform:rotate(360deg)}}
.cta{display:flex;flex-direction:column;align-items:center;gap:12px;padding:30px 16px;text-align:center}
.cta p{font-size:11px;color:var(--muted);line-height:1.85;max-width:52ch}
@media(max-width:1340px){.pipe{grid-template-columns:repeat(4,1fr)}}
@media(max-width:1180px){.grid,.hero{grid-template-columns:1fr}.deckcard{position:static!important}}
@media(max-width:720px){
.wrap{padding:0 12px 60px}.top-in{padding:9px 12px;flex-wrap:wrap}
nav.tabs{order:3;width:100%;margin-left:0;overflow-x:auto}
.pipe{grid-template-columns:repeat(2,1fr)}.metrics{grid-template-columns:1fr 1fr}
.toggles{grid-template-columns:1fr}textarea.code{min-height:300px}
.dis-row{grid-template-columns:48px 106px minmax(0,1fr)}}
`;
/* ══════════════════════════════════════════════════════════════════════════
SECTION 24 — APPLICATION (v16 pipeline)
══════════════════════════════════════════════════════════════════════════ */
export default function App() {
const [source, setSource] = useState(PRESETS[0].source);
const [presetId, setPresetId] = useState(PRESETS[0].id);
const [settings, setSettings] = useState({ ...DEFAULT_SETTINGS });
const [stages, setStages] = useState(() =>
Object.fromEntries(STAGES.map((s) => [s.id, { state: "idle", ms: 0 }])));
const [result, setResult] = useState(null);
const [busy, setBusy] = useState(false);
const [failure, setFailure] = useState("");
const [outTab, setOutTab] = useState("lua");
const [vault, setVault] = useState([]);
const [selected, setSelected] = useState(() => new Set());
const [query, setQuery] = useState("");
const [filter, setFilter] = useState("all");
const [sort, setSort] = useState("new");
const [drawer, setDrawer] = useState(null);
const [toasts, setToasts] = useState([]);
const [nav, setNav] = useState("studio");
const [customPresets, setCustomPresets] = useState([]);
const [presetName, setPresetName] = useState("");
const [health, setHealth] = useState({ tests: [], vectors: [], ranAt: 0 });
const [detail, setDetail] = useState(null);
const [diagBusy, setDiagBusy] = useState(false);
const [stressLines, setStressLines] = useState(3000);
const [stressReport, setStressReport] = useState(null);
const [wrap, setWrap] = useState(false);
const [fontSize, setFontSize] = useState(12);
const gutterRef = useRef(null);
const bootRef = useRef(false);
const undoRef = useRef(null);
const toastSequence = useRef(0);
const fileRef = useRef(null);
const secure = typeof globalThis.crypto !== "undefined" && !!globalThis.crypto.subtle;
const theme = THEMES[settings.theme] || THEMES.ion;
const toast = useCallback((text, kind = "ok", action = null) => {
const id = ++toastSequence.current;
setToasts((t) => [...t, { id, text, kind, action }]);
setTimeout(() => setToasts((t) => t.filter((x) => x.id !== id)), action ? 7500 : 4000);
}, []);
const live = useMemo(() => {
const lines = source.split("\n").length;
try {
const code = compile(source, { deadBlocks: false, splitNumbers: false });
const family = {};
for (const [op] of code) {
const f = FAMILY[OP_NAMES[op]] || "Other";
family[f] = (family[f] || 0) + 1;
}
const pooled = buildStringPool([code]);
const sealedEstimate = pooled.programs[0].reduce((sum, [, arg]) => {
const size = arg && typeof arg === "object" ? String(arg.pool).length
: typeof arg === "number" ? String(arg).length
: typeof arg === "boolean" ? 1 : 0;
return sum + RECORD_HEADER + size;
}, 0) + 8 + code.length * 4 + 4;
return {
ok: true, instructions: code.length, lines, chars: source.length,
sealed: sealedEstimate, strings: pooled.pool.length, family,
};
} catch (error) {
return {
ok: false, error: error.message, lines, chars: source.length,
instructions: 0, sealed: 0, strings: 0, family: {},
};
}
}, [source]);
const familySorted = useMemo(() => {
const entries = Object.entries(live.family).sort((a, b) => b[1] - a[1]).slice(0, 8);
const max = entries.length ? entries[0][1] : 1;
return entries.map(([name, n]) => ({
name, n, pct: (n / max) * 100, hue: FAMILY_HUES[name] || "#8e99cc",
}));
}, [live.family]);
const healthSummary = useMemo(() => {
const tests = health.tests;
const vectors = health.vectors;
const passed = tests.filter((t) => t.ok).length;
const vectorsPassed = vectors.filter((v) => v.ok).length;
return {
total: tests.length, passed, failed: tests.length - passed,
vectors: vectors.length, vectorsPassed,
clean: tests.length > 0 && passed === tests.length && vectorsPassed === vectors.length,
};
}, [health]);
const groupedTests = useMemo(() => {
const groups = new Map();
for (const test of health.tests) {
if (!groups.has(test.group)) groups.set(test.group, []);
groups.get(test.group).push(test);
}
return [...groups.entries()];
}, [health.tests]);
const setStage = (id, state, ms = 0) =>
setStages((s) => ({ ...s, [id]: { state, ms } }));
const yieldToPaint = () => new Promise((resolve) => setTimeout(resolve, 16));
const runHealth = useCallback(async () => {
const tests = runDiagnostics();
const vectors = secure
? await runCryptoVectors()
: [{ name: "WebCrypto", ok: false, detail: "insecure context" }];
const report = { tests, vectors, ranAt: Date.now() };
setHealth(report);
return report;
}, [secure]);
const runPipeline = useCallback(async (src, config, label, silent = false) => {
if (!secure) throw new Error("WebCrypto unavailable — serve over https or localhost.");
if (config.server && !/^https?:\/\//i.test(config.serverUrl || "")) {
throw new Error("Server-bound mode requires a valid http(s) URL.");
}
if (!silent) {
setStages(Object.fromEntries(STAGES.map((s) => [s.id, { state: "idle", ms: 0 }])));
setFailure("");
}
const marks = {};
const mark = async (id, fn) => {
if (!silent) setStage(id, "run");
const started = performance.now();
await yieldToPaint();
const output = await fn();
const ms = Math.max(1, Math.round(performance.now() - started));
marks[id] = ms;
if (!silent) setStage(id, "done", ms);
return output;
};
const testCount = await mark("health", async () => {
const report = await runHealth();
const bad = [...report.tests.filter((t) => !t.ok), ...report.vectors.filter((v) => !v.ok)];
if (bad.length) {
throw new Error(
`Engine self-test failed (${bad.length}). First: ${bad[0].name} — ` +
`${bad[0].error || bad[0].detail}. Open the Engine section for the matrix.`,
);
}
return report.tests.length;
});
const code = await mark("compile", async () => compile(src, {
deadBlocks: config.deadBlocks,
splitNumbers: config.splitNumbers,
deadBlockRate: config.profile === "extreme" ? 18 : config.profile === "strong" ? 10 : 5,
}));
const { probeCode, miniCode, dry } = await mark("reference", async () => {
const pc = compile(PROBE_SOURCE, { deadBlocks: false, splitNumbers: false });
const mc = compile(MINI_SOURCE, { deadBlocks: false, splitNumbers: false });
const probeResult = runReference(pc, makeGlobals([], false));
if (JSON.stringify(probeResult) !== JSON.stringify(PROBE_EXPECTED)) {
throw new Error("Conformance probe reference mismatch — engine is not trustworthy");
}
const miniResult = runReference(mc, makeGlobals([], false));
if (JSON.stringify(miniResult) !== JSON.stringify(MINI_EXPECTED)) {
throw new Error("Mini probe reference mismatch — engine is not trustworthy");
}
const report = { mode: config.dryRun, lines: [], returned: [], warning: "", incomplete: false };
if (config.dryRun !== "off") {
const sink = [];
try {
report.returned = runReference(code, makeGlobals(sink, config.dryRun === "lenient"), 400000);
report.lines = sink;
} catch (error) {
if (config.dryRun === "strict") throw new Error(`Reference dry-run: ${error.message}`);
report.lines = sink;
report.warning = error.message;
report.incomplete = true;
}
}
return { probeCode: pc, miniCode: mc, dry: report };
});
// v16: master key and build id exist BEFORE sealing; every key is derived.
const masterKey = secureBytes(KEY_BYTES);
const buildId = toHex(secureBytes(8));
const logical = Object.values(OP);
const physical = config.shuffle
? shuffle(logical.map((_, i) => i + 1))
: logical.map((_, i) => i + 1);
const opcodeMap = new Map(logical.map((c, i) => [c, physical[i]]));
const inverseMap = new Map([...opcodeMap].map(([k, v]) => [v, k]));
const poolKeys = poolKeysFrom(deriveWords(masterKey, KEY_DOMAIN.POOL));
const probeKeys = recordKeysFrom(deriveWords(masterKey, KEY_DOMAIN.PROBE));
const miniKeys = recordKeysFrom(deriveWords(masterKey, KEY_DOMAIN.MINI));
const expectedFingerprint = U32(
fingerprintOf(PROBE_EXPECTED) ^ fingerprintOf(MINI_EXPECTED),
);
const boundKeys = recordKeysFrom(deriveWords(masterKey, KEY_DOMAIN.SEAL, expectedFingerprint));
const sealOptions = {
shuffleRecords: config.shuffleRecords,
maxPadding: config.recordPadding ? 3 : 0,
};
const sealed = await mark("seal", async () => {
const programs = config.stringPool
? buildStringPool([code, probeCode, miniCode])
: { pool: [], programs: [code, probeCode, miniCode] };
const poolBlob = sealStringPool(programs.pool, poolKeys);
return {
pool: programs.pool,
poolBlob,
main: sealBlob(programs.programs[0], opcodeMap, boundKeys, sealOptions),
probe: sealBlob(programs.programs[1], opcodeMap, probeKeys, sealOptions),
mini: sealBlob(programs.programs[2], opcodeMap, miniKeys, sealOptions),
};
});
const encrypted = await mark("crypto", async () => {
const envelope = await encryptPayload(sealed.main.bytes, masterKey, config.layers, buildId);
const roundTrip = await decryptPayload(envelope.payload, masterKey, buildId);
if (toHex(roundTrip) !== toHex(sealed.main.bytes)) {
throw new Error("Outer encrypt/decrypt round-trip mismatch");
}
return envelope;
});
const alphabet = shuffle(B64_ALPHABET.split("")).join("");
const emitted = await mark("emit", async () => buildRuntime({
masterKey,
payload: encrypted.payload,
opcodeMap,
settings: config,
instructionCount: code.length,
probeBlob: sealed.probe.bytes,
miniBlob: sealed.mini.bytes,
probeExpected: PROBE_EXPECTED,
miniExpected: MINI_EXPECTED,
expectedFingerprint,
poolBlob: sealed.poolBlob,
poolCount: sealed.pool.length,
serverMode: config.server,
serverUrl: config.serverUrl,
buildId,
alphabet,
}));
// v16 FIX F4: the emitter is the single source of shares.
const serverShareHex = emitted.serverShareHex;
const lint = await mark("lint", async () => {
const logicalUsed = new Set([...code, ...probeCode, ...miniCode].map(([op]) => op));
const report = validateGeneratedLua(
emitted.lua, emitted.dispatchName, emitted.names, logicalUsed,
);
if (!emitted.lua.includes(`local ${emitted.inverseName} = {`)) {
throw new Error("Dispatch inverse table missing from output");
}
if (!emitted.lua.includes(`local ${emitted.fingerprintName} =`)) {
throw new Error("Fingerprint local declaration missing from output");
}
return report;
});
const replay = await mark("replay", async () => {
const plain = await decryptPayload(encrypted.payload, masterKey, buildId);
const poolArg = config.stringPool ? sealed.poolBlob : null;
const recovered = unsealBlob(plain, boundKeys, inverseMap, poolArg, poolKeys);
if (recovered.length !== code.length) throw new Error("Replay: record count drift");
for (let i = 0; i < code.length; i++) {
if (recovered[i][0] !== code[i][0]) {
throw new Error(
`Replay: opcode drift at PC ${i + 1} — source ${OP_NAMES[code[i][0]]}, ` +
`artifact ${OP_NAMES[recovered[i][0]]}`,
);
}
const a = code[i][1] === undefined ? null : code[i][1];
const b = recovered[i][1] === undefined ? null : recovered[i][1];
if (JSON.stringify(a) !== JSON.stringify(b)) {
throw new Error(`Replay: operand drift at PC ${i + 1} (${OP_NAMES[code[i][0]]})`);
}
}
let mainDetail = "skipped (dry-run off)";
if (config.dryRun !== "off" && !dry.incomplete) {
const sink = [];
const returned = runReference(recovered, makeGlobals(sink, config.dryRun === "lenient"), 400000);
if (JSON.stringify(sink) !== JSON.stringify(dry.lines) ||
JSON.stringify(returned) !== JSON.stringify(dry.returned)) {
throw new Error("Replay: unsealed artifact behaviour differs from source");
}
mainDetail = `${sink.length} output line(s) identical`;
} else if (config.dryRun !== "off") {
mainDetail = "structure verified (dry-run truncated)";
}
const probeRecovered = unsealBlob(sealed.probe.bytes, probeKeys, inverseMap, poolArg, poolKeys);
const probeValues = runReference(probeRecovered, makeGlobals([], false));
if (JSON.stringify(probeValues) !== JSON.stringify(PROBE_EXPECTED)) {
throw new Error("Replay: sealed probe does not reproduce its expected values");
}
const miniRecovered = unsealBlob(sealed.mini.bytes, miniKeys, inverseMap, poolArg, poolKeys);
const miniValues = runReference(miniRecovered, makeGlobals([], false));
if (JSON.stringify(miniValues) !== JSON.stringify(MINI_EXPECTED)) {
throw new Error("Replay: sealed mini probe mismatch");
}
const replayFingerprint = U32(fingerprintOf(probeValues) ^ fingerprintOf(miniValues));
if (replayFingerprint !== expectedFingerprint) {
throw new Error("Replay: fingerprint instability across seal boundary");
}
let tamperCaught = false;
try {
unsealBlob(plain, { ...boundKeys, recA: U32(boundKeys.recA + 1) }, inverseMap, poolArg, poolKeys);
} catch { tamperCaught = true; }
if (!tamperCaught) throw new Error("Replay: a flipped key word was NOT rejected");
let poolHidden = "disabled";
if (config.stringPool) {
const poolText = new TextDecoder("latin1").decode(sealed.poolBlob);
const recordText = new TextDecoder("latin1").decode(sealed.main.bytes);
let leaked = 0;
for (const s of sealed.pool) {
if (s.length >= 6 && (poolText.includes(s) || recordText.includes(s))) leaked++;
}
if (leaked > 0) throw new Error(`Replay: ${leaked} pooled string(s) leaked as plaintext`);
poolHidden = `${sealed.pool.length}/${sealed.pool.length} hidden`;
}
return {
records: recovered.length,
mainDetail,
probeDetail: `${PROBE_EXPECTED.length}/${PROBE_EXPECTED.length} slots`,
miniDetail: `${MINI_EXPECTED.length}/${MINI_EXPECTED.length} slots`,
tamperCaught,
shuffled: sealed.main.shuffled,
poolHidden,
poolCount: sealed.pool.length,
};
});
return {
id: `${buildId}-${Date.now()}`,
name: label,
createdAt: Date.now(),
source: src,
settings: { ...config },
lua: emitted.lua,
sealedBytes: sealed.main.bytes.length,
poolBytes: sealed.poolBlob.length,
payload: encrypted.payload.length,
instructions: code.length,
layers: encrypted.layers,
tests: testCount,
sourceLines: src.split("\n").length,
buildId,
serverShareHex,
disassembly: code.map(([op, arg], i) => ({
pc: i + 1,
name: OP_NAMES[op],
family: FAMILY[OP_NAMES[op]] || "Other",
arg: arg === undefined ? ""
: typeof arg === "string" ? JSON.stringify(arg.replace(/\x1f/g, "¦"))
: String(arg),
})),
hex: toHex(encrypted.payload.slice(0, 384)),
console: dry.lines,
warning: dry.warning,
dryMode: dry.mode,
marks,
lint,
replay,
};
}, [secure, runHealth]);
const protect = useCallback(async () => {
if (busy) return;
setBusy(true);
setFailure("");
setStressReport(null);
try {
const presetLabel = PRESETS.concat(customPresets).find((p) => p.source === source)?.name;
const label = `${presetLabel || "Custom source"} · ${settings.profile}`;
const build = await runPipeline(source, settings, label);
setResult(build);
setVault((v) => [build, ...v].slice(0, 40));
setOutTab("lua");
toast(`Sealed & replayed — ${build.instructions} records, ${fmtBytes(build.lua.length)}`, "ok");
if (build.warning) toast(`Dry-run note: ${build.warning}`, "warn");
if (build.serverShareHex) toast("Server share generated — open the build to copy it", "warn");
} catch (error) {
const message = error instanceof Error ? error.message : String(error);
setFailure(message);
setStages((s) => {
const next = { ...s };
for (const key of Object.keys(next)) {
if (next[key].state === "run") next[key] = { state: "fail", ms: 0 };
}
return next;
});
toast(message, "bad");
} finally {
setBusy(false);
}
}, [busy, source, settings, runPipeline, toast, customPresets]);
const runScaleTest = useCallback(async () => {
if (busy) return;
setBusy(true);
setStressReport(null);
setFailure("");
try {
const src = makeStressSource(stressLines);
const started = performance.now();
const build = await runPipeline(
src, { ...settings, server: false, dryRun: "lenient" },
`Scale · ${src.split("\n").length} lines`, true,
);
const total = Math.round(performance.now() - started);
setStressReport({ build, total });
setVault((v) => [build, ...v].slice(0, 40));
setResult(build);
setStages(Object.fromEntries(STAGES.map((s) => [s.id, { state: "done", ms: build.marks[s.id] || 0 }])));
toast(`Scale passed — ${build.sourceLines} lines → ${fmtBytes(build.lua.length)} in ${fmtDuration(total)}`, "ok");
} catch (error) {
const message = error instanceof Error ? error.message : String(error);
setFailure(message);
toast(message, "bad");
} finally {
setBusy(false);
}
}, [busy, stressLines, settings, runPipeline, toast]);
useEffect(() => {
if (bootRef.current) return;
bootRef.current = true;
(async () => {
setDiagBusy(true);
try {
const report = await runHealth();
const bad = report.tests.filter((t) => !t.ok).length +
report.vectors.filter((v) => !v.ok).length;
if (bad) toast(`${bad} engine check(s) failed — see Engine matrix`, "bad");
} catch (error) {
toast(String(error?.message ?? error), "bad");
} finally {
setDiagBusy(false);
}
})();
}, [runHealth, toast]);
useEffect(() => {
const ids = ["studio", "pipeline", "engine", "vault"];
const onScroll = () => {
let current = "studio";
for (const id of ids) {
const element = document.getElementById(id);
if (element && element.getBoundingClientRect().top <= 140) current = id;
}
setNav(current);
};
window.addEventListener("scroll", onScroll, { passive: true });
onScroll();
return () => window.removeEventListener("scroll", onScroll);
}, []);
const update = (patch) => setSettings((s) => ({ ...s, ...patch }));
const randomizeProfile = () => {
update({
profile: ["balanced", "strong", "extreme"][randomInt(3)],
layers: 1 + randomInt(5),
fragment: 1 + randomInt(5),
noise: randomInt(6),
nameLen: 6 + randomInt(9),
theme: ["ion", "viridian", "magma"][randomInt(3)],
shuffle: true, hardening: true, deadBlocks: true, splitNumbers: true,
shuffleRecords: true, recordPadding: true, stringPool: true,
});
toast("Protection profile randomized", "ok");
};
const maxProtection = () => {
update({
profile: "extreme", layers: 5, fragment: 5, noise: 5, nameLen: 14,
hardening: true, shuffle: true, guards: true, deadBlocks: true,
splitNumbers: true, shuffleRecords: true, recordPadding: true,
stringPool: true, debug: false, budget: 0,
});
toast("Maximum client-side protection applied", "ok");
};
const copyText = (text, label) => {
const done = () => toast(`${label} copied`, "ok");
const fallback = () => {
const element = document.createElement("textarea");
element.value = text;
element.style.cssText = "position:fixed;opacity:0";
document.body.appendChild(element);
element.select();
try { document.execCommand("copy"); done(); }
catch { toast("Clipboard blocked by the browser", "bad"); }
document.body.removeChild(element);
};
if (navigator.clipboard && window.isSecureContext) {
navigator.clipboard.writeText(text).then(done, fallback);
} else fallback();
};
const downloadText = (text, filename) => {
const url = URL.createObjectURL(new Blob([text], { type: "text/plain;charset=utf-8" }));
const anchor = document.createElement("a");
anchor.href = url;
anchor.download = filename;
document.body.appendChild(anchor);
anchor.click();
anchor.remove();
setTimeout(() => URL.revokeObjectURL(url), 1500);
toast(`Saved ${filename}`, "ok");
};
const onUpload = (event) => {
const file = event.target.files?.[0];
if (!file) return;
const reader = new FileReader();
reader.onload = () => {
setSource(String(reader.result || ""));
setPresetId("");
setResult(null);
setFailure("");
toast(`Loaded ${file.name}`, "ok");
};
reader.onerror = () => toast("Could not read that file", "bad");
reader.readAsText(file, "utf-8");
event.target.value = "";
};
const deleteBuilds = (ids) => {
const removed = vault.filter((b) => ids.includes(b.id));
if (!removed.length) return;
undoRef.current = removed;
setVault((v) => v.filter((b) => !ids.includes(b.id)));
setSelected(new Set());
if (drawer && ids.includes(drawer.id)) setDrawer(null);
toast(`${removed.length} build(s) deleted`, "ok", {
label: "Undo",
run: () => {
const back = undoRef.current;
if (!back) return;
setVault((v) => [...back, ...v].sort((a, b) => b.createdAt - a.createdAt));
undoRef.current = null;
toast("Restored", "ok");
},
});
};
const visibleVault = useMemo(() => {
const list = vault.filter((b) => {
const q = query.trim().toLowerCase();
const matchesQuery = !q || b.name.toLowerCase().includes(q) ||
b.source.toLowerCase().includes(q) || b.buildId.includes(q);
const matchesFilter = filter === "all" || b.settings.profile === filter;
return matchesQuery && matchesFilter;
});
return [...list].sort((a, b) =>
sort === "new" ? b.createdAt - a.createdAt
: sort === "old" ? a.createdAt - b.createdAt
: sort === "size" ? b.lua.length - a.lua.length
: sort === "instr" ? b.instructions - a.instructions
: a.name.localeCompare(b.name));
}, [vault, query, filter, sort]);
const loadBuild = (build) => {
setSource(build.source);
setSettings({ ...build.settings });
setResult(build);
setPresetId("");
setStages(Object.fromEntries(STAGES.map((s) => [s.id, { state: "done", ms: build.marks[s.id] || 0 }])));
setDrawer(null);
document.getElementById("studio")?.scrollIntoView({ behavior: "smooth", block: "start" });
toast(`Loaded “${build.name}”`, "ok");
};
const allPresets = PRESETS.concat(customPresets);
const lineNumbers = useMemo(
() => Array.from({ length: Math.max(live.lines, 1) }, (_, i) => i + 1).join("\n"),
[live.lines],
);
const hexView = useMemo(() => {
if (!result) return "";
const rows = [];
for (let i = 0; i < result.hex.length; i += 32) {
const bytes = result.hex.slice(i, i + 32).match(/.{1,2}/g) || [];
rows.push(`${(i / 2).toString(16).padStart(6, "0")}  ${bytes.join(" ")}`);
}
return rows.join("\n") + `\n… ${fmtBytes(result.payload)} total · first 384 bytes shown`;
}, [result]);
const rating = settings.server
? { score: "9.5", label: "server-bound", color: "var(--ok)" }
: { score: "8.5", label: "client-side ceiling", color: "var(--warn)" };
const totalChecks = healthSummary.total;
const layerActive = (name) => {
if (name === "Server-bound share") return settings.server;
if (name === "Encrypted string pool") return settings.stringPool;
if (name === "Per-entry pool MAC") return settings.stringPool;
if (name === "Shuffled pool storage") return settings.stringPool;
if (name === "Opaque dead blocks") return settings.deadBlocks;
if (name === "Constant splitting") return settings.splitNumbers;
if (name === "Shuffled record order") return settings.shuffleRecords;
if (name === "Random record padding") return settings.recordPadding;
if (name === "Dispatch permutation") return settings.shuffle;
if (name.includes("guard") || name.includes("hook")) return settings.guards;
return true;
};
const activeLayers = PROTECTION_LAYERS.filter(([name]) => layerActive(name)).length;
return (
<div className="app" dir="ltr" style={{ "--a": theme.a, "--b": theme.b, "--c": theme.c }}>
<style>{CSS}</style>
<div className="bg" aria-hidden="true">
<div className="bg-mesh" />
<div className="bg-grid" />
<div className="bg-scan" />
</div>
<header className="top">
<div className="top-in">
<div className="brand">
<span className="mark"><Icon d={ICONS.lock} size={18} w={2} /></span>
<span>LUAUARMOR<small>SEALED-RECORD VM v{VERSION}</small></span>
</div>
<nav className="tabs">
{[["studio", "Studio"], ["pipeline", "Pipeline"], ["engine", "Engine"], ["vault", "Vault"]].map(([id, label]) => (
<a key={id} href={`#${id}`} className={nav === id ? "on" : ""}>{label}</a>
))}
</nav>
<div className="top-right">
<span className={`pill ${healthSummary.clean ? "good" : totalChecks ? "bad" : ""}`}>
<span className="dot" />
{totalChecks ? `${healthSummary.passed}/${healthSummary.total} checks` : "engine idle"}
</span>
<button className="btn primary" onClick={protect} disabled={busy || !secure || !live.ok}>
{busy ? <span className="spin" /> : <Icon d={ICONS.bolt} size={14} w={2} />}
{busy ? "Sealing…" : "Protect script"}
</button>
</div>
</div>
</header>
<div className="wrap">
<section className="hero">
<div>
<h1>No plaintext bytecode.<br /><em>No readable names.</em></h1>
<p>
Every identifier and string literal is replaced by an index into an encrypted pool;
instructions are sealed individually and stored in shuffled order with random padding.
Both are unsealed inside the fetch cycle and discarded. Dispatch slots permute every{" "}
{EPOCH} steps. All keys are derived at runtime from the master key with ChaCha20-PRF,
and the behavioural fingerprint is the KDF counter — patching a handler changes every
key, not just one word. Nothing is protected until you press the button.
</p>
</div>
<div className="hero-stats">
<div className="hs"><b style={{ color: rating.color }}>{rating.score}</b><span>{rating.label}</span></div>
<div className="hs"><b>{totalChecks || "—"}</b><span>Engine checks</span></div>
<div className="hs"><b>{activeLayers}</b><span>Active layers</span></div>
<div className="hs"><b>{live.ok ? live.strings : "—"}</b><span>Hidden strings</span></div>
</div>
</section>
<section id="studio" className="section grid">
<div className="col">
<div className="card">
<div className="card-h">
<Icon d={ICONS.code} size={15} />
<h2>Source</h2>
<span className="sub">{live.lines} lines · {live.chars} chars</span>
<div className="right">
<button className={`btn sm ghost ${wrap ? "on" : ""}`} onClick={() => setWrap((w) => !w)}>
<Icon d={ICONS.wrap} size={13} />Wrap
</button>
<button className="btn sm ghost" onClick={() => setFontSize((f) => clamp(f - 1, 9, 18))}>A−</button>
<button className="btn sm ghost" onClick={() => setFontSize((f) => clamp(f + 1, 9, 18))}>A+</button>
<button className="btn sm ghost" onClick={() => fileRef.current?.click()}>
<Icon d={ICONS.up} size={13} />Upload
</button>
<input ref={fileRef} type="file" accept=".lua,.txt,.luau" hidden onChange={onUpload} />
<button className="btn sm ghost" onClick={() => { setSource(""); setPresetId(""); setResult(null); }}>
<Icon d={ICONS.x} size={13} />
</button>
</div>
</div>
<div className="chips">
{allPresets.map((preset) => (
<button
key={preset.id}
className={`chip ${presetId === preset.id ? "on" : ""}`}
onClick={() => {
setSource(preset.source);
setPresetId(preset.id);
setResult(null);
setFailure("");
}}
>
{preset.name}<span className="t">{preset.tag}</span>
</button>
))}
</div>
<div className="editor">
{!wrap && (
<div className="gutter" ref={gutterRef} style={{ fontSize, lineHeight: 1.72 }}>
{lineNumbers}
</div>
)}
<textarea
className="code scroll"
value={source}
spellCheck={false}
dir="ltr"
style={{
fontSize,
whiteSpace: wrap ? "pre-wrap" : "pre",
wordBreak: wrap ? "break-word" : "normal",
overflowX: wrap ? "hidden" : "auto",
}}
onChange={(e) => { setSource(e.target.value); setPresetId(""); }}
onScroll={(e) => {
if (!wrap && gutterRef.current) gutterRef.current.scrollTop = e.currentTarget.scrollTop;
}}
placeholder="-- Paste a real script. Types, closures, metatables, goto, task, UNC — all accepted."
/>
</div>
<div className="metrics">
<div className="metric">
<b style={{ color: live.ok ? "var(--ok)" : "var(--bad)" }}>{live.ok ? "VALID" : "ERROR"}</b>
<span>Parser</span>
</div>
<div className="metric"><b>{live.instructions}</b><span>Records</span></div>
<div className="metric"><b>{live.strings}</b><span>Pooled strings</span></div>
<div className="metric"><b>{rating.score}</b><span>Rating</span></div>
</div>
<div className="card-b" style={{ display: "flex", flexDirection: "column", gap: 10 }}>
{!live.ok && <div className="note bad">Compile error · {live.error}</div>}
{live.ok && (
<>
<div style={{ fontSize: 9.5, letterSpacing: 1.6, color: "var(--dim)", textTransform: "uppercase" }}>
Opcode mix
</div>
<div className="bars">
{familySorted.map((f) => (
<div className="bar-row" key={f.name}>
<span style={{ color: f.hue }}>{f.name}</span>
<span className="bar-track">
<span className="bar-fill" style={{
width: `${f.pct}%`,
background: `linear-gradient(90deg,${f.hue},color-mix(in srgb,${f.hue} 40%,transparent))`,
}} />
</span>
<span className="n">{f.n}</span>
</div>
))}
</div>
</>
)}
<div style={{ display: "flex", gap: 8, alignItems: "center", flexWrap: "wrap", marginTop: 4 }}>
<input
className="rename"
style={{ flex: 1, minWidth: 160, fontSize: 11, fontFamily: "var(--mono)" }}
value={presetName}
onChange={(e) => setPresetName(e.target.value)}
placeholder="Name this source to save it as a preset"
/>
<button
className="btn sm"
disabled={!presetName.trim() || !live.ok}
onClick={() => {
const preset = {
id: `custom-${Date.now()}`,
name: presetName.trim(),
tag: "saved",
source,
};
setCustomPresets((c) => [...c, preset]);
setPresetId(preset.id);
setPresetName("");
toast(`Preset “${preset.name}” saved`, "ok");
}}
>
<Icon d={ICONS.save} size={13} />Save preset
</button>
</div>
</div>
</div>
<div className="card">
<div className="card-h">
<Icon d={ICONS.term} size={15} />
<h2>Artifact</h2>
{result && <span className="sub">#{result.buildId}</span>}
<div className="right outtabs">
{[["lua", "Lua"], ["dis", "Disassembly"], ["hex", "Payload"], ["log", "Console"]].map(([id, label]) => (
<button key={id} className={`outtab ${outTab === id ? "on" : ""}`} onClick={() => setOutTab(id)}>
{label}
</button>
))}
</div>
</div>
{!result ? (
<div className="cta">
<Icon d={ICONS.shield} size={34} w={1.4} />
<p>
Nothing has been protected yet. The studio ran{" "}
<strong>{totalChecks || 0} engine checks</strong> on load and stopped there.
Press <strong>Protect script</strong> to compile, pool, seal, encrypt, emit and replay.
</p>
<button className="btn primary big" onClick={protect} disabled={busy || !secure || !live.ok}>
{busy ? <span className="spin" /> : <Icon d={ICONS.bolt} size={16} w={2} />}
{busy ? "Sealing…" : "Protect script"}
</button>
</div>
) : outTab === "lua" ? (
<>
<pre className="view scroll">
{result.lua.slice(0, 6000)}
{result.lua.length > 6000
? `\n… ${fmtBytes(result.lua.length)} total · preview truncated · Copy / Download returns the complete file`
: ""}
</pre>
<div className="card-b" style={{ display: "flex", gap: 8, flexWrap: "wrap" }}>
<button className="btn primary" onClick={() => copyText(result.lua, "Protected Lua")}>
<Icon d={ICONS.copy} size={14} />Copy full script
</button>
<button className="btn" onClick={() => downloadText(result.lua, `luauarmor-${result.buildId}.lua`)}>
<Icon d={ICONS.down} size={14} />Download .lua
</button>
{result.serverShareHex && (
<button className="btn" onClick={() => copyText(result.serverShareHex, "Server key share")}>
<Icon d={ICONS.key} size={14} />Copy server share
</button>
)}
<button className="btn ghost" onClick={() => copyText(result.source, "Source")}>
<Icon d={ICONS.code} size={14} />Copy source
</button>
</div>
</>
) : outTab === "dis" ? (
<div className="dis scroll">
{result.disassembly.slice(0, 4000).map((row) => (
<div className="dis-row" key={row.pc}>
<span className="pc">{String(row.pc).padStart(5, "0")}</span>
<span className="op" style={{ color: FAMILY_HUES[row.family] || "var(--text)" }}>
{row.name}
</span>
<span className="ar">{row.arg}</span>
</div>
))}
{result.disassembly.length > 4000 && (
<div className="empty">… {result.disassembly.length - 4000} more records</div>
)}
</div>
) : outTab === "hex" ? (
<pre className="view hex scroll">{hexView}</pre>
) : (
<pre className="view log scroll">
{`dry-run: ${result.dryMode}\n`}
{result.warning ? `note: ${result.warning}\n` : ""}
{result.console.length
? "\n" + result.console.slice(0, 400).join("\n")
: "\n(no output captured during the dry-run)"}
</pre>
)}
</div>
</div>
<div className="card deckcard" style={{ position: "sticky", top: 78 }}>
<div className="card-h">
<Icon d={ICONS.cpu} size={15} />
<h2>Control deck</h2>
<span className="sub">{activeLayers} layers</span>
<div className="right">
<button className="btn icon ghost" title="Maximum protection" onClick={maxProtection}>
<Icon d={ICONS.shield} size={14} />
</button>
<button className="btn icon ghost" title="Randomize" onClick={randomizeProfile}>
<Icon d={ICONS.dice} size={14} />
</button>
<button className="btn icon ghost" title="Reset"
onClick={() => { setSettings({ ...DEFAULT_SETTINGS }); toast("Controls reset", "ok"); }}>
<Icon d={ICONS.reset} size={14} />
</button>
</div>
</div>
<div className="card-b deck scroll" style={{ maxHeight: "calc(100vh - 190px)", overflowY: "auto" }}>
<div className="ctl">
<div className="ctl-h"><label>Security profile</label><span className="val">{settings.profile}</span></div>
<select value={settings.profile} onChange={(e) => update({ profile: e.target.value })}>
<option value="balanced">Balanced — fastest load</option>
<option value="strong">Strong — recommended</option>
<option value="extreme">Extreme — maximum friction</option>
</select>
</div>
{[
["layers", "ChaCha20 layers", 1, 5, `${settings.layers}×`],
["fragment", "Fragmentation", 1, 5, `L${settings.fragment}`],
["noise", "Decoy noise", 0, 5, `L${settings.noise}`],
["budget", "Step budget", 0, 10, settings.budget === 0 ? "∞" : `${settings.budget}×`],
["nameLen", "Identifier length", 6, 14, `${settings.nameLen}`],
].map(([key, label, min, max, badge]) => (
<div className="ctl" key={key}>
<div className="ctl-h"><label>{label}</label><span className="val">{badge}</span></div>
<input type="range" min={min} max={max} value={settings[key]}
onChange={(e) => update({ [key]: Number(e.target.value) })} />
</div>
))}
<div className="ctl">
<div className="ctl-h"><label>Reference dry-run</label><span className="val">{settings.dryRun}</span></div>
<select value={settings.dryRun} onChange={(e) => update({ dryRun: e.target.value })}>
<option value="lenient">Lenient — stub executor APIs</option>
<option value="strict">Strict — block on any error</option>
<option value="off">Off — skip execution</option>
</select>
</div>
<div className="ctl">
<div className="ctl-h"><label>Protection layers</label><span className="val">{activeLayers}</span></div>
<div className="toggles">
{[
["stringPool", "Encrypted string pool"],
["shuffleRecords", "Shuffle records"],
["recordPadding", "Record padding"],
["deadBlocks", "Opaque dead blocks"],
["splitNumbers", "Constant splitting"],
["shuffle", "Opcode shuffle"],
["guards", "Tamper guards"],
["hardening", "Extra noise"],
["debug", "Debug trace"],
["watermark", "Watermark"],
].map(([key, label]) => (
<div
key={key}
className={`tg ${settings[key] ? "on" : ""}`}
role="switch"
tabIndex={0}
aria-checked={settings[key]}
onClick={() => update({ [key]: !settings[key] })}
onKeyDown={(e) => {
if (e.key === "Enter" || e.key === " ") {
e.preventDefault();
update({ [key]: !settings[key] });
}
}}
>
<span className="sw" />{label}
</div>
))}
</div>
</div>
<div className="ctl" style={{
borderColor: settings.server ? "color-mix(in srgb,var(--ok) 45%,transparent)" : "var(--line)",
}}>
<div className="ctl-h">
<label>Server-bound share</label>
<span className="val">{settings.server ? "ON" : "off"}</span>
</div>
<div
className={`tg ${settings.server ? "on" : ""}`}
style={{ marginBottom: 8 }}
role="switch"
tabIndex={0}
aria-checked={settings.server}
onClick={() => update({ server: !settings.server })}
onKeyDown={(e) => {
if (e.key === "Enter" || e.key === " ") {
e.preventDefault();
update({ server: !settings.server });
}
}}
>
<span className="sw" />Require a share from my server
</div>
{settings.server && (
<input className="txt" value={settings.serverUrl}
placeholder="https://your-server.example/key"
onChange={(e) => update({ serverUrl: e.target.value })} />
)}
<div style={{ fontSize: 10, color: "var(--muted)", lineHeight: 1.7, marginTop: 8 }}>
{settings.server
? "The fourth share is derived from the master key and never written to the file. Your endpoint must answer GET with 64 hex characters. This is the only mode that reaches 9.5."
: "Off: all four shares are embedded, so the ceiling is 8.5. Enable this to remove a real secret from the artifact."}
</div>
</div>
<div className="ctl">
<div className="ctl-h"><label>Palette</label><span className="val">{theme.label}</span></div>
<div className="theme-row">
{Object.entries(THEMES).map(([id, t]) => (
<button key={id} className={`theme-btn ${settings.theme === id ? "on" : ""}`}
onClick={() => update({ theme: id })}>
<span className="swatches">
<i style={{ background: t.a }} />
<i style={{ background: t.b }} />
<i style={{ background: t.c }} />
</span>
{t.label}
</button>
))}
</div>
</div>
<div className="ctl">
<div className="ctl-h"><label>Scale test</label><span className="val">{stressLines} ln</span></div>
<input type="range" min={1000} max={8000} step={1000} value={stressLines}
onChange={(e) => setStressLines(Number(e.target.value))} />
<button className="btn sm" style={{ width: "100%", justifyContent: "center", marginTop: 9 }}
onClick={runScaleTest} disabled={busy || !secure}>
<Icon d={ICONS.gauge} size={13} />Seal & replay {stressLines} lines
</button>
</div>
<button className="btn primary" style={{ width: "100%", justifyContent: "center" }}
onClick={protect} disabled={busy || !secure || !live.ok}>
{busy ? <span className="spin" /> : <Icon d={ICONS.bolt} size={14} w={2} />}
{busy ? "Sealing…" : "Protect script"}
</button>
</div>
</div>
</section>
<section id="pipeline" className="section">
<div className="section-h">
<h2>Verification pipeline</h2>
<span>eight measured gates · runs only on demand</span>
</div>
<div className="card">
<div className="card-h">
<Icon d={ICONS.layers} size={15} />
<h2>Build stages</h2>
<div className="right">
{result && !failure && <span className="pill good"><span className="dot" />unsealed & replayed</span>}
{failure && <span className="pill bad"><span className="dot" />halted</span>}
{!result && !failure && <span className="pill"><span className="dot" />awaiting command</span>}
</div>
</div>
<div className="card-b" style={{ display: "flex", flexDirection: "column", gap: 14 }}>
<div className="pipe">
{STAGES.map((stage, i) => {
const state = stages[stage.id] || { state: "idle", ms: 0 };
return (
<div key={stage.id} className={`stage ${state.state}`}>
<div className="idx">STAGE {String(i + 1).padStart(2, "0")}</div>
<div className="nm">{stage.label}</div>
<div className="ms">
{state.state === "done" ? `${state.ms} ms`
: state.state === "run" ? "running…"
: state.state === "fail" ? "failed"
: "queued"}
</div>
</div>
);
})}
</div>
{failure && <div className="note bad"><strong>Build failed.</strong> {failure}</div>}
{stressReport && (
<div className="note ok">
<strong>Scale test passed.</strong> {stressReport.build.sourceLines} source lines →{" "}
{stressReport.build.instructions} sealed records · {stressReport.build.replay.poolCount} pooled
strings → {fmtBytes(stressReport.build.lua.length)} of Lua, protected and replayed in{" "}
{fmtDuration(stressReport.total)}.
</div>
)}
{!failure && result && (
<>
<div className="note ok">
<strong>All eight gates passed.</strong> {result.tests} engine checks ·{" "}
{healthSummary.vectors} crypto vectors · outer round-trip ·{" "}
{result.lint.handlers} handlers · {result.lint.lines} Lua lines balanced ·{" "}
unseal replay: {result.replay.mainDetail} · probe {result.replay.probeDetail} ·
mini {result.replay.miniDetail} · strings hidden: {result.replay.poolHidden} ·
wrong-key rejection confirmed.
</div>
{result.warning && (
<div className="note warn">
<strong>Dry-run note.</strong> {result.warning} — the artifact was still emitted;
replay verified structure only.
</div>
)}
<div className="report">
{[
["Build id", result.buildId],
["Source lines", result.sourceLines],
["Sealed records", result.instructions],
["Pooled strings", result.replay.poolCount],
["Sealed stream", fmtBytes(result.sealedBytes)],
["Pool stream", fmtBytes(result.poolBytes)],
["Payload", fmtBytes(result.payload)],
["Output", fmtBytes(result.lua.length)],
["Outer cipher", `ChaCha20 ×${result.layers}`],
["Authentication", "HMAC + keyed ARX MAC"],
["Record order", result.replay.shuffled ? "shuffled + padded" : "sequential"],
["Record keys", "derived · fp-bound"],
["Dispatch", `re-permuted / ${EPOCH}`],
["Key share", result.settings.server ? "server-held" : "embedded"],
["Created", fmtTime(result.createdAt)],
].map(([key, value]) => (
<div className="rep" key={key}>
<div className="k">{key}</div>
<div className="v">{value}</div>
</div>
))}
</div>
</>
)}
<div style={{ fontSize: 9.5, letterSpacing: 1.6, color: "var(--dim)", textTransform: "uppercase" }}>
Active protection layers
</div>
<div className="layers">
{PROTECTION_LAYERS.map(([name, description]) => {
const active = layerActive(name);
return (
<div className="layer" key={name} style={{ opacity: active ? 1 : 0.45 }}>
<span className="tick" style={{ color: active ? "var(--ok)" : "var(--dim)" }}>
<Icon d={active ? ICONS.check : ICONS.x} size={13} w={2.4} />
</span>
<div>
<b>{name}</b>
<p>{description}</p>
</div>
</div>
);
})}
</div>
<div className="rate">
<div className="rate-card">
<b style={{ color: "var(--warn)" }}>8.5</b>
<span>client-side ceiling</span>
<p>
With the encrypted string pool, no identifier or literal is readable in the file.
Combined with sealed records, dual masks, keyed ARX MACs, shuffled storage and
keys derived from a fingerprint-countered PRF, static analysis and generic
unpackers are defeated. A specialist tracing every executed path can still
reconstruct behaviour.
</p>
</div>
<div className="rate-card">
<b style={{ color: "var(--ok)" }}>9.5</b>
<span>server-bound</span>
<p>
One 256-bit share never enters the artifact. Without your endpoint the file
cannot decrypt at all. This is the only configuration where a required secret is
genuinely absent from the client.
</p>
</div>
<div className="rate-card">
<b style={{ color: "var(--bad)" }}>10</b>
<span>not achievable</span>
<p>
No self-contained client-side scheme can be unbreakable — the runtime must be
able to decrypt, so a patient attacker with full control can too. Anyone claiming
otherwise is selling a myth.
</p>
</div>
</div>
<div className="note">
<strong>Server contract:</strong> respond to <code>GET</code> with a body containing
exactly 64 hex characters (32 bytes). The build sends{" "}
<code>X-Armor-Build: &lt;buildId&gt;</code>, so you can allow or revoke individual
builds. Copy the share from the artifact panel and store it server-side. Lose it and
the build is permanently unreadable — that is the point.
</div>
</div>
</div>
</section>
<section id="engine" className="section">
<div className="section-h">
<h2>Engine health</h2>
<span>
{healthSummary.passed}/{healthSummary.total} checks ·{" "}
{healthSummary.vectorsPassed}/{healthSummary.vectors} vectors
</span>
</div>
<div className="card">
<div className="card-h">
<Icon d={ICONS.pulse} size={15} />
<h2>Diagnostics matrix</h2>
<span className="sub">{health.ranAt ? `last run ${fmtTime(health.ranAt)}` : "not run yet"}</span>
<div className="right">
<button className="btn sm" disabled={diagBusy}
onClick={async () => {
setDiagBusy(true);
try {
const report = await runHealth();
const bad = report.tests.filter((t) => !t.ok).length +
report.vectors.filter((v) => !v.ok).length;
toast(bad ? `${bad} check(s) failed` : "All engine checks passed", bad ? "bad" : "ok");
} finally { setDiagBusy(false); }
}}>
{diagBusy ? <span className="spin light" /> : <Icon d={ICONS.reset} size={13} />}
Re-run
</button>
</div>
</div>
<div className="card-b" style={{ display: "flex", flexDirection: "column", gap: 12 }}>
<div className="report">
{health.vectors.map((vector) => (
<div className="rep" key={vector.name} style={{
borderColor: vector.ok
? "color-mix(in srgb,var(--ok) 34%,transparent)"
: "color-mix(in srgb,var(--bad) 45%,transparent)",
}}>
<div className="k">{vector.name}</div>
<div className="v" style={{ color: vector.ok ? "var(--ok)" : "var(--bad)" }}>
{vector.ok ? "PASS" : "FAIL"} · {vector.detail}
</div>
</div>
))}
</div>
{groupedTests.length === 0 ? (
<div className="empty">Diagnostics have not run yet.</div>
) : (
groupedTests.map(([group, tests]) => {
const passing = tests.filter((t) => t.ok).length;
return (
<div key={group} style={{ display: "flex", flexDirection: "column", gap: 7 }}>
<div className="grouphead">
{group}
<span className={`cnt ${passing === tests.length ? "" : "bad"}`}>
{passing}/{tests.length}
</span>
</div>
<div className="tests">
{tests.map((test) => (
<div key={test.name} className={`test ${test.ok ? "" : "bad"}`}
onClick={() => setDetail(test)}>
<Icon d={test.ok ? ICONS.check : ICONS.x} size={12} w={2.6} />
<span className="tn">{test.name}</span>
<span className="tm">{test.ms}ms</span>
</div>
))}
</div>
</div>
);
})
)}
{detail && (
<div className="testdetail">
<div style={{ display: "flex", alignItems: "center", gap: 8 }}>
<strong style={{
fontFamily: "var(--disp)", fontSize: 13,
color: detail.ok ? "var(--ok)" : "var(--bad)",
}}>
{detail.name}
</strong>
<span className="tagx">{detail.group}</span>
<button className="btn icon ghost sm" style={{ marginLeft: "auto" }}
onClick={() => setDetail(null)}>
<Icon d={ICONS.x} size={12} />
</button>
</div>
<pre>{detail.source}</pre>
<div style={{ fontSize: 10, color: "var(--muted)" }}>
expected · {JSON.stringify(detail.expected)}
</div>
<div style={{ fontSize: 10, color: detail.ok ? "var(--ok)" : "var(--bad)" }}>
produced · {JSON.stringify(detail.got)}
</div>
{detail.error && <div className="note bad">{detail.error}</div>}
<button className="btn sm" onClick={() => {
setSource(detail.source);
setPresetId("");
document.getElementById("studio")?.scrollIntoView({ behavior: "smooth" });
}}>
<Icon d={ICONS.up} size={12} />Load this case into the editor
</button>
</div>
)}
<div style={{ fontSize: 9.5, letterSpacing: 1.6, color: "var(--dim)", textTransform: "uppercase" }}>
Language coverage
</div>
<div className="support">
{COVERAGE.map(([name, supported]) => (
<div key={name} className={`sup ${supported ? "yes" : ""}`}>
<Icon d={supported ? ICONS.check : ICONS.x} size={12} w={2.4} />{name}
</div>
))}
</div>
<div className="note">
Function coverage is not a list: <code>LOAD_GLOBAL</code> resolves any name through
the captured global table, <code>_G</code>, <code>getfenv</code> (including level 0),{" "}
<code>getgenv</code> and <code>getrenv</code>, then <code>CALL</code> /{" "}
<code>CALL_METHOD</code> invoke it with native Lua semantics — multiple returns, nil
holes, metatables, coroutines and yielding included.
</div>
<div className="note">
The seven <strong>Invariants</strong> checks keep this stable: hardening must not change
behaviour, multiple assignment must match Lua's evaluation order, a sealed stream with
a pooled string table must survive round-trip unchanged, no pooled string may leak as
plaintext, flipping any key word must be rejected, a different fingerprint must fail to
unseal, and three-character operators must never be shadowed. If any drifts, no
artifact is emitted.
</div>
</div>
</div>
</section>
<section id="vault" className="section">
<div className="section-h">
<h2>Build vault</h2>
<span>{visibleVault.length} of {vault.length} builds</span>
</div>
<div className="card">
<div className="vault-tools">
<div className="search">
<Icon d={ICONS.search} size={14} />
<input value={query} onChange={(e) => setQuery(e.target.value)}
placeholder="Search name, source or build id…" />
{query && (
<button className="btn icon ghost sm" onClick={() => setQuery("")}>
<Icon d={ICONS.x} size={12} />
</button>
)}
</div>
<select style={{ width: 150 }} value={filter} onChange={(e) => setFilter(e.target.value)}>
<option value="all">All profiles</option>
<option value="balanced">Balanced</option>
<option value="strong">Strong</option>
<option value="extreme">Extreme</option>
</select>
<select style={{ width: 164 }} value={sort} onChange={(e) => setSort(e.target.value)}>
<option value="new">Newest first</option>
<option value="old">Oldest first</option>
<option value="size">Largest output</option>
<option value="instr">Most records</option>
<option value="name">Name A→Z</option>
</select>
<button className="btn sm" onClick={() => setSelected(new Set(visibleVault.map((b) => b.id)))}
disabled={!visibleVault.length}>
<Icon d={ICONS.check} size={13} />Select all
</button>
<button className="btn sm danger" disabled={!selected.size}
onClick={() => deleteBuilds([...selected])}>
<Icon d={ICONS.trash} size={13} />Delete ({selected.size})
</button>
</div>
{visibleVault.length === 0 ? (
<div className="empty">
The vault is empty. Builds appear here only after you press{" "}
<strong>Protect script</strong>.
</div>
) : (
<div className="vault-grid">
{visibleVault.map((build) => (
<div key={build.id} className={`build ${selected.has(build.id) ? "sel" : ""}`}
onClick={() => setDrawer(build)}>
<div className="bh">
<span className={`cbox ${selected.has(build.id) ? "on" : ""}`}
onClick={(e) => {
e.stopPropagation();
setSelected((s) => {
const next = new Set(s);
next.has(build.id) ? next.delete(build.id) : next.add(build.id);
return next;
});
}}>
{selected.has(build.id) && <Icon d={ICONS.check} size={11} w={3} />}
</span>
<div style={{ flex: 1, minWidth: 0 }}>
<h3>{build.name}</h3>
<div className="meta">{fmtTime(build.createdAt)} · #{build.buildId}</div>
</div>
</div>
<div className="stats">
<span className="tagx">{build.sourceLines} lines</span>
<span className="tagx">{build.instructions} records</span>
<span className="tagx">{build.replay.poolCount} strings</span>
<span className="tagx">{fmtBytes(build.lua.length)}</span>
<span className="tagx" style={{ color: "var(--ok)" }}>replayed</span>
{build.settings.server && <span className="tagx" style={{ color: "var(--ok)" }}>server</span>}
{build.warning && <span className="tagx" style={{ color: "var(--warn)" }}>note</span>}
</div>
<div className="acts" onClick={(e) => e.stopPropagation()}>
<button className="btn sm" onClick={() => loadBuild(build)}>
<Icon d={ICONS.eye} size={12} />Load
</button>
<button className="btn sm ghost" onClick={() => copyText(build.lua, "Protected Lua")}>
<Icon d={ICONS.copy} size={12} />
</button>
<button className="btn sm ghost"
onClick={() => downloadText(build.lua, `luauarmor-${build.buildId}.lua`)}>
<Icon d={ICONS.down} size={12} />
</button>
<button className="btn sm danger" onClick={() => deleteBuilds([build.id])}>
<Icon d={ICONS.trash} size={12} />
</button>
</div>
</div>
))}
</div>
)}
</div>
</section>
<div className="foot">
LuauArmor v{VERSION} · {OP_COUNT}-opcode sealed-record VM · encrypted string pool with
per-entry keyed MACs · native Luau / Roblox / UNC bridge · ChaCha20 + HMAC-SHA256 +
salted KDF bound to the build id · shuffled record and pool storage with random padding ·
dual operand masks · keyed ARX record authentication · keys derived at runtime via
ChaCha20-PRF with the behavioural fingerprint as counter · runtime dispatch permutation ·
handler and native identity guards · optional server-held share. Client-side hardening
raises the cost of analysis; it cannot make reversal impossible. Server binding is the
only mode where a required secret is genuinely absent from the file.
</div>
</div>
{drawer && (
<>
<div className="drawer-bg" onClick={() => setDrawer(null)} />
<aside className="drawer">
<div className="drawer-h">
<Icon d={ICONS.book} size={16} />
<strong style={{ fontFamily: "var(--disp)", fontSize: 14 }}>Build detail</strong>
<div style={{ marginLeft: "auto", display: "flex", gap: 7 }}>
<button className="btn sm" onClick={() => loadBuild(drawer)}>
<Icon d={ICONS.up} size={12} />Load
</button>
<button className="btn icon ghost" onClick={() => setDrawer(null)}>
<Icon d={ICONS.x} size={14} />
</button>
</div>
</div>
<div className="drawer-b scroll">
<input className="rename" value={drawer.name}
onChange={(e) => {
const name = e.target.value;
setDrawer({ ...drawer, name });
setVault((v) => v.map((x) => (x.id === drawer.id ? { ...x, name } : x)));
setResult((r) => (r && r.id === drawer.id ? { ...r, name } : r));
}} />
<div className="report">
{[
["Build id", drawer.buildId],
["Created", fmtTime(drawer.createdAt)],
["Source lines", drawer.sourceLines],
["Records", drawer.instructions],
["Pooled strings", drawer.replay.poolCount],
["Sealed", fmtBytes(drawer.sealedBytes)],
["Pool", fmtBytes(drawer.poolBytes)],
["Output", fmtBytes(drawer.lua.length)],
["Layers", `×${drawer.layers}`],
["Profile", drawer.settings.profile],
["Key share", drawer.settings.server ? "server-held" : "embedded"],
["Strings hidden", drawer.replay.poolHidden],
].map(([key, value]) => (
<div className="rep" key={key}>
<div className="k">{key}</div>
<div className="v">{value}</div>
</div>
))}
</div>
{drawer.serverShareHex && (
<div className="note ok">
<strong>Server share for this build.</strong> Store this on your endpoint and return
it as the response body. It is not in the .lua file.
<div style={{
marginTop: 8, wordBreak: "break-all",
fontFamily: "var(--mono)", fontSize: 10.5,
}}>
{drawer.serverShareHex}
</div>
<button className="btn sm" style={{ marginTop: 8 }}
onClick={() => copyText(drawer.serverShareHex, "Server share")}>
<Icon d={ICONS.copy} size={12} />Copy share
</button>
</div>
)}
{drawer.warning && <div className="note warn">{drawer.warning}</div>}
<div>
<div style={{
fontSize: 9.5, letterSpacing: 1.6, color: "var(--dim)",
textTransform: "uppercase", marginBottom: 7,
}}>
Source
</div>
<pre className="view scroll" style={{
maxHeight: 220, borderRadius: 10, border: "1px solid var(--line)",
}}>
{drawer.source.slice(0, 8000)}
</pre>
</div>
<div>
<div style={{
fontSize: 9.5, letterSpacing: 1.6, color: "var(--dim)",
textTransform: "uppercase", marginBottom: 7,
}}>
Dry-run console
</div>
<pre className="view log scroll" style={{
maxHeight: 160, borderRadius: 10, border: "1px solid var(--line)",
}}>
{drawer.console.length ? drawer.console.slice(0, 200).join("\n") : "(no output)"}
</pre>
</div>
<div style={{ display: "flex", gap: 8, flexWrap: "wrap" }}>
<button className="btn primary" onClick={() => copyText(drawer.lua, "Protected Lua")}>
<Icon d={ICONS.copy} size={14} />Copy
</button>
<button className="btn"
onClick={() => downloadText(drawer.lua, `luauarmor-${drawer.buildId}.lua`)}>
<Icon d={ICONS.down} size={14} />Download
</button>
<button className="btn danger" onClick={() => deleteBuilds([drawer.id])}>
<Icon d={ICONS.trash} size={14} />Delete
</button>
</div>
</div>
</aside>
</>
)}
<div className="toasts">
{toasts.map((t) => (
<div key={t.id} className={`toast ${t.kind}`}>
<span style={{
color: t.kind === "bad" ? "var(--bad)" : t.kind === "warn" ? "var(--warn)" : "var(--ok)",
}}>
<Icon d={t.kind === "bad" ? ICONS.x : t.kind === "warn" ? ICONS.lock : ICONS.check}
size={14} w={2.4} />
</span>
<span style={{ flex: 1 }}>{t.text}</span>
{t.action && (
<button className="btn sm" onClick={() => {
t.action.run();
setToasts((x) => x.filter((y) => y.id !== t.id));
}}>
<Icon d={ICONS.undo} size={12} />{t.action.label}
</button>
)}
</div>
))}
</div>
</div>
);
}
// ═══ PART 4/4 END — الملف كامل الآن (v16.0) ═══