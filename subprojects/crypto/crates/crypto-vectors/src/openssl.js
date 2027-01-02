// Asks OpenSSL, as it is in Node, what `lean-web-crypto` is asked: a line of JSON for a line of JSON, with the same requests and the same answers (spec 006 FR17). What it cannot be
// asked, it says so, `unasked`, and then somebody else has to give that answer.
"use strict";
const crypto = require("crypto");

const hex = (text) => Buffer.from(text, "hex");
const out = (name, bytes) => ({ [name]: bytes.toString("hex") });

// Node's names of the hash functions, by those of the requests.
const hashOf = (name) => name.replace(/^SHA3-/, "sha3-").replace(/^SHA-512\//, "sha512-").replace(/^SHA-/, "sha").toLowerCase();

const aes = (key, mode) => `aes-${8 * key.length}-${mode}`;

function authenticated(cipher, r, size) {
  const [key, iv, aad, text] = [hex(r.key), hex(r.iv), hex(r.aad), hex(r.text)];
  const options = { authTagLength: size, plaintextLength: text.length };
  if (r.decrypt) {
    const own = crypto.createDecipheriv(cipher, key, iv, options);
    own.setAAD(aad, options);
    own.setAuthTag(hex(r.tag));
    return out("text", Buffer.concat([own.update(text), own.final()]));
  }
  const own = crypto.createCipheriv(cipher, key, iv, options);
  own.setAAD(aad, options);
  const sealed = Buffer.concat([own.update(text), own.final()]);
  return { ...out("text", sealed), ...out("tag", own.getAuthTag()) };
}

// A cipher by Node's name for it. Without a key that it has, there is no name.
const sizes = (key) => `${8 * key.length}`;
const cipherName = (r, key, mode) => ({ sm4: `sm4-${mode}`, "des-ede": mode === "ecb" ? "des-ede" : `des-ede-${mode}`, "des-ede3": mode === "ecb" ? "des-ede3" : `des-ede3-${mode}` })[r.cipher] ?? `${r.cipher}-${sizes(key)}-${mode}`;

function through(name, key, iv, r, options = {}) {
  const own = (r.decrypt ? crypto.createDecipheriv : crypto.createCipheriv)(name, key, iv, options);
  own.setAutoPadding(r.padded === true);
  return out("text", Buffer.concat([own.update(hex(r.text)), own.final()]));
}

// The synthetic vector stands in front in the text's own form, and is Node's tag.
function synthetic(r) {
  const key = hex(r.key);
  const name = `${r.cipher}-${4 * key.length}-siv`;
  const own = (r.decrypt ? crypto.createDecipheriv : crypto.createCipheriv)(name, key, null, { authTagLength: 16 });
  const text = hex(r.text);
  if (r.decrypt) own.setAuthTag(text.subarray(0, 16));
  for (const data of r.strings) own.setAAD(hex(data));
  const done = Buffer.concat([own.update(r.decrypt ? text.subarray(16) : text), own.final()]);
  return out("text", r.decrypt ? done : Buffer.concat([own.getAuthTag(), done]));
}

function code(name, key, options, text) {
  const own = crypto.createMac(name, key, options);
  own.update(text);
  return own.final();
}

// The registry's names, and Node's ciphers for them, each with the length of its tag.
const REGISTRY = {
  AEAD_AES_128_GCM: ["aes-128-gcm", 16], AEAD_AES_256_GCM: ["aes-256-gcm", 16], AEAD_AES_128_CCM: ["aes-128-ccm", 16], AEAD_AES_256_CCM: ["aes-256-ccm", 16],
  AEAD_AES_128_CCM_8: ["aes-128-ccm", 8], AEAD_AES_256_CCM_8: ["aes-256-ccm", 8], AEAD_CHACHA20_POLY1305: ["chacha20-poly1305", 16],
  AEAD_AES_128_GCM_SIV: ["aes-128-gcm-siv", 16], AEAD_AES_256_GCM_SIV: ["aes-256-gcm-siv", 16], AEAD_SM4_GCM: ["sm4-gcm", 16], AEAD_SM4_CCM: ["sm4-ccm", 16],
};
for (const bits of [128, 192, 256]) for (const tag of [128, 96, 64]) REGISTRY[`AEAD_AES_${bits}_OCB_TAGLEN${tag}`] = [`aes-${bits}-ocb`, tag / 8];

// A number without zeros in front, and a point by its coordinates.
const number = (bytes) => bytes.toString("hex").replace(/^0+(?=.)/, "");
const point = (own) => {
  const size = (own.length - 1) / 2;
  return own.length === 1 ? { infinity: true } : { x: number(own.subarray(1, 1 + size)), y: number(own.subarray(1 + size)) };
};

function withKey(r) {
  const own = crypto.createECDH(r.curve);
  own.setPrivateKey(hex(r.d));
  return own;
}

// What DER has of a signature (X.690, 8.1.3 and 8.3): a tag, a length and the contents, and an INTEGER without needless zeros, but with one in front of a first bit that is 1.
const der = (tag, bytes) => Buffer.concat([Buffer.from(bytes.length < 128 ? [tag, bytes.length] : [tag, 0x81, bytes.length]), bytes]);
const integer = (bytes) => {
  const digits = number(bytes);
  const even = digits.length % 2 ? `0${digits}` : digits;
  return der(2, hex(parseInt(even.slice(0, 2), 16) > 127 ? `00${even}` : even));
};

// The parameters of PKCS #3: those of a group that Node names, or numbers.
function diffieHellman(r) {
  if (r.group === undefined) return crypto.createDiffieHellman(hex(r.p), hex(r.g));
  const own = crypto.getDiffieHellman(r.group);
  return crypto.createDiffieHellman(own.getPrime(), own.getGenerator());
}

// A key of RSA that has both of its forms in the request, as Node wants it.
const rsaKey = (r) => crypto.createPrivateKey({ key: { kty: "RSA", ...Object.fromEntries(["n", "e", "d", "p", "q", "dp", "dq", "qi"].map((x) => [x, hex(r[x]).toString("base64url")])) }, format: "jwk" });

const OPERATIONS = {
  // Node writes a public value without the zeros in front.
  "pkcs3 public value": (r) => {
    if (r.l !== undefined) return null;
    const own = diffieHellman(r);
    own.setPrivateKey(hex(r.x));
    const value = own.generateKeys();
    return out("public", Buffer.concat([Buffer.alloc(own.getPrime().length - value.length), value]));
  },
  "pkcs3 secret key": (r) => {
    const own = diffieHellman(r);
    own.setPrivateKey(hex(r.x));
    return out("secret", own.computeSecret(hex(r.public)));
  },
  "aes-gcm": (r) => authenticated(aes(hex(r.key), "gcm"), r, r["tag size"]),
  "chacha20-poly1305": (r) => authenticated("chacha20-poly1305", r, 16),
  "ec decode": (r) => (r.hybrid === undefined ? point(crypto.ECDH.convertKey(hex(r.public), r.curve, undefined, undefined, "uncompressed")) : null),
  "ec public key": (r) => point(withKey(r).getPublicKey()),
  // Of a group that it names.
  group: (r) => {
    const own = crypto.getDiffieHellman(r.group);
    return { p: number(own.getPrime()), g: number(own.getGenerator()) };
  },
  // A cofactor of 1 changes nothing, and the curves over primes that Node calls so have it.
  "ecdh ephemeral": (r) => {
    if (!r.curve.startsWith("prime") || r.public === undefined) return null;
    const secret = withKey(r).computeSecret(hex(r.public));
    return out("secret", r.hash === undefined ? secret : Buffer.from(crypto.hkdfSync(hashOf(r.hash), secret, "", hex(r.info), r.length)));
  },
  // Its ECDH is the one without the cofactor.
  ecdh: (r) => (r.plain === true && r.public !== undefined ? out("secret", withKey(r).computeSecret(hex(r.public))) : null),
  "ecdsa verify": (r) => {
    if (r.public === undefined || r.message === undefined || r.r === undefined) return null;
    const key = crypto.createPublicKey({ key: hex(r.public), format: "raw-public", asymmetricKeyType: "ec", namedCurve: r.curve });
    return { valid: crypto.verify(hashOf(r.hash), hex(r.message), key, der(0x30, Buffer.concat([integer(hex(r.r)), integer(hex(r.s))]))) };
  },
  // A path of one certificate: whether the one anchor has issued it, by its name, its key and at that time.
  "certificate path": (r) => {
    if (r.anchors.length !== 1 || Object.keys(r).some((name) => !["op", "now", "certificate", "anchors"].includes(name))) return null;
    const [own, anchor] = [r.certificate, r.anchors[0]].map((one) => new crypto.X509Certificate(hex(one)));
    const isThen = Date.parse(own.validFrom) <= 1000 * r.now && 1000 * r.now <= Date.parse(own.validTo);
    if (!isThen || !own.checkIssued(anchor) || !own.verify(anchor.publicKey)) throw new Error("the anchor has not issued it");
    return { path: [r.certificate] };
  },
  // r and s one after the other. OpenSSL takes the empty identifier for a signer that nobody names, and Node has no way to name one.
  "sm2 verify": (r) => {
    if (r.signature === undefined || r.signature.length !== 128 || r.curve !== "SM2" || r.id !== "") return null;
    // `3059…` is a SubjectPublicKeyInfo with the OIDs 1.2.840.10045.2.1 and 1.2.156.10197.1.301.
    const key = crypto.createPublicKey({ key: Buffer.concat([hex("3059301306072a8648ce3d020106082a811ccf5501822d03420004"), hex(r.x), hex(r.y)]), format: "der", type: "spki" });
    const signature = der(0x30, Buffer.concat([integer(hex(r.signature.slice(0, 64))), integer(hex(r.signature.slice(64)))]));
    return { valid: crypto.verify("sm3", hex(r.message), key, signature) };
  },
  digest: (r) => (r.length === undefined ? out("digest", crypto.createHash(r.oid === undefined ? hashOf(r.hash) : r.oid.join(".")).update(hex(r.message)).digest()) : null),
  aes: (r) => through(`aes-${sizes(hex(r.key))}-ecb`, hex(r.key), null, r),
  "block cipher": (r) => {
    if (r.length !== undefined || r.cipher === undefined) return null;
    const key = hex(r.key);
    const mode = { ecb: "ecb", cbc: "cbc", ofb: "ofb", cs1: "cbc-cts", cs2: "cbc-cts", cs3: "cbc-cts", cfb: `cfb${r.segment === 64 || r.segment === 128 ? "" : r.segment}` }[r.mode];
    return mode === "cbc-cts" && r.mode !== "cs1" ? null : through(cipherName(r, key, mode), key, r.mode === "ecb" ? null : hex(r.iv), r);
  },
  "wide cipher": (r) => {
    const key = hex(r.key);
    if (r.mode === "ccm" || r.mode === "ocb" || r.mode === "gcm") return authenticated(cipherName(r, key, r.mode), r, r["tag size"]);
    if (r.mode === "wrap") return through(`id-${r.cipher}${sizes(key)}-wrap`, key, hex(r.iv ?? "a6a6a6a6a6a6a6a6"), r);
    if (r.mode === "wrap padded") return through(`id-${r.cipher}${sizes(key)}-wrap-pad`, key, hex(r.iv ?? "a65959a6"), r);
    return null;
  },
  xts: (r) => (r.unit === undefined && r.length === undefined ? through(r.cipher === "sm4" ? "sm4-xts" : `${r.cipher}-${4 * hex(r.key).length}-xts`, hex(r.key), hex(r.iv), r) : null),
  siv: synthetic,
  "gcm-siv": (r) => authenticated(aes(hex(r.key), "gcm-siv"), r, 16),
  aead: (r) => (Object.hasOwn(REGISTRY, r.name) ? authenticated(REGISTRY[r.name][0], r, REGISTRY[r.name][1]) : null),
  // With `any`, and with a vector that somebody gives, it can't be asked: it draws its own.
  "triple des wrap": (r) => (r.decrypt ? through("des3-wrap", hex(r.key), null, r) : null),
  cmac: (r) => (r.length === undefined && r.bits % 8 === 0 ? out("mac", code("cmac", hex(r.key), { cipher: cipherName(r, hex(r.key), "cbc") }, hex(r.message)).subarray(0, r.bits / 8)) : null),
  siphash: (r) => out("mac", code("siphash", hex(r.key), { outputLength: r.long ? 16 : 8 }, hex(r.message))),
  blake2: (r) => out("digest", code(r.function === "BLAKE2b" ? "blake2bmac" : "blake2smac", hex(r.key), { outputLength: r.size, ...(r.salt && { salt: hex(r.salt) }), ...(r.personalization && { customization: hex(r.personalization) }) }, hex(r.message))),
  kmac: (r) => (r["any length"] || r.bits % 8 !== 0 ? null : out("mac", code(`kmac-${r.strength}`, hex(r.key), { outputLength: r.bits / 8, ...(r.customization && { customization: hex(r.customization) }) }, hex(r.message)))),
  poly1305: (r) => out("mac", code("poly1305", hex(r.key), {}, hex(r.message))),
  scrypt: (r) => out("key", crypto.scryptSync(hex(r.password), hex(r.salt), r.size, { N: r.cost, r: r["block size"], p: r.parallelism, maxmem: 2 ** 30 })),
  argon2: (r) => out("tag", crypto.argon2Sync(`argon2${r.kind}`, {
    message: hex(r.password), nonce: hex(r.salt), parallelism: r.lanes, tagLength: r.size, memory: r.memory, passes: r.passes, ...(r.secret && { secret: hex(r.secret) }), ...(r.data && { associatedData: hex(r.data) }),
  })),
  chacha20: (r) => {
    const counter = Buffer.alloc(4);
    counter.writeUInt32LE(r.counter);
    return through("chacha20", hex(r.key), Buffer.concat([counter, hex(r.iv)]), r);
  },
  // PBES2 as far as it is a key from a password and a cipher with it.
  "password encryption": (r) => {
    const [password, salt] = [hex(r.password), hex(r.salt)];
    const key = r["block size"] === undefined ? crypto.pbkdf2Sync(password, salt, r.iterations, r["key length"], hashOf(r.hash))
      : crypto.scryptSync(password, salt, r["key length"], { N: r.iterations, r: r["block size"], p: r.parallelism });
    return through(cipherName({ cipher: r.cipher ?? "aes" }, key, "cbc"), key, hex(r.iv), { ...r, padded: true });
  },
  "rsa pkcs1 sign": (r) => {
    if (r.p === undefined || r.n === undefined) return null;
    const name = { "RIPEMD-160": "ripemd160", "MD5-SHA-1": "md5-sha1" }[r.hash] ?? hashOf(r.hash);
    return out("signature", crypto.sign(name, hex(r.message), { key: rsaKey(r), padding: crypto.constants.RSA_PKCS1_PADDING }));
  },
  // Node has one hash function for the label and for the mask.
  "rsa oaep decrypt": (r) => {
    if (r.p === undefined || r.n === undefined || r.mgf !== "MGF1" || r["mgf hash"] !== r.hash) return null;
    return out("message", crypto.privateDecrypt({ key: rsaKey(r), padding: crypto.constants.RSA_PKCS1_OAEP_PADDING, oaepHash: hashOf(r.hash), oaepLabel: hex(r.label) }, hex(r.ciphertext)));
  },
  // A ciphertext that is shorter than the modulus is taken too, whether somebody asks for that or not.
  "rsa pkcs1 decrypt implicitly": (r) => {
    if (r.pkcs8 === undefined && r.p === undefined) return null;
    const key = r.pkcs8 === undefined ? rsaKey(r) : crypto.createPrivateKey({ key: hex(r.pkcs8), format: "der", type: "pkcs8" });
    return out("message", crypto.privateDecrypt({ key, padding: crypto.constants.RSA_PKCS1_PADDING }, hex(r.ciphertext)));
  },
  hmac: (r) => (r.bits === undefined ? out("mac", crypto.createHmac(hashOf(r.hash), hex(r.key)).update(hex(r.text)).digest()) : null),
};

const lines = require("readline").createInterface({ input: process.stdin });
lines.on("line", (line) => {
  const request = JSON.parse(line);
  let answer;
  if (request.version) answer = { version: process.versions.openssl };
  else if (request.curve !== undefined && !crypto.getCurves().includes(request.curve)) answer = { unasked: `no curve ${request.curve}` };
  else if (!Object.hasOwn(OPERATIONS, request.op)) answer = { unasked: `no question about ${request.op}` };
  else {
    try {
      answer = OPERATIONS[request.op](request) ?? { unasked: `not with these fields: ${Object.keys(request).join(", ")}` };
    } catch (why) {
      // What it says is there for whoever reads the file: only that it gives no result is compared.
      answer = { error: why.code ? `${why.code}: ${why.message}` : why.message };
    }
  }
  process.stdout.write(`${JSON.stringify(answer)}\n`);
});
