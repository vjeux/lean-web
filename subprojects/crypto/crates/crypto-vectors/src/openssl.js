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
  digest: (r) => (r.length === undefined ? out("digest", crypto.createHash(hashOf(r.hash)).update(hex(r.message)).digest()) : null),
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
