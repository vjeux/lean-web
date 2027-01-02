// Certificates and keys for both ends, made when they are needed. It stands in front of the scripts that want them (`CERTIFICATES` in `sides.rs`).
"use strict";
const crypto = require("crypto");

const der = (tag, ...parts) => {
  const body = Buffer.concat(parts.map((part) => Buffer.from(part)));
  const size = body.length < 128 ? [body.length]
    : body.length < 256 ? [0x81, body.length] : [0x82, body.length >> 8, body.length & 255];
  return Buffer.concat([Buffer.from([tag, ...size]), body]);
};
const NAME = (name) => der(0x30, der(0x31, der(0x30, [0x06, 0x03, 0x55, 0x04, 0x03], der(0x0c, Buffer.from(name)))));
const ECDSA_SHA256 = Buffer.from("300a06082a8648ce3d040302", "hex");
const IS_AN_AUTHORITY = Buffer.from("a3133011300f0603551d130101ff040530030101ff", "hex");
const TIMES = der(0x30, der(0x17, Buffer.from("200101000000Z")), der(0x17, Buffer.from("491231235959Z")));
const pem = (bytes) => `-----BEGIN CERTIFICATE-----\n${bytes.toString("base64").replace(/.{64}/g, "$&\n")}\n-----END CERTIFICATE-----\n`;

// The certificates here are of one authority. Nobody but the server that wants one of its client looks at who has signed them.
const authority = crypto.generateKeyPairSync("ec", { namedCurve: "P-256" });
let count = 1;
function certificate(publicKey, name, isAuthority) {
  const what = der(0x30, [0xa0, 3, 2, 1, 2], [2, 1, count++ & 127], ECDSA_SHA256, NAME("an authority"), TIMES, NAME(name),
    publicKey.export({ type: "spki", format: "der" }), isAuthority ? IS_AN_AUTHORITY : []);
  return der(0x30, what, ECDSA_SHA256, der(3, [0], crypto.sign("sha256", what, authority.privateKey)));
}
const ANCHOR = certificate(authority.publicKey, "an authority", true);
// Who has signed each of them, and with which scheme.
const SIGNED = { issuer: NAME("an authority").toString("hex"), signed: 0x0403 };

const KINDS = {
  p256: ["ec", { namedCurve: "P-256" }],
  p384: ["ec", { namedCurve: "P-384" }],
  p521: ["ec", { namedCurve: "P-521" }],
  ed25519: ["ed25519", {}],
  rsa: ["rsa", { modulusLength: 2048 }],
  "rsa-pss": ["rsa-pss", { modulusLength: 2048 }],
  dsa: ["dsa", { modulusLength: 2048, divisorLength: 256 }],
  "ml-dsa-44": ["ml-dsa-44", {}],
  "ml-dsa-65": ["ml-dsa-65", {}],
  "ml-dsa-87": ["ml-dsa-87", {}],
};

// What a key is, for a program that knows no DER: `key` has the point, the bytes, or the modulus.
function said(kind, { publicKey, privateKey }) {
  const hex = (text) => Buffer.from(text, "base64url").toString("hex");
  if (kind === "rsa-pss") {
    const own = privateKey.export({ type: "pkcs8", format: "der" });
    // Where the contents of an element begin and end.
    const inside = (at) => {
      const count = own[at + 1] > 128 ? own[at + 1] - 128 : 0;
      const from = at + 2 + count;
      return [from, from + (count ? own.readUIntBE(at + 2, count) : own[at + 1])];
    };
    // A version, the algorithm, and in an OCTET STRING the numbers: a version, the modulus, and both exponents.
    let [next] = inside(0);
    for (let i = 0; i < 2; i++) [, next] = inside(next);
    [next] = inside(inside(next)[0]);
    const numbers = [];
    for (let i = 0; i < 4; i++) {
      const [from, to] = inside(next);
      numbers.push(own.toString("hex", from, to).replace(/^(00)+/, ""));
      next = to;
    }
    return { kind, key: numbers[1], exponent: numbers[2], secret: numbers[3] };
  }
  // Nobody here has one: this is for both ends in Node (RFC 9846, 4.3.3).
  if (kind === "dsa") return { kind, key: "", secret: "" };
  const own = privateKey.export({ format: "jwk" });
  // Its private key is the seed that both keys come from.
  if (kind.startsWith("ml-dsa")) return { kind, key: hex(own.pub), secret: hex(own.priv) };
  if (kind === "rsa") return { kind, key: hex(own.n), exponent: hex(own.e), secret: hex(own.d) };
  return { kind, key: own.y ? `04${hex(own.x)}${hex(own.y)}` : hex(own.x), secret: hex(own.d) };
}

const keys = new Map();
function key(kind, whose) {
  const name = `${whose} ${kind}`;
  if (!keys.has(name)) {
    const pair = crypto.generateKeyPairSync(...KINDS[kind]);
    const own = certificate(pair.publicKey, "localhost", false);
    keys.set(name, {
      cert: pem(own), key: pair.privateKey.export({ type: "pkcs8", format: "pem" }),
      said: { ...said(kind, pair), ...SIGNED, certificate: own.toString("hex") },
    });
  }
  return keys.get(name);
}
