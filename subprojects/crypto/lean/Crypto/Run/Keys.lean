import Crypto.Pkix.Agreement
import Crypto.Pkix.Formats
import Crypto.Pkix.Passwords
import Crypto.Run.Certificates
import Crypto.Run.Curves

/-!
# Keys in every format, asked by a request

A key is named by its format: `{"spki": "<hex>"}`, `{"pkcs8": …}`, `{"pkcs1": …}`, `{"pkcs1 public": …}`, `{"sec1": …}`, `{"pem": "<text>"}`, a point with its curve, `{"raw": …, "curve": …}`, or a private number with one,
`{"d": …, "curve": …}`. An answer has the key in each format that it has one in.
-/

namespace Crypto.Run

open Protocol (Json)
open Request
open Crypto.Pkix
open Crypto.Encoding (Base base16 base32 base32hex base64 base64url)

/-- The identifier of a curve by one of its names: OpenSSL's, and SEC 2's for the two that ANSI X9.62 named first. -/
def curveId? (name : String) : Option (List Nat) :=
  (Ec.OpenSsl.identifiers ++ [("secp192r1", [1, 2, 840, 10045, 3, 1, 1]), ("secp256r1", [1, 2, 840, 10045, 3, 1, 7])] : List (String × List Nat)).lookup name

def grammarOf (r : Json) : Encoding.Pem.Grammar := if flag r "strict" then .strict else if flag r "lax" then .lax else if flag r "loose" then .loose else .standard
def rulesOf (r : Json) : Ber.Rules := if flag r "basic" then .basic else .distinguished

/-- A key that a request names: the public one, and the private one where it is there. -/
structure NamedKey where
  half : PublicKey
  own : Option PrivateKey := none

def keyOfRequest (r : Json) (name : String) : Except String (Asn1.Result NamedKey) := do
  let own ← r.get name some
  let octets (format : String) : Option ByteArray := (own.field? format).bind Json.hex?
  let withHalf (key : Asn1.Result PrivateKey) : Asn1.Result NamedKey := do
    let key ← key
    match key.publicKey? with
    | some half => return { half, own := some key }
    | none => throw ⟨"spec 063 FR9", "the public key can't be computed from this one"⟩
  let domain? (curve : String) : Option (List Nat × Ec.Domain) := (curveId? curve).bind fun id => (EcParameters.named id).domain?.map (id, ·)
  if let some own := octets "spki" then return (NamedKey.mk · none) <$> publicKeyOfInfo own (rulesOf r)
  if let some own := octets "pkcs8" then return withHalf (privateKeyOfInfo own (rulesOf r))
  if let (some own, some password) := (octets "encrypted pkcs8", octets "password") then return withHalf (privateKeyOfEncrypted own password (rulesOf r))
  if let some own := octets "pkcs1" then return withHalf (rsaPrivateKeyOf .any own (rulesOf r))
  if let some own := octets "pkcs1 public" then return (NamedKey.mk · none) <$> rsaPublicKeyOf own (rulesOf r)
  if let some own := octets "sec1" then return withHalf (ecPrivateKeyAlone own (rulesOf r))
  if let some own := (own.field? "pem").bind Json.str? then
    return match publicKeyOfPem own (grammarOf r) (rulesOf r) with
      | .ok key => .ok { half := key }
      -- A text that has a block with a public key, which is none, says why.
      | .error why => if (Encoding.Pem.find? own publicLabels (grammarOf r)).isSome then .error why else withHalf (privateKeyOfPem own (grammarOf r) (rulesOf r))
  let some curve := (own.field? "curve").bind Json.str? | throw s!"`{name}` has no format that is here"
  let some (id, domain) := domain? curve | return .error ⟨"spec 063 FR18", s!"unsupported: the curve {curve}"⟩
  if let some d := octets "d" then return withHalf (.ok (.ec .any (.named id) { octets := ofNatBE (Number.ceilDiv (Number.len domain.n) 8) (toNatBE d) }))
  if let some own := octets "raw" then return match domain.decode own with
    | some _ => .ok { half := .ec .any (.named id) own }
    | none => .error ⟨"SEC 1, 2.3.4", "this is no point of the curve"⟩
  throw s!"`{name}` has no format that is here"

/-- A key read in one format and written in all. -/
def keyFormats (r : Json) : Answer := do
  let shown (name : String) (own : Asn1.Result ByteArray) : List (String × Json) := (own.toOption.map fun own => (name, Json.ofHex own)).toList
  let text (own : Asn1.Result String) : List (String × Json) := (own.toOption.map fun own => ("pem", Json.str own)).toList
  match ← keyOfRequest r "key" with
  | .error why => return fault why
  | .ok own => return .obj (match own.own with
    | some key => ("type", .str "private") :: shown "pkcs8" key.toDer ++ shown "pkcs8 with the public key" (key.toDer true) ++ shown "spki" own.half.toDer ++ text key.toPem ++
      (key.toOwnFormat.toOption.map fun block => [("own format", Json.ofHex block.octets), ("own pem", .str (Encoding.Pem.write block))]).getD []
    | none => ("type", .str "public") :: shown "spki" own.half.toDer ++ shown "pkcs1 public" own.half.toPkcs1 ++ text own.half.toPem)

/-- A PrivateKeyInfo with all that stands in it, its version, its attributes and its public key, read and written again in DER. -/
def keyInfo (r : Json) : Answer := do
  let own ← bytes r "pkcs8"
  let again : Asn1.Result ByteArray := do (← privateKeyInfoOf own (rulesOf r)).write
  return match again with
    | .ok again => .obj [("pkcs8", .ofHex again)]
    | .error why => fault why

/-- The secret of two keys. -/
def keyAgreement (r : Json) : Answer := do
  match ← keyOfRequest r "private", ← keyOfRequest r "public" with
  | .error why, _ | _, .error why => return fault why
  | .ok { own := some own, .. }, .ok { half, .. } => return value? "secret" (agree? own half (flag r "takes zeros")) "no agreement"
  | _, _ => return failed "no private key"

/-- The identifier of HMAC with a hash function (RFC 8018, B.1). -/
def hmacId (hash : String) : Option (List Nat) :=
  ([("SHA-1", 7), ("SHA-224", 8), ("SHA-256", 9), ("SHA-384", 10), ("SHA-512", 11), ("SHA-512/224", 12), ("SHA-512/256", 13)].lookup hash).map fun n => [1, 2, 840, 113549, 2, n]

/-- PBES2's parameters, each by its name; the function is HMAC with the hash function `hash`. -/
def passwordParameters (r : Json) : Except String (Option Pbes2Parameters) := do
  let prf := hmacId (← string r "hash")
  let (salt, iterations, keyLength, iv) := (← bytes r "salt", ← nat r "iterations", ← nat r "key length", ← bytes r "iv")
  return prf.bind fun prf => if iv.size = 16 then some { derivation := { salt, iterations, prf }, keyLength, iv := Block.read iv 0 } else none

/-- A private key under a password (RFC 5958, 3): `key` in any format, and the parameters of PBES2. -/
def keyEncryption (r : Json) : Answer := do
  let some parameters := (← passwordParameters r) | return failed "no such parameters"
  let password ← bytes r "password"
  match ← keyOfRequest r "key" with
  | .error why => return fault why
  | .ok { own := some own, .. } => return match own.encrypted parameters password with
    | .ok again => .obj [("encrypted pkcs8", .ofHex again), ("pem", .str (Encoding.Pem.write ⟨"ENCRYPTED PRIVATE KEY", again⟩))]
    | .error why => fault why
  | _ => return failed "no private key"

/-- Octets under a password by PBES2 with AES-CBC-Pad and PBKDF2 (RFC 8018, 6.2), with each parameter by its name; with `decrypt` the other way. -/
def passwordEncryption (r : Json) : Answer := do
  let some own := (← passwordParameters r) | return failed "no such parameters"
  let (password, text) := (← bytes r "password", ← bytes r "text")
  return value? "text" (if flag r "decrypt" then own.decrypt password text else own.encrypt password text) "decryption error"

/-- The AlgorithmIdentifier of PBMAC1 (RFC 8018, A.5) by its parameters: PBKDF2 with `hash`, and the HMAC of `mac` with a key of `key length` octets. -/
def codeParameters (r : Json) : Answer := do
  let (salt, iterations, length) := (← bytes r "salt", ← nat r "iterations", nat? r "key length")
  let (some prf, some mac) := (hmacId (← string r "hash"), hmacId (← string r "mac")) | return failed "no such function"
  return match do writeAlgorithm (← pbmac1Identifier { salt, iterations, length, prf } mac) with
    | .ok own => .obj [("algorithm", .ofHex own)]
    | .error why => fault why

/-- The code of a message by PBMAC1, with its AlgorithmIdentifier in DER (RFC 8018, 7.1), or whether `code` is one. -/
def passwordCode (r : Json) : Answer := do
  let (password, message) := (← bytes r "password", ← bytes r "message")
  match AlgorithmIdentifier.read (← bytes r "algorithm") with
  | .error why => return fault why
  | .ok own =>
    if let some code := (r.field? "code").bind Json.hex? then return .obj [("verifies", .bool (pbmac1Verifies own password message code))]
    return match pbmac1 own password message with
      | .ok code => .obj [("code", .ofHex code)]
      | .error why => fault why

/-- Blocks of PEM (RFC 7468): what a text has, and with `write` the text of one. -/
def pem (r : Json) : Answer := do
  if let some own := (r.field? "write").bind Json.hex? then return .obj [("text", .str (Encoding.Pem.write ⟨← string r "label", own⟩))]
  let text ← string r "text"
  let shown (one : Encoding.Pem.Block) : Json := .obj [("label", .str one.label), ("octets", .ofHex one.octets), ("is what the label says", .bool (contentsOf one (rulesOf r)).toBool)]
  if let some label := (r.field? "first").bind Json.str? then
    return value? "block" ((Encoding.Pem.find? text [label] (grammarOf r) (flag r "takes older labels")).map (·.octets)) "no block with this label"
  return .obj [("blocks", .arr ((Encoding.Pem.blocks text (grammarOf r) (flag r "takes another end")).map shown))]

/-- Octets in one of the bases of RFC 4648, and back. -/
def baseEncoding (r : Json) : Answer := do
  let base ← match ← string r "base" with
    | "base64" => pure base64
    | "base64url" => pure (base64url (!flag r "without pads"))
    | "base32" => pure base32
    | "base32hex" => pure base32hex
    | "base16" => pure base16
    | other => throw s!"a base {other}"
  if let some own := (r.field? "octets").bind Json.hex? then return .obj [("text", .str (base.encode own))]
  let ignored := ((r.field? "ignores").bind Json.str?).getD ""
  let rule := { ignores := ignored.toList.contains, takesBits := flag r "takes bits", takesMissingPads := flag r "takes missing pads", takesMorePads := flag r "takes more pads", foldsCase := flag r "folds case" }
  return value? "octets" (base.decode (← string r "text") rule) "this is no text of the base"

def ofKeys : List (String × (Json → Answer)) := [("key formats", keyFormats), ("key info", keyInfo), ("key agreement", keyAgreement), ("password encryption", passwordEncryption), ("password code", passwordCode), ("password code parameters", codeParameters), ("key encryption", keyEncryption), ("pem", pem), ("base", baseEncoding)]

end Crypto.Run
