import Crypto.Jose.CoseKeys
import Crypto.Jose.Keys
import Crypto.Pkix.Agreement
import Crypto.Pkix.Formats
import Crypto.Pkix.Passwords
import Crypto.Run.Certificates
import Crypto.Run.Curves

/-!
# Keys in every format, asked by a request

A key is named by its format: `{"spki": "<hex>"}`, `{"pkcs8": …}`, `{"pkcs1": …}`, `{"pkcs1 public": …}`, `{"sec1": …}`, `{"pem": "<text>"}`, a point with its curve, `{"raw": …, "curve": …}`, or a private number with one,
`{"d": …, "curve": …}`, as a JSON Web Key, its text or its object, `{"jwk": …}`, or as COSE's, `{"cose": …}`. An answer has the key in each format that it has one in.
-/

namespace Crypto.Run

open Protocol (Json)
open Request
open Crypto.Jose Crypto.Pkix
open Crypto.Encoding (Base base16 base32 base32hex base64 base64url)

/-- The identifier of a curve by one of its names: OpenSSL's, SEC 2's for the two that ANSI X9.62 named first, and those of JSON Web Keys. -/
def curveId? (name : String) : Option (List Nat) :=
  (Ec.OpenSsl.identifiers ++ [("secp192r1", [1, 2, 840, 10045, 3, 1, 1]), ("secp256r1", [1, 2, 840, 10045, 3, 1, 7])] ++ Jose.curves.map fun (own, _, id) => (own, id) : List (String × List Nat)).lookup name

def grammarOf (r : Json) : Encoding.Pem.Grammar := if flag r "strict" then .strict else if flag r "lax" then .lax else if flag r "loose" then .loose else .standard
def rulesOf (r : Json) : Ber.Rules := if flag r "basic" then .basic else .distinguished

/-- The JSON of the runner as the library's, and back. -/
def toLibrary : Protocol.Json → Encoding.Json
  | .null => .null
  | .bool own => .bool own
  | .num own => .number own 0
  | .str own => .string own
  | .arr own => .array (all own)
  | .obj own => .object (members own)
where
  all : List Protocol.Json → List Encoding.Json
    | [] => []
    | own :: more => toLibrary own :: all more
  members : List (String × Protocol.Json) → List (String × Encoding.Json)
    | [] => []
    | (name, own) :: more => (name, toLibrary own) :: members more

def ofLibrary : Encoding.Json → Protocol.Json
  | .null => .null
  | .bool own => .bool own
  | .number mantissa exponent => if 0 ≤ exponent then .num (mantissa * 10 ^ exponent.toNat) else .str s!"{mantissa}e{exponent}"
  | .string own => .str own
  | .array own => .arr (all own)
  | .object own => .obj (members own)
where
  all : List Encoding.Json → List Protocol.Json
    | [] => []
    | own :: more => ofLibrary own :: all more
  members : List (String × Encoding.Json) → List (String × Protocol.Json)
    | [] => []
    | (name, own) :: more => (name, ofLibrary own) :: members more

/-- What a reader of a request's keys lets through. -/
def keyRule (r : Json) : KeyRule :=
  { takesLeadingZeros := flag r "takes leading zeros", takesNoPrimes := !flag r "wants primes", takesMorePrimes := !flag r "refuses more primes"
    base64 := { takesBits := flag r "takes bits", ignores := fun c => flag r "takes pads" && c = '=' } }

/-- The JSON text of a key: its own, or that of an object. -/
def webKeyOf (own : Json) (rule : KeyRule) : Asn1.Result WebKey := match own with
  | .str text => WebKey.read text rule
  | other => WebKey.of (toLibrary other) rule

/-- A key that a request names, with the public half beside a private one. -/
def keyOfRequest (r : Json) (name : String) : Except String (Asn1.Result Material) := do
  let own ← r.get name some
  let octets (format : String) : Option ByteArray := (own.field? format).bind Json.hex?
  let withHalf (key : Asn1.Result PrivateKey) : Asn1.Result Material := do
    let key ← key
    match key.publicKey? with
    | some half => return .privateKey key half
    | none => throw ⟨"spec 063 FR9", "the public key can't be computed from this one"⟩
  let domain? (curve : String) : Option (List Nat × Ec.Domain) := (curveId? curve).bind fun id => (EcParameters.named id).domain?.map (id, ·)
  if let some own := octets "spki" then return .publicKey <$> publicKeyOfInfo own (rulesOf r)
  if let some own := octets "pkcs8" then return withHalf (privateKeyOfInfo own (rulesOf r))
  if let (some own, some password) := (octets "encrypted pkcs8", octets "password") then return withHalf (privateKeyOfEncrypted own password (rulesOf r))
  if let some own := octets "pkcs1" then return withHalf (rsaPrivateKeyOf .any own (rulesOf r))
  if let some own := octets "pkcs1 public" then return .publicKey <$> rsaPublicKeyOf own (rulesOf r)
  if let some own := octets "sec1" then return withHalf (ecPrivateKeyAlone own (rulesOf r))
  if let some own := (own.field? "pem").bind Json.str? then
    return match publicKeyOfPem own (grammarOf r) (rulesOf r) with
      | .ok key => .ok (.publicKey key)
      -- A text that has a block with a public key, which is none, says why.
      | .error why => if (Encoding.Pem.find? own publicLabels (grammarOf r)).isSome then .error why else withHalf (privateKeyOfPem own (grammarOf r) (rulesOf r))
  if let some own := octets "cose" then return (·.material) <$> CoseKey.read own
  if let some own := own.field? "jwk" then return (·.material) <$> webKeyOf own (keyRule r)
  let some curve := (own.field? "curve").bind Json.str? | throw s!"`{name}` has no format that is here"
  if let some key := (octets "raw").bind (octetKey curve ·) then return .ok (.publicKey key)
  if let some key := (octets "d").bind (octetPrivateKey curve ·) then return withHalf (.ok key)
  let some (id, domain) := domain? curve | return .error ⟨"spec 063 FR18", s!"unsupported: the curve {curve}"⟩
  if let some d := octets "d" then return withHalf (.ok (.ec .any (.named id) { octets := ofNatBE (Number.ceilDiv (Number.len domain.n) 8) (toNatBE d) }))
  if let some own := octets "raw" then return match domain.decode own with
    | some _ => .ok (.publicKey (.ec .any (.named id) own))
    | none => .error ⟨"SEC 1, 2.3.4", "this is no point of the curve"⟩
  throw s!"`{name}` has no format that is here"

/-- A key in each of its formats. -/
def formatsOf (own : Material) : List (String × Json) :=
  let shown (name : String) (own : Asn1.Result ByteArray) : List (String × Json) := (own.toOption.map fun own => (name, Json.ofHex own)).toList
  let text (own : Asn1.Result String) : List (String × Json) := (own.toOption.map fun own => ("pem", Json.str own)).toList
  let web : List (String × Json) := (own.members.map fun members => ("jwk", ofLibrary (.object members))).toList
  let cose (own : PublicKey) : List (String × Json) := ((writeCoseKey own).map fun own => ("cose", Json.ofHex own)).toList
  match own with
  | .privateKey key half => ("type", .str "private") :: shown "pkcs8" key.toDer ++ shown "pkcs8 with the public key" (key.toDer true) ++ shown "spki" half.toDer ++ text key.toPem ++ web ++
      (key.toOwnFormat.toOption.map fun block => [("own format", Json.ofHex block.octets), ("own pem", .str (Encoding.Pem.write block))]).getD []
  | .publicKey own => ("type", .str "public") :: shown "spki" own.toDer ++ shown "pkcs1 public" own.toPkcs1 ++ text own.toPem ++ web ++ cose own
  | .symmetric own => ("type", .str "secret") :: ("raw", .ofHex own) :: web

/-- A key read in one format and written in all. -/
def keyFormats (r : Json) : Answer := do
  match ← keyOfRequest r "key" with
  | .error why => return fault why
  | .ok own => return .obj (formatsOf own)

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
  | .ok (.privateKey own _), .ok other => match other.public? with
    | some other => return value? "secret" (agree? own other (flag r "takes zeros")) "no agreement"
    | none => return failed "no public key"
  | _, _ => return failed "no private key"

/-- The identifier of HMAC with a hash function (RFC 8018, B.1). -/
def hmacId (hash : String) : Option (List Nat) :=
  ([("SHA-1", 7), ("SHA-224", 8), ("SHA-256", 9), ("SHA-384", 10), ("SHA-512", 11), ("SHA-512/224", 12), ("SHA-512/256", 13)].lookup hash).map fun n => [1, 2, 840, 113549, 2, n]

/-- PBES2's parameters, each by its name: PBKDF2 with HMAC of the hash function `hash`, or scrypt where `block size` is there; and the cipher, which is AES if `cipher` does not say another one. -/
def passwordParameters (r : Json) : Except String (Option Pbes2Parameters) := do
  let (salt, keyLength, iv) := (← bytes r "salt", ← nat r "key length", ← bytes r "iv")
  let derivation : Option Derivation ← match nat? r "block size" with
    | some blockSize => pure (some (.scrypt { salt, cost := ← nat r "iterations", blockSize, parallelism := ← nat r "parallelism" }))
    | none =>
      let iterations ← nat r "iterations"
      -- RC2 doesn't say how long its key is.
      let length := if (r.field? "cipher").bind Json.str? == some "rc2" then some keyLength else none
      pure ((hmacId (← string r "hash")).map fun prf => .pbkdf2 { salt, iterations, length, prf })
  let cipher : Option Cms.ContentCipher := match (r.field? "cipher").bind Json.str? with
    | none => some (.of (.of128 .aes keyLength) iv)
    | some "des-ede3" => if keyLength = 24 then some (.of .desEde3 iv) else none
    | some "des" => if keyLength = 8 then some (.des iv) else none
    | some "rc2" => some (.rc2 ((nat? r "bits").getD (8 * keyLength)) iv)
    | some name => (Blocks128.named name).map fun cipher => .of (.of128 cipher keyLength) iv
  return do return { derivation := ← derivation, cipher := ← cipher }

/-- A private key under a password (RFC 5958, 3): `key` in any format, and the parameters of PBES2. -/
def keyEncryption (r : Json) : Answer := do
  let some parameters := (← passwordParameters r) | return failed "no such parameters"
  let password ← bytes r "password"
  match ← keyOfRequest r "key" with
  | .error why => return fault why
  | .ok (.privateKey own _) => return match own.encrypted parameters password with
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
