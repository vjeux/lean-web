import Crypto.Pkix.PrivateKeys
import Crypto.Rsa.More
import Crypto.Rsa.Schemes
import Crypto.Run.Curves

/-! # RSA -/

namespace Crypto.Run

open Protocol (Json)
open Request

def rsaPublicKey (r : Json) : Except String Rsa.PublicKey := return ⟨← number r "n", ← number r "e"⟩

/-- A private key: in the second form when the request has the primes, with the triplets of the others in `others`, and in the
first otherwise (RFC 8017, 3.2). -/
def rsaPrivateKey (r : Json) : Except String Rsa.PrivateKey := do
  if (r.field? "p").isNone then return .exponent (← number r "n") (← number r "d")
  let others ← (← r.getD "others" Json.arr? []).mapM fun o => return (← number o "r", ← number o "d", ← number o "t")
  return .crt (← number r "p") (← number r "q") (← number r "dp") (← number r "dq") (← number r "qi") others

/-- The key of two primes and e: n, d, and what the second form has besides the primes (RFC 8017, 3.1 and 3.2). -/
def rsaKey (r : Json) : Answer := do
  match Rsa.ofPrimes (← number r "p") (← number r "q") (← number r "e") with
  | some (k, d, .crt _ _ dP dQ qInv _) =>
    return .obj [("n", ofNumber k.n), ("d", ofNumber d), ("dp", ofNumber dP), ("dq", ofNumber dQ), ("qi", ofNumber qInv)]
  | _ => return failed "no key"

/-- A hash function by its name, those that signatures take included. -/
def hashNamed (name : String) : Except String Hash := signatureHash (.obj [("hash", .str name)])

/-- The mask generation function of a request: MGF1 with `mgf hash`, or SHAKE128 or SHAKE256 itself. -/
def mgfOf (r : Json) : Except String Rsa.Mgf := do
  match ← string r "mgf" with
  | "MGF1" => return .mgf1 (← hashNamed (← string r "mgf hash"))
  | "SHAKE128" => return .shake128
  | "SHAKE256" => return .shake256
  | other => throw s!"no mask generation function `{other}`"

/-- The hash functions of DigestInfo, by name (RFC 8017, 9.2). -/
def digestAlgorithms : List (String × Rsa.DigestAlgorithm) := [
  ("MD5", .md5), ("SHA-1", .sha1), ("SHA-224", .sha224), ("SHA-256", .sha256), ("SHA-384", .sha384), ("SHA-512", .sha512),
  ("SHA-512/224", .sha512_224), ("SHA-512/256", .sha512_256), ("SHA3-224", .sha3_224), ("SHA3-256", .sha3_256),
  ("SHA3-384", .sha3_384), ("SHA3-512", .sha3_512), ("RIPEMD-160", .ripemd160), ("SM3", .sm3), ("MD5-SHA-1", .md5Sha1)]

def digestAlgorithmOf (r : Json) : Except String Rsa.DigestAlgorithm := do
  let name ← string r "hash"
  match digestAlgorithms.find? (·.1 == name) with
  | some (_, a) => return a
  | none => throw s!"no hash function `{name}` for DigestInfo"

def rsaOaepDecrypt (r : Json) : Answer := do
  let out := Rsa.oaepDecrypt (← rsaPrivateKey r) (← hashNamed (← string r "hash")) (← mgfOf r) (← bytes r "ciphertext")
    (← bytes r "label")
  return value? "message" out "decryption error"

def rsaOaepEncrypt (r : Json) : Answer := do
  let out := Rsa.oaepEncrypt (← rsaPublicKey r) (← hashNamed (← string r "hash")) (← mgfOf r) (← bytes r "message")
    (← bytes r "label") (← bytes r "seed")
  return value? "ciphertext" out "message too long"

def rsaPkcs1Decrypt (r : Json) : Answer := do
  return value? "message" (Rsa.pkcs1Decrypt (← rsaPrivateKey r) (← bytes r "ciphertext")) "decryption error"

def rsaPkcs1Sign (r : Json) : Answer := do
  return value? "signature" (Rsa.pkcs1Sign (← rsaPrivateKey r) (← digestAlgorithmOf r) (← bytes r "message")) "no signature"

/-- By the steps of RFC 8017, 8.2.2, or with `takes absent parameters` by the rule of RFC 5246, 4.7. -/
def rsaPkcs1Verify (r : Json) : Answer := do
  let takesAbsent := ((r.field? "takes absent parameters").bind Json.bool?).getD false
  return .obj [("valid", .bool (Rsa.pkcs1Verify (← rsaPublicKey r) (← digestAlgorithmOf r) (← bytes r "message")
    (← bytes r "signature") takesAbsent))]

/-- RSAES-PKCS1-v1_5 with an implicit rejection, which needs the private exponent besides the primes, or `d` alone. -/
def rsaPkcs1DecryptImplicitly (r : Json) : Answer := do
  let (key, d) ← if (r.field? "pkcs8").isSome then
      match (Pkix.privateKeyInfoOf (← bytes r "pkcs8")).bind fun own => (own.key?).getD (.error ⟨"RFC 8017", "no key that is known"⟩) with
      | .ok (.rsa _ _ d key) => pure (key, d)
      | _ => return failed "no key of RSA"
    else pure (← rsaPrivateKey r, ← number r "d")
  return value? "message" (Rsa.pkcs1DecryptImplicitly key d (← bytes r "ciphertext") (flag r "takes short")) "decryption error"

/-- The octets of the pseudorandom function of implicit rejection, and with `k` the length that they stand for. -/
def rsaRejectionOctets (r : Json) : Answer := do
  match Rsa.irprf (← bytes r "key") (← bytes r "label") (← nat r "length") with
  | none => return failed "an error of IRPRF"
  | some out => return .obj (("octets", .ofHex out) :: match nat? r "k" with
    | some k => [("message length", .num (Rsa.rejectionLength k out))]
    | none => [])

/-- The secret value of RSASVE: with `draws` a new one and its ciphertext, and else the one of a ciphertext. -/
def rsaSecretValue (r : Json) : Answer := do
  if (r.field? "draws").isNone then return value? "secret" (Rsa.recoverValue (← rsaPrivateKey r) (← bytes r "ciphertext")) "decryption error"
  let draws ← (← r.getD "draws" Json.arr? []).mapM fun own => match own.hex? with
    | some bytes => .ok (toNatBE bytes)
    | none => .error "no number"
  match Rsa.secretValue (← rsaPublicKey r) draws with
  | some ((z, c), _) => return .obj [("secret", .ofHex z), ("ciphertext", .ofHex c)]
  | none => return failed "no more numbers of the generator"

/-- The operations without a padding: the private one with `decrypt`, and with `strict` the one of SP 800-56B, 7.1. -/
def rsaRaw (r : Json) : Answer := do
  let block ← bytes r "block"
  if flag r "strict" then
    let out ← if flag r "decrypt" then pure (Rsa.strictDp (← rsaPrivateKey r) (toNatBE block)) else pure (Rsa.strictEp (← rsaPublicKey r) (toNatBE block))
    return value? "block" (out.map (ofNatBE block.size)) "out of range"
  let out ← if flag r "decrypt" then pure (Rsa.rawDecrypt (← rsaPrivateKey r) block) else pure (Rsa.rawEncrypt (← rsaPublicKey r) block)
  return value? "block" out "no block for this key"

def x931HashOf (r : Json) : Except String (Hash × UInt8) := do
  let name ← string r "hash"
  match Rsa.x931Trailers.lookup name with
  | some own => return own
  | none => throw s!"no trailer for `{name}`"

def rsaX931Sign (r : Json) : Answer := do
  let (h, trailer) ← x931HashOf r
  return value? "signature" (Rsa.x931Sign (← rsaPrivateKey r) h trailer (← bytes r "message")) "no signature"

def rsaX931Verify (r : Json) : Answer := do
  let (h, trailer) ← x931HashOf r
  return .obj [("valid", .bool (Rsa.x931Verify (← rsaPublicKey r) h trailer (← bytes r "message") (← bytes r "signature")))]

def ofMoreRsa : List (String × (Json → Answer)) := [("rsa pkcs1 decrypt implicitly", rsaPkcs1DecryptImplicitly), ("rsa rejection octets", rsaRejectionOctets), ("rsa secret value", rsaSecretValue), ("rsa raw", rsaRaw),
  ("rsa x931 sign", rsaX931Sign), ("rsa x931 verify", rsaX931Verify)]

def rsaPssSign (r : Json) : Answer := do
  let out := Rsa.pssSign (← rsaPrivateKey r) (← hashNamed (← string r "hash")) (← mgfOf r) (← bytes r "message")
    (← bytes r "salt")
  return value? "signature" out "encoding error"

def rsaPssVerify (r : Json) : Answer := do
  return .obj [("valid", .bool (Rsa.pssVerify (← rsaPublicKey r) (← hashNamed (← string r "hash")) (← mgfOf r)
    (← bytes r "message") (← bytes r "signature") (← nat r "salt length")))]

end Crypto.Run
