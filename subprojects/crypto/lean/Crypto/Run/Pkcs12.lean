import Crypto.Pkcs12.File
import Crypto.Run.AllCurves
import Crypto.Run.Certificates

/-!
# Files of PKCS #12, asked by a request

Opening one, making one, and the derivation of keys by itself. A key is its PKCS #8 by DER, and an identifier of an algorithm its AlgorithmIdentifier by DER.
-/

namespace Crypto.Run

open Protocol (Json)
open Request
open Crypto.Pkix
open Crypto.Pkcs12 (Pfx Password Openers Held Bag Integrity Privacy)

private def optionalBytes (r : Json) (name : String) : Except String (Option ByteArray) := if (r.field? name).isSome then some <$> bytes r name else return none

private def objects (r : Json) (name : String) : List Json := ((r.field? name).bind Json.arr?).getD []

private def orFault {α : Type} (own : Asn1.Result α) (then_ : α → Answer) : Answer := match own with
  | .ok own => then_ own
  | .error why => return fault why

/-- The password of a request, or none at all. -/
private def passwordIn (r : Json) : Password := ((r.field? "password").bind Json.str?).elim .none .of

/-- What else a program takes for the code: MD5 and SHA-3, as OpenSSL does. -/
private def moreHashes (r : Json) : List Rsa.DigestAlgorithm := if flag r "more hashes" then digests else []

private def named (attributes : List Pkcs12.Attribute) : List (String × Json) :=
  let name := match Pkcs12.friendlyNameIn attributes with | .ok (some own) => Json.str own | .ok none => .null | .error why => .str why.rule
  let id := match Pkcs12.localKeyIdIn attributes with | .ok (some own) => Json.ofHex own | .ok none => .null | .error why => .str why.rule
  [("name", name), ("id", id)]

/-- What is in a file: its keys and certificates with their names, in their order, the key that Node would take with its certificate, and what comes of a signature over it. -/
def openPkcs12 (r : Json) : Answer := do
  let password := passwordIn r
  let more := moreHashes r
  let keys := (objects r "readers").filterMap fun one => do
    let certificate ← (← (one.field? "certificate").bind Json.hex?) |> fun own => (Pkix.Certificate.read own).toOption
    let key ← (← (one.field? "key").bind Json.hex?) |> fun own => (privateKeyOfInfo own).toOption
    return (certificate, key)
  let reader : Cms.Reader := { keys }
  let trusted := (objects r "trusted").filterMap Json.hex?
  let whole ← bytes r "file"
  orFault (Pfx.read whole) fun file => do
    let signatures : Json := match file.signatures with
      | .error _ => .null
      | .ok all => .arr (all.map fun one => .obj [("valid", .bool one.result.toOption.isSome), ("certificate", one.certificate.elim .null fun own => .ofHex own.encoded)])
    let contents := if flag r "without code" then do
        let openers : Openers := { passwords := [password], reader }
        Pkcs12.contentsOf (← file.bags openers) openers
      else Pkcs12.openFile whole (Password.formsOf ((r.field? "password").bind Json.str?)) reader (fun own => trusted.contains own.encoded) (flag r "unprotected") more
    orFault contents fun own => do
      let shownKey (key : PrivateKey) : Json := match key.toDer with | .ok own => .ofHex own | .error why => .str why.rule
      let (pair, others) := own.pair
      return .obj [
        ("keys", .arr (own.keys.map fun (key, attributes) => .obj (("key", shownKey key) :: named attributes))),
        ("certificates", .arr (own.certificates.map fun (one, attributes) => .obj (("certificate", Json.ofHex one.encoded) :: named attributes))), ("lists", .num own.lists.length),
        ("unknown", .arr (own.unknown.map fun one => .str (".".intercalate (one.map toString)))),
        ("key", pair.elim .null fun (key, _) => shownKey key), ("certificate", (pair.bind (·.2)).elim .null fun own => .ofHex own.encoded), ("others", .arr (others.map fun one => Json.ofHex one.encoded)),
        ("signatures", signatures), ("code", .bool file.mac.isSome), ("counts", if flag r "counts" then .arr ([own.keys.length, own.certificates.length, others.length].map fun (n : Nat) => .num n) else .null)]

/-- A bag of a request: a key, under the password with `by`, a certificate, a list, a secret, or other bags. -/
private def bagIn (password : Password) : (fuel : Nat) → Json → Except String Bag
  | 0, _ => throw "the bags nest too deep"
  | fuel + 1, r => do
    let failing {α : Type} (own : Asn1.Result α) : Except String α := own.mapError (·.what)
    let held : Held ← match r.field? "key", r.field? "certificate", r.field? "crl", r.field? "secret", r.field? "sdsi" with
      | some _, _, _, _, _ => do
        let info ← bytes r "key"
        match ← optionalBytes r "by" with
        | none => pure (.key info)
        | some by_ => failing (do Pkcs12.shroud (← privateKeyOfInfo info) (← Pkcs12.encryptionOf (← AlgorithmIdentifier.read by_)) password)
      | _, some _, _, _, _ => do pure (.certificate (← bytes r "certificate"))
      | _, _, some _, _, _ => do pure (.crl (← bytes r "crl"))
      | _, _, _, some _, _ => do pure (.secret [1, 2, 3] (← bytes r "secret"))
      | _, _, _, _, some own => pure (.sdsi (own.str?.getD ""))
      | _, _, _, _, _ => do pure (.contents (← (objects r "bags").mapM (bagIn password fuel)))
    let name ← ((r.field? "name").bind Json.str?).toList.mapM fun own => failing (Pkcs12.friendlyName own)
    let id ← (← optionalBytes r "id").toList.mapM fun own => failing (Pkcs12.localKeyId own)
    return (held, name ++ id)

/-- A file with `parts` of bags, each open, under the password by the algorithm `by`, or for a reader, `to`, with a cipher, a key and a drawn string; and with a code by `algorithm`, `salt` and `iterations`, or a signature by `signer`. -/
def makePkcs12 (r : Json) : Answer := do
  let password := passwordIn r
  let algorithmOf (r : Json) (name : String) : Except String AlgorithmIdentifier := do (AlgorithmIdentifier.read (← bytes r name)).mapError (·.what)
  let parts ← (objects r "parts").mapM fun one => do
    let bags ← (objects one "bags").mapM (bagIn password 20)
    let privacy : Privacy ← match one.field? "by", one.field? "to" with
      | some _, none => do pure (.password (← (Pkcs12.encryptionOf (← algorithmOf one "by")).mapError (·.what)))
      | some _, some _ => do
        let to ← (Pkix.Certificate.read (← bytes one "to")).mapError (·.what)
        let some (.ok key) := publicKeyOf to.key | throw "no key for an envelope"
        pure (.publicKey (← (Cms.contentCipherOf (← algorithmOf one "by")).mapError (·.what)) (← bytes one "key") [.transport (.issuerAndSerial to.issuer to.serial) key .pkcs1 (← bytes one "random")])
      | none, _ => pure .open_
    return (bags, privacy)
  let integrity : Integrity ← match r.field? "signer" with
    | some signer => do
      let certificate ← (Pkix.Certificate.read (← bytes signer "certificate")).mapError (·.what)
      let key ← (privateKeyOfInfo (← bytes signer "key")).mapError (·.what)
      pure (.signed [{ identifier := .issuerAndSerial certificate.issuer certificate.serial, key, digestAlgorithm := ← algorithmOf signer "digest", signatureAlgorithm := ← algorithmOf signer "algorithm" }] [certificate])
    | none => do pure (.mac (← algorithmOf r "algorithm") (← bytes r "salt") (← nat r "iterations"))
  orFault (Pkcs12.make parts integrity password >>= (·.write)) fun own => return .obj [("file", .ofHex own)]

/-- So many octets for a purpose (RFC 7292, B.2), from a password as the procedure has it. -/
def derivePkcs12 (r : Json) : Answer := do
  return value? "key" (Pkcs12.derive (← signatureHash r) (← nat r "id").toUInt8 (← bytes r "password") (← bytes r "salt") (← nat r "iterations") (← nat r "size")) "the procedure has no output for these inputs"

/-- Whether two strings are the same for pkcs9CaseIgnoreMatch (RFC 2985, 6.1), each by its encoding. -/
def matchPkcs9 (r : Json) : Answer := do
  return .obj [("matches", .bool (Pkcs12.caseIgnoreMatches ⟨[], ← bytes r "a"⟩ ⟨[], ← bytes r "b"⟩))]

/-- What can be asked about such files. -/
def ofPkcs12 : List (String × (Json → Answer)) := [("pkcs12 open", openPkcs12), ("pkcs12 make", makePkcs12), ("pkcs12 derive", derivePkcs12), ("pkcs9 match", matchPkcs9)]

end Crypto.Run
