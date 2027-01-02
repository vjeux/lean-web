import Crypto.Cipher.Ecb
import Crypto.Cms.Enveloped
import Crypto.Pkix.Formats
import Crypto.Run.Certificates

/-!
# Messages of CMS, asked by a request

Reading one, checking its signatures, opening it, and making one, with every value that is drawn as an argument. A key is its PKCS #8 by DER, and an identifier of an algorithm its AlgorithmIdentifier by DER.
-/

namespace Crypto.Run

open Protocol (Json)
open Request
open Crypto.Pkix
open Crypto.Cms (Message SignedData SignerInfo Identifier Reader Opened ContentCipher KeyWrap To Recipient Material Signer)

private def dottedOf (own : List Nat) : Json := .str (".".intercalate (own.map toString))

private def optionalBytes (r : Json) (name : String) : Except String (Option ByteArray) := if (r.field? name).isSome then some <$> bytes r name else return none

/-- Objects in a list that need not be there. -/
private def objects (r : Json) (name : String) : List Json := ((r.field? name).bind Json.arr?).getD []

private def algorithmIn (r : Json) (name : String) : Except String AlgorithmIdentifier := do
  match AlgorithmIdentifier.read (← bytes r name) with
  | .ok own => return own
  | .error why => throw s!"`{name}` is no AlgorithmIdentifier: {why.what}"

private def privateIn (r : Json) (name : String) : Except String PrivateKey := do
  match privateKeyOfInfo (← bytes r name) with
  | .ok own => return own
  | .error why => throw s!"`{name}` is no private key: {why.what}"

private def certificateIn (r : Json) (name : String) : Except String Pkix.Certificate := do
  match Pkix.Certificate.read (← bytes r name) with
  | .ok own => return own
  | .error why => throw s!"`{name}` is no certificate: {why.what}"

private def octetStrings (r : Json) (name : String) : Except String (List ByteArray) := match (r.field? name).bind Json.arr? with
  | none => .ok []
  | some all => match all.mapM Json.hex? with
    | some all => .ok all
    | none => .error s!"`{name}` has to be strings of octets"

private def shownIdentifier : Identifier → Json
  | .issuerAndSerial _ serial => .obj [("serial", .str (toString serial))]
  | .subjectKey own => .obj [("key", .ofHex own)]

private def shownAttributes (own : Option (List Cms.Attribute)) : Json := match own with
  | none => .null
  | some all => .arr (all.map fun one => .obj [("type", dottedOf one.type), ("values", .arr (one.values.map Json.ofHex))])

private def shownAlgorithm (own : AlgorithmIdentifier) : Json := dottedOf own.algorithm

private def kindOf : Recipient → String
  | .transport .. => "transport"
  | .agreement .. => "agreement"
  | .symmetric .. => "symmetric"
  | .password .. => "password"
  | .other .. => "other"
  | .unknown => "unknown"

/-- What a message has (RFC 5652, 3 to 9), what is wrong with its versions, and whether it is written back as what it says. -/
def cmsRead (r : Json) : Answer := do
  match Message.read (← bytes r "message") with
  | .error why => return fault why
  | .ok own =>
    let again := (own.write.toOption.bind fun written => (Message.read written).toOption.bind fun own => own.write.toOption.map (· == written)).getD false
    let common := [("wrong", Json.arr (own.wrongVersions.map fun one => .str s!"{one.rule}: {one.what}")), ("again", .bool again), ("same", .bool (own.write.toOption == some (← bytes r "message")))]
    return .obj <| common ++ match own with
      | .data own => [("type", Json.str "data"), ("content", .ofHex own)]
      | .signed own => [("type", .str "signed"), ("version", .num own.version), ("content type", dottedOf own.content.type), ("content", own.content.content.elim .null Json.ofHex), ("element", own.content.element.elim .null fun (tag, _) => .num tag.number), ("certificates", .num (own.material.certificates.getD []).length),
          ("lists", .num (own.material.lists.getD []).length), ("digests", .arr (own.digestAlgorithms.map shownAlgorithm)),
          ("signers", .arr (own.signers.map fun one => .obj [("version", .num one.version), ("signer", shownIdentifier one.signer), ("digest", shownAlgorithm one.digestAlgorithm), ("algorithm", shownAlgorithm one.signatureAlgorithm), ("signed", shownAttributes one.signedAttributes),
            ("unsigned", shownAttributes one.unsignedAttributes)]))]
      | .enveloped own => [("type", .str "enveloped"), ("version", .num own.version), ("content type", dottedOf own.encrypted.type), ("cipher", shownAlgorithm own.encrypted.algorithm), ("recipients", .arr (own.recipients.map fun one => .str (kindOf one))),
          ("unprotected", shownAttributes own.unprotectedAttributes)]
      | .digested own => [("type", .str "digested"), ("version", .num own.version), ("content type", dottedOf own.content.type), ("digest", .ofHex own.digest)]
      | .encrypted own => [("type", .str "encrypted"), ("version", .num own.version), ("content type", dottedOf own.encrypted.type), ("cipher", shownAlgorithm own.encrypted.algorithm), ("unprotected", shownAttributes own.unprotectedAttributes)]
      | .authenticated own => [("type", .str "authenticated"), ("version", .num own.version), ("content type", dottedOf own.content.type), ("code", shownAlgorithm own.macAlgorithm), ("recipients", .arr (own.recipients.map fun one => .str (kindOf one))),
          ("authenticated", shownAttributes own.authenticatedAttributes)]
      | .other type own => [("type", dottedOf type), ("content", .ofHex own)]

/-- Each signature of a message, with the signer's certificate, whether it is right and the signatures on it (RFC 5652, 5.6 and 11.4). -/
def cmsVerify (r : Json) : Answer := do
  let others := (← octetStrings r "certificates").filterMap fun one => (Pkix.Certificate.read one).toOption
  match Message.read (← bytes r "message") with
  | .error why => return fault why
  | .ok (.signed own) =>
    match own.verify (← optionalBytes r "content") others with
    | .error why => return fault why
    | .ok all =>
      let certificates := ((own.material.x509).toOption.getD []) ++ others
      let shown (one : Cms.Verified) : Json :=
        let on := match one.signer.countersignatures with
          | .error why => [fault why]
          | .ok counters => counters.map fun counter =>
            let checked : Asn1.Result Unit := do
              let some certificate := counter.certificateIn certificates | throw ⟨"RFC 5652, 5.6", "nobody has the signer's certificate"⟩
              counter.countersigns one.signer (← Cms.keyOf certificate certificates)
            .obj [("valid", .bool checked.toOption.isSome)]
        .obj ([("signer", shownIdentifier one.signer.signer), ("valid", .bool one.result.toOption.isSome), ("time", ((one.signer.signedAttributes.bind fun all => (Cms.signingTimeIn all).toOption.join)).elim .null (.num ·))] ++
          (match one.result with | .error why => [("why", Json.str s!"{why.rule}: {why.what}")] | .ok _ => []) ++ (if on.isEmpty then [] else [("countersignatures", .arr on)]))
      -- Whoever asks for some members of each signature gets them alone.
      let only := (objects r "only").filterMap Json.str?
      let some (own : Json) : Json := match own with
        | .obj members => if only.isEmpty then own else .obj (members.filter fun (name, _) => only.contains name)
        | own => own
      return .obj [("signatures", .arr (all.map (some <| shown ·))), ("degenerate", .bool own.isDegenerate)]
  | .ok _ => return failed "the message isn't signed"

private def readerOf (r : Json) : Except String Reader := do
  let keys ← (objects r "keys").mapM fun one => do return (← certificateIn one "certificate", ← privateIn one "key")
  let symmetric ← (objects r "symmetric").mapM fun one => do return (← bytes one "name", ← bytes one "key")
  return { keys, symmetric, passwords := ← octetStrings r "passwords", others := (← octetStrings r "others").filterMap fun one => (Pkix.Certificate.read one).toOption, checksUse := !flag r "any use" }

private def shownOpened : Opened → Json
  | .content type own => .obj [("type", dottedOf type), ("content", .ofHex own)]
  | .notForReader => failed "nothing for this reader"
  | .fault why => fault why

/-- What a message says to a reader: an envelope or authenticated data by the reader's keys, encrypted data by the key of its content, and a digested content (RFC 5652, 6 to 9). -/
def cmsOpen (r : Json) : Answer := do
  let content ← optionalBytes r "content"
  let plain (type : List Nat) (own : Asn1.Result ByteArray) : Json := match own with
    | .ok own => .obj [("type", dottedOf type), ("content", .ofHex own)]
    | .error why => fault why
  match Message.read (← bytes r "message") with
  | .error why => return fault why
  | .ok (.enveloped own) => return shownOpened (own.open (← readerOf r) content)
  | .ok (.authenticated own) => return shownOpened (own.open (← readerOf r) content)
  | .ok (.encrypted own) => return plain own.encrypted.type (own.decrypt (← bytes r "key") content)
  | .ok (.digested own) => return plain own.content.type (own.verify content)
  | .ok _ => return failed "the message has nothing to open"

private def writtenMessage (own : Asn1.Result Message) : Json := match own.bind (·.write) with
  | .ok own => .obj [("message", .ofHex own)]
  | .error why => fault why

private def identifierFor (r : Json) (certificate : Pkix.Certificate) : Except String Identifier :=
  if flag r "by key" then match certificate.subjectKeyIdentifier with
    | some own => .ok (.subjectKey own)
    | none => .error "the certificate has no identifier of its key"
  else .ok (.issuerAndSerial certificate.issuer certificate.serial)

private def typeIn (r : Json) : List Nat := (r.field? "type").bind identifier? |>.getD Cms.idData

private def signerOf (r : Json) : Except String Signer := do
  let attributes ← (objects r "attributes").mapM fun one => do
    let some type := (one.field? "type").bind identifier? | throw "an attribute has an object identifier"
    return ({ type, values := ← octetStrings one "values" } : Cms.Attribute)
  let (digestAlgorithm, signatureAlgorithm) := (← algorithmIn r "digest", ← algorithmIn r "algorithm")
  -- A copy of both algorithms among what is signed (RFC 6211).
  let copy ← if !flag r "protected" then pure [] else match ({ digest := digestAlgorithm, signature := some signatureAlgorithm } : Cms.AlgorithmProtection).attribute with
    | .ok own => pure [own]
    | .error why => throw why.what
  return { identifier := ← identifierFor r (← certificateIn r "certificate"), key := ← privateIn r "key", digestAlgorithm, signatureAlgorithm
           attributes := if flag r "bare" then none else some (attributes ++ copy), random := (← optionalBytes r "random").getD .empty }

private def materialIn (r : Json) : Except String Material := do
  let certificates ← octetStrings r "certificates"
  let lists ← octetStrings r "lists"
  return { certificates := if certificates.isEmpty then none else some (certificates.map fun one => (.certificate, one)), lists := if lists.isEmpty then none else some (lists.map fun one => (true, one)) }

/-- Signed data, by some signers with their certificates, and with a signature on each where somebody countersigns (RFC 5652, 5 and 11.4). -/
def cmsSign (r : Json) : Answer := do
  let signers ← (objects r "signers").mapM signerOf
  let content ← bytes r "content"
  -- A content that is an element of DER, as PKCS #7 has it.
  let (content, element) ← if flag r "element" then match Cms.elementOf content with
      | .ok (content, element) => pure (content, some element)
      | .error why => return fault why
    else pure (content, none)
  let made ← match SignedData.make content signers (typeIn r) (flag r "external") (← materialIn r) element with
    | .error why => return fault why
    | .ok own => pure own
  let counter ← ((r.field? "countersigner").mapM signerOf : Except String _)
  return writtenMessage do
    let signers ← made.signers.mapM fun one => match counter with
      | none => .ok one
      | some counter => one.countersigned counter
    return .signed { made with signers }

private def toOf (r : Json) : Except String To := do
  let random := (← optionalBytes r "random").getD .empty
  let cipher : Except String ContentCipher := do match Cms.contentCipherOf (← algorithmIn r "cipher") with
    | .ok own => return own
    | .error why => throw why.what
  let wrap : Except String KeyWrap := do match Cms.keyWrapOf (← algorithmIn r "wrap") with
    | .ok own => return own
    | .error why => throw why.what
  let keyIn (one : Pkix.Certificate) : Except String PublicKey := match publicKeyOf one.key with
    | some (.ok own) => .ok own
    | _ => .error "the certificate has no key that is here"
  match ← string r "by" with
  | "transport" => do
    let certificate ← certificateIn r "certificate"
    let .ok transport := Cms.transportOf (← algorithmIn r "algorithm") | throw "no key transport"
    return .transport (← identifierFor r certificate) (← keyIn certificate) transport random
  | "agreement" => do
    let certificate ← certificateIn r "certificate"
    let sender ← ((r.field? "sender certificate").mapM fun _ => do identifierFor .null (← certificateIn r "sender certificate") : Except String _)
    return .agreement (← privateIn r "sender") sender (← optionalBytes r "ukm") (← wrap) [(← identifierFor r certificate, ← keyIn certificate, random)]
  | "symmetric" => return .symmetric (← bytes r "name") (← bytes r "key") (← wrap) random
  | "password" => do
    let derivation ← ((r.field? "derivation").mapM fun _ => do match Cms.derivationOf (← algorithmIn r "derivation") with
      | .ok own => return own
      | .error why => throw why.what : Except String _)
    return .password (← bytes r "password") derivation (← cipher) random
  | other => throw s!"no way to a reader is called `{other}`"

/-- An envelope, encrypted data or authenticated data with a key that the request gives (RFC 5652, 6, 8 and 9), or digested data (7). -/
def cmsMake (r : Json) : Answer := do
  let (content, type) := (← bytes r "content", typeIn r)
  let to ← (objects r "to").mapM toOf
  match ← string r "as" with
  | "enveloped" => match Cms.contentCipherOf (← algorithmIn r "cipher") with
    | .ok cipher => let key ← bytes r "key"; return writtenMessage (.enveloped <$> Cms.EnvelopedData.make content key cipher to type)
    | .error why => return fault why
  | "encrypted" => match Cms.contentCipherOf (← algorithmIn r "cipher") with
    | .ok cipher => let key ← bytes r "key"; return writtenMessage (.encrypted <$> Cms.EncryptedData.make content key cipher type)
    | .error why => return fault why
  | "digested" => let digest ← algorithmIn r "digest"; return writtenMessage (.digested <$> Cms.DigestedData.make content digest type)
  | "authenticated" =>
    let (key, code) := (← bytes r "key", ← if (r.field? "code").isSome then algorithmIn r "code" else pure Cms.usualCode)
    let attributes ← ((r.field? "digest").mapM fun _ => do return (← algorithmIn r "digest", ([] : List Cms.Attribute)) : Except String _)
    return writtenMessage (.authenticated <$> Cms.AuthenticatedData.make content key code to attributes type)
  | "data" => return writtenMessage (.ok (.data content))
  | "certificates" => let material ← materialIn r; return writtenMessage (.ok (.signed (SignedData.ofMaterial material)))
  | other => throw s!"no message is called `{other}`"

/-- Keys under keys (RFC 3217, 4; RFC 3211, 2.3), and a key from a common secret (RFC 2631, 2.1), each by itself. -/
def cmsKey (r : Json) : Answer := do
  match ← string r "ask" with
  | "wrap" => match Cms.keyWrapOf (← algorithmIn r "wrap") with
    | .ok own => return value? "wrapped" (own.wrap (← bytes r "key") (← bytes r "text") ((← optionalBytes r "random").getD .empty)) "the key isn't wrapped"
    | .error why => return fault why
  | "unwrap" => match Cms.keyWrapOf (← algorithmIn r "wrap") with
    | .ok own => return value? "text" (own.unwrap (← bytes r "key") (← bytes r "text")) "the key isn't unwrapped"
    | .error why => return fault why
  | "derive" =>
    let some wrap := (r.field? "wrap").bind identifier? | throw "`wrap` is an object identifier"
    let (secret, party, size) := (← bytes r "secret", ← optionalBytes r "party", ← nat r "size")
    let inputs := (List.range ((size + 19) / 20)).mapM fun i => (secret ++ ·) <$> Cms.otherInfo wrap (i + 1) party size
    match Cms.keyMaterial secret wrap party size with
    | .ok own => return .obj [("key", .ofHex own), ("inputs", .arr ((inputs.toOption.getD []).map Json.ofHex))]
    | .error why => return fault why
  | "cipher" => match Cms.contentCipherOf (← algorithmIn r "cipher") with
    | .ok own =>
      let again := (own.identifier.toOption.bind fun id => (writeAlgorithm id).toOption) == some (← bytes r "cipher")
      let (key, text) := (← bytes r "key", ← bytes r "text")
      return .obj [("text", ((if flag r "decrypt" then own.decrypt else own.encrypt) key text).elim .null Json.ofHex), ("again", .bool again)]
    | .error why => return fault why
  | other => throw s!"nothing called `{other}` to ask of keys"

/-- RC2 on a block, and the numbers by which its parameters say how many bits of a key count (RFC 2268, 2 to 6). -/
def rc2 (r : Json) : Answer := do
  if let some version := nat? r "version" then return .obj [("bits", (Rc2.bitsOfVersion version).elim .null (.num ·))]
  let (key, text) := (← bytes r "key", ← bytes r "text")
  let some cipher := Rc2.withKey key ((nat? r "bits").getD (8 * key.size)) | return failed "no key of RC2"
  return value? "text" (if flag r "decrypt" then Ecb.decrypt cipher text else Ecb.encrypt cipher text) "not whole blocks"

def ofMessages : List (String × (Json → Answer)) :=
  [("cms read", cmsRead), ("cms verify", cmsVerify), ("cms open", cmsOpen), ("cms sign", cmsSign), ("cms make", cmsMake), ("cms key", cmsKey), ("rc2", rc2)]

end Crypto.Run
