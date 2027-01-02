import Crypto.Cms.AlgorithmProtection
import Crypto.Cms.Algorithms
import Crypto.Cms.Message
import Crypto.Pkix.Path

/-!
# Signed, digested and bare messages

What a signature of CMS is over, and whether it is right (RFC 5652, 5.4 to 5.6), with the attributes that go with it (5.3 and 11), signatures on signatures (11.4), and how one is made; and messages that are only digested (7). Whether the certificate of a signer is valid is asked
in `Crypto.Pkix.Path`: "The selection and validation of the signer's public key MAY be based on certification path validation […], but is beyond the scope of this document" (5.6).
-/

namespace Crypto.Cms

open Crypto.Asn1 Crypto.Ber Crypto.Pkix

/-! ## Algorithms -/

/-- The signature's algorithm beside its hash function. `rsaEncryption` says RSA with PKCS #1's padding "regardless of the message digest algorithm employed" (RFC 3370, 3.2), and a key's own identifier for DSA and ECDSA is taken for the signature's in the same way. All others are as in
certificates (RFC 3370, 3.1 and 3.2; RFC 4056 for RSASSA-PSS), and the hash function that they name has to be the one that the signer names. -/
def signatureOf (own digest : AlgorithmIdentifier) : Result SignatureAlgorithm := do
  let hash ← messageDigestOf digest
  -- The digest of the empty string tells every two hash functions apart that are here.
  let same (one : Hash) : Result Unit := if one.digest .empty = hash.hash.digest .empty then return else throw ⟨"RFC 5652, 5.3", "the signature has another hash function than the signer names"⟩
  if own.algorithm = rsaEncryption then
    if own.parameters.any (· != nullParameters) then throw ⟨"RFC 3370, 3.2", "the parameters have to be NULL"⟩
    -- [RFC 3370: 3.2/12]
    return .pkcs1 hash
  if own.algorithm = idDsa && own.parameters.isNone then return .dsa hash.hash
  if own.algorithm = idEcPublicKey then return .ecdsa hash.hash
  match signatureAlgorithmOf own with
  -- [RFC 5652: 5.1/36]
  | none => lacks "signature" own.algorithm
  | some algorithm => do
    let algorithm ← algorithm
    match algorithm with
    -- [RFC 3370: 3.2/12]
    | .pkcs1 of => same of.hash
    | .pss of => same of.hash.hash
    | .dsa of | .ecdsa of => same of
    | _ => pure ()
    return algorithm

/-- The same for whoever makes a signature, who has less freedom than a reader. RSA's identifiers come also without parameters, as RFC 4055, 5 asks for those that name a hash function, and a writer doesn't leave them out: for all of them "the AlgorithmIdentifier parameters field MUST be NULL" (RFC 3370, 3.2). And some messages have the identifier of a key of DSA or of a curve there, with any hash function, where a signature has one of its own, which says with which one it is: "DSA MUST be used with the SHA-1 message digest algorithm" (RFC 3370, 3.1), to which RFC 5758, 3.1 adds two. -/
def signatureToWrite (own digest : AlgorithmIdentifier) : Result SignatureAlgorithm := do
  let _ ← digestToWrite digest
  -- [RFC 3370: 3.1/2]
  if own.algorithm = idDsa || own.algorithm = idEcPublicKey then throw ⟨if own.algorithm = idDsa then "RFC 3370, 3.1" else "RFC 5480, 2.1", "this is the identifier of a key, and a signature has another one"⟩
  -- [RFC 3370: 3.2/17]
  if own.parameters.isNone && (own.algorithm = rsaEncryption || (pkcs1Algorithms.lookup own.algorithm).isSome) then throw ⟨"RFC 3370, 3.2", "the parameters have to be NULL"⟩
  if let some own := signatureAlgorithmToWrite own then discard own
  signatureOf own digest

/-! ## Verification -/

/-- What is digested for a signature: the content by itself, "[o]nly the octets comprising the value of the eContent OCTET STRING", or, where attributes are signed, "the complete DER encoding of the SignedAttrs value" (RFC 5652, 5.4). [RFC 5652: 5.4/5] -/
def SignerInfo.signedOctets (own : SignerInfo) (content : ByteArray) : Result ByteArray := match own.signedAttributes with
  -- [RFC 5652: 5.3/23; 5.4/1 to 4, 6, 13]
  | none => return content
  -- [RFC 5652: 5/8; 5.3/23; 5.4/1, 10]
  | some all => attributesEncoded all

/-- Whether an attribute stands where it may among the signed and the unsigned ones of a signature (`misplacedIn`; RFC 5652, 11.1 to 11.4; RFC 6211, 2). -/
def misplaced (signed unsigned : List Attribute) : Option Fault := (misplacedIn .unsigned unsigned).orElse fun _ => misplacedIn .signed signed

/-- What the attributes of a signature have to be (RFC 5652, 5.3, 5.6 and 11): signed ones, with the content type and the digest, where the content is no plain data; the type that the message has; and "the message digest value calculated by the recipient MUST be the same as the value of the
messageDigest attribute". A countersignature is over a signature, has no content type, and a digest "if it contains any other attributes" (11.4). [EN 319 122-1: 5.1.1/5, 6; 5.1.2/5, 6; RFC 2985: 5.3.1/2, 6; 5.3.2/2, 6; 5.3.6/5, 7; RFC 6211: 3.1/1, 3, 4, 6, 7] -/
def checkAttributes (own : SignerInfo) (type : Option (List Nat)) (digest : ByteArray) : Result Unit := do
  if let some fault := misplaced (own.signedAttributes.getD []) (own.unsignedAttributes.getD []) then throw fault
  let some all := own.signedAttributes | match type with
    -- [RFC 5652: 5.3/27]
    | some type => if type = idData then return else throw ⟨"RFC 5652, 5.3", "a content that is no plain data needs signed attributes"⟩
    | none => return
  if all.isEmpty then throw ⟨"RFC 5652, 5.3", "there are no attributes"⟩
  match type, ← contentTypeIn all with
  -- [RFC 5652: 5.3/30, 31; 11.1/2]
  | some _, none => throw ⟨"RFC 5652, 5.3", "the content type isn't among the signed attributes"⟩
  -- [RFC 5652: 5.6/8; 11.1/3]
  | some type, some signed => if type ≠ signed then throw ⟨"RFC 5652, 5.6", "the signed content type is another one than the message's"⟩
  -- [RFC 5652: 5.3/33; 5.4/9; 11.4/11]
  | none, some _ => throw ⟨"RFC 5652, 11.4", "a signature on a signature has a content type"⟩
  | none, none => pure ()
  -- [RFC 5652: 5.3/30, 34; 11.2/4]
  let some signed ← digestIn all | throw ⟨"RFC 5652, 5.3", "the digest isn't among the signed attributes"⟩
  -- [RFC 5652: 11.2/1]
  if signed ≠ digest then throw ⟨"RFC 5652, 5.6", "the content has another digest than the signed one"⟩
  let _ ← signingTimeIn all
  checkProtection all { digest := own.digestAlgorithm, signature := some own.signatureAlgorithm }

/-- Whether a signature is one of this content by this key: `.ok` or what is wrong. "The recipient MUST NOT rely on any message digest values computed by the originator" (RFC 5652, 5.6). `type` is the content's, or none for a signature on a signature. -/
def SignerInfo.verify (own : SignerInfo) (type : Option (List Nat)) (content : ByteArray) (key : PublicKey) (rule : SignatureRule := {}) : Result Unit := do
  -- [RFC 5652: 5/16; 5.1/16; 5.3/25; 11.2/2]
  let hash ← messageDigestOf own.digestAlgorithm
  -- [RFC 5652: 5/16; 5.4/2 to 4; 5.6/6; 11.2/2]
  checkAttributes own type (hash.hash.digest content)
  let algorithm ← signatureOf own.signatureAlgorithm own.digestAlgorithm
  -- [RFC 5652: 5/17; 5.6/1]
  if !verifies rule key algorithm (← own.signedOctets content) (bitsOfOctets own.signature) then throw ⟨"RFC 5652, 5.6", "this key has made no such signature"⟩

/-- The signer's certificate among some: "the preferred method is from a certificate obtained from the SignedData certificates field" (RFC 5652, 5.6). [RFC 5652: 5.3/13] -/
def SignerInfo.certificateIn (own : SignerInfo) (all : List Pkix.Certificate) (prepare : Preparation := asciiOnly) : Option Pkix.Certificate := all.find? (own.signer.isOf · prepare)

/-- The public key of a certificate, with its parameters from the issuer's key where they are only there (RFC 3370, 3.1: "If absent, the subject DSA public key uses the same DSA parameters as the certificate issuer"), who can have them from another one in turn. `fuel` is as
many certificates as there are. -/
def keyAmong (own : Pkix.Certificate) (among : List Pkix.Certificate) (prepare : Preparation) : (fuel : Nat) → Result PublicKey
  | 0 => throw ⟨"RFC 3279, 2.3.2", "a key has no parameters, and its issuer's key has none for it"⟩
  | fuel + 1 => do
    let some key := publicKeyOf own.key | lacks "key" own.key.algorithm.algorithm
    let key ← key
    if let .ec _ (.named id) _ := key then if (namedCurves.lookup id).isNone then lacks "curve" id
    let lacksParameters := match key with
      -- [RFC 3370: 3.1/5]
      | .dsa none _ | .ec _ .inherited _ => true
      | _ => false
    if !lacksParameters then return key
    let some issuer := among.find? (·.subject.matches prepare own.issuer) | throw ⟨"RFC 3279, 2.3.2", "a key has no parameters, and nobody has its issuer's certificate"⟩
    return key.inherit (← keyAmong issuer among prepare fuel)

@[inherit_doc keyAmong] def keyOf (own : Pkix.Certificate) (among : List Pkix.Certificate) (prepare : Preparation := asciiOnly) : Result PublicKey := keyAmong own among prepare (among.length + 1)

/-- What comes of each signature of a message. -/
structure Verified where
  signer : SignerInfo
  /-- Its certificate, where the message or whoever reads it has one. -/
  certificate : Option Pkix.Certificate
  result : Result Unit

/-- Each signature of a message with what comes of it. One of the "external signatures" needs its content from elsewhere (RFC 5652, 5.2); `others` are certificates that the reader has. "When more than one signature is present, the successful validation of one signature associated with a given signer is usually treated as a successful
signature by that signer" (RFC 5652, 5): which of them have to be right is the reader's to say. -/
def SignedData.verify (own : SignedData) (content : Option ByteArray := none) (others : List Pkix.Certificate := []) (rule : SignatureRule := {}) (prepare : Preparation := asciiOnly) : Result (List Verified) := do
  let certificates := (← own.material.x509) ++ others
  -- Without signers there is nothing to check, and no content either.
  if own.signers.isEmpty then return []
  -- [RFC 5652: 5.2/11]
  let some content := own.content.content.or content | throw ⟨"RFC 5652, 5.2", "the content isn't in the message"⟩
  return own.signers.map fun signer =>
    let certificate := signer.certificateIn certificates prepare
    { signer, certificate, result := do
        let some certificate := certificate | throw ⟨"RFC 5652, 5.6", "nobody has the signer's certificate"⟩
        signer.verify (some own.content.type) content (← keyOf certificate certificates prepare) rule }

/-- The signatures on a signature, "one or more signatures on the contents octets of the signature OCTET STRING in a SignerInfo value" (RFC 5652, 11.4). "The UnsignedAttributes in a signerInfo may include multiple instances of the countersignature attribute", each of which "MUST" have a value or more. [EN 319 122-1: 5.2.7/5; RFC 2985: 5.3.6/1, 10, 13, 14] -/
def SignerInfo.countersignatures (own : SignerInfo) : Result (List SignerInfo) := do
  let all ← ((own.unsignedAttributes.getD []).filter (·.type = idCountersignature)).mapM fun one => do
    -- [RFC 5652: 11.4/17]
    if one.values.isEmpty then throw ⟨"RFC 5652, 11.4", "a signature on a signature is without a value"⟩
    -- [RFC 5652: 11.4/16, 20, 21]
    one.values.mapM fun value => do signerInfoOf (← readType "Countersignature" value)
  return all.flatten

/-- Whether a signature is one on another signature by this key. [EN 319 122-1: 5.2.7/3; RFC 2985: 5.3.6/2, 9; RFC 5652: 5.3/33; 11.4/1, 3, 15] -/
def SignerInfo.countersigns (own on : SignerInfo) (key : PublicKey) (rule : SignatureRule := {}) : Result Unit := own.verify none on.signature key rule

/-! ## Making one -/

/-- Octets that an algorithm draws for a signature: the number k of DSA and ECDSA, the salt of RSASSA-PSS, and what ML-DSA and SLH-DSA add (spec 063 FR14). -/
abbrev Random := ByteArray

/-- A signature by a private key with one of the algorithms of `SignatureAlgorithm`, as a certificate has it too. -/
def signWith (algorithm : SignatureAlgorithm) (key : PrivateKey) (message : ByteArray) (random : Random := .empty) : Option ByteArray :=
  -- [RFC 3370: 3.1/15, 16]
  let pair : Nat × Nat → Option ByteArray := fun (r, s) => (writeAs algorithmModules.get "PKIX1Algorithms88" "Dss-Sig-Value" (.components [("r", number r), ("s", number s)])).toOption
  -- [RFC 5652: 5.3/38]
  match algorithm, key with
  -- [RFC 3370: 3.2/18]
  | .pkcs1 digest, .rsa .any _ _ key => Rsa.pkcs1Sign key digest message
  | .pss parameters, .rsa use _ _ key => if use.allowsPss parameters && random.size = parameters.saltLength then Rsa.pssSign key parameters.hash.hash (.mgf1 parameters.maskHash.hash) message random else none
  | .dsa hash, .dsa (some domain) x => (Dsa.sign domain hash x (toNatBE random) message).bind pair
  | .ecdsa hash, .ec .any curve key => do
    let domain ← curve.domain?
    pair (← Ec.Ecdsa.sign domain hash (← key.number? domain) (toNatBE random) message)
  | .ed25519, .ed25519 key => Ed25519.sign key message
  | .ed448, .ed448 key => Ed448.sign key message
  | .mlDsa set, .mlDsa own key => if set.k = own.k then do MlDsa.sign set (← key.mlDsa? set).2 message .empty random else none
  | .slhDsa set, .slhDsa own key => if set = own then SlhDsa.sign set key message .empty (if random.isEmpty then none else some random) else none
  | _, _ => none

/-- What a signer signs with. -/
structure Signer where
  /-- [RFC 5652: 5.3/20] -/
  identifier : Identifier
  key : PrivateKey
  digestAlgorithm : AlgorithmIdentifier
  signatureAlgorithm : AlgorithmIdentifier
  /-- Attributes that are signed, but for the content type and the digest, which are added. None at all, and the signature is over the content itself. -/
  attributes : Option (List Attribute) := some []
  unsignedAttributes : Option (List Attribute) := none
  random : Random := .empty

/-- The attributes of a signature, with the content type and the digest of the content (RFC 5652, 5.3): the type is left out for a signature on a signature (11.4). -/
def withRequired (all : List Attribute) (type : Option (List Nat)) (digest : ByteArray) : Result (List Attribute) := do
  -- [RFC 5652: 5.3/31]
  let ofType ← type.toList.mapM fun type => do return ({ type := idContentType, values := [← writeType "ContentType" (.arcs type)] } : Attribute)
  -- [RFC 5652: 5.3/34]
  return ofType ++ [{ type := idMessageDigest, values := [← writeType "MessageDigest" (.octets digest)] }] ++ all

/-- "For each signer, a message digest, or hash value, is computed on the content with a signer-specific message-digest algorithm", with the attributes if there are any; "the message digest is digitally signed using the signer's private key"; and both "are collected into a SignerInfo value"
(RFC 5652, 5). A signature that `verify` would refuse isn't made. -/
def Signer.sign (own : Signer) (type : Option (List Nat)) (content : ByteArray) : Result SignerInfo := do
  let hash ← messageDigestOf own.digestAlgorithm
  -- [RFC 5652: 5/8]
  let signedAttributes ← own.attributes.mapM (withRequired · type (hash.hash.digest content))
  let info : SignerInfo := { version := own.identifier.signerVersion, signer := own.identifier, digestAlgorithm := own.digestAlgorithm, signedAttributes, signatureAlgorithm := own.signatureAlgorithm, signature := .empty, unsignedAttributes := own.unsignedAttributes }
  checkAttributes info type (hash.hash.digest content)
  -- [RFC 5652: 5.3/37; 5.5/1]
  let some signature := signWith (← signatureToWrite own.signatureAlgorithm own.digestAlgorithm) own.key (← info.signedOctets content) own.random | throw ⟨"RFC 5652, 5.5", "the key signs nothing with this algorithm"⟩
  return { info with signature }

/-- Signed data over a content (RFC 5652, 5), which the message has or leaves out (5.2). The hash functions of all signers are named in front (5.1), each once. With an `element` it is a message of PKCS #7, whose content is that element with these octets inside: "Implementations MAY examine the value of the
eContentType, and then adjust the expected DER encoding of eContent based on the object identifier value" (5.2.1), and `elementOf` takes an element apart. -/
def SignedData.make (content : ByteArray) (signers : List Signer) (type : List Nat := idData) (isExternal : Bool := false) (material : Material := {}) (element : Option Element := none) : Result SignedData := do
  -- [RFC 5652: 5/13, 15; 5.1/14; 5.2/11; 5.3/24]
  let own : SignedData := { version := 1, digestAlgorithms := (signers.map (·.digestAlgorithm)).eraseDups, content := { type, content := if isExternal then none else some content, element }, material, signers := ← signers.mapM (·.sign (some type) content) }
  -- [RFC 5652: 5.1/10]
  return { own with version := own.versionFor }

/-- A signature with another one on it (RFC 5652, 11.4). -/
def SignerInfo.countersigned (own : SignerInfo) (by_ : Signer) : Result SignerInfo := do
  let value ← writeType "Countersignature" (← by_.sign none own.signature).value
  return { own with unsignedAttributes := some (own.unsignedAttributes.getD [] ++ [{ type := idCountersignature, values := [value] }]) }

/-- A message with certificates and lists alone, which is how they are handed on: "In the degenerate case where there are no signers […], the content type within the EncapsulatedContentInfo value being "signed" MUST be id-data […], and the content field of the EncapsulatedContentInfo value MUST be omitted"
(RFC 5652, 5.2). -/
def SignedData.ofMaterial (material : Material) : SignedData := let own : SignedData := { version := 1, content := {}, material }; { own with version := own.versionFor }

/-- Whether a message without signers is as the text has it (RFC 5652, 5.2). [RFC 5652: erratum 7863] -/
def SignedData.isDegenerate (own : SignedData) : Bool := own.signers.isEmpty && own.content == {}

/-! ## Digested data -/

/-- "A recipient verifies the message digest by comparing the message digest to an independently computed message digest" (RFC 5652, 7): the content, where the digest is its own. -/
def DigestedData.verify (own : DigestedData) (content : Option ByteArray := none) : Result ByteArray := do
  let some content := own.content.content.or content | throw ⟨"RFC 5652, 5.2", "the content isn't in the message"⟩
  if (← messageDigestOf own.digestAlgorithm).hash.digest content ≠ own.digest then throw ⟨"RFC 5652, 7", "the content has another digest"⟩
  return content

/-- "The message-digest algorithm and the message digest are collected together with the content into a DigestedData value" (RFC 5652, 7). -/
def DigestedData.make (content : ByteArray) (digestAlgorithm : AlgorithmIdentifier) (type : List Nat := idData) : Result DigestedData := do
  -- [RFC 5652: 7/5, 18, 20]
  let own : DigestedData := { version := 0, digestAlgorithm, content := { type, content := some content }, digest := (← digestToWrite digestAlgorithm).hash.digest content }
  return { own with version := own.versionFor }

end Crypto.Cms
