import Crypto.Cms.Signed

/-!
# Which certificate a signer means

"The signing certificate attribute is designed to prevent simple substitution and re-issue attacks, and to allow for a restricted set of certificates to be used in verifying a signature" (RFC 5035, 2): a signed attribute with the hash of the signer's certificate, in its first version by SHA-1 and in its second one by any hash function, and maybe those of the
certificates that lead to it.
-/

namespace Crypto.Cms

open Crypto.Asn1 Crypto.Ber
open Crypto.Pkix hiding Attribute attributeOf Content

/-- The modules of RFC 5035, A and of CMS with those that they import from. -/
def essModules : Thunk Spec := .mk fun _ => specByNames ["ExtendedSecurityServices-2006", "CryptographicMessageSyntax2004", "AttributeCertificateVersion1", "PKIXAttributeCertificate", "PKIX1Explicit88", "PKIX1Implicit88"]

def readEss (type : String) (own : ByteArray) (rules : Rules := .basic) : Result Val := do read? essModules.get rules (← essModules.get.type? "ExtendedSecurityServices-2006" type) own

/-- `id-aa-signingCertificate` and `id-aa-signingCertificateV2` (RFC 5035, 5 and 3). [RFC 5035: 5/9] -/
def idSigningCertificate : List Nat := [1, 2, 840, 113549, 1, 9, 16, 2, 12]
@[inherit_doc idSigningCertificate] def idSigningCertificateV2 : List Nat := [1, 2, 840, 113549, 1, 9, 16, 2, 47] -- [RFC 5035: 3/5]

/-- ESSCertIDv2, and ESSCertID with the hash function that it always has (RFC 5035, 4 and 6): "The hash of the entire certificate allows for a verifier to check that the certificate used in the verification process was the same certificate the signer intended", with "the identification of the certificate" beside it "unless the value can be inferred from other information". -/
structure CertificateId where
  /-- [RFC 5035: 4/19] -/
  hash : Rsa.DigestAlgorithm
  /-- [RFC 5035: 4/19, 20; 6/6, 9] -/
  digest : ByteArray
  /-- [RFC 5035: 4/19, 21; 6/6, 9] -/
  issuerSerial : Option (List GeneralName × Int) := none

/-- SigningCertificate or SigningCertificateV2: "the list of certificates that are to be used in validating the message", and "a sequence of policy information terms that identify those certificate policies that the signer asserts apply to the certificate, and under which the certificate should be relied upon" (RFC 5035, 3). -/
structure SigningCertificate where
  /-- [RFC 5035: 3/7; 5/8] -/
  certificates : List CertificateId
  /-- [RFC 5035: 3/7; 5/8] -/
  policies : Option (List (List Nat)) := none

/-- [RFC 5035: 4/21] -/
private def issuerSerialOf (own : Val) : Result (List GeneralName × Int) := do return (← each generalNameOf (← part own "issuer"), ← integer (← part own "serialNumber"))

/-- The attribute of each version by its octets. The second one has SHA-256 "DEFAULT" (RFC 5035, 4), and the first one SHA-1, for "SigningCertificate forces the use of the SHA-1 hash algorithm" (RFC 5035, 2). A list without a certificate names nobody. [EN 319 122-1: 5.2.2.1/4; 5.2.2.2/3, 5; 5.2.2.3/5] -/
def SigningCertificate.read (isV2 : Bool) (own : ByteArray) : Result SigningCertificate := do
  let value ← readEss (if isV2 then "SigningCertificateV2" else "SigningCertificate") own
  let one (own : Val) : Result CertificateId := do
    -- [RFC 5035: 6/9]
    let hash ← if isV2 then messageDigestOf (← algorithmOf (← part own "hashAlgorithm")) else pure .sha1
    return { hash, digest := ← octets (← part own "certHash"), issuerSerial := ← optional own "issuerSerial" issuerSerialOf }
  let certificates ← each one (← part value "certs")
  if certificates.isEmpty then throw ⟨"RFC 5035, 3", "the attribute names no certificate"⟩
  return { certificates, policies := ← optional value "policies" (each fun own => do arcs (← part own "policyIdentifier")) }

def SigningCertificate.write (own : SigningCertificate) (isV2 : Bool := true) : Result ByteArray := do
  let one (own : CertificateId) : Result Val := do
    if !isV2 && own.hash.oid ≠ Rsa.DigestAlgorithm.sha1.oid then throw ⟨"RFC 5035, 2", "the first version has SHA-1 only"⟩
    -- DER leaves out what is the default (X.690, 11.5).
    let hash := if isV2 && own.hash.oid ≠ Rsa.DigestAlgorithm.sha256.oid then [("hashAlgorithm", algorithmValue (writtenDigest own.hash))] else []
    let issuer := own.issuerSerial.map fun (names, serial) => ("issuerSerial", Val.components [("issuer", .list (names.map generalNameValue)), ("serialNumber", .integer serial)])
    return .components (hash ++ [("certHash", .octets own.digest)] ++ issuer.toList)
  let certificates ← own.certificates.mapM one
  let policies := own.policies.map fun all => ("policies", Val.list (all.map fun one => .components [("policyIdentifier", .arcs one)]))
  writeAs essModules.get "ExtendedSecurityServices-2006" (if isV2 then "SigningCertificateV2" else "SigningCertificate") (.components ([("certs", .list certificates)] ++ policies.toList))

/-- The identification of a certificate: "For non-attribute certificates, the issuer MUST contain only the issuer name from the certificate encoded in the directoryName choice of GeneralNames" (RFC 5035, 4). [RFC 5035: 3/11; 5/12] -/
def CertificateId.of (own : Pkix.Certificate) (hash : Rsa.DigestAlgorithm := .sha256) (namesIssuer : Bool := true) : CertificateId :=
  -- [RFC 5035: 3/10, 16; 4/28, 31; 5/11, 17]
  { hash, digest := hash.hash.digest own.encoded, issuerSerial := if namesIssuer then some ([.directory own.issuer], own.serial) else none }

/-- Whether a certificate is the one that is meant: `certHash` is "computed over the entire DER-encoded certificate (including the signature)", by "the identifier of the algorithm" beside it (RFC 5035, 4, where erratum 2364 takes SHA-1 out), and its issuer with the serial number are those that stand there, if they do. RFC 5035 says nothing of a right hash beside another issuer
(`docs/open-points.md`), and for EN 319 122-1, 5.2.2 the issuer is a hint and the hash alone counts, which `byHash` says. [EN 319 122-1: 5.2.2.2/6, 8, 9; 5.2.2.3/6, 9, 10] -/
def CertificateId.isOf (own : CertificateId) (certificate : Pkix.Certificate) (prepare : Preparation := asciiOnly) (byHash : Bool := false) : Bool :=
  -- [RFC 5035: 4/23]
  own.hash.hash.digest certificate.encoded = own.digest && (byHash || own.issuerSerial.all fun (names, serial) =>
    serial = certificate.serial && match names with
      | [.directory issuer] => issuer.matches prepare certificate.issuer
      | _ => false)

/-- What the attributes of a signature say of the signer's certificate, the second version first: "If present, the SigningCertificateV2 attribute MUST be a signed attribute; it MUST NOT be an unsigned attribute", "[a] SignerInfo MUST NOT include multiple instances", and the attribute "MUST include only a single instance of AttributeValue" (RFC 5035, 3), and so the first
version (RFC 5035, 5). "If both attributes exist in a single message, they are independently evaluated" (RFC 5035, 2). [EN 319 122-1: 5.2.2.2/2; 5.2.2.3/2] -/
def signingCertificates (own : SignerInfo) : Result (List SigningCertificate) := do
  let signed := own.signedAttributes.getD []
  -- [RFC 5035: 5/21]
  if (own.unsignedAttributes.getD []).any fun one => one.type = idSigningCertificate || one.type = idSigningCertificateV2 then throw ⟨"RFC 5035, 3", "the signer's certificate is named where nobody has signed it"⟩
  -- [RFC 5035: 2/8; 3/26]
  let second ← (← single signed idSigningCertificateV2 "RFC 5035, 3").mapM (SigningCertificate.read true)
  -- [RFC 5035: 2/8; 5/26]
  let first ← (← single signed idSigningCertificate "RFC 5035, 5").mapM (SigningCertificate.read false)
  -- [RFC 5816: 2.2.1/9]
  return second.toList ++ first.toList

/-- The signer's certificate among some, as the attributes want it. "The first certificate identified in the sequence of certificate identifiers MUST be the certificate used to verify the signature", and "[i]f the hash of the certificate does not match the certificate used to verify the signature, the signature MUST be considered invalid" (RFC 5035, 3 and 5). So each
certificate that the hashes of all the attributes fit is looked for: "the application should attempt a search for a different certificate with the same public key and for which the hashes match. If no such certificate can be found, this is a failure case" (RFC 5035, 2). "Recipients that attempt to evaluate both attributes may choose to reject" one whose attributes
name two certificates (RFC 5035, 7), which comes out here as none. [EN 319 122-1: 5.2.2.1/2, 7] -/
def signerAmong (own : SignerInfo) (all : List Pkix.Certificate) (prepare : Preparation := asciiOnly) (byHash : Bool := false) : Result (Option Pkix.Certificate) := do
  let wanted ← signingCertificates own
  -- [RFC 5035: 2/14, 22]
  let isIt (one : Pkix.Certificate) : Bool := own.signer.isOf one prepare && wanted.all fun own => own.certificates.head?.any (·.isOf one prepare byHash)
  return all.find? isIt

/-- The same where somebody needs it. One that the signature means by its name and number, or by the identifier of its key, and that the attributes don't mean is another one than the signer's. -/
def signerIn (own : SignerInfo) (all : List Pkix.Certificate) (prepare : Preparation := asciiOnly) (byHash : Bool := false) : Result Pkix.Certificate := do
  if let some certificate ← signerAmong own all prepare byHash then return certificate
  -- [RFC 5035: 2/14; 3/13; 5/14]
  if (own.certificateIn all prepare).isSome then throw ⟨"RFC 5035, 3", "the certificate isn't the one that the signature names"⟩
  throw ⟨"RFC 5652, 5.6", "nobody has the signer's certificate"⟩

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
  -- [RFC 5652: 5.2/11; RFC 2315: 7/19, 20]
  let some content := own.content.content.or content | throw ⟨"RFC 5652, 5.2", "the content isn't in the message"⟩
  return own.signers.map fun signer =>
    -- [RFC 5035: 3/12; 5/13]
    let certificate := signerIn signer certificates prepare
    -- [RFC 5035: 3/12; 5/13]
    { signer, certificate := certificate.toOption, result := do signer.verify (some own.content.type) content (← keyOf (← certificate) certificates prepare) rule }

/-- What is wrong with a path whose signer names certificates: "If more than one certificate is present, subsequent certificates limit the set of certificates that are used during validation" (RFC 5035, 3), which erratum 6566 says more exactly: each of them has to be in the path; and so for the
first version (RFC 5035, 5). Others can be in the path as well, for the attribute may name only some of them, and the anchor's own with them. "Certificates can be either attribute certificates (limiting authorizations) or public key certificates" (RFC 5035, 3): one of attributes is none of a path, which only its octets tell, so that `attributes` are those that somebody has. Of one that is neither
there nor among `others` nobody can say whether a path has it. [EN 319 122-1: 5.2.2.1/3] -/
def missingIn (own : List SigningCertificate) (others : List Pkix.Certificate) (attributes : List ByteArray := []) (prepare : Preparation := asciiOnly) (byHash : Bool := false) (path : List Pkix.Certificate) : Option Fault :=
  let isAmong (all : List Pkix.Certificate) (one : CertificateId) : Bool := all.any (one.isOf · prepare byHash)
  -- [RFC 5035: erratum 6566]
  let missing := (own.flatMap (·.certificates)).filter fun one => !isAmong path one && !attributes.any fun octets => one.hash.hash.digest octets = one.digest
  -- [RFC 5035: 3/17; 5/15, 18]
  if missing.isEmpty then none
  -- [RFC 5035: 5/15; erratum 6566]
  else if missing.any (isAmong others) then some ⟨"RFC 5035, 3", "a certificate that the signature names is none of its path"⟩
  else some ⟨"spec 063 FR11", "nobody has a certificate that the signature names"⟩

/-- The policies "that the signer asserts apply to the certificate, and under which the certificate should be relied upon", which suggest "a policy value to be used in the relying party's certification path validation" (RFC 5035, 3): those of every attribute that has some. -/
def policiesOf (own : List SigningCertificate) : Option (List (List Nat)) := (own.filterMap (·.policies)).foldl (fun found one => some (found.elim one (·.filter one.contains))) none

/-- The attribute for a signature: "When the SHA-1 hash function is used, the SigningCertificate attribute MUST be used. The SigningCertificateV2 attribute MUST be used if any algorithm other than SHA-1 is used and SHOULD NOT be used for SHA-1" (RFC 5035, 2). -/
def signingCertificateAttribute (certificate : Pkix.Certificate) (hash : Rsa.DigestAlgorithm := .sha256) (others : List Pkix.Certificate := []) : Result Attribute := do
  -- [RFC 5816: 2.2.1/8]
  let isV2 := hash.oid ≠ Rsa.DigestAlgorithm.sha1.oid
  let value ← ({ certificates := (certificate :: others).map (CertificateId.of · hash) } : SigningCertificate).write isV2
  -- [RFC 5816: 2.2.1/8]
  return { type := if isV2 then idSigningCertificateV2 else idSigningCertificate, values := [value] }

end Crypto.Cms
