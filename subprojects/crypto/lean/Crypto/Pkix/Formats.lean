import Crypto.Encoding.Pem
import Crypto.Pkix.Bundle
import Crypto.Pkix.WriteKeys

/-!
# Keys as files have them

A key from its DER or from PEM (RFC 7468), in the formats that its algorithm has besides SubjectPublicKeyInfo and PKCS #8: PKCS #1's (RFC 8017, A.1) and SEC 1's (SEC 1, C.4; RFC 5915, 4).
-/

namespace Crypto.Pkix

open Crypto.Asn1 Crypto.Ber Crypto.Encoding

/-- A public key as PKCS #1 has it by itself: RSAPublicKey (RFC 8017, A.1.1). -/
def rsaPublicKeyOf (own : ByteArray) (rules : Rules := .distinguished) : Result PublicKey := do
  let value ← readIn "PKIX1Algorithms88" "RSAPublicKey" own rules
  return .rsa .any ⟨← natural (← part value "modulus"), ← natural (← part value "publicExponent")⟩

/-- A private key from its octets as PKCS #8 has it. The public key that stands beside it, if one does, "may not agree with the private key because either it is wrong or the wrong algorithm was used" (RFC 8410, A): then it is no key, where the other half can
be computed. -/
def privateKeyOfInfo (own : ByteArray) (rules : Rules := .distinguished) : Result PrivateKey := do
  let info ← privateKeyInfoOf own rules
  match info.key? rules with
  | some key =>
    let key ← key
    if let (some beside, some half) := (info.publicKey, key.publicKey?) then
      if (← half.info).key != beside then throw ⟨"RFC 8410, A", "the public key beside the private one is none of it"⟩
    return key
  | none => throw ⟨"spec 063 FR18", s!"unsupported: a key of the algorithm {".".intercalate (info.algorithm.algorithm.map toString)}"⟩

/-- A private key for a curve by itself, as SEC 1 and RFC 5915 have it: its curve has to stand in it, "implementations that conform to this document MUST always include the parameters field" (RFC 5915, 3). -/
def ecPrivateKeyAlone (own : ByteArray) (rules : Rules := .distinguished) : Result PrivateKey := do
  let key ← ecPrivateKeyOf own rules
  match key.parameters with
  | some curve => return .ec .any curve key
  | none => throw ⟨"RFC 5915, 3", "the key has no parameters"⟩

/-- The modules of a request for a certificate, PKCS #10's, and of an attribute certificate, RFC 5755's, as RFC 5912 has them, with those that they import from. -/
def requests : Thunk Spec := .mk fun _ => specOf ["PKCS-10", "PKIXAttributeCertificate-2009", "PKIX-X400Address-2009", "PKIX-CommonTypes-2009", "AlgorithmInformation-2009", "PKIX1Explicit-2009", "PKIX1Implicit-2009", "PKIX1-PSS-OAEP-Algorithms-2009", "PKIXAlgs-2009",
  "CryptographicMessageSyntax-2009"]

/-- What stands in a block by its label, as a type and its module (RFC 7468, 4, figure 4): "Public-key certificates are encoded using the "CERTIFICATE" label" (RFC 7468, 5.1), "Certificate Revocation Lists (CRLs) are encoded using the "X509 CRL"
label" (RFC 7468, 6), "PKCS #10 Certification Requests are encoded using the "CERTIFICATE REQUEST" label" (RFC 7468, 7), "PKCS #7 Cryptographic Message Syntax structures are encoded using the "PKCS7" label" (RFC 7468, 8), "Cryptographic Message
Syntax structures are encoded using the "CMS" label" (RFC 7468, 9), "Attribute certificates are encoded using the "ATTRIBUTE CERTIFICATE" label" (RFC 7468, 12) and "Public keys are encoded using the "PUBLIC KEY" label" (RFC 7468, 13). -/
def typesOfLabels : List (String × Thunk Spec × String × String) := [
  ("CERTIFICATE", certificates, "PKIX1Explicit88", "Certificate"), ("X509 CRL", certificates, "PKIX1Explicit88", "CertificateList"), ("CERTIFICATE REQUEST", requests, "PKCS-10", "CertificationRequest"),
  ("PKCS7", messages, "CryptographicMessageSyntax2004", "ContentInfo"), ("CMS", messages, "CryptographicMessageSyntax2004", "ContentInfo"), ("PRIVATE KEY", keyModules, "AsymmetricKeyPackageModuleV1", "OneAsymmetricKey"),
  ("ENCRYPTED PRIVATE KEY", keyModules, "AsymmetricKeyPackageModuleV1", "EncryptedPrivateKeyInfo"), ("ATTRIBUTE CERTIFICATE", requests, "PKIXAttributeCertificate-2009", "AttributeCertificate"),
  ("PUBLIC KEY", certificates, "PKIX1Explicit88", "SubjectPublicKeyInfo")]

/-- The value in a block, by the type that its label says: "The encoded data MUST be a BER (DER strongly preferred; see Appendix B) encoded ASN.1 Certificate structure" (RFC 7468, 5.1), and so for each label: "CertificateList" (6), "CertificationRequest" (7),
"ContentInfo" (8 and 9), "PrivateKeyInfo structure as described in PKCS #8 [RFC5208], or a OneAsymmetricKey" (10), "EncryptedPrivateKeyInfo" (11), "AttributeCertificate" (12) and "SubjectPublicKeyInfo" (13). What is none is a fault and no value:
"parsers must be prepared to handle unexpected data" (RFC 7468, 14). -/
def contentsOf (own : Pem.Block) (rules : Rules := .basic) : Result Val := do
  let some (_, spec, module, type) := typesOfLabels.find? (·.1 == own.label) | throw ⟨"RFC 7468, 4", s!"nothing says what stands under the label {own.label}"⟩
  read? spec.get rules (← spec.get.type? module type) own.octets

/-- The labels of blocks that have a public key. -/
def publicLabels : List String := ["PUBLIC KEY", "RSA PUBLIC KEY", "CERTIFICATE"]

/-- A public key from PEM, by its label: "PUBLIC KEY" is a SubjectPublicKeyInfo (RFC 7468, 13), `RSA PUBLIC KEY` is PKCS #1's, and a certificate has one, too (RFC 7468, 5). -/
def publicKeyOfPem (own : String) (grammar : Pem.Grammar := .standard) (rules : Rules := .distinguished) : Result PublicKey := do
  let some block := Pem.find? own publicLabels grammar | throw ⟨"RFC 7468, 13", "there is no public key"⟩
  if block.label == "PUBLIC KEY" then publicKeyOfInfo block.octets rules
  else if block.label == "RSA PUBLIC KEY" then rsaPublicKeyOf block.octets rules
  else
    let certificate ← readAs "Certificate" block.octets rules
    let info ← keyInfoOf (← part (← part certificate "tbsCertificate") "subjectPublicKeyInfo")
    match publicKeyOf info with
    | some key => key
    | none => throw ⟨"spec 063 FR18", s!"unsupported: a key of the algorithm {".".intercalate (info.algorithm.algorithm.map toString)}"⟩

/-- A private key from PEM, by its label: "PRIVATE KEY" is PKCS #8's (RFC 7468, 10), "EC PRIVATE KEY" is RFC 5915's (its section 4), and `RSA PRIVATE KEY` PKCS #1's. -/
def privateKeyOfPem (own : String) (grammar : Pem.Grammar := .standard) (rules : Rules := .distinguished) : Result PrivateKey := do
  let some block := Pem.find? own ["PRIVATE KEY", "RSA PRIVATE KEY", "EC PRIVATE KEY"] grammar | throw ⟨"RFC 7468, 10", "there is no private key"⟩
  if block.label == "PRIVATE KEY" then privateKeyOfInfo block.octets rules
  else if block.label == "RSA PRIVATE KEY" then rsaPrivateKeyOf .any block.octets rules
  else ecPrivateKeyAlone block.octets rules

/-- A public key of RSA as PKCS #1 has it: "An RSA public key should be represented with the ASN.1 type RSAPublicKey" (RFC 8017, A.1.1), which is what stands inside of its SubjectPublicKeyInfo. -/
def PublicKey.toPkcs1 (own : PublicKey) : Result ByteArray := match own with
  | .rsa .. => do return bytesOfBits (← own.info).key
  | _ => wrongShape "a key of RSA"

/-- A public key as DER. -/
def PublicKey.toDer (own : PublicKey) : Result ByteArray := do (← own.info).write

/-- A private key as DER, as the first version of PKCS #8 has it, or the second with its public key beside it. -/
def PrivateKey.toDer (own : PrivateKey) (withPublicKey : Bool := false) : Result ByteArray := do
  let beside ← if withPublicKey then match own.publicKey? with
      | some key => do pure (some (← key.info).key)
      | none => throw ⟨"RFC 5958, 2", "the public key can't be computed from this one"⟩
    else pure none
  (← own.info beside).write

/-- A private key as its own algorithm's text has it, with the label that goes with that: RSAPrivateKey of PKCS #1 (RFC 8017, A.1.2), or ECPrivateKey with its parameters and its public key, "PEM encoding, which is the Base64 encoding […] of the
DER-encoded ECPrivateKey object" (RFC 5915, 4). "[I]mplementations that conform to this document MUST always include the parameters field" and "SHOULD always include the publicKey field" (RFC 5915, 3). -/
def PrivateKey.toOwnFormat (own : PrivateKey) : Result Pem.Block := match own with
  | .rsa _ e d key => do return ⟨"RSA PRIVATE KEY", ← writeRsaPrivateKey e d key⟩
  | .ec _ parameters key => do
    let half := match own.publicKey? with
      | some (.ec _ _ point) => some point
      | _ => none
    return ⟨"EC PRIVATE KEY", ← writeEcPrivateKey { key with parameters := some parameters, publicKey := half }⟩
  | _ => wrongShape "a key of RSA or of a curve of SEC 1"

def PublicKey.toPem (own : PublicKey) : Result String := do return Pem.write ⟨"PUBLIC KEY", ← own.toDer⟩
def PrivateKey.toPem (own : PrivateKey) : Result String := do return Pem.write ⟨"PRIVATE KEY", ← own.toDer⟩

end Crypto.Pkix
