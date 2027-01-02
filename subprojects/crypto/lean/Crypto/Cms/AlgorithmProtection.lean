import Crypto.Cms.Message

/-!
# Algorithms that somebody has signed

"In an algorithm substitution attack, the attacker changes either the algorithm being used or the parameters of the algorithm in order to change the result of a signature verification process" (RFC 6211, 1). An attribute has a copy of both algorithms of a signature, or of a message authentication code, "so that they are protected by the signature or authentication
process" (RFC 6211, 1).
-/

namespace Crypto.Cms

open Crypto.Asn1 Crypto.Ber
open Crypto.Pkix hiding Attribute Content attributeOf

/-- The module of RFC 6211, A, which takes its types from a newer edition of CMS's module; here they are those of RFC 5652. [RFC 6211: A/2, 4 to 13] -/
def protectionModules : Thunk Spec := .mk fun _ =>
  specByNames ["CMSAlgorithmProtectionAttribute", "CryptographicMessageSyntax2004", "PKIX1Explicit88", "PKIX1Implicit88"] [("CryptographicMessageSyntax2004", "CryptographicMessageSyntax-2009")]

/-- `id-aa-CMSAlgorithmProtection` (RFC 6211, 2). [RFC 6211: 2/4, 5] -/
def idAlgorithmProtection : List Nat := pkcs9 52

/-- CMSAlgorithmProtection: "digestAlgorithm contains a copy of the SignerInfo.digestAlgorithm field or the AuthenticatedData.digestAlgorithm field including any parameters associated with it" (RFC 6211, 2), and beside it stands a copy of the signature's algorithm or of the code's. [RFC 6211: 1/4, 48; 2/7, 9, 10, 12] -/
structure AlgorithmProtection where
  digest : AlgorithmIdentifier
  signature : Option AlgorithmIdentifier := none
  mac : Option AlgorithmIdentifier := none
deriving DecidableEq

/-- "Exactly one of signatureAlgorithm or macAlgorithm SHALL be present" (RFC 6211, 2). [RFC 6211: 2/14] -/
def AlgorithmProtection.check (own : AlgorithmProtection) : Result Unit :=
  if own.signature.isSome = own.mac.isSome then throw ⟨"RFC 6211, 2", "the attribute has the algorithm of a signature and that of a code, or neither"⟩ else return

/-- An attribute's value by its type. [RFC 6211: 2/2, 3, 6] -/
def AlgorithmProtection.read (own : ByteArray) : Result AlgorithmProtection := do
  let value ← read? protectionModules.get .basic (← protectionModules.get.type? "CMSAlgorithmProtectionAttribute" "CMSAlgorithmProtection") own
  let own : AlgorithmProtection := { digest := ← algorithmOf (← part value "digestAlgorithm"), signature := ← optional value "signatureAlgorithm" algorithmOf, mac := ← optional value "macAlgorithm" algorithmOf }
  own.check
  return own

def AlgorithmProtection.write (own : AlgorithmProtection) : Result ByteArray := do
  own.check
  let named (name : String) (one : Option AlgorithmIdentifier) : List (String × Val) := (one.map fun one => (name, algorithmValue one)).toList
  writeAs protectionModules.get "CMSAlgorithmProtectionAttribute" "CMSAlgorithmProtection" (.components ([("digestAlgorithm", algorithmValue own.digest)] ++ named "signatureAlgorithm" own.signature ++ named "macAlgorithm" own.mac))

/-- The attribute for a signature or a code. -/
def AlgorithmProtection.attribute (own : AlgorithmProtection) : Result Attribute := do return { type := idAlgorithmProtection, values := [← own.write] }

/-- Whether two identifiers name the same algorithm "modulo encoding" (RFC 6211, 3.1 and 3.2):
- "A field with a default value MUST compare as identical, independently of whether the value is defaulted or is explicitly provided. This implies that a binary compare of the encoded bytes is insufficient" (RFC 6211, 3). Of the algorithms that are here only RSASSA-PSS has such fields.
- NULL can "be included in the ASN.1 encoding by some implementations and be omitted by other implementations", and "[i]t is left to the implementer of this attribute to decide the comparison for equality is satisfied in this case" (RFC 6211, 3): here it is.
- Parameters that nobody knows are the same where their encodings are, with every length as short as it can be.
[RFC 6211: 3/2 to 5] -/
def sameAlgorithm (own other : AlgorithmIdentifier) : Bool :=
  let plain (one : AlgorithmIdentifier) : Option ByteArray := one.parameters.filter (· ≠ nullParameters)
  let definitely (one : ByteArray) : Option Octets := (readTree one.toList).toOption.map fun tree => (definite tree).write
  own.algorithm = other.algorithm && match plain own, plain other with
    | none, none => true
    | some a, some b => a = b || if own.algorithm = idRsassaPss then match pssParametersOf a, pssParametersOf b with
        | .ok a, .ok b => a.hash.oid = b.hash.oid && a.maskHash.oid = b.maskHash.oid && a.saltLength = b.saltLength
        | _, _ => false
      else (definitely a).isSome && definitely a = definitely b
    | _, _ => false

/-- The steps that a validator of signatures or of codes takes who "supports this attribute": each field of the structure "MUST be compared to" its copy in the attribute, and "[i]f the fields are not the same (modulo encoding), then signature validation MUST fail", and so authentication (RFC 6211, 3.1 and 3.2). "An algorithm protection attribute MUST have a single attribute
value", "[t]he SignedAttributes in a signerInfo MUST include only one instance of the algorithm protection attribute", and so the authenticated ones (RFC 6211, 2). `actual` has the algorithms of the structure: that of a signature "is populated only if the attribute is placed in a SignerInfo.signedAttrs sequence", and that of a code only in
"an AuthenticatedData.authAttrs sequence" (RFC 6211, 2). Without the attribute nothing is asked.
[RFC 6211: 2/11, 13, 15, 16, 19, 20; 3.1/1, 3, 4, 6, 7; 3.2/1, 3, 4, 6, 7; EN 319 122-1: 5.2.13/3, 5] -/
def checkProtection (attributes : List Attribute) (actual : AlgorithmProtection) : Result Unit := do
  let some value ← single attributes idAlgorithmProtection "RFC 6211, 2" | return
  let own ← AlgorithmProtection.read value
  let section_ := if actual.signature.isSome then "RFC 6211, 3.1" else "RFC 6211, 3.2"
  if !sameAlgorithm own.digest actual.digest then throw ⟨section_, "the hash function is another one than the signed one"⟩
  let same : Option AlgorithmIdentifier → Option AlgorithmIdentifier → Bool
    | some a, some b => sameAlgorithm a b
    | none, none => true
    | _, _ => false
  if !same own.signature actual.signature || !same own.mac actual.mac then throw ⟨section_, "the algorithm is another one than the signed one"⟩

/-! ## Where attributes may be -/

/-- The attributes that have to be protected, each with the rule: "The content-type attribute MUST be a signed attribute or an authenticated attribute; it MUST NOT be an unsigned attribute, unauthenticated attribute, or unprotected attribute", and so the message digest and the time (RFC 5652, 11.1 to 11.3), and the one of this module (RFC 6211, 2).
[RFC 5652: 11.1/4; 11.2/6; 11.3/3; RFC 6211: 2/17] -/
def protectedOnly : List (List Nat × String) :=
  -- [RFC 5652: 11.2/6; 11.3/3]
  [(idContentType, "RFC 5652, 11.1"), (idMessageDigest, "RFC 5652, 11.2"), (idSigningTime, "RFC 5652, 11.3"), (idAlgorithmProtection, "RFC 6211, 2")]

/-- The five places in which a message can have attributes (RFC 5652, 5.3, 6.1, 8 and 9.1): two of a signature, two of authenticated data, and one beside an encrypted content. -/
inductive AttributePlace where
  | signed | unsigned | authenticated | unauthenticated | unprotected
deriving DecidableEq, Repr

/-- What stands where it must not: an attribute that has to be protected and isn't, and a signature on a signature anywhere but among what is not signed: "The countersignature attribute MUST be an unsigned attribute; it MUST NOT be a signed attribute, an authenticated attribute, an unauthenticated attribute, or an unprotected attribute" (RFC 5652, 11.4).
[RFC 5652: 11.4/4; EN 319 122-1: 5.1.1/2; 5.1.2/2; 5.2.1/2; 5.2.7/2; 5.2.13/2; RFC 2985: 5.3.6/3] -/
def misplacedIn (place : AttributePlace) (all : List Attribute) : Option Fault := all.findSome? fun one =>
  if one.type = idCountersignature then if place = .unsigned then none else some ⟨"RFC 5652, 11.4", "a signature on a signature stands among other attributes than unsigned ones"⟩
  else if place = .signed || place = .authenticated then none
  -- [RFC 5652: 11.2/6; 11.3/3]
  else (protectedOnly.lookup one.type).map fun rule => ⟨rule, "the attribute isn't protected"⟩

/-- Whether the attributes beside an encrypted content, which nothing protects, may stand there. -/
def checkUnprotected (all : Option (List Attribute)) : Result Unit := match misplacedIn .unprotected (all.getD []) with
  | some fault => throw fault
  | none => return

end Crypto.Cms
