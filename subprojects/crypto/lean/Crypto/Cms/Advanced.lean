import Crypto.Cms.RevocationInformation
import Crypto.Tsp.Accept

/-!
# Advanced signatures

What a signature says beside who made it, by attributes that European law asks for and that signatures in PDF have: where and as whom somebody signed, to what they commit, by which policy, of which type the content is, and a stamp of the content from before (EN 319 122-1, 5). The types are those of its annex D. Its words may not be here, so that comments say in our own words
what it asks for, each with the numbers of its sentences.
-/

namespace Crypto.Cms

open Crypto.Asn1 Crypto.Ber
open Crypto.Pkix hiding Attribute Content attributeOf

/-- The module of EN 319 122-1, annex D, which counts where a clause has a type otherwise. It takes from newer editions of modules than those that are read here: what it takes of messages, certificates, lists, stamps, attribute certificates and strings of the directory is the same in both, but for parameters that the newer ones have for such a string and for an algorithm.
[EN 319 122-1: 4.2/1; 4.3/1; 4.4/1; 4.5/1; 4.6/1; 4.8.1/1; 4.8.2/1 to 3, 5 to 8; 5.2.6.1/22; D/1 to 122] -/
def advancedModules : Thunk Spec := .mk fun _ =>
  specByNames ["ETSI-CAdES-ExplicitSyntax97", "PKIXTSP", "PKIXAttributeCertificate", "ExtendedSecurityServices-2006"] [
    ("PKIX1Explicit88", "PKIX1Explicit-2009"), ("PKIX1Explicit88", "PKIX1Explicit88"), ("PKIX1Explicit88", "SelectedAttributeTypes"), ("PKIX1Implicit88", "PKIX1Implicit-2009"), ("PKIX1Implicit88", "PKIX1Implicit88"),
    ("CryptographicMessageSyntax2004", "CryptographicMessageSyntax-2010"), ("CryptographicMessageSyntax2004", "CryptographicMessageSyntax"), ("CryptographicMessageSyntax2004", "CryptographicMessageSyntax2004"),
    ("PKIXAttributeCertificate", "PKIXAttributeCertificate-2009"), ("ExtendedSecurityServices-2006", "ExtendedSecurityServices-2009"), ("PKIXCMP-2009", "PKIXCMP")]

/-- A value of one of its types, by BER, which has all of DER, and with all that the type asks for, such as how many there are. Each clause has its types from annex D.
[EN 319 122-1: 4.7.1/1; 4.7.2/1; 5.2.3/15; 5.2.4.2/10; 5.2.5/8; 5.2.6.1/12; 5.2.6.2/10; 5.2.8/8; 5.2.9.1/9; 5.2.9.2/8, 16; 5.2.10/10] -/
def readAdvanced (type : String) (own : ByteArray) : Result Val := do
  let spec := advancedModules.get
  let form ← spec.type? "ETSI-CAdES-ExplicitSyntax97" type
  let value ← read? spec .basic form own
  if !(← belongs spec spec.fuel [] form value) then throw ⟨"EN 319 122-1, D", s!"this is no value that `{type}` allows"⟩
  return value

/-- The octets of a value whose type an identifier beside it says, or of any. -/
def anyOctets : Val → Result ByteArray
  | .open_ scope type own => do write advancedModules.get .basic (← form advancedModules.get advancedModules.get.fuel scope type) own
  | .encoded own => .ok own
  | _ => wrongShape "a value of any type"

/-- Something that the module has as an identifier with a value of its own kind, which can be left out. -/
abbrev Kinded := List Nat × Option ByteArray

def kindedOf (id value : String) (own : Val) : Result Kinded := do return (← arcs (← part own id), ← optional own value anyOctets)

/-! ## The attributes and where they stand -/

/-- The attributes that have to be signed, by their sections: those of EN 319 122-1, annex D, and of RFC 5035, A for the references between messages. -/
inductive Advanced where
  /-- 5.2.3 -/
  | commitment
  /-- 5.2.4.2 -/
  | mimeType
  /-- 5.2.5 -/
  | location
  /-- 5.2.6.1 -/
  | signer
  /-- 5.2.8 -/
  | contentStamp
  /-- 5.2.9.1 -/
  | policy
  /-- 5.2.11, 5.2.12 and 5.2.4.1, by RFC 5035. -/
  | reference | identifier | hints
deriving DecidableEq, Repr

def Advanced.all : List Advanced := [.commitment, .mimeType, .location, .signer, .contentStamp, .policy, .reference, .identifier, .hints]

/-- The identifier of each (EN 319 122-1, 5.2 and D). [EN 319 122-1: 5.2.3/13; 5.2.4.2/9; 5.2.5/7; 5.2.6.1/11; 5.2.8/7; 5.2.9.1/8] -/
def Advanced.oid : Advanced → List Nat
  | .commitment => smime 16
  | .mimeType => [0, 4, 0, 1733, 2, 1]
  | .location => smime 17
  | .signer => [0, 4, 0, 19122, 1, 1]
  | .contentStamp => smime 20
  | .policy => smime 15
  | .reference => smime 10
  | .identifier => smime 7
  | .hints => smime 4
where
  /-- The attributes of S/MIME (RFC 5035, A). -/
  smime (n : Nat) : List Nat := [1, 2, 840, 113549, 1, 9, 16, 2, n]

/-- The section that the attribute is in. -/
def Advanced.section_ : Advanced → String
  | .commitment => "5.2.3" | .mimeType => "5.2.4.2" | .location => "5.2.5" | .signer => "5.2.6.1" | .contentStamp => "5.2.8" | .policy => "5.2.9.1" | .reference => "5.2.11" | .identifier => "5.2.12" | .hints => "5.2.4.1"

/-- The attribute of a kind among those that are signed: it has to be signed, and has one value (EN 319 122-1, 5.2).
[EN 319 122-1: 5.2.3/2, 11; 5.2.4.1/2; 5.2.4.2/2, 7; 5.2.5/2, 5; 5.2.6.1/2, 9; 5.2.8/2, 5; 5.2.9.1/2, 5; 5.2.11/2; 5.2.12/2] -/
def SignerInfo.advanced (own : SignerInfo) (kind : Advanced) : Result (Option ByteArray) := do
  let rule := s!"EN 319 122-1, {kind.section_}"
  if (own.unsignedAttributes.getD []).any (·.type = kind.oid) then throw ⟨rule, "the attribute isn't signed"⟩
  single (own.signedAttributes.getD []) kind.oid rule

/-! ## Policies -/

/-- Which specification a document of a policy follows, by an identifier or an address (EN 319 122-1, 5.2.9.2). [EN 319 122-1: 5.2.9.2/31 to 33] -/
inductive Specification where
  | id (own : List Nat)
  | uri (own : String)
deriving DecidableEq, Repr

/-- The same type stands beside a stored policy. [EN 319 122-1: 5.2.10/17] -/
def specificationOf : Val → Result Specification
  | .choice "oid" own => .id <$> arcs own
  | .choice "uri" own => .uri <$> ascii own
  | _ => wrongShape "a specification"

/-- What says more of a policy (EN 319 122-1, 5.2.9.2): where its document is, a notice that whoever validates the signature should show, by the organization that has it under some numbers, by its text or by both, and which specification the document follows. [EN 319 122-1: 5.2.9.2/2, 4 to 6, 25, 27, 28, 30] -/
inductive PolicyQualifier where
  | uri (own : String)
  | notice (reference : Option (List Nat × List Int)) (text : Option (List Nat))
  | specification (own : Specification)
deriving DecidableEq, Repr

/-- The identifiers of the three kinds (EN 319 122-1, 5.2.9.2). -/
def idPolicyUri : List Nat := [1, 2, 840, 113549, 1, 9, 16, 5, 1]
@[inherit_doc idPolicyUri] def idPolicyNotice : List Nat := [1, 2, 840, 113549, 1, 9, 16, 5, 2]
@[inherit_doc idPolicyUri] def idPolicySpecification : List Nat := [0, 4, 0, 19122, 2, 1]

/-- A qualifier, whose identifier says what its value is. One of another kind is none of the three that there are. [EN 319 122-1: 5.2.9.2/15] -/
def policyQualifierOf (own : Val) : Result PolicyQualifier := do
  let (id, value) ← kindedOf "sigPolicyQualifierId" "qualifier" own
  let some value := value | throw ⟨"EN 319 122-1, 5.2.9.2", "a qualifier of the policy has no value"⟩
  let text : Val → Result (List Nat)
    | .choice _ own => characters own
    | _ => wrongShape "a text"
  if id = idPolicyUri then return .uri (← ascii (← readAdvanced "SPuri" value))
  else if id = idPolicySpecification then return .specification (← specificationOf (← readAdvanced "SPDocSpecification" value))
  else if id = idPolicyNotice then
    let notice ← readAdvanced "SPUserNotice" value
    let reference (one : Val) : Result (List Nat × List Int) := do return (← text (← part one "organization"), ← each integer (← part one "noticeNumbers"))
    return .notice (← optional notice "noticeRef" reference) (← optional notice "explicitText" text)
  else throw ⟨"EN 319 122-1, 5.2.9.2", "a qualifier of the policy is of no kind that there is"⟩

/-- The policy that a signature was made by: its identifier, which is that of one version, and the digest of its document with its hash function (EN 319 122-1, 5.2.9.1). [EN 319 122-1: 5.2.9.1/19, 20, 22, 23, 33 to 35] -/
structure SignaturePolicy where
  id : List Nat
  algorithm : AlgorithmIdentifier
  /-- None for a value of zeros only, however long, or of no octets, which says that nobody knows it (EN 319 122-1, 5.2.9.1). -/
  digest : Option ByteArray
  /-- One kind can be there more than once. -/
  qualifiers : List PolicyQualifier := []
deriving DecidableEq

/-- A policy has to have a name, so that the alternative without one is refused (EN 319 122-1, 5.2.9.1). [EN 319 122-1: 5.2.9.1/3, 6, 7, 18, 21, 27] -/
def SignaturePolicy.read (own : ByteArray) : Result SignaturePolicy := do
  let .choice "signaturePolicyId" value ← readAdvanced "SignaturePolicyIdentifier" own | throw ⟨"EN 319 122-1, 5.2.9.1", "the policy has no name"⟩
  let hash ← part value "sigPolicyHash"
  let digest ← octets (← part hash "hashValue")
  return {
    id := ← arcs (← part value "sigPolicyId"), algorithm := ← algorithmOf (← part hash "hashAlgorithm"), digest := if digest.toList.all (· = 0) then none else some digest
    qualifiers := (← optional value "sigPolicyQualifiers" (each policyQualifierOf)).getD [] }

/-- Whether the document of a policy is the one that the signature names: by its digest, where there is one. Over which octets the digest goes is for the specification of the document (EN 319 122-1, 5.2.9.1). [EN 319 122-1: 5.2.9.1/31; 5.2.10/20] -/
def SignaturePolicy.isOf (own : SignaturePolicy) (document : ByteArray) : Result Unit := do
  let hash ← messageDigestOf own.algorithm
  if own.digest.any (· ≠ hash.hash.digest document) then throw ⟨"EN 319 122-1, 5.2.9.1", "the policy has another digest than the one that is signed"⟩

/-- The document of a policy beside a signature, or where a file system has it, with the specification that it follows (EN 319 122-1, 5.2.10). [EN 319 122-1: 5.2.10/3 to 5, 14, 16] -/
structure PolicyStore where
  specification : Specification
  document : Except String ByteArray

/-- `id-aa-ets-sigPolicyStore` (EN 319 122-1, 5.2.10). [EN 319 122-1: 5.2.10/9] -/
def idPolicyStore : List Nat := [0, 4, 0, 19122, 1, 3]

/-- The stored policy of a signature, in an attribute that isn't signed and has one value (EN 319 122-1, 5.2.10). Nothing protects it but the digest in the signed one, which shows whether it was changed. [EN 319 122-1: 5.2.10/2, 7, 8, 19] -/
def SignerInfo.policyStore (own : SignerInfo) : Result (Option PolicyStore) := do
  if (own.signedAttributes.getD []).any (·.type = idPolicyStore) then throw ⟨"EN 319 122-1, 5.2.10", "the store of a policy is signed"⟩
  let some value ← single (own.unsignedAttributes.getD []) idPolicyStore "EN 319 122-1, 5.2.10" | return none
  let value ← readAdvanced "SignaturePolicyStore" value
  let document ← match ← part value "spDocument" with
    | .choice "sigPolicyEncoded" own => .ok <$> octets own
    | .choice "sigPolicyLocalURI" own => .error <$> ascii own
    | _ => wrongShape "a document"
  return some { specification := ← specificationOf (← part value "spDocSpec"), document }

/-! ## Attributes of PKCS #9 -/

/-- Attributes that a signer can add besides (RFC 2985, 5.3.4, 5.3.5, 5.6.1 and 5.6.2): a nonce or a number, which "will make it possible for the signer to protect against certain attacks, i.e. replay attacks"; "a short synopsis of a message"; and the algorithms that the signer's programs know. [RFC 2985: 5.3.4/3; 5.3.5/3; 5.6.1/1] -/
def idRandomNonce : List Nat := pkcs9 25 ++ [3]
@[inherit_doc idRandomNonce] def idSequenceNumber : List Nat := pkcs9 25 ++ [4]
@[inherit_doc idRandomNonce] def idSigningDescription : List Nat := pkcs9 13
@[inherit_doc idRandomNonce] def idCapabilities : List Nat := pkcs9 15

/-- SMIMECapabilities: a list of algorithms, each with its identifier and with parameters where it has some. RFC 2985, 5.6.2 prints the type "for the sake of completeness" and leaves it to S/MIME, whose module in RFC 5911, 2 has the parameters as optional. [RFC 2985: 5.6.2/2 to 6] -/
def checkCapabilities (own : ByteArray) : Result Unit := do
  let wrong {α : Type} : Result α := throw ⟨"RFC 5911, 2", "the signer's algorithms are no list of algorithms"⟩
  let sequence : Tag := ⟨.universal, 16⟩
  let .constructed tag _ (one :: more) ← readTree own.toList | wrong
  if tag ≠ sequence then wrong
  for one in one :: more do match one with
    | .constructed tag _ (.primitive type _ _ :: rest) => if tag ≠ sequence || type ≠ ⟨.universal, 6⟩ || 1 < rest.length then wrong
    | _ => wrong

/-- Whether those among the signed attributes have one value each, of their type: "RandomNonce ::= OCTET STRING (SIZE(4..MAX))", "SequenceNumber ::= INTEGER (1..MAX)" (RFC 2985, 5.3.4 and 5.3.5) and a string of the directory (RFC 2985, 5.6.1). [RFC 2985: 5.3.4/4 to 7; 5.3.5/4 to 6; 5.6.1/3] -/
def checkPkcs9 (signed : List Attribute) : Result Unit := do
  if let some own ← single signed idRandomNonce "RFC 2985, 5.3.4" then
    if (← octetsIn own .basic).size < 4 then throw ⟨"RFC 2985, 5.3.4", "the nonce has fewer than four octets"⟩
  if let some own ← single signed idSequenceNumber "RFC 2985, 5.3.5" then
    if (← integer (← readIn "PKIX1Algorithms88" "DSAPublicKey" own .basic)) < 1 then throw ⟨"RFC 2985, 5.3.5", "the number of the signature isn't from 1 on"⟩
  if let some own ← single signed idSigningDescription "RFC 2985, 5.6.1" then let _ ← readAs "DirectoryString" own .basic
  (← single signed idCapabilities "RFC 2985, 5.6.2").forM checkCapabilities

/-! ## What the others say -/

/-- To what the signer commits, by its identifier, whose meaning a policy or a register says, with what qualifies it (EN 319 122-1, 5.2.3). [EN 319 122-1: 5.2.3/3, 14] -/
structure Commitment where
  id : List Nat
  qualifiers : List Kinded := []

/-- [EN 319 122-1: 5.2.3/12] -/
def Commitment.read (own : ByteArray) : Result Commitment := do
  let value ← readAdvanced "CommitmentTypeIndication" own
  return { id := ← arcs (← part value "commitmentTypeId"), qualifiers := (← optional value "commitmentTypeQualifier" (each (kindedOf "commitmentQualifierId" "qualifier"))).getD [] }

/-- The characters of a string of the directory. -/
def directoryText (own : Val) : Result (List Nat) := do
  let octets ← writeAs certificates.get "PKIX1Explicit88" "DirectoryString" own
  let some (_, text) := ({ type := [], value := octets } : Pkix.Attribute).string? | wrongShape "a string of the directory"
  return text

/-- Where somebody signed: a country, a place and up to six lines of an address (EN 319 122-1, 5.2.5). [EN 319 122-1: 5.2.5/3] -/
structure Location where
  country : Option (List Nat) := none
  locality : Option (List Nat) := none
  address : Option (List (List Nat)) := none

/-- One of the three has to be there (EN 319 122-1, 5.2.5). [EN 319 122-1: 5.2.5/6, 10, 12; D/33] -/
def Location.read (own : ByteArray) : Result Location := do
  let value ← readAdvanced "SignerLocation" own
  let own : Location := { country := ← optional value "countryName" directoryText, locality := ← optional value "localityName" directoryText, address := ← optional value "postalAddress" (each directoryText) }
  if own.country.isNone && own.locality.isNone && own.address.isNone then throw ⟨"EN 319 122-1, 5.2.5", "the signer's location is empty"⟩
  return own

/-- As whom somebody signed: what they claim, certificates of attributes that an authority has made for them, in X.509's form by their octets and in others by their identifiers, and what others have signed about them (EN 319 122-1, 5.2.6.1). What the attributes mean nobody here knows. [EN 319 122-1: 5.2.6.1/3 to 7, 23, 24, 29 to 32] -/
structure SignerAttributes where
  claimed : List Attribute := []
  certificates : List ByteArray := []
  otherCertificates : List Kinded := []
  assertions : List Kinded := []

/-- An attribute that claims something by an assertion of SAML, which is an OCTET STRING, and an assertion of SAML that somebody else has signed (EN 319 122-1, 5.2.6.2 and 5.2.6.3). [EN 319 122-1: 5.2.6.2/9; 5.2.6.3/1, 3; D/123 to 132] -/
def idClaimedSaml : List Nat := [0, 4, 0, 19122, 1, 2]
@[inherit_doc idClaimedSaml] def idSignedSaml : List Nat := [0, 4, 0, 19122, 3, 0]

/-- Not all of it can be missing, and the lists of certificates and of assertions have something in them if they are there (EN 319 122-1, 5.2.6.1). An assertion of SAML is the one value of its attribute, and an OCTET STRING (EN 319 122-1, 5.2.6.2 and 5.2.6.3). [EN 319 122-1: 5.2.6.1/10, 28, 33, 39; 5.2.6.2/2, 3, 6 to 8; 5.2.6.3/2] -/
def SignerAttributes.read (own : ByteArray) : Result SignerAttributes := do
  let value ← readAdvanced "SignerAttributeV2" own
  let names := ["claimedAttributes", "certifiedAttributesV2", "signedAssertions"]
  if names.all fun name => (value.component? name).isNone then throw ⟨"EN 319 122-1, 5.2.6.1", "the signer's attributes are empty"⟩
  if (names.drop 1).any fun name => match value.component? name with | some (.list []) => true | _ => false then throw ⟨"EN 319 122-1, 5.2.6.1", "a list of the signer's attributes is empty"⟩
  let claimed := (← optional value "claimedAttributes" (each attributeOf)).getD []
  for one in claimed do if one.type = idClaimedSaml then match one.values with
    | [own] => let _ ← octetsIn own .basic
    | _ => throw ⟨"EN 319 122-1, 5.2.6.2", "an assertion isn't the one value of its attribute"⟩
  let assertions := (← optional value "signedAssertions" (each (kindedOf "signedAssertionID" "signedAssertion"))).getD []
  for (id, own) in assertions do if id = idSignedSaml then match own with
    | some own => let _ ← octetsIn own .basic
    | none => throw ⟨"EN 319 122-1, 5.2.6.3", "a signed assertion isn't there"⟩
  let certified := (← optional value "certifiedAttributesV2" (each .ok)).getD []
  let certificates ← certified.filterMapM fun
    | .choice "attributeCertificate" own => some <$> writeAs messages.get "PKIXAttributeCertificate" "AttributeCertificate" own
    | _ => return none
  let otherCertificates ← certified.filterMapM fun
    | .choice "otherAttributeCertificate" own => some <$> kindedOf "otherAttributeCertID" "otherAttributeCert" own
    | _ => return none
  return { claimed, certificates, otherCertificates, assertions }

/-- Whether a text names a type of media as MIME does: a type and a subtype with `/` between them, which are tokens, and maybe parameters behind `;` (see RFC 9110, 8.3.1), by itself, or in the field `Content-Type` of a whole header (EN 319 122-1, 5.2.4.2 and E.3). [EN 319 122-1: 5.2.4.2/14; E.3/5 to 11] -/
def isMediaType (own : String) : Bool :=
  let isToken (c : Char) : Bool := c.isAlphanum || "!#$%&'*+-.^_`|~".toList.contains c
  let isSpace (c : Char) : Bool := c = ' ' || c = '\t' || c = '\r'
  let bare (own : List Char) : List Char := ((own.dropWhile isSpace).reverse.dropWhile isSpace).reverse
  let isNamed (own : List Char) : Bool :=
    let own := bare (own.takeWhile (· ≠ ';'))
    let (type, rest) := (own.takeWhile (· ≠ '/'), own.dropWhile (· ≠ '/'))
    !type.isEmpty && type.all isToken && 1 < rest.length && (rest.drop 1).all isToken
  let field := "content-type:".toList
  isNamed own.toList || (own.splitOn "\n").any fun line => (line.toList.take field.length).map Char.toLower = field && isNamed (line.toList.drop field.length)

/-- The type of the signed content (EN 319 122-1, 5.2.4.2). [EN 319 122-1: 5.2.4.2/4, 8, 13] -/
def mimeTypeOf (own : ByteArray) : Result String := do
  let text := String.ofList ((← characters (← readAdvanced "MimeType" own)).map Char.ofNat)
  if !isMediaType text then throw ⟨"EN 319 122-1, 5.2.4.2", "the type of the content is no type of media"⟩
  return text

/-- What the innermost content of messages in one another is, with a description, which has to say how plain data are shown (EN 319 122-1, 5.2.4.1; RFC 5035, A). [EN 319 122-1: 5.2.4.1/4, 7, 9, 10] -/
structure ContentHints where
  description : Option (List Nat)
  type : List Nat

/-- [EN 319 122-1: 5.2.4.1/6, 11] -/
def ContentHints.read (own : ByteArray) : Result ContentHints := do
  let value ← readEss "ContentHints" own
  -- UTF8String is a string of octets in the notation of 1988.
  let text (own : Val) : Result (List Nat) := do
    let some text := String.fromUTF8? (← octets own) | throw ⟨"RFC 5035, A", "the description of a content is no text of UTF-8"⟩
    return text.toList.map (·.toNat)
  let own : ContentHints := { description := ← optional value "contentDescription" text, type := ← arcs (← part value "contentType") }
  if own.type = idData && own.description.all (·.isEmpty) then throw ⟨"EN 319 122-1, 5.2.4.1", "nothing says how plain data are to be shown"⟩
  return own

/-- A link from one signed message to another (EN 319 122-1, 5.2.11): the type of its content, its identifier and its signature (RFC 5035, A). [EN 319 122-1: 5.2.11/3, 6] -/
structure ContentReference where
  type : List Nat
  identifier : ByteArray
  signature : ByteArray

/-- [EN 319 122-1: 5.2.11/5] -/
def ContentReference.read (own : ByteArray) : Result ContentReference := do
  let value ← readEss "ContentReference" own
  return { type := ← arcs (← part value "contentType"), identifier := ← octets (← part value "signedContentIdentifier"), signature := ← octets (← part value "originatorSignatureValue") }

/-- What somebody calls a content by, in order to refer to it later (EN 319 122-1, 5.2.12). [EN 319 122-1: 5.2.12/3, 5] -/
def SignerInfo.contentIdentifier (own : SignerInfo) : Result (Option ByteArray) := do (← own.advanced .identifier).mapM fun own => do octets (← readEss "ContentIdentifier" own)

/-- Whether a link leads to a signature over a content of some type (EN 319 122-1, 5.2.11 and 5.2.12). [EN 319 122-1: 5.2.11/7] -/
def ContentReference.isOf (own : ContentReference) (type : List Nat) (signer : SignerInfo) : Result Bool := do
  return own.type = type && own.signature = signer.signature && (← signer.contentIdentifier) = some own.identifier

/-- A stamp of the content from before it was signed: of the octets of the content without tag and length, or of those that are elsewhere (EN 319 122-1, 5.2.8). [EN 319 122-1: 5.2.8/3, 6, 11 to 14] -/
def checkContentStamp (own content : ByteArray) : Result Tsp.Token := do
  let token ← Tsp.Token.read own
  token.covers content
  return token

/-- The stamps on a signature as EN 319 122-1, 5.3 has them, one in each attribute, which isn't signed. Others are as if they weren't there. [EN 319 122-1: 5.3/2, 5] -/
def SignerInfo.withSingleStamps (own : SignerInfo) : SignerInfo :=
  { own with unsignedAttributes := own.unsignedAttributes.map (·.filter fun one => one.type ≠ Tsp.idTimeStampToken || one.values.length = 1) }

/-! ## All of them -/

/-- What the advanced attributes of a signature say, each read and found right, and for a stamp of the content the token (EN 319 122-1, 5.2). -/
structure AdvancedFacts where
  commitment : Option Commitment := none
  mimeType : Option String := none
  location : Option Location := none
  signer : Option SignerAttributes := none
  contentStamp : Option Tsp.Token := none
  policy : Option SignaturePolicy := none
  policyStore : Option PolicyStore := none
  hints : Option ContentHints := none
  reference : Option ContentReference := none
  identifier : Option ByteArray := none

/-- The facts of a signature over a content, or, with `isCounter`, over another signature, which has no type and no hints at one (EN 319 122-1, 5.2.4.1 and 5.2.4.2). What is asked of all of them:
- the attribute for the signer's certificate says no policies, and its second version has another hash function than SHA-1 (EN 319 122-1, 5.2.2.2 and 5.2.2.3);
- an attribute that claims something by SAML stands only among the signer's attributes (EN 319 122-1, 5.2.6.2);
- a stored policy is the one that is signed (EN 319 122-1, 5.2.10);
- attributes of PKCS #9 have their own values (`checkPkcs9`).
[EN 319 122-1: 5.2.2.2/7; 5.2.2.3/3, 8; 5.2.4.1/3; 5.2.4.2/3; 5.2.6.2/4; 5.2.10/20] -/
def SignerInfo.advancedFacts (own : SignerInfo) (content : ByteArray) (isCounter : Bool := false) : Result AdvancedFacts := do
  let signed := own.signedAttributes.getD []
  if (← signingCertificates own).any (·.policies.isSome) then throw ⟨"EN 319 122-1, 5.2.2", "the signer's certificate comes with policies"⟩
  if let some second ← (← single signed idSigningCertificateV2 "RFC 5035, 3").mapM (SigningCertificate.read true) then
    if second.certificates.any (·.hash.oid = Rsa.DigestAlgorithm.sha1.oid) then throw ⟨"EN 319 122-1, 5.2.2.3", "the signer's certificate is named by SHA-1 in the second version"⟩
  if (signed ++ own.unsignedAttributes.getD []).any (·.type = idClaimedSaml) then throw ⟨"EN 319 122-1, 5.2.6.2", "an assertion of SAML stands outside of the signer's attributes"⟩
  checkPkcs9 signed
  let facts : AdvancedFacts := {
    commitment := ← (← own.advanced .commitment).mapM Commitment.read, mimeType := ← (← own.advanced .mimeType).mapM mimeTypeOf, location := ← (← own.advanced .location).mapM Location.read
    signer := ← (← own.advanced .signer).mapM SignerAttributes.read, contentStamp := ← (← own.advanced .contentStamp).mapM (checkContentStamp · content), policy := ← (← own.advanced .policy).mapM SignaturePolicy.read
    policyStore := ← own.policyStore, hints := ← (← own.advanced .hints).mapM ContentHints.read, reference := ← (← own.advanced .reference).mapM ContentReference.read, identifier := ← own.contentIdentifier }
  if isCounter && facts.hints.isSome then throw ⟨"EN 319 122-1, 5.2.4.1", "a signature on a signature hints at a content"⟩
  if isCounter && facts.mimeType.isSome then throw ⟨"EN 319 122-1, 5.2.4.2", "a signature on a signature has a type of media"⟩
  if let (some policy, some store) := (facts.policy, facts.policyStore) then if let .ok document := store.document then policy.isOf document
  return facts

/-- The facts of every signature of a message of CMS, which has one at least (EN 319 122-1, 4.1 and 4.6), each with those of the signatures on it (EN 319 122-1, 5.2.7). A content that isn't in the message is given. [EN 319 122-1: 4.1/1, 2; 4.6/3, 4; 5.2.7/3] -/
def SignedData.advancedFacts (own : SignedData) (content : Option ByteArray := none) : Result (List (AdvancedFacts × List AdvancedFacts)) := do
  if own.signers.isEmpty then throw ⟨"EN 319 122-1, 4.6", "nobody has signed the message"⟩
  let some content := own.content.content.or content | throw ⟨"RFC 5652, 5.2", "the content isn't in the message"⟩
  own.signers.mapM fun one => do return (← one.advancedFacts content, ← (← one.countersignatures).mapM (·.advancedFacts one.signature true))

/-- The notices that whoever validates a signature should show, by the policy of that: each by its text, and by the organization that has it with its numbers (EN 319 122-1, 5.2.9.2). [EN 319 122-1: 5.2.9.2/5, 27] -/
def AdvancedFacts.notices (own : AdvancedFacts) : List (Option (List Nat × List Int) × Option (List Nat)) :=
  (own.policy.elim [] (·.qualifiers)).filterMap fun | .notice reference text => some (reference, text) | _ => none

end Crypto.Cms
