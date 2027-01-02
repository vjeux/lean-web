import NodeHost.Openssl.CertificateKeys
import NodeHost.Stack
import Unicode.Gen.Editions
import Unicode.Idna.Processing
import Unicode.Normalization.Stability

/-!
# What the extensions of a certificate say, and who has issued it

Which octets are an extension of a kind, and what it says, is by RFC 5280, 4.2 (`Crypto.Pkix`), and when two names are the same by its 7.1. What a caller sees is by X509V3_get_d2i(3), X509_check_ca(3), X509_check_issued(3),
ASN1_TYPE_get(3), d2i_X509(3) and X509_get_default_cert_file(3). The errors, and what no page says, are by
[`crypto/x509/v3_lib.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/x509/v3_lib.c), [`crypto/x509/v3_purp.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/x509/v3_purp.c),
[`crypto/x509/v3_genn.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/x509/v3_genn.c), [`crypto/asn1/a_type.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/asn1/a_type.c),
[`crypto/asn1/a_d2i_fp.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/asn1/a_d2i_fp.c) and [`include/internal/common.h`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/include/internal/common.h).

C++ looks into a general name, a description of a way and a value of any type by itself, so these are structures in its memory.
-/

namespace NodeHost.Openssl.CertificateParts

open Node.Cpp (M Ptr alloc load store undefined unsupported)
open Crypto.Ber (Tlv)
open Crypto.Pkix (Content)
open NodeProgram.Gen (at_ACCESS_DESCRIPTION_st_location at_ACCESS_DESCRIPTION_st_method at_GENERAL_NAME_st_d at_asn1_type_st_value at_otherName_st_value)

/-! ## Names that are the same (RFC 5280, 7.1) -/

def unicode : _root_.Unicode.Database := _root_.Unicode.v17_0_0

/-- Whether a character is mapped to nothing by RFC 4518, 2.2, which lists them: some hyphens, joiners and selectors, and "[a]ll other control code (e.g., Cc) points or code points with a control function". -/
def isNothing (c : Nat) : Bool :=
  let within (a b : Nat) := a ≤ c && c ≤ b
  [0xAD, 0x1806, 0x34F, 0xFFFC, 0x200B, 0x6DD, 0x70F, 0x180E, 0xFEFF, 0xE0001].contains c || within 0x180B 0x180D || within 0xFE00 0xFE0F || within 0 8 || within 0xE 0x1F || within 0x7F 0x84 || within 0x86 0x9F || within 0x200C 0x200F ||
    within 0x202A 0x202E || within 0x2060 0x2063 || within 0x206A 0x206F || within 0xFFF9 0xFFFB || within 0x1D173 0x1D17A || within 0xE0020 0xE007F
/-- The ones that are mapped to a space (RFC 4518, 2.2). -/
def isSpace (c : Nat) : Bool := (9 ≤ c && c ≤ 13) || c == 0x85 || c == 0x20 || c == 0xA0 || c == 0x1680 || (0x2000 ≤ c && c ≤ 0x200A) || c == 0x2028 || c == 0x2029 || c == 0x202F || c == 0x205F || c == 0x3000

/-- Case folding "as specified in Appendix B.2 of [RFC3454]" for Unicode 3.2, which that text makes from the full folding with "b = NormalizeWithKC(Fold(a)); c = NormalizeWithKC(Fold(b)); if c is not the same as b, add a mapping for
"a to c"" (RFC 3454, 3.2). A character that version had not is one that the preparation refuses. Some letters got small ones only later, as `Ⴀ` did, and that version folds them to nothing else. -/
def fold (c : Nat) : List Nat :=
  let own (c : Nat) : List Nat := let all := unicode.caseFolding c; if all.all (unicode.isAssignedIn (3, 2)) then all else [c]
  let once (all : List Nat) := unicode.normalizeAsIn (3, 2) .nfkc (all.flatMap own)
  let (b, twice) := (once [c], once (once [c]))
  if twice == b then own c else twice
/-- What the preparation refuses (RFC 4518, 2.4): characters that Unicode 3.2 has not, those that change how others are shown, private ones, what is no character, and U+FFFD. -/
def isProhibited (c : Nat) : Bool :=
  !unicode.isAssignedIn (3, 2) c || [0x340, 0x341, 0xFFFD].contains c || (0xE000 ≤ c && c ≤ 0xF8FF) || 0xF0000 ≤ c || (0xD800 ≤ c && c ≤ 0xDFFF) || (0xFDD0 ≤ c && c ≤ 0xFDEF) || c % 0x10000 ≥ 0xFFFE

/-- "[C]onforming implementations MUST perform the six-step string preparation algorithm described in [RFC4518] for each attribute of type DirectoryString" (RFC 5280, 7.1). Characters of a TeletexString are its octets. -/
def prepare : Crypto.Pkix.Preparation := fun _ own =>
  let mapped := (own.filter (!isNothing ·)).flatMap fun c => if isSpace c then [0x20] else fold c
  let whole := unicode.normalizeAsIn (3, 2) .nfkc mapped
  if whole.any isProhibited then none else some (Crypto.Pkix.withoutSpaces (_root_.Unicode.Idna.isMark unicode) whole)

/-- Whether two names are the same. -/
def areSame (a b : Crypto.Pkix.Name) : Bool := Crypto.Pkix.Name.matches prepare a b

/-! ## Who is a CA, and who has issued a certificate -/

/-- What `X509_check_ca(3)` and `X509_check_issued(3)` ask of a certificate (`ossl_x509v3_cache_extensions`). -/
structure Facts where
  serial : Int
  (issuer subject : Crypto.Pkix.Name)
  all : List Crypto.Pkix.Extension
namespace Facts
def pick {α : Type} (own : Facts) (pick : Content → Option α) : Option α := Crypto.Pkix.pickContent own.all pick
def keyUsage (own : Facts) : Option (List Crypto.Pkix.KeyUse) := own.pick fun | .keyUsage one => some one | _ => none
def basicConstraints (own : Facts) : Option Crypto.Pkix.BasicConstraints := own.pick fun | .basicConstraints one => some one | _ => none
def subjectKey (own : Facts) : Option ByteArray := own.pick fun | .subjectKeyIdentifier one => some one | _ => none
def issuerKey (own : Facts) : Option Crypto.Pkix.AuthorityKeyIdentifier := own.pick fun | .authorityKeyIdentifier one => some one | _ => none
end Facts

/-- These, when each extension that the library knows can be read. -/
def whole (p : Ptr) : M (Option Facts) := do
  let parts ← Certificates.at_ p
  let own : Facts := { serial := ← Asn1.integerAt parts.serial, issuer := ← Certificates.nameOf parts.issuer, subject := ← Certificates.nameOf parts.subject, all := ← Certificates.extensionsOf p }
  let isReadable := own.all.all fun one => match one.content? with
    | some (.error _) => false
    | some (.ok (.keyUsage uses)) => !uses.isEmpty
    | _ => true
  return if isReadable then some own else none

/-- The error for a certificate that isn't complete (X509_check_issued(3)), of the part for extensions. -/
def refuse : M Unit := raise 34 158  -- `ERR_LIB_X509V3`, `X509V3_R_INVALID_CERTIFICATE`

/-- The kind of certificate that Netscape's extension says, `1` for a CA of any of three kinds. -/
def isNetscapeCa (own : Facts) : Bool := own.all.any fun one =>
  one.id == [2, 16, 840, 1, 113730, 1, 1] && match Crypto.Ber.readTlv (one.value.size + 1) one.value.toList with
    | .ok (tree, _) => match Crypto.Ber.bitsIn 1000 tree with
      | .ok bits => (bits.drop 5).take 3 |>.any id
      | .error _ => false
    | .error _ => false

/-- Whether an algorithm for signatures is one for a key, by what each is made of. -/
def isFor (algorithm key : Ptr) : M Int32 := do
  if key == .null then return 24  -- `X509_V_ERR_NO_ISSUER_PUBLIC_KEY`
  let some (_, kind) := CertificateKeys.signatureParts? (← Objects.number (← Certificates.algorithmAt algorithm).1).toNatClampNeg | return 76  -- `X509_V_ERR_UNSUPPORTED_SIGNATURE_ALGORITHM`
  let is (name : String) : M Bool := do return (← KeyItems.isA key (← textOf name)) == 1
  return if (← is (shortName kind)) || (kind = 912 && (← is "RSA")) then 0 else 77  -- `X509_V_ERR_SIGNATURE_ALGORITHM_MISMATCH`

/-- The key of a certificate for these questions, whose errors nobody sees. -/
def quietKey (p : Ptr) : M Ptr := do
  let _ ← mark
  let key ← CertificateKeys.ofCertificate p
  let _ ← popToMark
  return key

/-- The identifier of a key and the number that a certificate says of its issuer, beside those that the issuer has (`X509_check_akid`). -/
def hasIssuerKey (issuer subject : Facts) : Int32 := match subject.issuerKey with
  | none => 0
  | some own =>
    if own.key.any fun key => issuer.subjectKey.any (· != key) then 30  -- `X509_V_ERR_AKID_SKID_MISMATCH`
    else if own.serial.any (· != issuer.serial) then 31  -- `X509_V_ERR_AKID_ISSUER_SERIAL_MISMATCH`
    else match (own.issuer.getD []).findSome? fun | .directory name => some name | _ => none with
      | some name => if areSame name issuer.issuer then 0 else 31
      | none => 0

/-- `X509_check_ca(3)`. "If the basic constraints extension is not present in a version 3 certificate", a certificate can still be one of a CA by its key usage; the answers 3 to 5 are this library's. -/
def checkCa (p : Ptr) : M Int32 := do
  let some own ← whole p | do
    refuse
    return 0
  if own.keyUsage.any fun uses => !uses.contains .keyCertSign then return 0
  if let some constraints := own.basicConstraints then return if constraints.isCa then 1 else 0
  let parts ← Certificates.at_ p
  let isItself ← do
    if !(areSame own.issuer own.subject && hasIssuerKey own own == 0) then pure false
    else pure ((← isFor parts.innerAlgorithm (← quietKey p)) == 0)
  if parts.version == 0 && isItself then return 3
  if own.keyUsage.isSome then return 4
  return if isNetscapeCa own then 5 else 0

/-- `X509_check_issued(3)`: 0 when a certificate can have been issued with another one, or the first thing that says no. -/
def checkIssued (issuer subject : Ptr) : M Int32 := do
  let (one, other) := (← Certificates.at_ issuer, ← Certificates.at_ subject)
  if !areSame (← Certificates.nameOf one.subject) (← Certificates.nameOf other.issuer) then return 29  -- `X509_V_ERR_SUBJECT_ISSUER_MISMATCH`
  let (some own, some theirs) := (← whole issuer, ← whole subject) | do
    refuse
    return 1  -- `X509_V_ERR_UNSPECIFIED`
  let found := hasIssuerKey own theirs
  if found != 0 then return found
  let found ← isFor other.innerAlgorithm (← quietKey issuer)
  if found != 0 then return found
  return if own.keyUsage.any fun uses => !uses.contains .keyCertSign then 32 else 0  -- `X509_V_ERR_KEYUSAGE_NO_CERTSIGN`

/-! ## Values of any type: `ASN1_TYPE` -/

def newAny (kind : Int32 := -1) (value : Ptr := .null) : M Ptr := do
  let p ← alloc 16
  store p kind
  store (p +ₚ at_asn1_type_st_value) value
  return p
def anyAt (p : Ptr) : M (Int32 × Ptr) := return (← load Int32 p, ← load Ptr (p +ₚ at_asn1_type_st_value))
/-- `ASN1_TYPE_free(3)` -/
def freeAnyAt (p : Ptr) : M Unit := do
  if p == .null then return
  let (kind, value) ← anyAt p
  Asn1.freeAny kind value
  Node.Cpp.free p
/-- `ASN1_TYPE_get(3)`: the kind, and 0 when there is no value. -/
def anyKind (p : Ptr) : M Int32 := do
  let (kind, value) ← anyAt p
  return if kind == 1 || kind == 5 || value != .null then kind else 0
/-- `ASN1_TYPE_set1(3)`: the value is a copy of the one that is given. A BOOLEAN is TRUE for every pointer but null. -/
def setAny (p : Ptr) (kind : Int32) (value : Ptr) : M Int32 := do
  let copy ← if kind == 1 then pure (.address (if value == .null then 0 else 0xFF))
    else if kind == 5 || value == .null then pure .null
    else if kind == 6 then Objects.ofOctets (← Objects.octetsAt value)
    else Asn1.newString (← Asn1.kind value) (← Asn1.octets value) (← load Int64 (value +ₚ 16))
  let (before, old) ← anyAt p
  Asn1.freeAny before old
  store p kind
  store (p +ₚ at_asn1_type_st_value) copy
  return 1
/-- `i2d_ASN1_TYPE(3)` -/
def anyToOctets (p to_ : Ptr) : M Int32 := do
  if p == .null then return 0
  let (kind, value) ← anyAt p
  Asn1.handOut (← Asn1.anyOctets kind value) to_
/-- `d2i_ASN1_SEQUENCE_ANY`: the values in a SEQUENCE, one after the other. -/
def anyOfRow (to_ from_ : Ptr) (n : Int64) : M Ptr := do
  let place ← load Ptr from_
  let own ← readBytes place n.toNatClampNeg
  let fail : M Ptr := do
    Certificates.raiseAll (Templates.whyNot (.many false .any) "ASN1_SEQUENCE_ANY" own.toList)
    return .null
  let .ok (tree, rest) := Crypto.Ber.readTlv (own.size + 1) own.toList | fail
  if tree.tag != ⟨.universal, 16⟩ || !Asn1.isValue 1000 tree then return ← fail
  let all ← Stack.new
  for one in Certificates.partsOf tree do
    let (kind, value) ← Asn1.anyOf one
    let _ ← Stack.push all (← newAny kind value)
  store from_ (place +ₚ (own.size - rest.length))
  if to_ != .null then store to_ all
  return all

/-! ## Extensions as structures -/

/-- A general name (RFC 5280, 4.2.1.6), by its tree: its form, and what it is. -/
def newGeneral (own : Tlv) : M Ptr := do
  let form := own.tag.number
  let value ← match form, Certificates.partsOf own with
    | 0, [type, value] => do
      let p ← alloc 16
      store p (← Asn1.objectOf type)
      let some inside := (Certificates.partsOf value).head? | undefined "a name of another kind without a value"
      let (kind, inside) ← Asn1.anyOf inside
      store (p +ₚ at_otherName_st_value) (← newAny kind inside)
      pure p
    | 1, _ | 2, _ | 6, _ => Asn1.newString 22 (← Asn1.contentsOf own)
    | 7, _ => Asn1.newString 4 (← Asn1.contentsOf own)
    | 8, _ => Asn1.objectOf own
    | 4, [name] => Certificates.newName name
    | _, _ => Asn1.newString 16 (Asn1.wholeOf own)
  let p ← alloc 16
  store p (Int32.ofNat form)
  store (p +ₚ at_GENERAL_NAME_st_d) value
  return p
/-- `GENERAL_NAME_free(3)` -/
def freeGeneral (p : Ptr) : M Unit := do
  if p == .null then return
  let (form, value) := (← load Int32 p, ← load Ptr (p +ₚ at_GENERAL_NAME_st_d))
  if form == 0 then
    Objects.free (← load Ptr value)
    freeAnyAt (← load Ptr (value +ₚ at_otherName_st_value))
    Node.Cpp.free value
  else if form == 4 then Certificates.freeName value
  else if form == 8 then Objects.free value
  else Asn1.freeString value
  Node.Cpp.free p

/-- A description of a way (RFC 5280, 4.2.2.1): what it is for, and where. -/
def newAccess (own : Tlv) : M Ptr := do match Certificates.partsOf own with
  | [method, location] => do
    let p ← alloc 16
    store (p +ₚ at_ACCESS_DESCRIPTION_st_method) (← Asn1.objectOf method)
    store (p +ₚ at_ACCESS_DESCRIPTION_st_location) (← newGeneral location)
    return p
  | _ => undefined "a description of a way that is none"
/-- `ACCESS_DESCRIPTION_free(3)` -/
def freeAccess (p : Ptr) : M Unit := do
  if p == .null then return
  Objects.free (← load Ptr (p +ₚ at_ACCESS_DESCRIPTION_st_method))
  freeGeneral (← load Ptr (p +ₚ at_ACCESS_DESCRIPTION_st_location))
  Node.Cpp.free p

open Certificates (one)
/-- The types of the extensions in the errors. -/
def directoryType : Templates.Item := .strings "DIRECTORYSTRING" [12, 19, 20, 28, 30]
def generalType : Templates.Item := .choice "GENERAL_NAME" [
  one "d.otherName" (.sequence "OTHERNAME" [one "type_id" (.simple 6), one "value" .any false (some 0)]) false none (some 0), one "d.rfc822Name" (.simple 22) false none (some 1), one "d.dNSName" (.simple 22) false none (some 2),
  one "d.x400Address" (.simple 16) false none (some 3), one "d.directoryName" Certificates.nameType false (some 4),
  one "d.ediPartyName" (.sequence "EDIPARTYNAME" [one "nameAssigner" directoryType true (some 0), one "partyName" directoryType false (some 1)]) false none (some 5), one "d.uniformResourceIdentifier" (.simple 22) false none (some 6),
  one "d.iPAddress" (.simple 4) false none (some 7), one "d.registeredID" (.simple 6) false none (some 8)]
def accessType : Templates.Item := .sequence "ACCESS_DESCRIPTION" [one "method" (.simple 6), one "location" generalType]

/-- The extensions that somebody can ask for here, by their numbers: the type in RFC 5280, the one of the library, and how each element becomes a structure. -/
def rows (number : Int32) : Option (String × Templates.Item × (Tlv → M Ptr)) :=
  if number == 85 then some ("SubjectAltName", generalType, newGeneral) else if number == 86 then some ("IssuerAltName", generalType, newGeneral)
  else if number == 126 then some ("ExtKeyUsageSyntax", .simple 6, Asn1.objectOf) else if number == 177 then some ("AuthorityInfoAccessSyntax", accessType, newAccess) else none

/-- `X509V3_EXT_d2i(3)`: "returns a pointer to an extension specific structure or NULL if the extension could not be decoded (invalid syntax or not supported)". An extension has the value and nothing behind it (RFC 5280, 4.2). -/
def structure_ (p : Ptr) : M Ptr := do
  let (object, _, value) ← Certificates.extensionAt p
  let number ← Objects.number object
  let some (type, item, make) := rows number | do
    if number == 0 then return .null
    unsupported s!"the structure of the extension {longName number.toNatClampNeg}, which Node never asks for"
  let some (tree, _) ← (do
    let bytes ← Asn1.octets value
    match Crypto.Pkix.readAs type bytes .basic with
    | .ok _ => return (Crypto.Ber.readTlv (bytes.size + 1) bytes.toList).toOption
    | .error _ =>
      match Templates.item (bytes.size + 40) bytes.toList (.many false item) none false with
      | .error why => Certificates.raiseAll why
      | .ok _ => pure ()
      return none) | return .null
  let all ← Stack.new
  for own in Certificates.partsOf tree do let _ ← Stack.push all (← make own)
  return all

/-- `X509_get_ext_d2i(3)`: without a place for which one, "only one occurrence of an extension is permissible", and the status is -2 for several, -1 for none, and else whether it is critical. -/
def structureBy (p : Ptr) (number : Int32) (critical index : Ptr) : M Ptr := do
  let all := (← Certificates.at_ p).extensions
  let say (status : Int32) : M Unit := if critical == .null then pure () else store critical status
  let from_ ← if index == .null then pure 0 else do pure ((← load Int32 index) + 1).toNatClampNeg
  let mut found := []
  for (own, i) in (all.drop from_).zipIdx from_ do
    if (← Objects.number (← Certificates.extensionAt own).1) == number then found := found ++ [(own, i)]
  match found with
  | [] =>
    if index != .null then store index (-1 : Int32)
    say (-1)
    return .null
  | (own, i) :: others =>
    if index != .null then store index (Int32.ofNat i)
    else if !others.isEmpty then
      say (-2)
      return .null
    say (← Certificates.extensionIsCritical own)
    structure_ own

/-! ## The header of a value -/

/-- `ASN1_get_object`: what the identifier and the length of a value say (X.690, 8.1.2 and 8.1.3), and the pointer behind them. It answers with 0x20 for a constructed one, 1 for one without a length, and 0x80 for an error. -/
def header (from_ length number class_ : Ptr) (n : Int64) : M Int32 := do
  let place ← load Ptr from_
  let own ← readBytes place n.toNatClampNeg
  match Templates.headerOf own.toList with
  | .error why =>
    let ((reason, _) :: _) := why | undefined "an error without a reason"
    raise Asn1.ofAsn1 reason
    -- One whose contents end too early says all the same what its header says.
    return if reason = 155 then 0x80 ||| (if (own[0]?).any (· &&& 0x20 != 0) then 0x20 else 0) else 0x80
  | .ok found =>
    store length (Int64.ofNat (found.size.getD 0))
    store number (Int32.ofNat found.number)
    store class_ (Int32.ofNat (64 * found.class_))
    store from_ (place +ₚ (own.size - found.rest.length))
    return (if found.isConstructed then 0x20 else 0) ||| (if found.size.isNone then 1 else 0)

/-! ## Numbers and packed values -/

/-- `ASN1_INTEGER_new(3)` and `ASN1_INTEGER_set_int64(3)` -/
def newNumber : M Ptr := Asn1.newString 2 .empty
def setNumber (p : Ptr) (n : Int64) : M Int32 := do
  let own ← Asn1.newInteger n.toInt
  Node.Cpp.free (← Asn1.data p)
  store p (← Asn1.length own)
  store (p +ₚ 4) (← Asn1.kind own)
  store (p +ₚ 8) (← Asn1.data own)
  Node.Cpp.free own
  return 1

/-- The types whose values `ASN1_item_pack` is asked to write: `X509_ALGOR_it` and `RSA_PSS_PARAMS_it`. -/
def algorithmItem : Ptr := constant 14 0
def limitsItem : Ptr := constant 14 1

/-- The parameters of RSASSA-PSS (RFC 4055, 3.1) that C++ fills in by itself: `hashAlgorithm`, `maskGenAlgorithm`, `saltLength`, `trailerField`, and the digest of the mask. -/
def newLimits : M Ptr := do
  let p ← alloc 40
  for i in List.range 5 do store (p +ₚ 8 * i) Ptr.null
  return p
def freeLimits (p : Ptr) : M Unit := do
  if p == .null then return
  for i in [0, 1, 4] do Certificates.freeAlgorithm (← load Ptr (p +ₚ 8 * i))
  for i in [2, 3] do Asn1.freeString (← load Ptr (p +ₚ 8 * i))
  Node.Cpp.free p
def limitsOctets (p : Ptr) : M ByteArray := do
  let mut parts := []
  for i in List.range 4 do
    let one ← load Ptr (p +ₚ 8 * i)
    if one != .null then
      let inside ← if i < 2 then Certificates.algorithmOctets one else Asn1.anyOctets 2 one
      parts := parts ++ [Crypto.Der.tlv (0xA0 + i).toUInt8 inside]
  return Crypto.Der.sequence parts

/-- `ASN1_item_pack(3)`: a value as octets in a string, which is a new one where none is given. -/
def pack (own item to_ : Ptr) : M Ptr := do
  let octets ← if item == algorithmItem then Certificates.algorithmOctets own else if item == limitsItem then limitsOctets own else undefined "a type that is none of ASN1_item_pack's"
  let p ← Asn1.newString 4 octets
  if to_ == .null then return p
  let before ← load Ptr to_
  if before == .null then
    store to_ p
    return p
  Node.Cpp.free (← Asn1.data before)
  store before (← Asn1.length p)
  store (before +ₚ 8) (← Asn1.data p)
  Node.Cpp.free p
  return before

/-! ## Certificates in a BIO -/

/-- As many octets of a BIO as there are, up to a number, and whether it ended with an answer below zero, as one in memory does, and not with 0. -/
def readOctets (asked : Asked) (bio : Ptr) (n : Nat) : M (ByteArray × Bool) := do
  if n = 0 then return (.empty, false)
  let room ← alloc n
  let mut own : ByteArray := .empty
  let mut isBelow := false
  for _ in List.range n do
    if own.size = n then break
    let count ← Bio.read asked bio room (Int32.ofNat (n - own.size))
    if count ≤ 0 then
      isBelow := count < 0
      break
    own := own ++ (← readBytes room count.toNatClampNeg)
  Node.Cpp.free room
  return (own, isBelow)

/-- Why there is no value: `ASN1_R_NOT_ENOUGH_DATA`, `ASN1_R_HEADER_TOO_LONG` and `ASN1_R_TOO_LONG`. -/
def noValue {α : Type} (reason : Nat) : M (Option α) := do
  raise Asn1.ofAsn1 reason
  return none
def tooShort : Nat := 142
def longHeader : Nat := 123
def tooLong : Nat := 155

/-- The identifier of a value in a BIO, and the first octet of its length (X.690, 8.1.2 and 8.1.3). A number above 30 goes on up to an octet below 128, of which five are read at most, two octets or one at a time. -/
def identifierIn (asked : Asked) (bio : Ptr) : (fuel : Nat) → (own : ByteArray) → M (Option ByteArray)
  | 0, _ => noValue longHeader
  | fuel + 1, own => do
    let all := own.toList.drop 1
    let front := all.takeWhile (· ≥ 128)
    if own.data.getD 0 0 &&& 0x1F != 0x1F || front.length + 1 < all.length then return some own
    if 5 < all.length then return ← noValue longHeader
    let wanted := if front.length = all.length then 2 else 1
    let (more, _) ← readOctets asked bio wanted
    if more.size < wanted then return ← noValue tooShort
    identifierIn asked bio fuel (own ++ more)

/-- The octets of one value in a BIO (X.690, 8.1), no more than it has: its header first, and then its contents. A value without a length goes on up to its end. What is no value has the octets that were read up to there. A BIO with nothing in
it has none, which is no error when it says 0 for its end (`asn1_d2i_read_bio`). -/
def valueIn (asked : Asked) (bio : Ptr) : (fuel : Nat) → (open_ : Nat) → (before : ByteArray) → M (Option ByteArray)
  | 0, _, _ => undefined "values in values without an end"
  | fuel + 1, open_, before => do
    let (first, isBelow) ← readOctets asked bio 2
    if first.isEmpty && before.isEmpty && !isBelow then return none
    if first.size < 2 then return ← noValue tooShort
    let some first ← identifierIn asked bio 8 first | return none
    let size := first.toList.getLast!.toNat
    if 0x88 < size then return ← noValue tooLong
    let (more, _) ← if 0x80 < size then readOctets asked bio (size - 0x80) else pure (.empty, false)
    if 0x80 < size && more.size < size - 0x80 then return ← noValue tooShort
    let number := ((first.toList.drop 1).dropLast.foldl (fun n b => 128 * n + b.toNat % 128) 0)
    if 2 ^ 31 ≤ number || (size = 0x80 && first.data.getD 0 0 &&& 0x20 == 0) then return ← noValue longHeader
    let own := before ++ first ++ more
    if size = 0x80 then return ← valueIn asked bio fuel (open_ + 1) own
    let n := if size < 0x80 then size else Crypto.toNatBE more
    if 2 ^ 63 ≤ n then return ← noValue longHeader
    if 2 ^ 31 ≤ n then return ← noValue tooLong
    let (inside, _) ← readOctets asked bio n
    if inside.size < n then return ← noValue tooShort
    let open_ := if first.data.getD 0 0 == 0 && n = 0 then open_ - 1 else open_
    if open_ = 0 then return some (own ++ inside) else valueIn asked bio fuel open_ (own ++ inside)

/-- `d2i_X509_bio(3)` -/
def ofBio (asked : Asked) (bio to_ : Ptr) : M Ptr := do
  let some own ← valueIn asked bio 100000 0 .empty | return .null
  Certificates.place (← Certificates.read own) to_ .null
/-- `i2d_X509_bio(3)` -/
def certificateToBio (asked : Asked) (bio p : Ptr) : M Int32 := do CertificateKeys.toBio asked bio (← Certificates.octetsOf (← Certificates.at_ p))

/-- A block of PEM (RFC 7468) for a BIO. -/
def writeBlock (asked : Asked) (bio : Ptr) (label : String) (own : ByteArray) : M Int32 := do CertificateKeys.toBio asked bio (Crypto.Encoding.Pem.write ⟨label, own⟩).toUTF8
/-- `PEM_write_bio_X509(3)` and `PEM_write_bio_X509_PUBKEY` -/
def certificateToPem (asked : Asked) (bio p : Ptr) : M Int32 := do writeBlock asked bio "CERTIFICATE" (← Certificates.octetsOf (← Certificates.at_ p))
def infoToPem (asked : Asked) (bio p : Ptr) : M Int32 := do writeBlock asked bio "PUBLIC KEY" (← Certificates.keyInfoOctets p)

/-! ## Where the library looks for certificates -/

/-- The directory of the library's settings (`OPENSSLDIR`), which is chosen when a library is built: the pinned Node for Linux on x86-64 says this one (`X509_get_default_cert_dir(3)`). -/
def directory : String := "/etc/ssl"
/-- `X509_get_default_cert_file(3)`, `X509_get_default_cert_dir(3)` and the variables of the environment for them -/
def defaultFile : M Ptr := textOf (directory ++ "/cert.pem")
def defaultDirectory : M Ptr := textOf (directory ++ "/certs")
def fileVariable : M Ptr := textOf "SSL_CERT_FILE"
def directoryVariable : M Ptr := textOf "SSL_CERT_DIR"

/-- `X509_verify_cert_error_string(3)` -/
def resultText (n : Int64) : M Ptr := textOf (((if n < 0 then none else Gen.verifications.lookup n.toNatClampNeg)).getD "unknown certificate verification error")

end NodeHost.Openssl.CertificateParts
