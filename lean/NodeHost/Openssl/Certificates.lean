import Crypto.Pkix.Certificate
import NodeHost.Openssl.Asn1
import NodeHost.Openssl.Digests
import NodeHost.Openssl.Pem
import NodeHost.Openssl.Templates

/-!
# Certificates, as Node's C++ gets them

Whether octets are a certificate is by RFC 5280, 4.1 and A.1, and by the basic encoding rules of X.690, for d2i_X509(3) says that these functions understand them. `Crypto.Pkix.readAs` says it. Every part that a caller can ask for
is made at once and lasts as long as its certificate. What a caller sees is by d2i_X509(3), X509_get0_notBefore(3), X509_get_subject_name(3), X509_NAME_ENTRY_get_object(3), X509v3_get_ext_by_NID(3), X509_EXTENSION_set_object(3),
X509_ALGOR_dup(3), X509_cmp(3) and X509_digest(3), and what no page says by
[`crypto/x509/x_x509.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/x509/x_x509.c), [`crypto/x509/x_name.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/x509/x_name.c),
[`crypto/x509/x509_cmp.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/x509/x509_cmp.c) and [`crypto/x509/x509_v3.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/x509/x509_v3.c).
-/

namespace NodeHost.Openssl.Certificates

open Node.Cpp (M Ptr alloc load store undefined)
open Crypto.Ber (Tlv)

/-! ## The names of the types and their fields in the errors -/

def one (name : String) (type : Templates.Item) (isOptional : Bool := false) (explicit implicit : Option Nat := none) : Templates.Field := .mk name type isOptional explicit implicit

def partsOf : Tlv → List Tlv
  | .constructed _ _ parts => parts
  | .primitive .. => []

/-- The kinds of strings whose characters count when two names are compared (`ASN1_MASK_CANON`). -/
def comparedKinds : List Nat := [12, 19, 20, 22, 26, 28, 30]
/-- A name is taken only when it can be compared, so every string in it has to have characters (`x509_name_canon`). The errors of what fails first. -/
def whyNoName (own : Templates.Octets) : Templates.Wrong := match Crypto.Ber.readTlv (own.length + 1) own with
  | .error _ => []
  | .ok (name, _) =>
    let wrong : Option Nat := ((partsOf name).flatMap partsOf).findSome? fun pair => do
      let value ← (partsOf pair)[1]?
      guard (value.tag.class == .universal && comparedKinds.contains value.tag.number)
      let contents ← (Crypto.Ber.octetsIn 1000 value).toOption
      match Asn1.utf8Of (Int32.ofNat value.tag.number) (toBytes contents) with
      | .error why => why
      | .ok _ => none
    (wrong.map (·, "")).toList

def algorithmType : Templates.Item := .sequence "X509_ALGOR" [one "algorithm" (.simple 6), one "parameter" .any true]
def timeType : Templates.Item := .strings "ASN1_TIME" [23, 24]
def entryType : Templates.Item := .sequence "X509_NAME_ENTRY" [one "object" (.simple 6), one "value" (.strings "ASN1_PRINTABLE" [3, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 28, 29, 30])]
def nameType : Templates.Item := .looked (.many false (.many true entryType)) whyNoName
def extensionType : Templates.Item := .sequence "X509_EXTENSION" [one "object" (.simple 6), one "critical" (.simple 1) true, one "value" (.simple 4)]
def keyInfoType : Templates.Item := .sequence "X509_PUBKEY" [one "algor" algorithmType, one "public_key" (.simple 3)]
def signedType : Templates.Item := .sequence "X509_CINF" [one "version" (.simple 2) true (some 0), one "serialNumber" (.simple 2), one "signature" algorithmType, one "issuer" nameType,
  one "validity" (.sequence "X509_VAL" [one "notBefore" timeType, one "notAfter" timeType]), one "subject" nameType, one "key" keyInfoType, one "issuerUID" (.simple 3) true none (some 1),
  one "subjectUID" (.simple 3) true none (some 2), one "extensions" (.many false extensionType) true (some 3)]
def certificateType : Templates.Item := .sequence "X509" [one "cert_info" signedType, one "sig_alg" algorithmType, one "signature" (.simple 3)]
/-- What can stand behind a trusted certificate, which is the library's own type. -/
def trustType : Templates.Item := .sequence "X509_CERT_AUX" [one "trust" (.many false (.simple 6)) true, one "reject" (.many false (.simple 6)) true none (some 0), one "alias" (.simple 12) true, one "keyid" (.simple 4) true,
  one "other" (.many false algorithmType) true none (some 1)]

def raiseAll (own : Templates.Wrong) : M Unit := own.forM fun (reason, text) => raise Asn1.ofAsn1 reason text

/-- Both names of a certificate: what follows the serial number and the algorithm, and what follows the validity. -/
def namesOf (own : Tlv) : List Tlv :=
  let inside := (partsOf ((partsOf own).headD default)).dropWhile (·.tag == ⟨.context, 0⟩)
  [inside[2]?, inside[4]?].filterMap id

/-- The value of a type of RFC 5280 at the beginning of some octets, by its tree, and how many octets it has; or the errors. `names` are the names in it, which are taken only when they can be compared. -/
def readAs (type : String) (own : Templates.Item) (name : String) (bytes : ByteArray) (names : Tlv → List Tlv := fun _ => []) : M (Option (Tlv × Nat)) := do
  let octets := bytes.toList
  let found := do
    let (tree, rest) ← (Crypto.Ber.readTlv (octets.length + 1) octets).toOption
    let n := octets.length - rest.length
    let _ ← (Crypto.Pkix.readAs type (bytes.extract 0 n) .basic).toOption
    guard (Asn1.isValue 1000 tree)
    guard ((names tree).all fun own => (whyNoName own.write).isEmpty)
    return (tree, n)
  if found.isNone then raiseAll (Templates.whyNot own name octets)
  return found

/-! ## Algorithms: `X509_ALGOR` -/

def wrongTree {α : Type} (what : String) : M α := undefined s!"{what}, and its tree is another one's"

def newAlgorithm (own : Tlv) : M Ptr := do match partsOf own with
  | [type] => newItem (.algorithm (← Asn1.objectOf type) (-1) .null)
  | [type, parameters] => do
    let (kind, value) ← Asn1.anyOf parameters
    newItem (.algorithm (← Asn1.objectOf type) kind value)
  | _ => wrongTree "an algorithm"
def algorithmAt (p : Ptr) : M (Ptr × Int32 × Ptr) := do match ← itemAt p with
  | .algorithm object kind value => return (object, kind, value)
  | _ => wrongTree "an algorithm"
/-- `X509_ALGOR_free(3)` -/
def freeAlgorithm (p : Ptr) : M Unit := do
  if p == .null then return
  let (object, kind, value) ← algorithmAt p
  Objects.free object
  Asn1.freeAny kind value
  freeItem p
/-- `X509_ALGOR_get0(3)`: the value only for who asks for its kind, and not when there are no parameters. -/
def algorithmParts (object kind value p : Ptr) : M Unit := do
  let (one, sort, parameters) ← algorithmAt p
  if object != .null then store object one
  if kind != .null then
    store kind sort
    if sort != -1 && value != .null then store value parameters
/-- `X509_ALGOR_new(3)`, and `X509_ALGOR_set0(3)`: "If ptype is V_ASN1_UNDEF the parameter is omitted", and what is given belongs to the algorithm from here on. With `V_ASN1_EOC` the parameters stay. -/
def newEmptyAlgorithm : M Ptr := newItem (.algorithm (constant object 0) (-1) .null)
def setAlgorithm (p object : Ptr) (kind : Int32) (value : Ptr) : M Int32 := do
  if p == .null then return 0
  let (one, sort, before) ← algorithmAt p
  Objects.free one
  if kind == 0 then setItem p (.algorithm object sort before)
  else
    Asn1.freeAny sort before
    setItem p (.algorithm object kind (if kind == -1 then .null else if kind == 1 then .address (if value == .null then 0 else 0xFF) else value))
  return 1
/-- `X509_ALGOR_set_md(3)`: with NULL for its parameters, but for a digest that has none there (`EVP_MD_FLAG_DIGALGID_ABSENT`). -/
def setDigest (p digest : Ptr) : M Unit := do
  let hasNone := (← Digests.flags digest) &&& 8 != 0
  let _ ← setAlgorithm p (← Objects.ofNumber (← Digests.type digest)) (if hasNone then -1 else 5) .null
def algorithmOctets (p : Ptr) : M ByteArray := do
  let (object, kind, value) ← algorithmAt p
  let parameters ← if kind == -1 then pure .empty else Asn1.anyOctets kind value
  return Crypto.Der.sequence [Crypto.Der.tlv 6 (← Objects.octetsAt object), parameters]

/-! ## Names: `X509_NAME` and `X509_NAME_ENTRY` -/

/-- A value of an attribute, which is a string for the library whatever it is. -/
def newAttributeValue (own : Tlv) : M Ptr := do
  let (kind, value) ← Asn1.anyOf own
  if [1, 5, 6].contains kind then Asn1.newString kind (← Asn1.contentsOf own) else return value

/-- "The Name describes a hierarchical name composed of attributes" (RFC 5280, 4.1.2.4): each with the number of its set, and the octets of all of them. -/
def newName (own : Tlv) : M Ptr := do
  let bytes := Asn1.wholeOf own
  let mut entries := []
  for (set, i) in (partsOf own).zipIdx do
    for pair in partsOf set do match partsOf pair with
      | [type, value] => entries := (← newItem (.entry i (← Asn1.objectOf type) (← newAttributeValue value))) :: entries
      | _ => wrongTree "an attribute"
  newItem (.name (← Node.Cpp.allocWith (bytes.data.map .number)) bytes.size entries.reverse)
def nameAt (p : Ptr) : M (Ptr × Nat × List Ptr) := do match ← itemAt p with
  | .name place size entries => return (place, size, entries)
  | _ => wrongTree "a name"
def entryAt (p : Ptr) : M (Nat × Ptr × Ptr) := do match ← itemAt p with
  | .entry set object value => return (set, object, value)
  | _ => wrongTree "an entry of a name"
/-- `X509_NAME_free(3)` -/
def freeName (p : Ptr) : M Unit := do
  if p == .null then return
  let (place, _, entries) ← nameAt p
  for entry in entries do
    let (_, object, value) ← entryAt entry
    Objects.free object
    Asn1.freeString value
    freeItem entry
  Node.Cpp.free place
  freeItem p

/-- `X509_NAME_entry_count(3)`, `X509_NAME_get_entry(3)` -/
def entryCount (p : Ptr) : M Int32 := do if p == .null then return 0 else return Int32.ofNat (← nameAt p).2.2.length
def entry (p : Ptr) (i : Int32) : M Ptr := do if p == .null || i < 0 then return .null else return ((← nameAt p).2.2[i.toNatClampNeg]?).getD .null
/-- `X509_NAME_ENTRY_get_object(3)`, `X509_NAME_ENTRY_get_data(3)`, `X509_NAME_ENTRY_set(3)` -/
def entryObject (p : Ptr) : M Ptr := do if p == .null then return .null else return (← entryAt p).2.1
def entryValue (p : Ptr) : M Ptr := do if p == .null then return .null else return (← entryAt p).2.2
def entrySet (p : Ptr) : M Int32 := return Int32.ofNat (← entryAt p).1
/-- `X509_NAME_get0_der(3)`: the octets stay the name's. -/
def nameOctets (p place size : Ptr) : M Int32 := do
  let (own, n, _) ← nameAt p
  if place != .null then store place own
  if size != .null then store size (UInt64.ofNat n)
  return 1

/-! ## Extensions: `X509_EXTENSION` -/

/-- "Each extension includes an OID and an ASN.1 structure" (RFC 5280, 4.2), and FALSE for critical when nobody says it. -/
def newExtension (own : Tlv) : M Ptr := do match partsOf own with
  | [type, value] => newItem (.extension (← Asn1.objectOf type) false (← Asn1.newString 4 (← Asn1.contentsOf value)))
  | [type, critical, value] => newItem (.extension (← Asn1.objectOf type) ((← Asn1.contentsOf critical).toList.any (· != 0)) (← Asn1.newString 4 (← Asn1.contentsOf value)))
  | _ => wrongTree "an extension"
def extensionAt (p : Ptr) : M (Ptr × Bool × Ptr) := do match ← itemAt p with
  | .extension object isCritical value => return (object, isCritical, value)
  | _ => wrongTree "an extension"
def freeExtension (p : Ptr) : M Unit := do
  let (object, _, value) ← extensionAt p
  Objects.free object
  Asn1.freeString value
  freeItem p
/-- `X509_EXTENSION_get_object(3)`, `X509_EXTENSION_get_critical(3)`, `X509_EXTENSION_get_data(3)` -/
def extensionObject (p : Ptr) : M Ptr := do if p == .null then return .null else return (← extensionAt p).1
def extensionIsCritical (p : Ptr) : M Int32 := do if p == .null then return 0 else return if (← extensionAt p).2.1 then 1 else 0
def extensionValue (p : Ptr) : M Ptr := do if p == .null then return .null else return (← extensionAt p).2.2

/-! ## Certificates: `X509` -/

/-- "This field is used to carry the public key and identify the algorithm with which the key is used" (RFC 5280, 4.1.2.7). The key is made when somebody asks for it. -/
def newKeyInfo (own : Tlv) : M Ptr := do
  let [algorithm, bits] := partsOf own | wrongTree "a key"
  newItem (.keyInfo (Asn1.wholeOf own) (← newAlgorithm algorithm) (← Asn1.newBits (← Asn1.bitsOf bits)) none)
def keyInfoOctets (p : Ptr) : M ByteArray := do match ← itemAt p with
  | .keyInfo encoded .. => return encoded
  | _ => wrongTree "an information on a key"

/-- The parts of a certificate, from its tree (RFC 5280, 4.1). -/
def partsFrom (own : Tlv) : M CertificateParts := do
  let [signed, outer, signature] := partsOf own | wrongTree "a certificate"
  let isMarked (n : Nat) (own : Tlv) : Bool := own.tag == ⟨.context, n⟩
  let inside := partsOf signed
  let serial :: inner :: issuer :: validity :: subject :: key :: more := inside.dropWhile (isMarked 0) | wrongTree "a certificate"
  let [before, after] := partsOf validity | wrongTree "a validity"
  let version ← match inside.find? (isMarked 0) with
    | some own => match partsOf own with | [n] => Asn1.integerOf n | _ => wrongTree "a version"
    | none => pure 0
  let extensions := ((more.filter (isMarked 3)).flatMap partsOf).flatMap partsOf
  return {
    signed := Asn1.wholeOf signed, version, serial := ← Asn1.newInteger (← Asn1.integerOf serial)
    notBefore := (← Asn1.anyOf before).2, notAfter := (← Asn1.anyOf after).2, issuer := ← newName issuer, subject := ← newName subject
    key := ← newKeyInfo key
    outerAlgorithm := ← newAlgorithm outer, innerAlgorithm := ← newAlgorithm inner, signature := ← Asn1.newBits (← Asn1.bitsOf signature)
    extensions := ← extensions.mapM newExtension }

def at_ (p : Ptr) : M CertificateParts := do match ← itemAt p with
  | .certificate own => return own
  | _ => wrongTree "a certificate"

def freeKeyInfo (p : Ptr) : M Unit := do
  if p == .null then return
  match ← itemAt p with
  | .keyInfo _ algorithm bits key =>
    if (← load UInt64 p) ≤ 1 then
      freeAlgorithm algorithm
      Asn1.freeString bits
      freeItem (key.getD .null)
    freeItem p
  | _ => wrongTree "an information on a key"

def freeParts (own : CertificateParts) : M Unit := do
  for p in [own.serial, own.notBefore, own.notAfter, own.signature] do Asn1.freeString p
  for p in [own.issuer, own.subject] do freeName p
  for p in [own.outerAlgorithm, own.innerAlgorithm] do freeAlgorithm p
  own.extensions.forM freeExtension
  freeKeyInfo own.key
/-- `X509_free(3)` -/
def free (p : Ptr) : M Unit := do
  if p == .null then return
  if (← load UInt64 p) ≤ 1 then freeParts (← at_ p)
  freeItem p

/-- A certificate at the beginning of some octets, and how many it has. -/
def read (own : ByteArray) : M (Option (CertificateParts × Nat)) := do
  let some (tree, n) ← readAs "Certificate" certificateType "X509" own namesOf | return none
  return some (← partsFrom tree, n)


/-- What every `d2i_…` does with what it has read (d2i_X509(3)): the pointer to the octets goes behind them, and an object that was there already gets the new parts, or ends when there are none. -/
def place (own : Option (CertificateParts × Nat)) (to_ from_ : Ptr) : M Ptr := do
  let old ← if to_ == .null then pure .null else load Ptr to_
  match own with
  | none =>
    if old != .null then
      free old
      store to_ Ptr.null
    return .null
  | some (parts, n) =>
    if from_ != .null then store from_ ((← load Ptr from_) +ₚ n)
    if old != .null then
      freeParts (← at_ old)
      setItem old (.certificate parts)
      return old
    let p ← newItem (.certificate parts)
    if to_ != .null then store to_ p
    return p

/-- `d2i_X509(3)` -/
def ofOctets (to_ from_ : Ptr) (n : Int64) : M Ptr := do place (← read (← readBytes (← load Ptr from_) n.toNatClampNeg)) to_ from_

/-- The encoding of a certificate: what was signed stays as it came, and the rest is by the distinguished encoding rules. -/
def octetsOf (own : CertificateParts) : M ByteArray := do
  return Crypto.Der.sequence [own.signed, ← algorithmOctets own.outerAlgorithm, ← Asn1.bitOctets own.signature]
/-- `i2d_X509(3)` -/
def toOctets (p to_ : Ptr) : M Int32 := do if p == .null then return 0 else Asn1.handOut (← octetsOf (← at_ p)) to_
/-- `X509_dup(3)` -/
def copy (p : Ptr) : M Ptr := do
  if p == .null then return .null
  place (← read (← octetsOf (← at_ p))) .null .null

/-- `PEM_read_bio_X509` of PEM_read_bio_PrivateKey(3): what is in a block with the label is no certificate is one error more, of PEM. -/
def ofPem (asked : Asked) (label : String) (read : ByteArray → M (Option (CertificateParts × Nat))) (bio to_ f argument : Ptr) : M Ptr := do
  let some (_, octets) ← Pem.read asked bio label f argument | return .null
  let own ← place (← read octets) to_ .null
  if own == .null then raise Pem.ofPem (common 13)  -- `ERR_R_ASN1_LIB`
  return own

/-- `d2i_X509_AUX`: a certificate, and behind it whom it is trusted for, if there is anything more. -/
def readTrusted (own : ByteArray) : M (Option (CertificateParts × Nat)) := do
  let some (parts, n) ← read own | return none
  let more := own.extract n own.size
  if more.isEmpty then return some (parts, n)
  match Templates.item (more.size + 40) more.toList trustType none false with
  | .ok rest =>
    let size := more.size - (rest.getD []).length
    return some ({ parts with trust := more.extract 0 size }, n + size)
  | .error why =>
    raiseAll why
    freeParts parts
    return none

/-- `X509_get_version(3)`: what is no number of 64 bits is -1, with an error. -/
def version (p : Ptr) : M Int64 := do
  let n := (← at_ p).version
  if -(2 ^ 63) ≤ n && n < 2 ^ 63 then return Int64.ofInt n
  raise Asn1.ofAsn1 (if n < 0 && -(2 ^ 64) < n then 224 else 223)  -- `ASN1_R_TOO_SMALL`, `ASN1_R_TOO_LARGE`
  return -1
/-- `X509_get_signature_nid(3)` -/
def signatureNumber (p : Ptr) : M Int32 := do Objects.number (← algorithmAt (← at_ p).outerAlgorithm).1
/-- `X509_get0_signature(3)` -/
def signature (to_ algorithm p : Ptr) : M Unit := do
  let own ← at_ p
  if to_ != .null then store to_ own.signature
  if algorithm != .null then store algorithm own.outerAlgorithm

/-- `X509_get_ext_count(3)`, `X509_get_ext(3)`, and `X509_get_ext_by_NID(3)`, which looks behind a place and says -2 for a number without an object. -/
def extensionCount (p : Ptr) : M Int32 := return Int32.ofNat (← at_ p).extensions.length
def extension (p : Ptr) (i : Int32) : M Ptr := do if i < 0 then return .null else return ((← at_ p).extensions[i.toNatClampNeg]?).getD .null
def extensionBy (p : Ptr) (number last : Int32) : M Int32 := do
  let wanted ← Objects.ofNumber number
  if wanted == .null then return -2
  let wanted ← Objects.octetsAt wanted
  let first := if last < 0 then 0 else last.toNatClampNeg + 1
  for (one, i) in ((← at_ p).extensions.drop first).zipIdx first do
    if (← Objects.octetsAt (← extensionAt one).1) == wanted then return Int32.ofNat i
  return -1

/-- The extensions as RFC 5280 has them (4.2). They come from the parts that were read already, for a certificate whose version or times that text refuses has them all the same. -/
def extensionsOf (p : Ptr) : M (List Crypto.Pkix.Extension) := do
  (← at_ p).extensions.mapM fun one => do
    let (object, isCritical, value) ← extensionAt one
    let .ok id := Crypto.Ber.readArcs (← Objects.octetsAt object).toList | wrongTree "an extension"
    return { id, isCritical, value := ← Asn1.octets value }
/-- A name as RFC 5280 has it (4.1.2.4). -/
def nameOf (p : Ptr) : M Crypto.Pkix.Name := do
  let (place, size, _) ← nameAt p
  let .ok own := Crypto.Pkix.readAs "Name" (← readBytes place size) .basic >>= Crypto.Pkix.nameOf | wrongTree "a name"
  return own

/-- `X509_digest(3)` -/
def digest (p type to_ size : Ptr) : M Int32 := do
  let own ← octetsOf (← at_ p)
  let from_ ← Node.Cpp.allocWith (own.data.map .number)
  let done ← Digests.whole from_ (UInt64.ofNat own.size) to_ size type .null
  Node.Cpp.free from_
  return done

/-- `X509_cmp(3)`: in the order of their digests by SHA-1, and of what was signed for two with the same digest. -/
def compare (a b : Ptr) : M Int32 := do
  if a == b then return 0
  let (one, other) := (← at_ a, ← at_ b)
  let inOrder (a b : ByteArray) : Int32 := match Ord.compare a.toList b.toList with | .lt => -1 | .eq => 0 | .gt => 1
  let found := inOrder (Crypto.Hash.sha1.digest (← octetsOf one)) (Crypto.Hash.sha1.digest (← octetsOf other))
  if found != 0 then return found
  if one.signed.size != other.signed.size then return if one.signed.size < other.signed.size then -1 else 1
  return inOrder one.signed other.signed

end NodeHost.Openssl.Certificates
