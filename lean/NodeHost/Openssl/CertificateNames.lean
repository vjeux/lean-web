import NodeHost.Openssl.Certificates

/-!
# For which names a certificate is, and how a name is printed

Which names match is by X509_check_host(3), with RFC 5280, 7.2 and 7.5 for letters, and what a name looks like by X509_NAME_print_ex(3) and ASN1_STRING_print_ex(3). What the pages leave open is as in
[`crypto/x509/v3_utl.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/x509/v3_utl.c) and [`crypto/asn1/a_strex.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/asn1/a_strex.c).
-/

namespace NodeHost.Openssl.CertificateNames

open Node.Cpp
open Node.Cpp.Library (bytesFrom bytesAt)
open Crypto.Pkix (GeneralName)

abbrev Octets := List UInt8

/-! ## Names of hosts -/

/-- `X509_CHECK_FLAG_…` -/
def alwaysSubject : UInt32 := 1
def noWildcards : UInt32 := 2
def noPartialWildcards : UInt32 := 4
def multiLabelWildcards : UInt32 := 8
def singleLabelSubdomains : UInt32 := 16
def neverSubject : UInt32 := 32

def has (flags one : UInt32) : Bool := flags &&& one != 0
def lower (b : UInt8) : UInt8 := if 65 ≤ b && b ≤ 90 then b + 32 else b
/-- "[U]sing a case-insensitive ASCII comparison" (RFC 5280, 7.5). What somebody wants has no zero in it, so a name with one is never the same. -/
def areAlike (a b : Octets) : Bool := a.map lower == b.map lower
def isLetterOrDigit (b : UInt8) : Bool := (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)
def isLabelOctet (b : UInt8) : Bool := isLetterOrDigit b || b == 45
def labels (own : Octets) : List Octets := own.splitOn 46
def beginsWithIdn (own : Octets) : Bool := (own.take 4).map lower == [120, 110, 45, 45]

/-- What stands in front of the `*` of a name and behind it, when the name has one that counts: one only, in the first label and not in its middle, in a name with three labels at least, each of which is one of a host. -/
def star? (own : Octets) (flags : UInt32) : Option (Octets × Octets) := do
  let all := labels own
  let first :: others := all | none
  guard (2 ≤ others.length && first.count 42 = 1 && !(own.drop (first.length)).contains 42)
  let (front, behind) := (first.takeWhile (· != 42), (first.dropWhile (· != 42)).drop 1)
  guard (front.isEmpty || behind.isEmpty)
  guard (!has flags noPartialWildcards || (front.isEmpty && behind.isEmpty))
  guard !beginsWithIdn front
  let isLabel (own : Octets) : Bool := !own.isEmpty && own.all isLabelOctet && own.head? != some 45 && own.getLast? != some 45
  guard (others.all isLabel && (front ++ behind).all isLabelOctet && front.head? != some 45 && behind.getLast? != some 45 && front.getLast? != some 45)
  return (front, own.drop (front.length + 1))

/-- A name that begins with a dot is there for every host below it (X509_check_host(3)). -/
def matchesBelow (pattern wanted : Octets) (flags : UInt32) : Bool :=
  let front := pattern.take (pattern.length - wanted.length)
  wanted.length ≤ pattern.length && areAlike (pattern.drop front.length) wanted && !front.contains 0 && (!has flags singleLabelSubdomains || !front.contains 46)

/-- Whether a name in a certificate, which can have a wildcard, is the one that somebody wants. -/
def isHost (pattern wanted : Octets) (flags : UInt32) : Bool :=
  if 1 < wanted.length && wanted.head? == some 46 then matchesBelow pattern wanted flags
  else match if has flags noWildcards then none else star? pattern flags with
    | none => areAlike pattern wanted
    | some (front, behind) =>
      let middle := (wanted.drop front.length).take (wanted.length - front.length - behind.length)
      let isWhole := front.isEmpty && behind.head? == some 46
      front.length + behind.length ≤ wanted.length && areAlike front (wanted.take front.length) && areAlike (wanted.drop (wanted.length - behind.length)) behind &&
        (isWhole || !beginsWithIdn wanted) &&
        (middle == [42] || middle.all fun b => isLabelOctet b || (isWhole && has flags multiLabelWildcards && b == 46))

/-- RFC 5280, 7.5: "the local-part of each name is an exact match", and the host in letters of any size. -/
def isMailbox (own wanted : Octets) (_ : UInt32) : Bool :=
  let (host, front) := (own.reverse.takeWhile (· != 64), own.reverse.dropWhile (· != 64))
  let (other, before) := (wanted.reverse.takeWhile (· != 64), wanted.reverse.dropWhile (· != 64))
  if front.length ≤ 1 then own == wanted else areAlike host other && front == before

/-! ## The names that a certificate has -/

/-- The alternative names of a certificate; none where the extension is missing, is there twice or is broken. -/
def alternatives (p : Ptr) : M (List GeneralName) := do
  let [one] := (← Certificates.extensionsOf p).filter fun one => one.id == [2, 5, 29, 17] | return []
  match one.content? with
  | some (.ok (.subjectAltName all)) => return all
  | _ => return []

/-- The values of the attributes of a type in a subject, each in UTF-8, or nothing for one that has none. -/
def attributes (p : Ptr) (number : Nat) : M (List (Option ByteArray)) := do
  let (_, _, entries) ← Certificates.nameAt (← Certificates.at_ p).subject
  let wanted ← Objects.octetsAt (constant object number)
  let mut found := []
  for entry in entries do
    let (_, type, value) ← Certificates.entryAt entry
    if (← Objects.octetsAt type) == wanted then found := (Asn1.utf8Of (← Asn1.kind value) (← Asn1.octets value)).toOption :: found
  return found.reverse

/-- Where somebody has found a name, a copy of it for whom asks. -/
def found (peer : Ptr) (own : Octets) : M Int32 := do
  if peer != .null then store peer (← Node.Cpp.allocWith (((own.takeWhile (· != 0)) ++ [0]).map Byte.number).toArray)
  return 1

/-- What `X509_check_host(3)` and its like do: the alternative names of the right form, and the subject where there are none of these, or as the flags say. -/
def check (p : Ptr) (pick : GeneralName → Option Octets) (isOne : Octets → Octets → UInt32 → Bool) (subject : Option Nat) (wanted : Octets) (flags : UInt32) (peer : Ptr) : M Int32 := do
  let names := (← alternatives p).filterMap pick
  if let some own := names.find? fun own => !own.isEmpty && isOne own wanted flags then return ← found peer own
  if !names.isEmpty && !has flags alwaysSubject then return 0
  let some number := subject | return 0
  if has flags neverSubject then return 0
  for own in ← attributes p number do match own with
    | none => return -1
    | some own => if own.size ≠ 0 && isOne own.toList wanted flags then return ← found peer own.toList
  return 0

/-- What somebody asks for, as octets: up to its end when no length is given, and none when there is a zero in it. One zero at the end doesn't count. -/
def wantedAt (from_ : Ptr) (size : UInt64) : M (Option Octets) := do
  if from_ == .null then return none
  let own ← if size == 0 then bytesAt from_ else bytesFrom from_ size.toNat
  let own := if 1 < own.length && own.getLast? == some 0 then own.dropLast else own
  return if own.contains 0 then none else some own

/-- `NID_commonName`, `NID_pkcs9_emailAddress` -/
def commonName : Nat := 13
def emailAddress : Nat := 48

/-- `X509_check_host(3)` -/
def checkHost (p name : Ptr) (size : UInt64) (flags : UInt32) (peer : Ptr) : M Int32 := do
  let some wanted ← wantedAt name size | return -2
  check p (fun | .dns own => some own.toUTF8.toList | _ => none) isHost (some commonName) wanted flags peer
/-- The mailbox in an `otherName` of the type `id-on-SmtpUTF8Mailbox` (RFC 8398, 3), which is a UTF8String. -/
def mailboxOf (type : List Nat) (value : ByteArray) : Option Octets := do
  guard (type == [1, 3, 6, 1, 5, 5, 7, 8, 9])
  let (tree, _) ← (Crypto.Ber.readTlv (value.size + 1) value.toList).toOption
  guard (tree.tag == ⟨.universal, 12⟩)
  (Crypto.Ber.octetsIn 1000 tree).toOption
/-- `X509_check_email(3)` -/
def checkMail (p address : Ptr) (size : UInt64) (flags : UInt32) : M Int32 := do
  let some wanted ← wantedAt address size | return -2
  check p (fun | .rfc822 own => some own.toUTF8.toList | .other type value => mailboxOf type value | _ => none) isMailbox (some emailAddress) wanted flags .null
/-- `X509_check_ip(3)` -/
def checkAddress (p address : Ptr) (size : UInt64) (flags : UInt32) : M Int32 := do
  if address == .null then return -2
  check p (fun | .ip own => some own.toList | _ => none) (fun own wanted _ => own == wanted) none (← bytesFrom address size.toNat) flags .null

/-! ## Names as texts -/

/-- `ASN1_STRFLGS_…` and `XN_FLAG_…` -/
def isSet (flags : UInt64) (bit : Nat) : Bool := (flags >>> UInt64.ofNat bit) &&& 1 == 1
def escapes2253 : Nat := 0
def escapesControls : Nat := 1
def escapesHigh : Nat := 2
def quotes : Nat := 3
def toUtf8 : Nat := 4
def ignoresType : Nat := 5
def showsType : Nat := 6
def dumpsAll : Nat := 7
def dumpsUnknown : Nat := 8
def dumpsWhole : Nat := 9
def escapes2254 : Nat := 10
def isReversed : Nat := 20
def hasSpaces : Nat := 23
def dumpsUnknownFields : Nat := 24
def isAligned : Nat := 25

def ascii (text : String) : Octets := text.toUTF8.toList
/-- Two digits for each octet, with large letters. -/
def hexOf (own : Octets) : Octets := own.flatMap fun b => ascii (hexadecimal b.toNat 2 (isLarge := true))

/-- The characters that RFC 2253 escapes wherever they stand, at the beginning, and at the end. -/
def always : Octets := ascii "\"+,;<>\\"
def first : Octets := ascii " #"
def last : Octets := ascii " "

/-- A character as it is printed, and whether the whole has to stand between quotes because of it. -/
def escaped (flags : UInt64) (isFirst isLast : Bool) (c : Nat) : Octets × Bool :=
  if 0xFFFF < c then (ascii ("\\W" ++ hexadecimal c 8 (isLarge := true)), false)
  else if 0xFF < c then (ascii ("\\U" ++ hexadecimal c 4 (isLarge := true)), false)
  else
    let b := c.toUInt8
    let isSpecial := isSet flags escapes2253 && (always.contains b || (isFirst && first.contains b) || (isLast && last.contains b))
    let isControl := c < 32 || c = 127
    let code := (ascii "\\" ++ hexOf [b], false)
    if isSpecial && (b != 92 || !isSet flags quotes) then if isSet flags quotes && b != 34 then ([b], true) else ([92, b], false)
    else if 127 < c then if isSet flags escapesHigh then code else ([b], false)
    else if isControl && isSet flags escapesControls then code
    else if isSet flags escapes2254 && (c = 0 || (ascii "()*\\").contains b) then code
    else if b == 92 && (isSet flags escapes2253 || isSet flags quotes || isSet flags escapesControls || isSet flags escapesHigh || isSet flags escapes2254) then ([92, 92], false)
    else ([b], false)

/-- The names of the kinds (`ASN1_tag2str(3)`), for the kinds of strings. -/
def kindNames : List (Nat × String) := [(3, "BIT STRING"), (4, "OCTET STRING"), (12, "UTF8STRING"), (16, "SEQUENCE"), (18, "NUMERICSTRING"), (19, "PRINTABLESTRING"), (20, "T61STRING"), (22, "IA5STRING"), (28, "UNIVERSALSTRING"), (30, "BMPSTRING")]

/-- The characters of a string by the width that its kind has, or nothing where they are none. A name is taken only when each string in it has whole characters (`Certificates.whyNoName`). -/
def charactersOf (width : Nat) (own : ByteArray) : Option (List Nat) := do
  if width = 0 then return (← String.fromUTF8? own).toList.map (·.toNat)
  return (List.range (own.size / width)).map fun i => Crypto.toNatBE (own.extract (width * i) (width * i + width))

/-- A string by what the flags say (ASN1_STRING_print_ex(3)), or nothing when its octets are no characters. -/
def printedString (p : Ptr) (flags : UInt64) : M (Option Octets) := do
  let (kind, own) := (← Asn1.kind p, ← Asn1.octets p)
  let front := if isSet flags showsType then ascii (((kindNames.lookup kind.toNatClampNeg).getD "") ++ ":") else []
  let width := if isSet flags dumpsAll then none else if isSet flags ignoresType then some 1 else match Asn1.widthOf kind with
    | some width => some width
    | none => if isSet flags dumpsUnknown then none else some 1
  let some width := width | do
    let all ← if isSet flags dumpsWhole then Asn1.anyOctets kind p else pure own
    return some (front ++ 35 :: hexOf all.toList)
  let some codes := charactersOf width own | return none
  let n := codes.length
  let units := codes.zipIdx.flatMap fun (c, i) =>
    let isHere := (i == 0 && n ≠ 1, i + 1 == n)
    if isSet flags toUtf8 then (Crypto.Ber.writeUtf8 c).map fun b => (b.toNat, isHere) else [(c, isHere)]
  let all := units.map fun (c, isFirst, isLast) => escaped flags isFirst isLast c
  let whole := all.flatMap (·.1)
  return some (front ++ (if all.any (·.2) then 34 :: whole ++ [34] else whole))

/-- What stands between two sets of a name, between two attributes of one, and whether each set has a line (`XN_FLAG_SEP_…`). -/
def separators? (flags : UInt64) : Option (String × String × Bool) := match (flags >>> 16) &&& 0xF with
  | 1 => some (",", "+", false)
  | 2 => some (", ", " + ", false)
  | 3 => some ("; ", " + ", false)
  | 4 => some ("\n", " + ", true)
  | _ => none

/-- The name of an attribute, and how many places it takes. -/
def typeName (object : Ptr) (flags : UInt64) : M (Option (String × Nat)) := do
  let number := (← Objects.number object).toNatClampNeg
  let way := ((flags >>> 21) &&& 3).toNat
  if way = 3 then return none
  if way = 2 || number = 0 then match Crypto.Ber.readArcs (← Objects.octetsAt object).toList with
    | .ok arcs => return some (String.ofList ((dotted arcs).toList.take 79), 0)
    | .error _ => undefined "an identifier that is none"
  return some (if way = 0 then (shortName number, 10) else (longName number, 25))

/-- `X509_NAME_print_ex(3)`: "it returns -1 on error or other values on success", which is how many octets there are. -/
def print (asked : Asked) (bio p : Ptr) (indent : Int32) (flags : UInt64) : M Int32 := do
  if flags == 0 then Node.Cpp.unsupported "a name in the format of X509_NAME_print"
  let some (between, inside, hasLines) := separators? flags | return -1
  let spaces := List.replicate indent.toNatClampNeg (32 : UInt8)
  let (_, _, entries) ← Certificates.nameAt p
  let mut out := spaces
  let mut before : Option Nat := none
  for entry in if isSet flags isReversed then entries.reverse else entries do
    let (set, object, value) ← Certificates.entryAt entry
    if let some other := before then out := out ++ (if other = set then ascii inside else ascii between ++ (if hasLines then spaces else []))
    before := some set
    if let some (name, width) ← typeName object flags then
      let fill := if isSet flags isAligned then width - name.length else 0
      out := out ++ ascii name ++ List.replicate fill 32 ++ ascii (if isSet flags hasSpaces then " = " else "=")
    let isUnknown := (← Objects.number object) == 0 && isSet flags dumpsUnknownFields
    let some text ← printedString value (if isUnknown then flags ||| 0x80 else flags) | return -1
    out := out ++ text
  if out.isEmpty then return 0
  let from_ ← Node.Cpp.allocWith (out.map Byte.number).toArray
  let n ← Bio.write asked bio from_ (Int32.ofNat out.length)
  Node.Cpp.free from_
  return if n == Int32.ofNat out.length then n else -1

end NodeHost.Openssl.CertificateNames
