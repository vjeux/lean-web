import Crypto.Ber.Decode
import Crypto.Pkix.Modules

/-!
# Values of the modules, and names

`Fields` takes what the modules of RFC 5280 give for some octets apart, so that whoever reads a structure of theirs names its components and nothing else. The names of subjects and issuers are here,
too (RFC 5280, 4.1.2.4 and 4.2.1.6), with the rules by which two of them are the same (RFC 5280, 7).
-/

namespace Crypto.Pkix

open Crypto.Asn1 Crypto.Ber

/-- The modules of RFC 5280, A.1 and A.2. They are read when somebody needs one of their types, and once, as all modules here: a program that asks for a digest doesn't wait for them. -/
def certificates : Thunk Spec := .mk fun _ => specOf ["PKIX1Explicit88", "PKIX1Implicit88"]

/-- The same modules with types that can have got more since: "the X.500 standards community has developed a series of extensibility rules" (RFC 5280, B), which X.680 has as EXTENSIBILITY IMPLIED. -/
def extendedCertificates : Thunk Spec := .mk fun _ => Spec.of ((readModules ["PKIX1Explicit88", "PKIX1Implicit88"]).map ({ · with isExtensible := true })) (areObjectsAlike := true)

/-- What some octets are as a type of these modules, by DER: "For signature calculation, the data that is to be signed is encoded using the ASN.1 distinguished encoding rules (DER) [X.690]"
(RFC 5280, 4.1). A value has to be one that the constraints of its type allow, such as a sequence with at least one element. -/
def readAs (name : String) (own : ByteArray) (rules : Rules := .distinguished) (spec : Spec := certificates.get) : Result Val := do
  let type ← match spec.type? "PKIX1Explicit88" name with
    | .ok type => pure type
    | .error _ => spec.type? "PKIX1Implicit88" name
  let value ← read? spec rules type own
  if !(← belongs spec spec.fuel [] type value) then throw ⟨"RFC 5280, A", s!"this is no value that `{name}` allows"⟩
  return value

/-! ## Taking values apart -/

/-- What a value has not, where a type of the modules says that it has: no value that they give is without. -/
def wrongShape {α : Type} (what : String) : Result α := .error ⟨"RFC 5280, A", s!"a value is without {what}"⟩

def part (own : Val) (name : String) : Result Val :=
  match own.component? name with
  | some one => .ok one
  | none => wrongShape name

/-- A component that is there or not, read by `as`. One that has an alternative of a CHOICE or a number of an ENUMERATED that nobody knows counts as one that isn't there: "ignore all unknown named numbers in an ENUMERATED
type […], provided the number occurs as an optional element of a SET or SEQUENCE; and […] ignore all unknown elements […] in CHOICEs where the CHOICE is itself an optional element of a SET or SEQUENCE" (RFC 5280, B). -/
def optional {α : Type} (own : Val) (name : String) (as : Val → Result α) : Result (Option α) :=
  match own.component? name with
  | some (.unknown _) | none => .ok none
  | some one => some <$> as one

def arcs : Val → Result (List Nat)
  | .arcs own => .ok own
  | _ => wrongShape "an object identifier"

def integer : Val → Result Int
  | .integer own => .ok own
  | _ => wrongShape "a whole number"

/-- A whole number that its type has limited to those from 0 on. -/
def natural : Val → Result Nat
  | .integer (.ofNat own) => .ok own
  | _ => wrongShape "a whole number from 0 on"

def boolean : Val → Result Bool
  | .boolean own => .ok own
  | _ => wrongShape "a truth value"

def octets : Val → Result ByteArray
  | .octets own => .ok own
  | _ => wrongShape "a string of octets"

def bits : Val → Result (List Bool)
  | .bits own => .ok own
  | _ => wrongShape "a string of bits"

def characters : Val → Result (List Nat)
  | .string own => .ok own
  | _ => wrongShape "a string of characters"

/-- A string of characters that all are of ASCII, as those of IA5String are. -/
def ascii (own : Val) : Result String := do return String.ofList ((← characters own).map Char.ofNat)

/-- An open type, as its octets. -/
def encoded : Val → Result ByteArray
  | .encoded own => .ok own
  | _ => wrongShape "an encoding"

/-- The value of an open type whose own type is known, which a table says (X.682, 10); of others, the value itself. -/
def inside : Val → Val
  | .open_ _ _ own => own
  | own => own

def each {α : Type} (as : Val → Result α) : Val → Result (List α)
  | .list own | .bag own => own.mapM as
  | _ => wrongShape "a list"

/-- The octets of a string of bits that is made of whole octets. [RFC 3279: 2.3.5/75; RFC 4055: 3.2/4] -/
def bytesOfBits (own : List Bool) : ByteArray := octetsOfBits own

/-! ## Algorithms -/

/-- AlgorithmIdentifier (RFC 5280, 4.1.1.2): "The algorithm identifier is used to identify a cryptographic algorithm. The OBJECT IDENTIFIER component identifies the algorithm (such as DSA with
SHA-1)." The parameters, if there are any, are the octets of whatever type the algorithm says. -/
structure AlgorithmIdentifier where
  algorithm : List Nat
  parameters : Option ByteArray := none
deriving DecidableEq

/-- "algorithm field with null parameters" (RFC 5280, 6.1.4 e). -/
def nullParameters : ByteArray := ⟨#[5, 0]⟩

def algorithmOf (own : Val) : Result AlgorithmIdentifier := do
  -- [RFC 3211: B/16, 17]
  return { algorithm := ← arcs (← part own "algorithm"), parameters := ← optional own "parameters" encoded }

/-! ## Distinguished names -/

/-- An attribute of a name: its type, and its value as octets, whose type the first one says: "The type of the component AttributeValue is determined by the AttributeType; in general it will be a
DirectoryString" (RFC 5280, 4.1.2.4). -/
structure Attribute where
  type : List Nat
  value : ByteArray
deriving DecidableEq

/-- "The Name describes a hierarchical name composed of attributes, such as country name, and corresponding values, such as US" (RFC 5280, 4.1.2.4), the outermost first. -/
abbrev Name := List (List Attribute)

def attributeOf (own : Val) : Result Attribute := do
  return { type := ← arcs (← part own "type"), value := ← encoded (← part own "value") }

def nameOf : Val → Result Name
  | .choice "rdnSequence" own => each (each attributeOf) own
  | _ => wrongShape "a name"

/-- The kinds of strings that an attribute can have: "The DirectoryString type is defined as a choice of PrintableString, TeletexString, BMPString, UTF8String, and UniversalString" (RFC 5280,
4.1.2.4), and an IA5String is what `domainComponent` and `emailAddress` have (RFC 5280, 4.1.2.4 and 4.1.2.6). A VisibleString is only in the text of a notice (RFC 5280, 4.2.1.4). -/
inductive StringKind where
  | printable | teletex | bmp | utf8 | universal | ia5 | visible
deriving DecidableEq, Repr

/-- What the octets of an attribute's value are as a string: its kind, and its characters by their numbers. The characters of TeletexString are its octets, for "there is no standard for mapping
TeletexString values to Unicode, the mapping is left a local matter" (RFC 4518, 2.1). -/
def Attribute.string? (own : Attribute) : Option (StringKind × List Nat) := do
  let (tag, contents) ← match own.value.toList with
    | tag :: rest => match readLength rest with
      | .ok (_, size, rest) => if rest.length = size then some (tag, rest) else none
      | .error _ => none
    | [] => none
  let units (size : Nat) : Option (List Nat) := do
    guard (contents.length % size = 0)
    return (List.range (contents.length / size)).map fun i => numberOf ((contents.drop (size * i)).take size)
  match tag.toNat with
  | 12 => return (.utf8, (← String.fromUTF8? ⟨contents.toArray⟩).toList.map (·.toNat))
  | 19 => return (.printable, contents.map (·.toNat))
  | 20 => return (.teletex, contents.map (·.toNat))
  | 22 => return (.ia5, contents.map (·.toNat))
  | 28 => return (.universal, ← units 4)
  | 30 => return (.bmp, ← units 2)
  | _ => none

/-- An attribute type of names with what its values are: of which kinds of strings, and of how many characters. -/
structure AttributeType where
  name : String
  id : List Nat
  kinds : List StringKind := [.printable, .teletex, .bmp, .utf8, .universal]
  least : Nat := 1
  most : Option Nat := none

/-- The attribute types that names have (RFC 5280, 4.1.2.4 and 4.1.2.6; A.1, whose upper bounds "MUST be regarded as mandatory"): "Implementations of this specification MUST be prepared to receive the following standard attribute types in issuer and
subject (Section 4.1.2.6) names", then those that they "SHOULD be prepared to receive", and `domainComponent` and `emailAddress`. Whoever compares names needs none of them: one that is not here is
compared as well, and `wrongAttribute` holds their values to the bounds. -/
def attributeTypes : List AttributeType := [
  { name := "country", id := [2, 5, 4, 6], kinds := [.printable], least := 2, most := some 2 }, { name := "organization", id := [2, 5, 4, 10], most := some 64 },
  { name := "organizational unit", id := [2, 5, 4, 11], most := some 64 }, { name := "distinguished name qualifier", id := [2, 5, 4, 46], kinds := [.printable], least := 0 },
  { name := "state or province name", id := [2, 5, 4, 8], most := some 128 }, { name := "common name", id := [2, 5, 4, 3], most := some 64 },
  { name := "serial number", id := [2, 5, 4, 5], kinds := [.printable], most := some 64 }, { name := "locality", id := [2, 5, 4, 7], most := some 128 }, { name := "title", id := [2, 5, 4, 12], most := some 64 },
  { name := "surname", id := [2, 5, 4, 4], most := some 32768 }, { name := "given name", id := [2, 5, 4, 42], most := some 32768 }, { name := "initials", id := [2, 5, 4, 43], most := some 32768 },
  { name := "pseudonym", id := [2, 5, 4, 65], most := some 128 }, { name := "generation qualifier", id := [2, 5, 4, 44], most := some 32768 },
  { name := "domainComponent", id := [0, 9, 2342, 19200300, 100, 1, 25], kinds := [.ia5], least := 0 }, { name := "emailAddress", id := [1, 2, 840, 113549, 1, 9, 1], kinds := [.ia5], most := some 255 }]

def domainComponent : List Nat := [0, 9, 2342, 19200300, 100, 1, 25]
def emailAddress : List Nat := [1, 2, 840, 113549, 1, 9, 1]

/-! ## When two names are the same -/

/-- How the strings of names are prepared before they are compared (RFC 5280, 7.1), from a kind and characters by their numbers to a string that others are compared with; `none` where the preparation
fails. It is an argument of everything that compares names (spec 063 DEC-7), for steps 2 to 4 of RFC 4518 need Unicode's data, which `Crypto` has not. -/
abbrev Preparation := StringKind → List Nat → Option (List Nat)

/-- A letter of ASCII in lower case. -/
def lowerAscii (c : Nat) : Nat := if 0x41 ≤ c && c ≤ 0x5A then c + 32 else c

/-- "In step 6, Insignificant Character Removal, perform white space compression as specified in Section 2.6.1, Insignificant Space Handling, of [RFC4518]" (RFC 5280, 7.1): a string "starts with
exactly one space character, ends with exactly one SPACE character, and any inner (non-empty) sequence of space characters is replaced with exactly two SPACE characters"; and one without anything
else is two of them (RFC 4518, 2.6.1). A space is one that no combining mark follows, `isMark`. -/
def withoutSpaces (isMark : Nat → Bool) (own : List Nat) : List Nat :=
  let rec words : List Nat → (now : List Nat) → List (List Nat)
    | [], now => [now.reverse]
    | c :: more, now => if c = 0x20 && !(more.head?.any isMark) then now.reverse :: words more [] else words more (c :: now)
  match (words own []).filter (!·.isEmpty) with
  | [] => [0x20, 0x20]
  | first :: more => 0x20 :: first ++ more.flatMap ([0x20, 0x20] ++ ·) ++ [0x20]

/-- The six steps for strings of ASCII (RFC 4518, 2, with the clarifications of RFC 5280, 7.1), where they need no data: transcoding is nothing; the characters that only control go away or are a
space, and letters are folded; Unicode's normalization changes nothing, and nothing is prohibited; then the spaces. `none` for a string with other characters, which needs a preparation that knows
Unicode, and for TeletexString, whose characters no standard says. -/
def asciiOnly : Preparation := fun _ own =>
  if own.any (0x80 ≤ ·) then none
  else some (withoutSpaces (fun _ => false) ((own.filterMap fun c =>
    if 0x09 ≤ c && c ≤ 0x0D then some 0x20 else if c < 0x20 || c = 0x7F then none else some (lowerAscii c))))

/-- How an attribute of a name is prepared: "Comparisons of domainComponent attributes MUST be performed as specified in Section 7.3" (RFC 5280, 7.1), where "implementations shall perform a case-insensitive exact match" (RFC 5280, 7.3),
so that no space is dropped there. -/
def prepared (prepare : Preparation) (type : List Nat) (kind : StringKind) (own : List Nat) : Option (List Nat) :=
  if type == domainComponent then some (own.map lowerAscii) else prepare kind own

/-- "Two naming attributes match if the attribute types are the same and the values of the attributes are an exact match after processing with the string preparation algorithm" (RFC 5280, 7.1).
Values that are the same octets are the same whatever they are; what is no string, or fails in the preparation, matches nothing else: "Binary comparison should be used when unfamiliar attribute types
include attribute values with encoding options other than those found in DirectoryString" (RFC 5280, 4.1.2.6). -/
def Attribute.matches (prepare : Preparation) (a b : Attribute) : Bool :=
  a.type == b.type && (a.value == b.value || match a.string?, b.string? with
    | some (kind, own), some (other, theirs) => match prepared prepare a.type kind own, prepared prepare b.type other theirs with
      | some own, some theirs => own == theirs
      | _, _ => false
    | _, _ => false)

/-- "Two relative distinguished names RDN1 and RDN2 match if they have the same number of naming attributes and for each naming attribute in RDN1 there is a matching naming attribute in RDN2"
(RFC 5280, 7.1). -/
def rdnMatches (prepare : Preparation) (a b : List Attribute) : Bool :=
  a.length = b.length && a.all fun one => b.any (one.matches prepare)

/-- "Two distinguished names DN1 and DN2 match if they have the same number of RDNs, for each RDN in DN1 there is a matching RDN in DN2, and the matching RDNs appear in the same order in both DNs"
(RFC 5280, 7.1). -/
def Name.matches (prepare : Preparation) (a b : Name) : Bool :=
  a.length = b.length && (a.zip b).all fun (one, other) => rdnMatches prepare one other

/-- "A distinguished name DN1 is within the subtree defined by the distinguished name DN2 if DN1 contains at least as many RDNs as DN2, and DN1 and DN2 are a match when trailing RDNs in DN1 are
ignored" (RFC 5280, 7.1). -/
def Name.isWithin (prepare : Preparation) (own subtree : Name) : Bool :=
  subtree.length ≤ own.length && Name.matches prepare (own.take subtree.length) subtree

/-! ## General names -/

/-- A name of one of nine forms (RFC 5280, 4.2.1.6). -/
inductive GeneralName where
  /-- "The format and semantics of the name are indicated through the OBJECT IDENTIFIER in the type-id field. The name itself is conveyed as value field in otherName." -/
  | other (type : List Nat) (value : ByteArray)
  /-- An address for mail, "a "Mailbox" as defined in Section 4.1.2 of [RFC2821]". -/
  | rfc822 (own : String)
  | dns (own : String)
  /-- An address of X.400, which nobody here looks into. -/
  | x400 (own : Val)
  | directory (own : Name)
  | ediParty (own : Val)
  | uri (own : String)
  /-- The octets of an address in "network byte order", with a mask behind it in a name constraint. -/
  | ip (own : ByteArray)
  | registered (own : List Nat)
deriving Inhabited

/-- The form of a name, by the number of its tag. -/
def GeneralName.form : GeneralName → Nat
  | .other .. => 0 | .rfc822 _ => 1 | .dns _ => 2 | .x400 _ => 3 | .directory _ => 4 | .ediParty _ => 5 | .uri _ => 6 | .ip _ => 7 | .registered _ => 8

def generalNameOf : Val → Result GeneralName
  | .choice "otherName" own => do return .other (← arcs (← part own "type-id")) (← encoded (← part own "value"))
  | .choice "rfc822Name" own => .rfc822 <$> ascii own
  | .choice "dNSName" own => .dns <$> ascii own
  | .choice "x400Address" own => .ok (.x400 own)
  | .choice "directoryName" own => .directory <$> nameOf own
  | .choice "ediPartyName" own => .ok (.ediParty own)
  | .choice "uniformResourceIdentifier" own => .uri <$> ascii own
  | .choice "iPAddress" own => .ip <$> octets own
  | .choice "registeredID" own => .registered <$> arcs own
  | _ => wrongShape "a general name"

def lower (own : String) : String := String.ofList (own.toList.map fun c => Char.ofNat (lowerAscii c.toNat))

/-- Whether a string is the first part of an address for mail: words of letters, digits and some signs with single dots between them, or a string in quotation marks (RFC 2821, 4.1.2). -/
def isLocalPart (own : List Char) : Bool :=
  let isAtom (c : Char) : Bool := c.isAlpha || c.isDigit || "!#$%&'*+-/=?^_`{|}~".toList.contains c
  let rec isQuoted : List Char → Bool
    | ['"'] => true
    | '\\' :: c :: more => 32 ≤ c.toNat && c.toNat ≤ 126 && isQuoted more
    | c :: more => 32 ≤ c.toNat && c.toNat ≤ 126 && c != '"' && c != '\\' && isQuoted more
    | [] => false
  match own with
  | '"' :: more => isQuoted more
  | _ => ((String.ofList own).splitOn ".").all fun word => !word.isEmpty && word.toList.all isAtom

/-- An address for mail as its two parts: "The format of an rfc822Name is a "Mailbox" as defined in Section 4.1.2 of [RFC2821]. A Mailbox has the form "Local-part@Domain"" (RFC 5280, 4.2.1.6). `isLocal` says what a
first part can be, for one that is not of ASCII has other characters (RFC 9598, 3). -/
def mailbox? (own : String) (isLocal : List Char → Bool := isLocalPart) : Option (String × String) := do
  let chars := own.toList.reverse
  let host := chars.takeWhile (· != '@')
  let first := (chars.drop (host.length + 1)).reverse
  guard (host.length < chars.length && !host.isEmpty && !host.any (·.isWhitespace) && isLocal first)
  return (String.ofList first, String.ofList host.reverse)

/-- The ports that the schemes have where a URI names none (RFC 3986, 6.2.3; RFC 4516, 2; RFC 9110, 4.2): "Conforming implementations MUST recognize and perform scheme-based normalization for the following schemes: ldap,
http, https, and ftp" (RFC 5280, 7.4). -/
def portOf : String → Option String
  | "ldap" => some "389"
  | "http" => some "80"
  | "https" => some "443"
  | "ftp" => some "21"
  | _ => none

/-- The segments of a path without `.` and `..` (RFC 3986, 5.2.4), where each `..` takes the one before it away. -/
def withoutDots (path : List (List Char)) : List (List Char) :=
  let isDots (own : List Char) : Bool := own == ['.'] || own == ['.', '.']
  let kept := path.foldl (fun (out : List (List Char)) own => if own == ['.', '.'] then (if 1 < out.length then out.drop 1 else out) else if own == ['.'] then out else own :: out) []
  -- A path that ends in one of the two ends in `/`.
  (if path.getLast?.any isDots then [] :: kept else kept).reverse

/-- A URI as it is compared: "The scheme and host are normalized to lowercase", then "percent-encoding normalization", by which an octet is written as its character where that is unreserved and with capitals otherwise, "path segment
normalization", and "If recognized, the implementation MUST perform scheme-based normalization" (RFC 5280, 7.4, steps 2 to 5; RFC 3987, 5.3.2 and 5.3.3, which are RFC 3986, 6.2.2 and 6.2.3 for these characters). The first step is
about names that are not of ASCII, of which a URI has none. A scheme that isn't recognized keeps its port and its empty path. -/
def normalizedUri (own : String) : String :=
  let chars := own.toList
  let scheme := chars.takeWhile (· != ':')
  if scheme.length = chars.length then own
  else
    let name := String.ofList (scheme.map Char.toLower)
    let digit? (c : Char) : Option Nat := if c.isDigit then some (c.toNat - 48) else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (c.toLower.toNat - 87) else none
    let rec unescape : List Char → List Char
      | '%' :: a :: b :: more => match digit? a, digit? b with
        | some high, some low =>
          let c := Char.ofNat (16 * high + low)
          if c.isAlpha || c.isDigit || "-._~".toList.contains c then c :: unescape more else '%' :: a.toUpper :: b.toUpper :: unescape more
        | _, _ => '%' :: unescape (a :: b :: more)
      | c :: more => c :: unescape more
      | [] => []
    let rest := unescape (chars.drop (scheme.length + 1))
    let authority := match rest with
      | '/' :: '/' :: more => some (more.takeWhile fun c => !['/', '?', '#'].contains c)
      | _ => none
    let behind := match authority with
      | some own => rest.drop (2 + own.length)
      | none => rest
    let path := behind.takeWhile fun c => c != '?' && c != '#'
    let query := behind.drop path.length
    let port := portOf name
    let authority := authority.map fun own =>
      let user := own.take (own.length - (own.reverse.takeWhile (· != '@')).length)
      let host := (own.drop user.length).map Char.toLower
      -- A port that is empty, or the scheme's own, isn't written.
      let digits := (host.reverse.takeWhile (·.isDigit)).reverse
      let bare := host.take (host.length - digits.length - 1)
      let hasPort := (host.take (host.length - digits.length)).getLast? = some ':'
      user ++ if hasPort && port.isSome && (digits.isEmpty || some (String.ofList digits) == port) then bare else host
    let path := if path.head? = some '/' then ("/".intercalate ((withoutDots (((String.ofList path).splitOn "/").map (·.toList))).map String.ofList)).toList else path
    let path := if path.isEmpty && authority.isSome && port.isSome then ['/'] else path
    name ++ String.ofList (':' :: ((authority.map fun own => '/' :: '/' :: own).getD []) ++ path ++ query)

/-- Whether two general names are the same: names of a directory by 7.1; "When comparing DNS names for equality, conforming implementations MUST perform a case-insensitive exact match on the entire
DNS name" (RFC 5280, 7.2); two addresses for mail when "[t]he local-part of each name is an exact match, AND […] [t]he host-part of each name matches using a case-insensitive ASCII comparison"
(RFC 5280, 7.5); two URIs after they are prepared, when "conforming implementations shall perform a case-sensitive exact match" (RFC 5280, 7.4); and the others when they are the same. -/
def GeneralName.matches (prepare : Preparation) : GeneralName → GeneralName → Bool
  | .directory a, .directory b => Name.matches prepare a b
  | .dns a, .dns b => lower a == lower b
  | .rfc822 a, .rfc822 b => match mailbox? a, mailbox? b with
    | some (local_, host), some (localToo, its) => local_ == localToo && lower host == lower its
    | _, _ => a == b
  | .uri a, .uri b => normalizedUri a == normalizedUri b
  | .ip a, .ip b => a == b
  | .registered a, .registered b => a == b
  | .other type value, .other typeToo valueToo => type == typeToo && value == valueToo
  | .x400 a, .x400 b | .ediParty a, .ediParty b => a.same b
  | _, _ => false

/-- Whether two general names are written alike, which "identical" asks for, and not only whether they name the same. -/
def GeneralName.isIdentical : GeneralName → GeneralName → Bool
  | .directory a, .directory b => a == b
  | .dns a, .dns b | .rfc822 a, .rfc822 b | .uri a, .uri b => a == b
  | .ip a, .ip b => a == b
  | .registered a, .registered b => a == b
  | .other type value, .other typeToo valueToo => type == typeToo && value == valueToo
  | .x400 a, .x400 b | .ediParty a, .ediParty b => a.same b
  | _, _ => false

end Crypto.Pkix
