import Crypto.Ber.Decode
import Crypto.Asn1.Reference

/-!
# What is asked of notation and encodings that no suite has

Cases of our own for sentences of X.680 to X.683 and X.690 that say something of two versions of a type, of names in the tree of object identifiers, of
contexts of OSI and of the room in a string that contains an encoding. Each is right and wrong on both sides of its limit.
-/

namespace Crypto.Test.Asn1

open Crypto.Asn1 Crypto.Ber

/-- Modules together, or nothing when one can't be read. -/
def specOf (texts : List String) : Option Spec := do
  return Spec.of (← texts.mapM fun text => (readModule text).toOption)

/-- A module of one name around these assignments. -/
def withIn (body : String) (tags : String := "AUTOMATIC TAGS") : String := s!"M DEFINITIONS {tags} ::= BEGIN {body} END"

/-- The rules that a module breaks. -/
def broken (text : String) : Option (List String) := do
  return ((← specOf [text]).wrong.map (·.rule)).eraseDups

def octets (all : List UInt8) : ByteArray := ⟨all.toArray⟩

/-- What a value is, by its type and its name in a module, as octets of DER. -/
def encoded (spec : Spec) (type value : String) (rules : Rules := .distinguished) (options : Options := {}) : Option (List UInt8) := do
  let form ← (spec.type? "M" type).toOption
  let module ← spec.modules.find? (·.name == "M")
  let .value _ written := (← module.assigned? value).meaning | none
  let own ← (valueOf spec spec.fuel (.mk module []) form written).toOption
  return (← (write spec rules form own options).toOption).toList

/-- The rule by which octets are no value of a type, or nothing where they are one. -/
def refused (spec : Spec) (type : String) (own : List UInt8) (rules : Rules := .distinguished) : Option (Option String) := do
  let form ← (spec.type? "M" type).toOption
  return match read? spec rules form (octets own) with
    | .ok _ => none
    | .error why => some why.rule

/-! ## What DER refuses -/

def many : Option Spec := specOf ["M DEFINITIONS EXPLICIT TAGS ::= BEGIN
  Flag ::= BOOLEAN  Number ::= INTEGER  Kind ::= ENUMERATED { one(1) }  Bits ::= BIT STRING  Named ::= BIT STRING { a(0), b(1) }  Bytes ::= OCTET STRING
  Id ::= OBJECT IDENTIFIER  Text ::= UTF8String  Digits ::= NumericString  Old ::= UTCTime  Time ::= GeneralizedTime  Nothing ::= NULL
  Pair ::= SEQUENCE { a INTEGER, b BOOLEAN DEFAULT FALSE }  Both ::= SET { a INTEGER, b BOOLEAN }  All ::= SET OF INTEGER  List ::= SEQUENCE OF INTEGER
  Outer ::= [31] INTEGER  Inner ::= [200] IMPLICIT INTEGER
END"]

/-- spec 063 FR8: what isn't the one encoding of a value is refused, each case by its clause: lengths without an end (X.690, 10.1) and with octets they don't need
(10.1), strings in pieces (10.2), numbers with an octet too many (8.3.2, 8.4), unused bits that aren't zero (11.2.1) and zeros behind the last named bit (11.2.2), a BOOLEAN
that is neither 00 nor FF (11.1), a default that is written out (11.5), a set out of order (10.3, 11.6), times that aren't in UTC or end in a zero (11.7, 11.8), and
octets behind the value or missing from it. Beside each stands the encoding that is right, and what BER takes. -/
def der_refuses_what_is_not_canonical : Bool :=
  let isRead (type : String) (all : List UInt8) (rules : Rules := .distinguished) := (many.bind fun own => refused own type all rules) == some none
  let isWrong (type : String) (all : List UInt8) (rules : Rules := .distinguished) := (many.bind fun own => refused own type all rules).any (·.isSome)
  -- The type, what DER takes, and what only BER takes.
  let ofBer : List (String × List UInt8 × List (List UInt8)) := [
    ("Flag", [1, 1, 0xFF], [[1, 1, 1], [1, 1, 0x80], [1, 0x81, 1, 0xFF], [1, 0x82, 0, 1, 0xFF]]),
    ("Number", [2, 1, 5], [[2, 0x81, 1, 5]]),
    ("Bits", [3, 2, 3, 0xA8], [[3, 2, 3, 0xA9], [3, 2, 3, 0xAF], [0x23, 4, 3, 2, 3, 0xA8], [0x23, 0x80, 3, 2, 3, 0xA8, 0, 0]]),
    ("Named", [3, 2, 6, 0x40], [[3, 2, 5, 0x40], [3, 3, 0, 0x40, 0]]),
    ("Bytes", [4, 2, 1, 2], [[0x24, 6, 4, 1, 1, 4, 1, 2], [0x24, 0x80, 4, 1, 1, 4, 1, 2, 0, 0], [4, 0x81, 2, 1, 2]]),
    ("Text", [12, 2, 0x61, 0x62], [[0x2C, 6, 4, 1, 0x61, 4, 1, 0x62]]),
    ("Pair", [0x30, 3, 2, 1, 5], [[0x30, 6, 2, 1, 5, 1, 1, 0], [0x30, 0x80, 2, 1, 5, 0, 0], [0x30, 0x81, 3, 2, 1, 5]]),
    ("Pair", [0x30, 6, 2, 1, 5, 1, 1, 0xFF], [[0x30, 6, 2, 1, 5, 1, 1, 1]]),
    ("Both", [0x31, 6, 1, 1, 0xFF, 2, 1, 5], [[0x31, 6, 2, 1, 5, 1, 1, 0xFF]]),
    ("All", [0x31, 6, 2, 1, 1, 2, 1, 2], [[0x31, 6, 2, 1, 2, 2, 1, 1]]),
    ("Old", [23, 13] ++ "261230181500Z".toUTF8.toList, [[23, 11] ++ "2612301815Z".toUTF8.toList, [23, 17] ++ "261230191500+0100".toUTF8.toList]),
    ("Time", [24, 15] ++ "20261230181500Z".toUTF8.toList,
      [[24, 17] ++ "20261230181500.0Z".toUTF8.toList, [24, 11] ++ "2026123018Z".toUTF8.toList, [24, 19] ++ "20261230191500+0100".toUTF8.toList]),
    ("Outer", [0xBF, 31, 3, 2, 1, 5], [[0xBF, 31, 0x80, 2, 1, 5, 0, 0]]),
    ("Inner", [0x9F, 0x81, 0x48, 1, 5], [[0x9F, 0x81, 0x48, 0x81, 1, 5]])]
  -- What no rule takes.
  let never : List (String × List UInt8) := [
    ("Number", [2, 2, 0, 5]), ("Number", [2, 2, 0xFF, 0x80]), ("Number", [2, 0]), ("Number", [2, 1, 5, 0]), ("Number", [2, 2, 5]), ("Number", [0x22, 3, 2, 1, 5]),
    ("Kind", [10, 2, 0, 1]), ("Kind", [10, 1, 2]), ("Flag", [1, 2, 0xFF, 0xFF]), ("Flag", [1, 0]), ("Nothing", [5, 1, 0]), ("Bits", [3, 2, 8, 0xA8]), ("Bits", [3, 1, 1]),
    ("Bits", [3, 0]), ("Id", [6, 0]), ("Id", [6, 2, 0x2A, 0x86]), ("Id", [6, 3, 0x2A, 0x80, 1]), ("Text", [12, 1, 0xFF]), ("Digits", [18, 1, 0x61]),
    ("Pair", [0x30, 3, 1, 1, 0xFF]), ("Pair", [0x30, 6, 1, 1, 0xFF, 2, 1, 5]), ("Pair", [0x31, 3, 2, 1, 5]), ("List", [0x30, 3, 1, 1, 0]),
    ("Outer", [0xBF, 0x80, 31, 3, 2, 1, 5]), ("Inner", [0xBF, 0x81, 0x48, 3, 2, 1, 5]), ("Old", [23, 13] ++ "261330181500Z".toUTF8.toList)]
  ofBer.all (fun (type, right, others) => isRead type right && isRead type right .basic && others.all fun own => isWrong type own && isRead type own .basic) &&
    never.all fun (type, own) => isWrong type own && isWrong type own .basic

#guard der_refuses_what_is_not_canonical

/-! ## Tags with a number from 31 on -/

/-- spec 063 FR8: all octets of a large number but the last one have their first bit set, the one before the last too (X.690, 8.1.2.4, and correction 1). -/
def octets_of_tags : Bool :=
  let of (n : Nat) := writeTag true ⟨.context, n⟩
  of 30 == [0xBE] && of 31 == [0xBF, 31] && of 127 == [0xBF, 0x7F] && of 128 == [0xBF, 0x81, 0] && of 16384 == [0xBF, 0x81, 0x80, 0] &&
    of 2097152 == [0xBF, 0x81, 0x80, 0x80, 0] &&
    [30, 31, 127, 128, 16384, 2097152].all fun n => match readTag (of n ++ [7]) with
      | .ok (true, tag, [7]) => tag == ⟨.context, n⟩
      | _ => false

#guard octets_of_tags

/-! ## Names in the tree -/

/-- spec 063 FR8: which characters a label of a resource identifier has, and where a hyphen can't stand (X.680, 12.27; X.660, 7.5). -/
def labels_of_arcs : Bool :=
  ["ISO", "Joint-ISO-ITU-T", "8571_FTAM", "a.b~c", "1a", "\u00a0", "日本", "𐀀", "a--b", "ab-", "ab--c"].map isOtherLabel ==
    [true, true, true, true, true, true, true, true, true, false, false] &&
  (["", "12", "-a", "a b", "a/b", "a\"b", "xn--a"] ++ [0xE000, 0xFFFE, 0x1FFFF, 0xE0FFF].map fun n => String.singleton (Char.ofNat n)).all
    (!isOtherLabel ·)

#guard labels_of_arcs

/-- spec 063 FR8: both identifiers of a module are for one node (X.680, 13.8, sentence 1), as far as X.660 and the labels themselves say it. -/
def nodes_of_identifiers : Bool :=
  canBeSameNode [1, 0, 8571] ["ISO", "Standard", "8571"] && canBeSameNode [1, 0, 8571] ["ISO", "Standard", "8571_FTAM"] &&
    canBeSameNode [1, 0] ["1", "0"] && canBeSameNode [2, 27, 1] ["Joint-ISO-ITU-T", "Tag-Based", "1"] && canBeSameNode [2, 27, 1] ["Tag-Based", "1"] &&
    canBeSameNode [0, 0, 24, 680] ["ITU-T", "Recommendation", "X", "680"] &&
    !canBeSameNode [1, 0, 8571] ["ISO", "Standard", "8572"] && !canBeSameNode [1, 0] ["ITU-T", "0"] && !canBeSameNode [1, 0, 8571] ["ISO", "Standard"] &&
    !canBeSameNode [0, 0, 24, 680] ["ITU-T", "Recommendation", "Y", "680"] && !canBeSameNode [1, 3, 1] ["Tag-Based", "1"] &&
  broken "M { iso(1) standard(0) 9 } \"/ISO/Standard/9\" DEFINITIONS ::= BEGIN A ::= NULL END" == some [] &&
    broken "M { iso(1) standard(0) 9 } \"/ISO/Standard/8\" DEFINITIONS ::= BEGIN A ::= NULL END" == some ["13.8"]

#guard nodes_of_identifiers

/-! ## Two versions of a type -/

def versions : Option Spec := specOf ["M DEFINITIONS AUTOMATIC TAGS ::= BEGIN
  One ::= SEQUENCE { a INTEGER, ... }
  Two ::= SEQUENCE { a INTEGER, ..., b BOOLEAN }
  Three ::= SEQUENCE { a INTEGER, ..., b BOOLEAN, [[ c NULL, d INTEGER OPTIONAL ]] }
  Other ::= SEQUENCE { a INTEGER, ..., c BOOLEAN }
  Fixed ::= SEQUENCE { a INTEGER }
  E1 ::= ENUMERATED { x, ... }  E2 ::= ENUMERATED { x, ..., y }  E3 ::= ENUMERATED { x, y, ... }
  C1 ::= CHOICE { a NULL, ... }  C2 ::= CHOICE { a NULL, ..., b INTEGER }
  I1 ::= INTEGER (1..5, ...)  I2 ::= INTEGER (1..5, ..., 6..9)  I3 ::= INTEGER (1..6, ...)  I4 ::= INTEGER (1..5)
  two Two ::= { a 7, b TRUE }  three Three ::= { a 7, b TRUE, c NULL, d 9 }
  y E2 ::= y  c2 C2 ::= b : 5  seven I2 ::= 7
END"]

/-- spec 063 FR8: which types are extension-related, and in which order they are in their series (X.680, 3.8.38 to 3.8.40). -/
def series_of_types : Bool :=
  let isExtended (a b : String) : Option Bool := do
    let own ← versions
    (isExtendedBy own (← (own.type? "M" a).toOption) (← (own.type? "M" b).toOption)).toOption
  [("One", "One"), ("One", "Two"), ("Two", "Three"), ("One", "Three"), ("E1", "E2"), ("C1", "C2"), ("I1", "I2")].all
      (fun (a, b) => isExtended a b == some true) &&
    [("Two", "One"), ("Two", "Other"), ("One", "Fixed"), ("Fixed", "One"), ("E2", "E1"), ("E1", "E3"), ("C2", "C1"), ("I2", "I1"), ("I1", "I3"), ("I4", "I1"),
      ("One", "C1")].all fun (a, b) => isExtended a b == some false

#guard series_of_types

/-- spec 063 FR8: a value that a program with an older version of its type passes on comes back whole (X.680, 6, sentence 7, and 7.1), and the older one gives
what it does not know as an encoding or a number (X.680, 6, sentence 4, and 7.2). -/
def values_passed_on : Bool :=
  let relay (newer older value : String) (rules : Rules) : Option Bool := do
    let own ← versions
    let form ← (own.type? "M" newer).toOption
    let other ← (own.type? "M" older).toOption
    let module ← own.modules.head?
    let .value _ written := (← module.assigned? value).meaning | none
    let value ← (valueOf own own.fuel (.mk module []) form written).toOption
    return ((← (relayed own rules form other value).toOption).same value)
  [Rules.basic, .canonical, .distinguished].all fun rules =>
    [("Two", "One", "two"), ("Three", "One", "three"), ("Three", "Two", "three"), ("E2", "E1", "y"), ("C2", "C1", "c2"), ("I2", "I1", "seven")].all
      fun (newer, older, value) => relay newer older value rules == some true

#guard values_passed_on

/-- spec 063 FR8: two types with a class or objects in them are not identical, whatever is in them, so that a reference is no default of a component that isn't
of its own type name (X.680, C.3.3). `Spec.of` can take them for identical, as three modules of RFC 5911 and 5912 need it; types with other objects stay two. -/
def types_with_objects : Bool :=
  let text (set : String) := "M DEFINITIONS IMPLICIT TAGS ::= BEGIN
  C ::= CLASS { &id INTEGER UNIQUE, &Type }  Set C ::= { ... }  Other C ::= { ... }
  Named { C : Used } ::= SEQUENCE { id C.&id({Used}) }
  One ::= Named { {Set} }  one One ::= { id 1 }
  Holder ::= SEQUENCE { own Named { {" ++ set ++ "} } DEFAULT one }
END"
  let wrong (set : String) (areObjectsAlike : Bool) : Option (List String) := do
    return ((Spec.of [← (readModule (text set)).toOption] areObjectsAlike).wrong.map (·.rule)).eraseDups
  wrong "Set" false == some ["25.12"] && wrong "Set" true == some [] && wrong "Other" false == some ["25.12"] && wrong "Other" true == some ["25.12"]

#guard types_with_objects

/-! ## Tables -/

def tables : Option Spec := specOf ["M DEFINITIONS IMPLICIT TAGS ::= BEGIN
  CLASS-1 ::= CLASS { &id INTEGER UNIQUE, &kind INTEGER, &Type } WITH SYNTAX { ID &id KIND &kind TYPE &Type }
  Set CLASS-1 ::= { { ID 1 KIND 5 TYPE INTEGER } | { ID 2 KIND 5 TYPE BOOLEAN } | { ID 3 KIND 6 TYPE NULL } }
  Empty CLASS-1 ::= { ... }
  ById ::= SEQUENCE { id CLASS-1.&id({Set}), value CLASS-1.&Type({Set}{@id}) }
  ByKind ::= SEQUENCE { kind CLASS-1.&kind({Set}), value CLASS-1.&Type({Set}{@kind}) }
  Kinds INTEGER ::= { Set.&kind }
  None ::= INTEGER (Empty.&id)
  k ById ::= { id 2, value BOOLEAN : TRUE }
END"]

/-- spec 063 FR8: an identifier chooses the one type of an open value, and another component may leave several (X.682, 10.19 to 10.21). A set of values from
objects needs an object when it's used (X.681, 15.9). -/
def rows_of_tables : Bool :=
  let isIn (type : String) (value : Val) : Option (Option Bool) := do
    let own ← tables
    return (belongs own own.fuel [] (← (own.type? "M" type).toOption) value).toOption
  let of (type : Ty) (value : Val) : Val := .open_ default type value
  let pair (name : String) (n : Int) (value : Val) : Val := .components [(name, .integer n), ("value", value)]
  isIn "ById" (pair "id" 1 (of (.integer []) (.integer 4))) == some (some true) && isIn "ById" (pair "id" 1 (of .boolean (.boolean true))) == some (some false) &&
    isIn "ByKind" (pair "kind" 5 (of (.integer []) (.integer 4))) == some (some true) &&
    isIn "ByKind" (pair "kind" 5 (of .boolean (.boolean true))) == some (some true) &&
    isIn "ByKind" (pair "kind" 6 (of .boolean (.boolean true))) == some (some false) &&
    isIn "Kinds" (.integer 6) == some (some true) && isIn "Kinds" (.integer 7) == some (some false) && isIn "None" (.integer 1) == some none &&
    (tables.bind fun own => encoded own "ById" "k") == some [0x30, 6, 2, 1, 2, 1, 1, 0xFF] &&
    (tables.bind fun own => refused own "ById" [0x30, 6, 2, 1, 2, 1, 1, 0xFF]) == some none &&
    (tables.bind fun own => refused own "ById" [0x30, 6, 2, 1, 2, 2, 1, 5]).any (·.isSome)

#guard rows_of_tables

/-! ## Contexts, contents and data of other types -/

/-- spec 063 FR8: a context by its number is one that is defined, and while contexts are negotiated one that is proposed with that syntax (X.680, 36.6 and
36.7). -/
def contexts_of_osi : Bool :=
  let ber := [2, 1, 1]
  let der := [2, 1, 2, 1]
  let id (n : Int) : Val := .choice "presentation-context-id" (.integer n)
  let both (n : Int) (arcs : List Nat) : Val :=
    .choice "context-negotiation" (.components [("presentation-context-id", .integer n), ("transfer-syntax", .arcs arcs)])
  let defined := Environment.osi [⟨1, [ber]⟩] none
  let negotiating := Environment.osi [⟨1, [ber]⟩] (some [⟨3, [ber, der]⟩])
  allowsIdentification defined (id 1) && !allowsIdentification defined (id 3) && !allowsIdentification negotiating (id 1) &&
    !allowsIdentification .other (id 1) && !allowsIdentification defined (both 1 ber) && allowsIdentification negotiating (both 3 der) &&
    !allowsIdentification negotiating (both 3 [2, 1, 9]) && !allowsIdentification negotiating (both 1 ber) && !allowsIdentification .other (both 3 der) &&
    [defined, negotiating, .other].all fun where_ => allowsIdentification where_ (.choice "syntax" (.arcs ber)) && allowsIdentification where_ (.choice "fixed" .null)

#guard contexts_of_osi

def containers : Option Spec := specOf ["M DEFINITIONS ::= BEGIN
  Room ::= OCTET STRING (SIZE (3..4)) (CONTAINING INTEGER)
  Bits ::= BIT STRING (SIZE (24)) (CONTAINING INTEGER)
  More ::= OCTET STRING (SIZE (3, ...)) (CONTAINING INTEGER)
  small Room ::= CONTAINING 5  large Room ::= CONTAINING 300  larger Room ::= CONTAINING 70000
  bits Bits ::= CONTAINING 5  more More ::= CONTAINING 70000
  Ext ::= EXTERNAL
  ext Ext ::= { identification syntax : { 2 1 1 }, data-value '0500'H }
END"]

/-- spec 063 FR8: an encoding in bits or octets has the room that their size leaves (X.682, 11.4, sentence 4, and 11.6, sentence 4). -/
def room_for_contents : Bool :=
  let of (type value : String) := containers.bind fun own => encoded own type value
  let isRefused (type : String) (all : List UInt8) := containers.bind fun own => refused own type all
  of "Room" "small" == some [4, 3, 2, 1, 5] && of "Room" "large" == some [4, 4, 2, 2, 1, 0x2C] && of "Room" "larger" == none &&
    of "Bits" "bits" == some [3, 4, 0, 2, 1, 5] && of "More" "more" == some [4, 5, 2, 3, 1, 0x11, 0x70] &&
    isRefused "Room" [4, 3, 2, 1, 5] == some none && isRefused "Room" [4, 5, 2, 3, 1, 0x11, 0x70] == some (some "X.682, 11.4") &&
    isRefused "Bits" [3, 5, 0, 2, 2, 1, 0x2C] == some (some "X.682, 11.4") && isRefused "More" [4, 5, 2, 3, 1, 0x11, 0x70] == some none

#guard room_for_contents

/-- Types, each with one of its shortest values, and how many octets that has. -/
def shortest : List (String × String × Nat) := [
  ("BOOLEAN", "TRUE", 3), ("NULL", "NULL", 2), ("INTEGER (200..300)", "200", 4), ("INTEGER (-300..-200 | 70000)", "-200", 4), ("ENUMERATED { a(300), b(40000) }", "a", 4),
  ("SEQUENCE { a BOOLEAN, b INTEGER OPTIONAL, c NULL DEFAULT NULL, ..., d BOOLEAN }", "{ a TRUE }", 5), ("CHOICE { a BOOLEAN, b NULL }", "b : NULL", 2),
  ("BMPString (SIZE (2))", "\"ab\"", 6), ("[1] EXPLICIT BOOLEAN", "TRUE", 5), ("SEQUENCE (SIZE (2..3)) OF NULL", "{ NULL, NULL }", 6), ("BIT STRING (SIZE (9))", "'000000000'B", 5),
  ("BIT STRING { a(20) } (SIZE (21))", "{}", 3), ("OCTET STRING (SIZE (5, ...))", "'0000000000'H", 2), ("OBJECT IDENTIFIER", "{ 1 2 }", 3), ("REAL", "0", 2)]

/-- spec 063 FR8: contents for whose values the size leaves no room are an error of the module (X.682, 11.4, sentence 5, and 11.6, sentence 5): types like the two that the text gives, with NULL in three
bits, are refused (X.682, 11.3), and so is each size of one octet or one bit less than the shortest value has, which DER writes in just so many. -/
def contents_need_room : Bool :=
  let faults (type : String) : Option (List String) := (specOf [withIn s!"T ::= {type}"]).map fun spec => spec.wrong.map (·.rule)
  let ber := "ENCODED BY { 2 1 1 }"
  faults "BIT STRING (CONTAINING NULL) (SIZE (3))" == some ["X.682, 11.3"] && faults "BIT STRING (SIZE (3)) (CONTAINING NULL)" == some ["X.682, 11.4"] &&
    faults s!"OCTET STRING (SIZE (2)) (CONTAINING BOOLEAN {ber})" == some ["X.682, 11.6"] && faults s!"OCTET STRING (SIZE (3)) (CONTAINING BOOLEAN {ber})" == some [] &&
    faults "OCTET STRING (SIZE (2)) (CONTAINING BOOLEAN ENCODED BY { 1 2 3 })" == some [] && faults "BIT STRING (SIZE (25..31)) (CONTAINING BOOLEAN)" == some ["X.682, 11.4"] &&
    faults "OCTET STRING (SIZE (1..2, ...)) (CONTAINING BOOLEAN)" == some [] &&
    shortest.all fun (type, value, n) =>
      let isLeast := (specOf [withIn s!"T ::= {type} v T ::= {value}"]).any fun spec => match spec.type? "M" "T" with
        -- What can get more can have shorter values than those that are written.
        | .ok own => leastOctets spec spec.fuel own == n && (own.isExtensible || (encoded spec "T" "v").any (·.length == n))
        | .error _ => false
      isLeast && faults s!"OCTET STRING (SIZE ({n})) (CONTAINING {type})" == some [] && faults s!"OCTET STRING (SIZE (0..{n - 1})) (CONTAINING {type})" == some ["X.682, 11.4"] &&
        faults s!"BIT STRING (SIZE ({8 * n}..MAX)) (CONTAINING {type})" == some [] && faults s!"BIT STRING (SIZE (0..{8 * n - 1})) (CONTAINING {type})" == some ["X.682, 11.4"]

#guard contents_need_room

/-- spec 063 FR8: EXTERNAL with each of its three encodings comes back as it was (X.690, 8.18.5 to 8.18.9). -/
def data_in_external : Bool :=
  let isRight (all : List UInt8) (rules : Rules := .distinguished) := (containers.bind fun own => refused own "Ext" all rules) == some none
  (containers.bind fun own => encoded own "Ext" "ext") == some [0x28, 8, 6, 2, 0x51, 1, 0x81, 2, 5, 0] &&
    (containers.bind fun own => encoded own "Ext" "ext" .basic { external := "arbitrary" }) == some [0x28, 9, 6, 2, 0x51, 1, 0x82, 3, 0, 5, 0] &&
    (containers.bind fun own => encoded own "Ext" "ext" .basic { external := "single-ASN1-type" }) == some [0x28, 8, 6, 2, 0x51, 1, 0xA0, 2, 5, 0] &&
    isRight [0x28, 8, 6, 2, 0x51, 1, 0x81, 2, 5, 0] && isRight [0x28, 8, 6, 2, 0x51, 1, 0xA0, 2, 5, 0] && isRight [0x28, 8, 6, 2, 0x51, 1, 0x82, 2, 3, 0xA8]

#guard data_in_external

/-- spec 063 FR8: a string of digits as CHARACTER STRING, with the names that X.680 gives to its syntaxes (41.3 and 41.5), and no other type of strings. -/
def strings_by_their_syntax : Bool :=
  (match characterString "NumericString" [49, 32], characterString "PrintableString" [65] with
    | .ok a, .ok b =>
      a.same (.components [("identification", .choice "syntaxes" (.components [("abstract", .arcs [2, 1, 0, 1, 0]), ("transfer", .arcs [2, 1, 1])])),
        ("string-value", .octets (octets [18, 2, 49, 32]))]) &&
      b.same (.components [("identification", .choice "syntaxes" (.components [("abstract", .arcs [2, 1, 0, 1, 1]), ("transfer", .arcs [2, 1, 1])])),
        ("string-value", .octets (octets [19, 1, 65]))])
    | _, _ => false) && (characterString "IA5String" [65]).toOption.isNone

#guard strings_by_their_syntax

/-- spec 063 FR8: how many characters four types of strings have (X.680, 43.5 to 43.8), in the order of their numbers. -/
def alphabets_in_order : Bool :=
  ["NumericString", "PrintableString", "VisibleString", "IA5String"].map (fun name => (alphabet name).length) == [11, 74, 95, 128] &&
    ((alphabet "PrintableString").map Char.ofNat |> String.ofList) == " '()+,-./0123456789:=?ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz"

#guard alphabets_in_order

/-! ## What the second reading of X.680 found -/

/-- Whether each pair of modules is right on one side and wrong on the other, by the rule that it names. -/
def isOnBothSides (all : List (String × String × String)) : Bool :=
  all.all fun (rule, right, wrong) => broken (withIn right) == some [] && (broken (withIn wrong)).any (·.contains rule)

/-- spec 063 FR8: a constraint lets a value through or not as X.680 says on either side of each rule that its second reading named. Each pair has a module that is right
and one that breaks the rule. -/
def reading_of_x680 : Bool := isOnBothSides [
  -- 49.7 and C.6.2: a type in a set brings its own values, of which one at least is in the parent.
  ("49.7", "T ::= INTEGER (1..10) B ::= INTEGER (4..6) A ::= T (B)", "B ::= INTEGER (4..6) A ::= INTEGER (1..3 ^ B)"),
  ("49.7", "A ::= IA5String (SIZE (1..3) ^ SIZE (2..5))", "A ::= IA5String (SIZE (1) ^ SIZE (2))"),
  ("C.6.2", "V ::= INTEGER (0..30) W ::= INTEGER (25..35) Z ::= V (W | 24)", "V ::= INTEGER (0..30) Y ::= INTEGER (31..35) Z ::= V (Y | 24)"),
  -- 51.11: the ends of a range of durations are durations alike, and a value is held to them by its one form.
  ("51.11.3", "A ::= TIME (\"PT1M0.00S\"..\"PT1M30.00S\")", "A ::= TIME (\"PT1M0.00S\"..\"PT1M30.0S\")"),
  ("16.2", "A ::= TIME (\"PT1M0S\"..\"PT1M30S\") a A ::= \"PT0H1M10S\"", "A ::= TIME (\"PT1M0S\"..\"PT1M30S\") a A ::= \"PT0H2M10S\""),
  -- 22.7 and G.2.5: bits with names are as many as the digits in notation, and the same whatever zeros are behind them where names give them.
  ("51.5.4", "T ::= BIT STRING { a(0), b(1) } (SIZE (4)) x T ::= {a} z T ::= '1000'B", "T ::= BIT STRING { a(0), b(1) } (SIZE (4)) y T ::= '1'B"),
  ("16.2", "S ::= BIT STRING { a(0), b(1) } U ::= S ('1'B) u U ::= '100'B", "S ::= BIT STRING { a(0), b(1) } U ::= S ('1'B) u U ::= '010'B"),
  -- 51.8.7: without `...`, a component with a default may be left out, one that is OPTIONAL is absent.
  ("16.2", "S ::= SEQUENCE { a INTEGER, b INTEGER DEFAULT 1 } T ::= S (WITH COMPONENTS { a }) t T ::= { a 5 }",
    "S ::= SEQUENCE { a INTEGER, b INTEGER OPTIONAL } T ::= S (WITH COMPONENTS { a }) t T ::= { a 5, b 1 }"),
  -- 50.11, sentence 9: a table keeps the additions of the field's type.
  ("16.2", "C ::= CLASS { &id INTEGER (1..3, ..., 4) UNIQUE } S C ::= { {&id 4} } x C.&id ({S}) ::= 4",
    "C ::= CLASS { &id INTEGER (1..3, ..., 4) UNIQUE } S C ::= { {&id 4} } x C.&id ({S}) ::= 2"),
  -- 25.5 and 27.2: only a sequence has to have a component for COMPONENTS OF.
  ("25.5", "S ::= SET {} T ::= SET { a INTEGER, COMPONENTS OF S }", "S ::= SEQUENCE {} T ::= SEQUENCE { a INTEGER, COMPONENTS OF S }"),
  -- 51.10.2: white space around the sign of equality; a setting has a name.
  ("51.10.3", "A ::= TIME (SETTINGS \"Basic = Date  Date=YMD\")", "A ::= TIME (SETTINGS \"Basic=\")"),
  -- 21.8: in XML, a number for a type of base 2 only is one of base 2.
  ("16.2", "R ::= REAL (WITH COMPONENTS { mantissa (-16..16), base (2), exponent (-8..8) }) r ::= <R>0.5</R>",
    "R ::= REAL (WITH COMPONENTS { mantissa (-16..16), base (2), exponent (-8..8) }) s ::= <R>0.1</R>"),
  -- 25.12, C.7.7 and X.681, 11.7: a default and a setting are values of their types with their constraints.
  ("25.12", "S ::= SEQUENCE { a INTEGER (1..5) DEFAULT 3 }", "S ::= SEQUENCE { a INTEGER (1..5) DEFAULT 7 }"),
  ("X.681, 11.7", "C ::= CLASS { &v INTEGER (1..5) } o C ::= { &v 3 }", "C ::= CLASS { &v INTEGER (1..5) } o C ::= { &v 7 }"),
  -- 12.15.8: a reference is to a character that XML can have.
  ("12.15", "a ::= <UTF8String>&#65;&#x42;</UTF8String>", "a ::= <UTF8String>&#xD800;</UTF8String>"),
  ("12.15", "a ::= <UTF8String>&#65;&#x42;</UTF8String>", "a ::= <UTF8String>&#0;</UTF8String>"),
  ("12.15", "a ::= <UTF8String>&#65;&#x42;</UTF8String>", "a ::= <UTF8String>&#x110000;</UTF8String>"),
  -- 14.2: the low line before a name that begins with XML.
  ("14.3", "XMLa ::= INTEGER a ::= <_XMLa>5</_XMLa>", "XMLa ::= INTEGER b ::= <XMLa>5</XMLa>"),
  -- 21.4: mantissa, base and exponent, in this order and alone.
  ("21.5", "a REAL ::= { mantissa 1, base 10, exponent 2 }", "a REAL ::= { base 10, mantissa 1, exponent 2 }"),
  ("21.5", "a REAL ::= { mantissa 1, base 10, exponent 2 }", "a REAL ::= { mantissa 1, base 10, exponent 2, sign 1 }"),
  -- 36.5 and 37.5: what the associated types make absent.
  ("16.2", "x EMBEDDED PDV ::= { identification fixed : NULL, data-value '00'H }",
    "x EMBEDDED PDV ::= { identification fixed : NULL, data-value-descriptor \"a\", data-value '00'H }"),
  ("16.2", "x EXTERNAL ::= { identification syntax : {1 2 3}, data-value '00'H }",
    "x EXTERNAL ::= { identification syntaxes : { abstract {1 2}, transfer {1 3} }, data-value '00'H }"),
  -- 42, sentence 5: the names of characters are imported.
  ("14.4", "x IA5String ::= \"a\"", "x IA5String ::= cr"),
  -- 49.6: an exception without a marker only where a parameter or a comment is.
  ("49.6", "A ::= OCTET STRING (CONSTRAINED BY {} !5)", "A ::= OCTET STRING (CONTAINING INTEGER !5)"),
  ("49.6", "A ::= INTEGER (1..5, ... !5)", "A ::= INTEGER (1..5 !5)"),
  -- 51.1: Table 11 for fields of classes, alphabets and the types of time.
  ("51.1", "C ::= CLASS { &id INTEGER } A ::= C.&id (3)", "C ::= CLASS { &id INTEGER } A ::= C.&id (1..5)"),
  ("51.1", "A ::= IA5String (FROM (\"a\"..\"z\"))", "A ::= TeletexString (FROM (\"a\"..\"z\"))"),
  ("51.1", "A ::= DURATION (WITH COMPONENTS {..., weeks ABSENT})", "A ::= DATE (WITH COMPONENTS {..., years ABSENT})"),
  -- 51.4.4: ends of one character in an alphabet.
  ("51.4.4", "A ::= IA5String (FROM (\"a\"..\"z\"))", "A ::= IA5String (FROM (\"ab\"..\"z\"))"),
  -- 51.8.6 and 51.8.10.2, said of a type.
  ("51.8.6", "S ::= SEQUENCE { a INTEGER OPTIONAL, b INTEGER OPTIONAL } T ::= S (WITH COMPONENTS {..., a ABSENT, b ABSENT})",
    "S ::= SEQUENCE { a INTEGER OPTIONAL, b INTEGER OPTIONAL } T ::= S (WITH COMPONENTS {..., b ABSENT, a ABSENT})"),
  ("51.8.6", "S ::= SET { a INTEGER OPTIONAL, b INTEGER OPTIONAL } T ::= S (WITH COMPONENTS {..., a ABSENT})",
    "S ::= SET { a INTEGER OPTIONAL, b INTEGER OPTIONAL } T ::= S (WITH COMPONENTS {..., a ABSENT, a PRESENT})"),
  ("51.8.10.2", "S ::= CHOICE { a INTEGER, b NULL } T ::= S (WITH COMPONENTS {..., a PRESENT, b ABSENT})",
    "S ::= CHOICE { a INTEGER, b NULL } T ::= S (WITH COMPONENTS {..., a PRESENT, b PRESENT})"),
  -- 51.12.3 and 51.12.4, said of a type.
  ("51.12.3", "A ::= TIME (\"2000-01\"..\"2011-01\")", "A ::= TIME (\"1500-01\"..\"2011-01\")"),
  ("51.12.4", "A ::= TIME (\"10:00+01\"..\"11:00+01\")", "A ::= TIME (\"10:00+01\"..\"11:00+02\")"),
  -- 51.8.3: a table inside, written as a set of values, with a marker beside it.
  ("51.8.3", "C ::= CLASS { &id INTEGER UNIQUE } S C ::= { {&id 1} } A ::= SEQUENCE { a C.&id } B ::= A (WITH COMPONENTS {a ({S})})",
    "C ::= CLASS { &id INTEGER UNIQUE } S C ::= { {&id 1} } A ::= SEQUENCE { a C.&id } B ::= A (WITH COMPONENTS {a ({S})}, ...)"),
  -- 51.13.4: a range of recurrences is over their digits.
  ("16.2", "A ::= TIME (1..1) a A ::= \"R5/P1Y\"", "A ::= TIME (1..1) b A ::= \"R15/P1Y\"")]

#guard reading_of_x680

/-- spec 063 FR8: what the second reading of X.680 found of times, patterns, tags of lists and extensibility: a difference of whole hours with `:00` (38.3.3, Table 7),
the weeks that a year has (38.2.1 with ISO 8601, 4.1.4), `\` before any character but those of classes (A.2.8), no `|` at the end of a group (A.2.10), the tag of a type
of another module (26.10), and an alphabet that makes a constraint extensible (3.8.34, 51.7.4). -/
def reading_of_notation : Bool :=
  let reads (text : String) : Option Regex := Regex.read (fun _ => none) text.toList
  let ext (body : String) : Option Bool := do return (← ((← specOf [withIn body]).type? "M" "A").toOption).isExtensible
  let twoModules (value : String) : Option (List String) := do
    return ((← specOf ["O DEFINITIONS AUTOMATIC TAGS ::= BEGIN T ::= INTEGER END", withIn s!"L ::= SEQUENCE OF O.T {value}"]).wrong.map (·.rule))
  (Time.read "10:00+02:00").map (·.write) == some "10:00+02" && (Time.read "10:00+02:60").isNone && (Time.read "10:00+02:30").map (·.write) == some "10:00+02:30" &&
  (Time.read "1985-W53").isNone && (Time.read "2015-W53").isSome && (Time.read "2020-W53").isSome && (Time.read "2021-W53").isNone && (Time.read "2004-W53").isSome &&
  (reads "\\a").any (·.matches [97]) && (reads "[\\a]").any (·.matches [97]) && (reads "\\.").any (·.matches [46]) && (reads "\\d").any (·.matches [53]) &&
  (reads "(a|)").isNone && (reads "(a|b)").isSome && (reads "a|").isNone && (reads "|a").isNone &&
  twoModules "a ::= <L><T>5</T></L>" == some [] && twoModules "b ::= <L><O.T>5</O.T></L>" == some ["26.10"] &&
  ext "A ::= IA5String (FROM (\"a\"..\"z\", ...))" == some true && ext "A ::= IA5String (FROM (\"a\"..\"z\"))" == some false

#guard reading_of_notation

/-- spec 063 FR8: Tables 1, 2, 9 and 10, which nothing else asks, as the code has them: the tags of the universal class and their types, the characters of the
notation, and those of NumericString and PrintableString. -/
def tables_of_x680 : Bool :=
  let printable := String.ofList ((alphabet "PrintableString").map Char.ofNat)
  Gen.universalTags.length == 25 && (Gen.universalTags.find? (·.1 == 12)).map (·.2.2) == some ["UTF8String"] &&
  Gen.characters.length == 28 && isCharacter 'a' && isCharacter '&' && !isCharacter '$' && isCharacter (Char.ofNat 8209) &&
  String.ofList ((alphabet "NumericString").map Char.ofNat) == " 0123456789" &&
  printable == " '()+,-./0123456789:=?ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz" &&
  Gen.numericCharacters.length == 2 && Gen.printableCharacters.length == 15

#guard tables_of_x680

/-- spec 063 FR8: what the third reading of X.680 found: sizes are tried as numbers, however large (16.7 and 49.7), for lists of OF too; a type of base 2 only keeps
that in its constraints and by a name of 2 (21.8); a size of bits with names by a name (22.7 and 51.5.3); a default whose table leads out of it (25.12); C.6.2 for
enumerations, BOOLEAN and sizes; a table at any depth (51.8.3); and `-00` is no difference (38.2.1). -/
def third_reading_of_x680 : Bool := isOnBothSides [
  ("49.7", "A ::= OCTET STRING (SIZE (0..2147483647)) B ::= IA5String (SIZE (1..4294967295))", "A ::= OCTET STRING (SIZE (2147483646) ^ SIZE (2147483647))"),
  ("49.7", "A ::= SEQUENCE (SIZE (1..3 ^ 2..5)) OF INTEGER", "A ::= SEQUENCE (SIZE (1..3 ^ 4..5)) OF INTEGER"),
  ("49.7", "A ::= SET (SIZE (1..3 ^ 2..5)) OF INTEGER", "A ::= SET (SIZE (1..3 ^ 4..5)) OF INTEGER"),
  ("16.2", "two INTEGER ::= 2 R ::= REAL (WITH COMPONENTS { mantissa (-16..16), base (two), exponent (-8..8) }) r ::= <R>0.5</R> S ::= R (1..5)",
    "two INTEGER ::= 2 R ::= REAL (WITH COMPONENTS { mantissa (-16..16), base (two), exponent (-8..8) }) s ::= <R>0.1</R>"),
  ("51.5.4", "n INTEGER ::= 4 N ::= INTEGER (4) T ::= BIT STRING { a(0), b(1) } (SIZE (n)) x T ::= {a} U ::= BIT STRING { a(0) } (SIZE (N)) u U ::= {a}",
    "n INTEGER ::= 4 T ::= BIT STRING { a(0), b(1) } (SIZE (n)) x T ::= '1'B"),
  ("X.682, 10.9", "C ::= CLASS { &id INTEGER UNIQUE, &T } S C ::= { { &id 1, &T INTEGER } } A ::= SEQUENCE { id C.&id ({S}), v C.&T ({S}{@id}) DEFAULT INTEGER : 5 }",
    "C ::= CLASS { &id INTEGER UNIQUE, &T } S C ::= { { &id 1, &T INTEGER } } A ::= SEQUENCE { v C.&T ({S}{@id}) }"),
  ("C.6.2", "E ::= ENUMERATED { a, b, c } P ::= E (a | b) Q ::= E (b) Z ::= P (Q | a)", "E ::= ENUMERATED { a, b, c } P ::= E (a | b) Q ::= E (c) Z ::= P (Q | a)"),
  ("C.6.2", "P ::= BOOLEAN (TRUE) Q ::= BOOLEAN (TRUE) Z ::= P (Q | TRUE)", "P ::= BOOLEAN (TRUE) Q ::= BOOLEAN (FALSE) Z ::= P (Q | TRUE)"),
  ("C.6.2", "P ::= IA5String (SIZE (1..3)) Q ::= IA5String (SIZE (2)) Z ::= P (Q | \"a\")", "P ::= IA5String (SIZE (1..3)) Q ::= IA5String (SIZE (5)) Z ::= P (Q | \"a\")"),
  ("51.8.3", "C ::= CLASS { &id INTEGER UNIQUE } S C ::= { {&id 1} } I ::= SEQUENCE { a C.&id } A ::= SEQUENCE { s I } B ::= A (WITH COMPONENTS {s (WITH COMPONENTS {a ({S})})})",
    "C ::= CLASS { &id INTEGER UNIQUE } S C ::= { {&id 1} } I ::= SEQUENCE { a C.&id } A ::= SEQUENCE { s I } B ::= A (WITH COMPONENTS {s (WITH COMPONENTS {a ({S})})}, ...)")] &&
  (Time.read "10:00-00").isNone && (Time.read "10:00+00").isSome && (Time.read "10:00-00:30").isSome

#guard third_reading_of_x680

/-- spec 063 FR8: what the fourth reading of X.680 found: a table at any depth is a set of values on a field of a class there, and a value in braces is none
(51.8.3); base 2 alone is what lets 2 through and not 10, by names, arithmetic or ALL EXCEPT (21.8); a default's digits are held to its sizes, and a table that leads
out of it is asked when its sequence is there (25.12; X.682, 10.17 and 10.18); a size is extensible by its constraint (50.4 with 51.5.3); and a hyphen ends no
range of a class (A.2.2). -/
def fourth_reading_of_x680 : Bool := isOnBothSides [
  ("51.8.3", "I ::= SEQUENCE { x INTEGER } N ::= SEQUENCE { a I } B ::= N (WITH COMPONENTS {a ({x 1})}, ...) L ::= SEQUENCE { a SEQUENCE OF INTEGER } C ::= L (WITH COMPONENTS {a ({1, 2})}, ...)",
    "C ::= CLASS { &id INTEGER UNIQUE } S C ::= { {&id 1} } I ::= SEQUENCE { a C.&id } A ::= SEQUENCE { s I } B ::= A (WITH COMPONENTS {s (WITH COMPONENTS {a ({S})})}, ...)"),
  -- 0.5 is the same number in base 2, and 0.1 is not: its mantissa has 53 bits, which the constraint leaves out.
  ("16.2", "R ::= REAL (WITH COMPONENTS {..., mantissa (-16..16), base (ALL EXCEPT 10)}) r ::= <R>0.5</R> T ::= REAL (WITH COMPONENTS {..., base (2 | 2)}) t T ::= 0.5",
    "R ::= REAL (WITH COMPONENTS {..., mantissa (-16..16), base (ALL EXCEPT 10)}) s ::= <R>0.1</R>"),
  ("51.5.4", "T ::= BIT STRING { a(0), b(1) } (SIZE (4)) S ::= SEQUENCE { t T DEFAULT {a} }", "T ::= BIT STRING { a(0), b(1) } (SIZE (4)) S ::= SEQUENCE { t T DEFAULT '1'B }"),
  ("X.682, 10.9", "C ::= CLASS { &id INTEGER UNIQUE, &T } S C ::= { { &id 1, &T INTEGER } } A ::= SEQUENCE { id C.&id ({S}), v SEQUENCE { w C.&T ({S}{@id}) } DEFAULT { w INTEGER : 5 } }",
    "C ::= CLASS { &id INTEGER UNIQUE, &T } S C ::= { { &id 1, &T INTEGER } } A ::= SEQUENCE { v SEQUENCE { w C.&T ({S}{@id}) } }")] &&
  ((specOf [withIn "A ::= IA5String (SIZE (1..5, ...))"]).bind fun spec => (spec.type? "M" "A").toOption.map (·.isExtensible)) == some true &&
  ((specOf [withIn "A ::= SEQUENCE (SIZE (1..5, ...)) OF INTEGER"]).bind fun spec => (spec.type? "M" "A").toOption.map (·.isExtensible)) == some true &&
  (Regex.read (fun _ => none) "[a-\\d]".toList).isNone && (Regex.read (fun _ => none) "[a-]".toList).any (·.matches [45]) &&
  (Regex.read (fun _ => none) "[^-]".toList).any (!·.matches [45]) &&
  -- Base 2 by a type in the constraint, which brings its own (X.680, 21.8 with 51.3).
  isOnBothSides [("16.2", "Two ::= INTEGER (2) R ::= REAL (WITH COMPONENTS {..., mantissa (-16..16), base (Two)}) r R ::= 0.5",
    "Two ::= INTEGER (2) R ::= REAL (WITH COMPONENTS {..., mantissa (-16..16), base (Two)}) r ::= <R>0.1</R>")]

#guard fourth_reading_of_x680

end Crypto.Test.Asn1
