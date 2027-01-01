import Crypto.Asn1.Constraints
import Crypto.Asn1.Rules
import Crypto.Ber.Strings

/-!
# Encoding by type

The encoding of a value by BER, CER or DER (X.690, 8 to 11). Where BER leaves a choice to the sender it's one of `Options`; CER and DER have none.

A comment names a sentence of X.690 by its place and says in other words what it asks for (spec 003 FR14).
-/

namespace Crypto.Ber

open Crypto.Asn1

/-- What a sender chooses in BER (X.690, 7.3), and what it knows from elsewhere. In CER and DER only the last three count. -/
structure Options where
  /-- The form of the length of a constructed encoding with so many octets (X.690, 8.1.3.2 b and c), and of a primitive one (X.690, 8.1.3.3 and 8.1.3.5,
  sentence 6): one that has no room for the length gives way to the shortest one. -/
  constructedLength : Nat → LengthForm := .fewest
  primitiveLength : Nat → LengthForm := .fewest
  /-- The octet for TRUE, any but zero (X.690, 8.2.2, sentence 2). -/
  true_ : UInt8 := 0xFF
  /-- One of the bases 2, 8 and 16 by their logarithms 1, 3 and 4 (X.690, 8.5.4). -/
  realBase : Nat := 1
  /-- How many octets a segment of a string has, and none for a string in one piece (X.690, 8.6.1, 8.6.4, 8.7.1 and 8.7.3.1). -/
  segment : Option Nat := none
  /-- How the components of a set are put in order, by their tags (X.690, 8.11.2), and the members of a set of one type, by their encodings (X.690, 8.12.3). -/
  order : List (Tag × Tlv) → List (Tag × Tlv) := id
  orderOf : List Tlv → List Tlv := id
  /-- Whether a component that is as its default says is written (X.690, 8.9.3 and 8.11.3). -/
  withDefaults : Bool := false
  /-- The register of coded character sets, for the escape sequences of strings, if somebody has it (X.690, 8.23.5.1). -/
  register : Option (List Registered) := none
  /-- Whether who uses the notation has allowed announcers (X.690, 8.23.5.4). -/
  allowsAnnouncers : Bool := false
  /-- How to put a value that is in EXTERNAL: as the encoding of its type, as octets or as bits (X.690, 8.18.5 to 8.18.8). -/
  external : String := "octet-aligned"
deriving Inhabited

/-- A form that has room for a length: the one that is asked for, or the shortest one. -/
def LengthForm.fitting (own : LengthForm) (isConstructed : Bool) (n : Nat) : LengthForm :=
  match own with
  | .short => if n < 128 then .short else .fewest n
  | .long count => if 0 < count && count < 127 && countOf n ≤ count then .long count else .fewest n
  | .indefinite => if isConstructed then .indefinite else .fewest n

/-- A primitive encoding with its length: the fewest octets in CER and DER (X.690, 9.1, sentence 2, and 10.1). -/
def primitive (rules : Rules) (options : Options) (tag : Tag) (contents : Octets) : Tlv :=
  let n := contents.length
  .primitive tag (if rules.isCanonical then .fewest n else (options.primitiveLength n).fitting false n) contents

/-- A constructed encoding: without a length in CER (X.690, 9.1, sentence 1), with one in DER (X.690, 10.1). -/
def constructed (rules : Rules) (options : Options) (tag : Tag) (parts : List Tlv) : Tlv :=
  let n := (Tlv.writeAll parts).length
  .constructed tag (match rules with
    | .basic => (options.constructedLength n).fitting true n
    | .canonical => .indefinite
    | .distinguished => .fewest n) parts

/-- An encoding with another tag in the place of its own one: implicit tagging, which leaves form and contents as they are (X.690, 8.14.4). -/
def Tlv.retag (own : Tlv) (tag : Tag) : Tlv :=
  match own with
  | .primitive _ form contents => .primitive tag form contents
  | .constructed _ form parts => .constructed tag form parts

/-- An encoding with all tags of its type: the innermost one stands in the place of its own, and each other one is around it, constructed (X.690, 8.14.2 to
8.14.4). A choice and an open type have the tags of what is chosen, and theirs are all around that (X.690, 8.13 and 8.15). -/
def withTags (rules : Rules) (options : Options) (isBare : Bool) (tags : List Tag) (own : Tlv) : Tlv :=
  let around (all : List Tag) (own : Tlv) : Tlv := all.reverse.foldl (fun own tag => constructed rules options tag [own]) own
  match tags.getLast? with
  | some last => if isBare then around tags own else around tags.dropLast (own.retag last)
  | none => own

/-- Pieces of so many octets; the last one has what is left. `fuel` is how many octets there are. -/
def inPieces (count : Nat) : (fuel : Nat) → Octets → List Octets
  | 0, _ => []
  | fuel + 1, own => if own.length ≤ count then [own] else own.take count :: inPieces count fuel (own.drop count)

/-- A string of octets in one piece, or cut into segments of the same type of the universal class one behind the other (X.690, 8.7.1 to 8.7.3.2). CER cuts one of
more than 1000 octets into pieces of 1000, each primitive, with one octet at least in the last one (X.690, 9.2), and DER cuts none (X.690, 10.2). -/
def writeString (rules : Rules) (options : Options) (tag : Tag) (inner : Nat) (own : Octets) : Tlv :=
  let cut (count : Nat) := constructed rules options tag ((inPieces count own.length own).map (primitive rules options (universal inner)))
  match rules, options.segment with
  | .distinguished, _ | .basic, none | .basic, some 0 => primitive rules options tag own
  | .canonical, _ => if own.length ≤ 1000 then primitive rules options tag own else cut 1000
  | .basic, some count => cut count

/-- The same for bits: each segment says how many of its bits are not used, which is none but for the last one (X.690, 8.6.4 to 8.6.4.1). In CER a segment has 1000
octets with that one (X.690, 9.2, sentence 3). -/
def writeBitString (rules : Rules) (options : Options) (tag : Tag) (own : List Bool) : Tlv :=
  let cut (count : Nat) := constructed rules options tag
    ((piecesOf (8 * count) own.length own).map fun piece => primitive rules options (universal 3) (writeBits piece))
  match rules, options.segment with
  | .distinguished, _ | .basic, none | .basic, some 0 => primitive rules options tag (writeBits own)
  | .canonical, _ => if own.length ≤ 8 * 999 then primitive rules options tag (writeBits own) else cut 999
  | .basic, some count => cut count
where
  piecesOf (count : Nat) : (fuel : Nat) → List Bool → List (List Bool)
    | 0, _ => []
    | fuel + 1, own => if own.length ≤ count then [own] else own.take count :: piecesOf count fuel (own.drop count)

/-! ## Sets -/

/-- The tag by which a component of a set has its place: its own one; for a choice without a tag in DER that of the chosen alternative (X.690, 10.3), and in CER
the smallest one that any of its alternatives has, also through choices in it (X.690, 9.3). -/
def placeOf (spec : Spec) (rules : Rules) (type : Form) (own : Tlv) : Result Tag := do
  match type.tags.head?, rules with
  | some tag, _ => return tag
  | none, .canonical =>
    let all := (← startsOf spec spec.fuel type).filterMap fun
      | .tag own => some own
      | .any | .added => none
    return all.foldl (fun least one => if one.isBefore least then one else least) (all.headD own.tag)
  | none, _ => return own.tag

/-- The components of a set in their order: as the sender likes in BER (X.690, 8.11.2), by their tags in CER and DER (X.690, 9.3 and 10.3). -/
def inOrder (rules : Rules) (options : Options) (all : List (Tag × Tlv)) : List Tlv :=
  let all := if rules.isCanonical then all.mergeSort fun a b => !b.1.isBefore a.1 else options.order all
  all.map (·.2)

/-- The members of a set of one type: in ascending order of their encodings in CER and DER, a shorter one with zeros behind it (X.690, 11.6). -/
def inOrderOf (rules : Rules) (options : Options) (all : List Tlv) : List Tlv :=
  if rules.isCanonical then ((all.map fun one => (one.write, one)).mergeSort fun a b => isUpToPadded a.1 b.1).map (·.2) else options.orderOf all

/-! ## EXTERNAL -/

/-- The value of EXTERNAL as one of the sequence type by which it's encoded (X.690, 8.18.1): the two references by the alternative of its identification
(X.690, 8.18.2 and 8.18.4, Table 2), the descriptor where it has one (X.690, 8.18.3), and the data as octets, as bits, or as the encoding that they are (X.690, 8.18.5
to 8.18.11). -/
def encodedExternal (options : Options) (own : Val) : Result Val := do
  let some (.choice name chosen) := own.component? "identification" | throw ⟨"X.690, 8.18.2", "there is no identification"⟩
  let some (_, direct, indirect) := Gen.identifications.find? (·.1 == name) | throw ⟨"X.690, 8.18.4", s!"`{name}` is no alternative"⟩
  let part (component : String) : Option Val := if component == name then some chosen else chosen.component? component
  let (direct, indirect) := (direct.bind part, indirect.bind part)
  if direct.isNone && indirect.isNone then throw ⟨"X.690, 8.18.4", s!"`{name}` can't be in EXTERNAL"⟩
  let some data := own.component? "data-value" | throw ⟨"X.690, 8.18.5", "there are no data"⟩
  let encoding ← match data, options.external with
    -- Data that are no whole number of octets can only be bits (X.690, 8.18.8).
    | .bits _, _ => pure (Val.choice "arbitrary" data)
    -- One that came as the encoding of its type stays one (X.690, 8.18.6 and 8.18.9).
    | .encoded _, _ => pure (.choice "single-ASN1-type" data)
    | .octets own, "arbitrary" => pure (.choice "arbitrary" (.bits (own.toList.flatMap fun b => bitsOf 8 b.toNat)))
    | .octets own, "single-ASN1-type" => pure (.choice "single-ASN1-type" (.encoded own))
    | .octets _, _ => pure (.choice "octet-aligned" data)
    | _, _ => throw ⟨"X.690, 8.18.5", "the data are no octets"⟩
  let some_ (name : String) (own : Option Val) : List (String × Val) := own.toList.map (name, ·)
  return .components (some_ "direct-reference" direct ++ some_ "indirect-reference" indirect ++
    some_ "data-value-descriptor" (own.component? "data-value-descriptor") ++ [("encoding", encoding)])

/-- That sequence type as the text writes it, with explicit tags (X.690, 8.18.1). -/
def externalType : Option (Scope × Ty) :=
  (associated Gen.encodedExternal).map (.mk (ownModule .explicit) [], ·)

/-! ## Values -/

/-- The rules by which something in bits or octets is encoded: those that the constraint names (X.682, 11.6), or those around it (X.682, 11.4). -/
def rulesInside (spec : Spec) (rules : Rules) (scope : Scope) (by_ : Option Written) : Result Rules := do
  let some written := by_ | return rules
  match ← valueOf spec spec.fuel scope (← form spec spec.fuel scope .objectIdentifier) written with
  | .arcs own => match Rules.named? own with
    | some own => return own
    | none => throw ⟨"X.682, 11.6", "the contents are encoded by other rules"⟩
  | _ => throw ⟨"X.682, 11.2", "this is no object identifier"⟩

/-- That an encoding has room in the bits or octets that contain it: their other constraints let them through, or can still get more (X.682, 11.4, sentence 4,
11.5, sentence 2, and 11.6, sentence 4). -/
def checkRoom (spec : Spec) (type : Form) (bare : Val) : Result Unit := do
  let others := type.constraints.filter fun (_, .mk constraint _) => constraint matches .subtype ..
  let answer ← permits spec spec.fuel [] { type with constraints := others } bare
  if !(answer.isIn || answer.isExtensible) then throw ⟨"X.682, 11.4", "the encoding has no room in the string"⟩

mutual
/-- The encoding of a value of a type (X.690, 8.1.4). A constraint and an extension marker change nothing in it (X.690, 8.1.1.4), nor do instructions for
encodings (X.690, 8.1.1.5 and 8.14.1). -/
def encode (spec : Spec) (rules : Rules) (options : Options) (fuel : Nat) (type : Form) (own : Val) : Result Tlv := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    let tag := type.tags.getLast?.getD endTag
    let done (own : Tlv) : Result Tlv := return withTags rules options false type.tags own
    let one (contents : Octets) : Result Tlv := done (primitive rules options tag contents)
    let bad {α : Type} (rule what : String) : Result α := throw ⟨rule, what⟩
    match type.kind, own with
    -- What a value is stands in one octet (X.690, 8.2.1 and 8.2.2), all of its bits set for TRUE in CER and DER (X.690, 11.1).
    | .boolean, .boolean own => one [if own then (if rules.isCanonical || options.true_ = 0 then 0xFF else options.true_) else 0]
    | .integer _, .integer own => one (writeInteger own)
    -- The number of its name (X.690, 8.4).
    | .enumerated root more, .enumerated name => match (root ++ more.getD []).lookup name with
      | some n => one (writeInteger n)
      | none => bad "X.690, 8.4" s!"`{name}` has no number"
    | .enumerated _ (some _), .unknown (.integer n) => one (writeInteger n)
    | .real, .real own =>
      one (writeReal (if rules.isCanonical || ![1, 3, 4].contains options.realBase then 1 else options.realBase) own)
    | .bitString named, .bits own =>
      -- With names for its bits zeros at the end say nothing: they are left out in CER and DER (X.690, 8.6.2.4 and 11.2.2).
      done (writeBitString rules options tag (if rules.isCanonical && !named.isEmpty then withoutZeros own else own))
    | .octetString, .octets own => done (writeString rules options tag 4 own.toList)
    | .bitString _, .containing own | .octetString, .containing own => match type.contents? with
      | some (scope, some inner, by_) =>
        let inside := (← encode spec (← rulesInside spec rules scope by_) options fuel (← form spec fuel scope inner) own).write
        match type.kind with
        | .octetString => do
          checkRoom spec type (.octets ⟨inside.toArray⟩)
          done (writeString rules options tag 4 inside)
        | _ => do
          let bits := inside.flatMap fun b => bitsOf 8 b.toNat
          checkRoom spec type (.bits bits)
          done (writeBitString rules options tag bits)
      | _ => bad "X.682, 11.4" "the type says nothing of its contents"
    | .null, .null => one []
    | .sequence members, .components all =>
      done (constructed rules options tag ((← encodeParts spec rules options fuel members all).map (·.2)))
    | .set members, .components all => done (constructed rules options tag (inOrder rules options (← encodeParts spec rules options fuel members all)))
    -- As many as there are, in their order (X.690, 8.10.1 to 8.10.3).
    | .sequenceOf _ place of, .list all =>
      let inner ← form spec fuel place of
      done (constructed rules options tag (← all.mapM (encode spec rules options fuel inner)))
    -- Their order says nothing (X.690, 8.12.1 to 8.12.3).
    | .setOf _ place of, .bag all =>
      let inner ← form spec fuel place of
      done (constructed rules options tag (inOrderOf rules options (← all.mapM (encode spec rules options fuel inner))))
    | .choice members, .choice name own => match members.all.find? (·.name == name) with
      | some one => return withTags rules options true type.tags (← encode spec rules options fuel (← componentForm spec fuel one) own)
      | none => bad "X.690, 8.13" s!"`{name}` is no alternative"
    | .choice ⟨_, some _, _⟩, .unknown (.encoded own) => return withTags rules options true type.tags (← readTree own.toList)
    | .objectIdentifier, .arcs own => match writeArcs own with
      | some contents => one contents
      | none => bad "X.690, 8.19.4" "there is no such node"
    | .relativeOid, .arcs own => if own.isEmpty then bad "X.690, 8.20.2" "there are no arcs" else one (writeRelativeArcs own)
    | .iri, .labels own => one (writeLabels false own)
    | .relativeIri, .labels own => one (writeLabels true own)
    -- As the sequence that stands for it (X.690, 8.17.1 and 8.24.1), with its data as they are (X.690, 8.17.2 and 8.24.2).
    | .embeddedPdv, own | .characterString, own => match type.kind.associated? with
      | some (place, inner) => done (← encode spec rules options fuel (← form spec fuel place inner) own)
      | none => bad "X.690, 8.17.1" "there is no type for it"
    | .external, own => match externalType with
      | some (place, inner) => done (← encode spec rules options fuel (← form spec fuel place inner) (← encodedExternal options own))
      | none => bad "X.690, 8.18.1" "there is no type for it"
    | .time, .time own | .date, .time own | .timeOfDay, .time own | .dateTime, .time own | .duration, .time own => one (writeTime type.kind own)
    | .string name, .string own =>
      -- Only characters of the type have octets (X.690, 8.23.1), as `readCharacters` asks on the way back.
      if let some code := own.find? (!hasCharacter name ·) then throw ⟨"X.690, 8.23.1", s!"{name} has no character {code}"⟩
      let octets := writeCharacters name own
      if let some why := wrongEscapes options.register rules.isCanonical name options.allowsAnnouncers octets.length (assumedSets name) octets then throw why
      done (writeString rules options tag 4 octets)
    | .useful name, .string own =>
      if let some code := own.find? (!hasCharacter (usefulString name) ·) then throw ⟨"X.690, 8.23.1", s!"{name} has no character {code}"⟩
      let some own := if rules.isCanonical then canonicalTime name own else some own | bad "X.690, 11.7.1" "there is no UTC for it: a local time, or one that is in a year beyond the type's"
      done (writeString rules options tag 4 (writeCharacters (usefulString name) own))
    -- As if it were one of its own type alone (X.690, 8.1.2.7 and 8.15), or as somebody has encoded it.
    | .open_, .open_ scope inner own => return withTags rules options true type.tags (← encode spec rules options fuel (← form spec fuel scope inner) own)
    | .open_, .encoded own => return withTags rules options true type.tags (← readTree own.toList)
    | _, _ => bad "X.690, 8.1.4" "this is no value of the type"

/-- The encodings of the components, in the order in which they stand in the type (X.690, 8.9.1 to 8.9.3, 8.11.1 and 8.11.3), each with the tag that gives it a
place in a set. One that is as its default says is left out in CER and DER (X.690, 11.5), and in BER as the sender likes. What a newer version has added
stands where more can come. -/
def encodeParts (spec : Spec) (rules : Rules) (options : Options) (fuel : Nat) (members : Members) (all : List (String × Val)) :
    Result (List (Tag × Tlv)) := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    if let some (name, _) := all.find? fun (name, _) => name != "..." && !members.all.any (·.name == name) then
      throw ⟨"X.690, 8.9.2", s!"`{name}` is no component"⟩
    let part (one : Component) : Result (Option (Tag × Tlv)) := do
      let type ← componentForm spec fuel one
      match all.lookup one.name, one.presence with
      | none, .required => throw ⟨"X.690, 8.9.2", s!"`{one.name}` is not there"⟩
      | none, _ => return none
      | some own, presence =>
        if let .default written := presence then
          if (rules.isCanonical || !options.withDefaults) && (← valueOf spec fuel one.scope type written).same own then return none
        let tree ← encode spec rules options fuel type own
        return some (← placeOf spec rules type tree, tree)
    let unknown ← match all.lookup "..." with
      | some (.list own) => own.mapM fun
        | .encoded own => do let tree ← readTree own.toList; return (tree.tag, tree)
        | _ => throw ⟨"X.690, 8.9.2", "what is not known is no encoding"⟩
      | _ => pure []
    if !unknown.isEmpty && members.more.isNone then throw ⟨"X.690, 8.9.2", "the type can't have more components"⟩
    let known := (members.all.take (members.first.length + members.added.length)).filterMapM part
    let last := members.last.filterMapM part
    return (← known) ++ unknown ++ (← last)

/-- The tree of octets that somebody has encoded. -/
def readTree (own : Octets) : Result Tlv := read .basic own
end

/-- The octets of a value (X.690, 8.1.1.1). -/
def write (spec : Spec) (rules : Rules) (type : Form) (own : Val) (options : Options := {}) : Result ByteArray := do
  return ⟨(← encode spec rules options spec.fuel type own).write.toArray⟩

/-- The abstract syntax of the strings of a type, for the two that X.680 names (X.680, 41.3 and 41.5). -/
def characterSyntax? (name : String) : Option (List Nat) := do
  let items ← match name with
    | "NumericString" => some Gen.numericStringNames
    | "PrintableString" => some Gen.printableStringNames
    | _ => none
  arcsOf (fun _ _ => none) [] (oidParts (tokensOf ((items.drop 1).takeWhile (· != .sign "}"))))

/-- A string of one of these as a value of CHARACTER STRING, encoded as its own type is by BER, which its transfer syntax says (X.680, 41.3 and 41.5, sentences 10
and 11). -/
def characterString (name : String) (own : List Nat) : Result Val := do
  let spec := Spec.of []
  let some (arcs, transfer, _) := (characterSyntax? name).bind fun arcs => Rules.basic.names.map (arcs, ·) |
    throw ⟨"41.3", s!"the strings of {name} have no abstract syntax with a name"⟩
  let octets ← write spec .basic (← form spec spec.fuel default (.string name)) (.string own)
  return .components [("identification", .choice "syntaxes" (.components [("abstract", .arcs arcs), ("transfer", .arcs transfer)])),
    ("string-value", .octets octets)]

end Crypto.Ber
