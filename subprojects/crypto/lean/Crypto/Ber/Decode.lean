import Crypto.Ber.Encode

/-!
# Decoding by type

The value that an encoding by BER, CER or DER is of (X.690, 8 to 11). First each part goes to its component by its tag, and what an open type has stays
an encoding; then these get their types from the tables on them, when all that is around them is known (`resolve`). CER and DER refuse what they
do not allow, each thing with its clause, and at last whatever is not the one encoding of its value (X.690, 7.4).

A comment names a sentence of X.690 by its place and says in other words what it asks for (spec 003 FR14).
-/

namespace Crypto.Ber

open Crypto.Asn1

/-! ## Strings -/

/-- The octets of a string: its contents, or those of its segments one behind the other (X.690, 8.7.2 to 8.7.3.2). Each segment is an OCTET STRING, whatever
the type of the whole is (X.690, 8.7.3.2, sentence 6, and 8.23.3). -/
def octetsIn : (fuel : Nat) → Tlv → Result Octets
  | 0, _ => circle
  | _, .primitive _ _ contents => .ok contents
  | fuel + 1, .constructed _ _ parts => List.flatten <$> parts.mapM fun part =>
    if part.tag = universal 4 then octetsIn fuel part else .error ⟨"X.690, 8.7.3.2", "a segment is no OCTET STRING"⟩

/-- The same for bits: each segment but the last one has a multiple of eight (X.690, 8.6.4, sentence 2, and 8.6.4.1). -/
def bitsIn : (fuel : Nat) → Tlv → Result (List Bool)
  | 0, _ => circle
  | _, .primitive _ _ contents => readBits contents
  | fuel + 1, .constructed _ _ parts => do
    let all ← parts.mapM fun part =>
      if part.tag = universal 3 then bitsIn fuel part else .error ⟨"X.690, 8.6.4.1", "a segment is no BIT STRING"⟩
    if all.dropLast.any (·.length % 8 != 0) then throw ⟨"X.690, 8.6.4", "a segment before the last one has another number than whole octets"⟩
    return all.flatten

/-- What CER and DER do not allow for the form of a string: none in pieces in DER (X.690, 10.2); in CER one piece up to 1000 octets, and else primitive pieces of
1000 with something in the last one (X.690, 9.2). `least` is how many octets a piece with something in it has: a second one for bits. -/
def wrongPieces (rules : Rules) (least : Nat) : Tlv → Option Fault
  | .primitive _ _ contents =>
    if rules = .canonical && 1000 < contents.length then some ⟨"X.690, 9.2", "a string of more than 1000 octets is in one piece"⟩ else none
  | .constructed _ _ parts => match rules with
    | .basic => none
    | .distinguished => some ⟨"X.690, 10.2", "a string is in pieces"⟩
    | .canonical =>
      let sizes := parts.map fun
        | .primitive _ _ contents => some contents.length
        | .constructed .. => none
      let isRight := 1 < sizes.length && sizes.dropLast.all (· == some 1000) &&
        (sizes.getLast?.join).any fun n => least ≤ n && n ≤ 1000
      if isRight then none else some ⟨"X.690, 9.2", "the pieces of a string have not 1000 octets each"⟩

/-- What of CER and DER a GeneralizedTime or UTCTime is against (X.690, 11.7 and 11.8). -/
def wrongTime (name : String) (own : List Nat) : Option Fault :=
  let isUtc := name == "UTCTime"
  let rule (n : Nat) : String := s!"X.690, {if isUtc then "11.8" else "11.7"}.{n}"
  let text := own.map Char.ofNat
  let (digits, rest) := text.span (·.isDigit)
  if text.getLast? != some 'Z' then some ⟨rule 1, "the time does not end with Z"⟩
  else if digits.length != (if isUtc then 12 else 14) then some ⟨rule 2, "there are no seconds"⟩
  else if rest.head? == some ',' then some ⟨rule 4, "the decimal sign is a comma"⟩
  else if rest.length = 2 || (rest.dropLast.getLast?) == some '0' then some ⟨rule 3, "the fraction has zeros at its end"⟩
  else none

/-! ## Which part belongs where -/

/-- Where a part of an encoding can belong to: a component with what it can begin with, or where a newer version can have added something (X.680, 52.7.1). -/
inductive Slot where
  | component (own : Component) (type : Form) (starts : List Start) (isNeeded : Bool)
  | more

def Slot.isNeeded : Slot → Bool
  | .component _ _ _ isNeeded => isNeeded
  | .more => false

def Slot.hasTag (tag : Tag) : Slot → Bool
  | .component _ _ starts _ => starts.contains (.tag tag)
  | .more => false

def Slot.hasAny : Slot → Bool
  | .component _ _ starts _ => (starts.contains .any || starts.contains .added)
  | .more => true

/-- The first of these for a tag: one that is known to begin with it, and else one where anything can be, for only one place in a type can get what nobody knows
yet (X.680, 52.7 and 52.8.4). -/
def slotFor (tag : Tag) (all : List Slot) : Option Nat :=
  (all.findIdx? (·.hasTag tag)).or (all.findIdx? Slot.hasAny)

/-- That nothing is missing. -/
def noneIsNeeded (rule : String) (all : List Slot) : Result Unit :=
  match all.find? Slot.isNeeded with
  | some (.component one ..) => .error ⟨rule, s!"`{one.name}` is not there"⟩
  | _ => .ok ()

/-- The parts of a sequence, each with where it belongs: in the order of the type (X.690, 8.9.2 and 8.9.3), so that a part is for one of the components up to the first
one that has to be there. -/
def assign : List Slot → List Tlv → Result (List (Slot × Tlv))
  | slots, [] => do noneIsNeeded "X.690, 8.9.2" slots; return []
  | slots, part :: parts => do
    let near := slots.takeWhile (!·.isNeeded) ++ (slots.dropWhile (!·.isNeeded)).take 1
    let some i := slotFor part.tag near | do
      noneIsNeeded "X.690, 8.9.2" near
      throw ⟨"X.690, 8.9.2", "there is something that is no component"⟩
    let slot := near[i]?.getD .more
    return (slot, part) :: (← assign (slots.drop (if slot matches .more then i else i + 1)) parts)

/-- The same for a set, where each part can be for any component that has none yet (X.690, 8.11.2). -/
def assignSet : List Slot → List Tlv → Result (List (Slot × Tlv))
  | slots, [] => do noneIsNeeded "X.690, 8.11.2" slots; return []
  | slots, part :: parts => do
    let some i := slotFor part.tag slots | throw ⟨"X.690, 8.11.2", "there is something that is no component, or a component twice"⟩
    let slot := slots[i]?.getD .more
    return (slot, part) :: (← assignSet (if slot matches .more then slots else slots.eraseIdx i) parts)

/-- The components of a type as places for parts. What was added later need not be there, for the sender can have an older version (X.680, 6, sentence 2). -/
def slotsOf (spec : Spec) (members : Members) : Result (List Slot) := do
  let slot (isAdded : Bool) (one : Component) : Result Slot := do
    let type ← componentForm spec spec.fuel one
    return .component one type (← startsOf spec spec.fuel type) (!isAdded && one.presence matches .required)
  return (← members.first.mapM (slot false)) ++ (← members.added.mapM (slot true)) ++ (if members.more.isSome then [.more] else []) ++
    (← members.last.mapM (slot false))

/-! ## EXTERNAL -/

/-- A value of the sequence type by which EXTERNAL is encoded as one of its own (X.690, 8.18.2 to 8.18.11): the alternative of the identification that has these two
references (X.690, 8.18.4, Table 2). Data that are no whole number of octets stay bits (X.680, 37.7). -/
def decodedExternal (own : Val) : Result Val := do
  let identification ← match own.component? "direct-reference", own.component? "indirect-reference" with
    | some direct, none => pure (Val.choice "syntax" direct)
    | none, some indirect => pure (.choice "presentation-context-id" indirect)
    | some direct, some indirect =>
      pure (.choice "context-negotiation" (.components [("presentation-context-id", indirect), ("transfer-syntax", direct)]))
    | none, none => throw ⟨"X.690, 8.18.4", "there is no reference"⟩
  let some (.choice _ data) := own.component? "encoding" | throw ⟨"X.690, 8.18.5", "there are no data"⟩
  return .components ([("identification", identification)] ++ ((own.component? "data-value-descriptor").toList.map ("data-value-descriptor", ·)) ++
    [("data-value", data)])

/-! ## Values -/

/-- An encoding without the tags that are around it: each is there, constructed, with the next one as all of its contents (X.690, 8.14.3). -/
def withoutTags : List Tag → Tlv → Result Tlv
  | [], own => .ok own
  | tag :: more, own => match own with
    | .constructed found _ [inner] => if found = tag then withoutTags more inner else .error ⟨"X.690, 8.1.2.1", "this is the tag of another type"⟩
    | _ => .error ⟨if own.tag = tag then "X.690, 8.14.3" else "X.690, 8.1.2.1", "this is no value with this tag around it"⟩

mutual
/-- The value of a type that an encoding is of (X.690, 8.1.4), with the encodings that open types have as they are. -/
def decode (spec : Spec) (rules : Rules) (options : Options) (fuel : Nat) (type : Form) (own : Tlv) : Result Val := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    let isBare := type.kind matches .choice _ | .open_
    let own ← withoutTags (if isBare then type.tags else type.tags.dropLast) own
    -- (X.690, 8.1.2.1)
    if !isBare && some own.tag != type.tags.getLast? then throw ⟨"X.690, 8.1.2.1", "this is the tag of another type"⟩
    let bad {α : Type} (rule what : String) : Result α := throw ⟨rule, what⟩
    let primitive (rule : String) : Result Octets := match own with
      | .primitive _ _ contents => return contents
      | .constructed .. => bad rule "the encoding is constructed"
    let parts (rule : String) : Result (List Tlv) := match own with
      | .constructed _ _ parts => return parts
      | .primitive .. => bad rule "the encoding is primitive"
    let string (inner : String) : Result (List Nat) := do
      if let some why := wrongPieces rules 1 own then throw why
      let octets ← octetsIn fuel own
      if let some why := wrongEscapes options.register rules.isCanonical inner options.allowsAnnouncers octets.length (assumedSets inner) octets then
        throw why
      readCharacters inner octets
    -- What bits or octets contain is a value of its type (X.682, 11.4 and 11.6). Of an open type nobody knows here what it is, or whether there is one: a table
    -- says that when all around it is known (`resolve`), and until then they stay as they are.
    let inside (octets : Octets) (bare : Val) : Result Val := match type.contents? with
      | some (scope, some inner, by_) => do
        let inner ← form spec fuel scope inner
        if inner.kind matches .open_ then return bare
        if let .bits bits := bare then if bits.length % 8 != 0 then bad "X.682, 11.4" "the contents are no whole number of octets"
        let rules ← rulesInside spec rules scope by_
        checkRoom spec type bare
        return .containing (← decode spec rules options fuel inner (← read rules octets))
      | _ => return bare
    match type.kind with
    | .boolean =>
      let contents ← primitive "X.690, 8.2.1"
      if rules.isCanonical && contents.any fun b => b != 0 && b != 0xFF then bad "X.690, 11.1" "TRUE is not FF"
      return .boolean (← readBoolean contents)
    | .integer _ => return .integer (← readInteger (← primitive "X.690, 8.3.1"))
    | .enumerated root more =>
      let n ← readInteger (← primitive "X.690, 8.4")
      match (root ++ more.getD []).find? (·.2 == n) with
      | some (name, _) => return .enumerated name
      -- One of a newer version (X.680, 6, sentence 3, and 7.2).
      | none => if more.isSome then return .unknown (.integer n) else bad "X.690, 8.4" s!"no value has the number {n}"
    | .real =>
      let contents ← primitive "X.690, 8.5.1"
      let value ← readReal contents
      if rules.isCanonical && writeReal 1 value != contents then
        bad (if value matches .decimal .. then "X.690, 11.3.2" else "X.690, 11.3.1") "the number has another form"
      return .real value
    | .bitString named =>
      if let some why := wrongPieces rules 2 own then throw why
      let bits ← bitsIn fuel own
      if rules.isCanonical then
        if let .primitive _ _ contents := own then if writeBits bits != contents then bad "X.690, 11.2.1" "an unused bit is set"
        if let .constructed _ _ parts := own then
          if let some (.primitive _ _ contents) := parts.getLast? then
            if (readBits contents).toOption.map writeBits != some contents then bad "X.690, 11.2.1" "an unused bit is set"
        if !named.isEmpty && withoutZeros bits != bits then bad "X.690, 11.2.2" "there are zeros at the end"
      -- With names for bits the value is the same whatever zeros are behind them (X.680, 22.7; X.690, 8.6.2.4).
      inside (octetsOfBits bits).toList (.bits (type.kind.bitsOf bits))
    | .octetString =>
      if let some why := wrongPieces rules 1 own then throw why
      let octets ← octetsIn fuel own
      inside octets (.octets ⟨octets.toArray⟩)
    | .null => if (← primitive "X.690, 8.8.1").isEmpty then return .null else bad "X.690, 8.8.2" "NULL has contents"
    | .sequence members => decodeParts spec rules options fuel members (← assign (← slotsOf spec members) (← parts "X.690, 8.9.1"))
    | .set members =>
      let all ← assignSet (← slotsOf spec members) (← parts "X.690, 8.11.1")
      if rules.isCanonical then
        let places ← all.mapM fun (slot, part) => match slot with
          | .component _ type _ _ => placeOf spec rules type part
          | .more => return part.tag
        if (places.zip (places.drop 1)).any fun (a, b) => !a.isBefore b then
          bad (if rules = .canonical then "X.690, 9.3" else "X.690, 10.3") "the components are not in the order of their tags"
      decodeParts spec rules options fuel members all
    | .sequenceOf _ place of =>
      let inner ← form spec fuel place of
      return .list (← (← parts "X.690, 8.10.1").mapM (decode spec rules options fuel inner))
    | .setOf _ place of =>
      let inner ← form spec fuel place of
      let all ← parts "X.690, 8.12.1"
      if rules.isCanonical && (all.zip (all.drop 1)).any fun (a, b) => !isUpToPadded a.write b.write then
        bad "X.690, 11.6" "the values are not in the order of their encodings"
      return .bag (← all.mapM (decode spec rules options fuel inner))
    | .choice members =>
      match slotFor own.tag (← slotsOf spec members) with
      | some i => match (← slotsOf spec members)[i]? with
        | some (.component one type _ _) => return .choice one.name (← decode spec rules options fuel type own)
        -- An alternative of a newer version (X.680, 6, sentence 3, and 7.2).
        | _ => return .unknown (.encoded ⟨own.write.toArray⟩)
      | none => bad "X.690, 8.13" "no alternative has this tag"
    | .objectIdentifier => return .arcs (← readArcs (← primitive "X.690, 8.19.1"))
    | .relativeOid => return .arcs (← readRelativeArcs (← primitive "X.690, 8.20.1"))
    | .iri => return .labels (← readLabels false (← primitive "X.690, 8.21.1"))
    | .relativeIri => return .labels (← readLabels true (← primitive "X.690, 8.22.1"))
    | .embeddedPdv | .characterString => match type.kind.associated? with
      | some (place, inner) =>
        let inner ← form spec fuel place inner
        decode spec rules options fuel inner (own.retag (inner.tags.getLast?.getD endTag))
      | none => bad "X.690, 8.17.1" "there is no type for it"
    | .external => match externalType with
      | some (place, inner) =>
        let inner ← form spec fuel place inner
        decodedExternal (← decode spec rules options fuel inner (own.retag (inner.tags.getLast?.getD endTag)))
      | none => bad "X.690, 8.18.1" "there is no type for it"
    | .time | .date | .timeOfDay | .dateTime | .duration =>
      let contents ← primitive "X.690, 8.26"
      let value ← readTime type.kind contents
      if rules.isCanonical && writeTime type.kind value != contents then bad "X.690, 11.9.1" "the time has another form"
      return .time value
    | .string name => return .string (← string name)
    | .useful name =>
      let own ← string (usefulString name)
      if name != "ObjectDescriptor" then
        if (GeneralTime.read (name == "UTCTime") (own.map Char.ofNat)).isNone then
          bad (if name == "UTCTime" then "47.3" else "46.3") s!"this is no {name}"
        if rules.isCanonical then if let some why := wrongTime name own then throw why
      return .string own
    | .open_ => return .encoded ⟨own.write.toArray⟩

/-- The components of a sequence or set in the order of the type, with those that are not there but have a default (X.680, 25.12); in CER and DER no such one is there with
that value (X.690, 11.5). What nobody knows is a list with the name `...` (X.680, 6 and 7.1). -/
def decodeParts (spec : Spec) (rules : Rules) (options : Options) (fuel : Nat) (members : Members) (all : List (Slot × Tlv)) : Result Val := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    let found ← all.filterMapM fun (slot, part) => match slot with
      | .more => return none
      | .component one type _ _ => do
        let value ← decode spec rules options fuel type part
        if let .default written := one.presence then
          if rules.isCanonical && (← valueOf spec fuel one.scope type written).same value then
            throw ⟨"X.690, 11.5", s!"`{one.name}` is there with its default"⟩
        return some (one.name, value)
    let unknown := all.filterMap fun (slot, part) => if slot matches .more then some (Val.encoded ⟨part.write.toArray⟩) else none
    let whole ← members.all.filterMapM fun one => match found.lookup one.name, one.presence with
      | some value, _ => return some (one.name, value)
      | none, .default written => do return some (one.name, ← valueOf spec fuel one.scope (← componentForm spec fuel one) written)
      | none, _ => return none
    checkComponents members true ((members.all.map (·.name)).filter fun name => (found.lookup name).isSome)
    return .components (whole ++ if unknown.isEmpty then [] else [("...", .list unknown)])
end

/-! ## Open types -/

/-- The value of an open type from its encoding: as one of the type that the table on it names by what is around it (X.690, 8.15; X.682, 10.5 and 10.6). Where no
table does, or an object that nobody here knows, it stays as it is. -/
def opened (spec : Spec) (rules : Rules) (options : Options) (around : Around) (type : Form) (own : ByteArray) : Result Val := do
  match ← typeInTable spec spec.fuel around type with
  | some (scope, inner) =>
    return .open_ scope inner (← decode spec rules options spec.fuel (← form spec spec.fuel scope inner) (← read rules own.toList))
  | none => return .encoded own

/-- A value with the types of all open types in it that tables name. `around` is what it is in; what is inside of an open type or of a type with a name of its
own is written elsewhere, so that no `@` in it leads out of it (X.682, 10.10 and 10.13). -/
def resolve (spec : Spec) (rules : Rules) (options : Options) : (fuel : Nat) → Around → Form → Val → Result Val
  | 0, _, _, _ => circle
  | fuel + 1, around, type, own => do
    let around := if type.reference.isSome then [] else around
    let inside : Around := (own, type) :: around
    match type.kind, own with
    | .sequence members, .components all | .set members, .components all =>
      return .components (← all.mapM fun (name, value) => match members.all.find? (·.name == name) with
        | some one => do return (name, ← resolve spec rules options fuel inside (← componentForm spec spec.fuel one) value)
        | none => return (name, value))
    | .choice members, .choice name value => match members.all.find? (·.name == name) with
      | some one => return .choice name (← resolve spec rules options fuel inside (← componentForm spec spec.fuel one) value)
      | none => return own
    | .sequenceOf _ place of, .list all =>
      let inner ← form spec spec.fuel place of
      return .list (← all.mapM (resolve spec rules options fuel inside inner))
    | .setOf _ place of, .bag all =>
      let inner ← form spec spec.fuel place of
      return .bag (← all.mapM (resolve spec rules options fuel inside inner))
    | .bitString _, .containing value | .octetString, .containing value => match type.contents? with
      | some (place, some inner, by_) =>
        let rules ← rulesInside spec rules place by_
        return .containing (← resolve spec rules options fuel inside (← form spec spec.fuel place inner) value)
      | _ => return own
    -- Of an open type: a value where the table names a type, and else no more than the bits, as of a signature that is no value of any type.
    | .bitString _, .bits _ | .octetString, .octets _ => match type.contents? with
      | some (place, some inner, by_) =>
        let rules ← rulesInside spec rules place by_
        let inner ← form spec spec.fuel place inner
        let octets := match own with
          | .bits bits => octetsOfBits bits
          | .octets octets => octets
          | _ => .empty
        if !(inner.kind matches .open_) || (← typeInTable spec spec.fuel inside inner).isNone then return own
        checkRoom spec type own
        return .containing (← resolve spec rules options fuel inside inner (.encoded octets))
      | _ => return own
    | .open_, .encoded value => match ← opened spec rules options around type value with
      | .open_ scope inner value => return .open_ scope inner (← resolve spec rules options fuel [] (← form spec spec.fuel scope inner) value)
      | own => return own
    | .open_, .open_ scope inner value => return .open_ scope inner (← resolve spec rules options fuel [] (← form spec spec.fuel scope inner) value)
    | _, _ => return own

/-- The value of a type that some octets are the encoding of, with nothing behind it (X.690, 12.1). In CER and DER they are the ones that its value has
(X.690, 7.4), whatever is wrong with others. -/
def read? (spec : Spec) (rules : Rules) (type : Form) (own : ByteArray) (options : Options := {}) : Result Val := do
  let tree ← read rules own.toList
  let value ← resolve spec rules options spec.fuel [] type (← decode spec rules options spec.fuel type tree)
  if rules.isCanonical then
    let again ← encode spec rules options spec.fuel type value
    if again.write != own.toList then throw ⟨"X.690, 7.4", "this is not the encoding that the value has"⟩
  return value

/-- Whether a value is one that its type allows, with all constraints that stand in the type (X.680, 49.1 and 51). -/
def checkAllowed (spec : Spec) (type : Form) (own : Val) : Result Unit := do
  if !(← belongs spec spec.fuel [] type own) then throw ⟨"X.680, 51", s!"this is no value that `{type.reference.getD type.builtin}` allows"⟩

/-- What some octets are as a type of a module by its name, where they come from somebody else. An encoding says nothing of the constraints of its type (X.690, 8.1.1.4), such as that a set has something in it, so octets that keep every rule of their encoding can still be no value of it. -/
def readAllowed (spec : Spec) (module type : String) (own : ByteArray) (rules : Rules) : Result Val := do
  let type ← spec.type? module type
  let value ← read? spec rules type own
  checkAllowed spec type value
  return value

/-- What becomes of a value that somebody with another version of its type passes on: written by the one, read and written again by the other, and read by the
one (X.680, 6, sentence 7, and 7.1). When the two types are extension-related (`isExtendedBy`) it's the value itself. -/
def relayed (spec : Spec) (rules : Rules) (own other : Form) (value : Val) : Result Val := do
  let between ← read? spec rules other (← write spec rules own value)
  read? spec rules own (← write spec rules other between)

end Crypto.Ber
