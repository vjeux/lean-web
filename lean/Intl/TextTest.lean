import Intl.Gen.Program
import Intl.Laws

/-!
# What the program with ECMA-402 has

The kernel asks the data of the program what the sentences of the text say about its objects, properties and Records.
-/

namespace Intl.TextTest

open Ecma Ecma.Notation

/-- ES2026 with Annex B and ECMA-402. -/
abbrev P : Program := Ecma.Gen.Es2026.AnnexB.Intl.program

/-- The constructors that `Intl` has, each with its prototype object and with the slot that its instances begin with. -/
def constructors : List (Name × Name × Name) := [
  (n%"Intl.Collator", n%"Intl.Collator.prototype", n%"InitializedCollator"),
  (n%"Intl.DateTimeFormat", n%"Intl.DateTimeFormat.prototype", n%"InitializedDateTimeFormat"),
  (n%"Intl.DisplayNames", n%"Intl.DisplayNames.prototype", n%"InitializedDisplayNames"),
  (n%"Intl.DurationFormat", n%"Intl.DurationFormat.prototype", n%"InitializedDurationFormat"),
  (n%"Intl.ListFormat", n%"Intl.ListFormat.prototype", n%"InitializedListFormat"),
  (n%"Intl.Locale", n%"Intl.Locale.prototype", n%"InitializedLocale"),
  (n%"Intl.NumberFormat", n%"Intl.NumberFormat.prototype", n%"InitializedNumberFormat"),
  (n%"Intl.PluralRules", n%"Intl.PluralRules.prototype", n%"InitializedPluralRules"),
  (n%"Intl.RelativeTimeFormat", n%"Intl.RelativeTimeFormat.prototype", n%"InitializedRelativeTimeFormat"),
  (n%"Intl.Segmenter", n%"Intl.Segmenter.prototype", n%"InitializedSegmenter")]

/-- The kind and the prototype of an object of the realm, and whether it has other internal slots or properties of a function. -/
def shape (x : Name) : Option (Option Name × Bool × Bool) :=
  (P.intrinsics.find? x).map fun i => (i.prototype, i.kind matches .ordinary, i.slots.isEmpty)

/-- spec 010 FR5 (§8): `Intl` is an ordinary object, so it has no [[Call]] and no [[Construct]]. -/
theorem intl_is_no_function : (P.intrinsics.find? n%"Intl").any (·.kind matches .ordinary) = true := by decide +kernel

/-- spec 010 FR5 (§10.3 and the like): each prototype object is an ordinary one with the [[Prototype]] that every object has, and has none of the slots of
an instance. The constructor is a function. -/
theorem prototypes_are_no_instances : (constructors.all fun (c, p, _) =>
    shape p == some (some n%"Object.prototype", true, true) && (P.intrinsics.find? c).any (·.kind matches .function _)) = true := by decide +kernel

/-- A property that not every profile has, as it is where one has it. -/
def whereItIs : PropertyDef → PropertyDef
  | .only _ _ p => p
  | p => p

/-- The accessor property with a String as its key. -/
def accessor? (x : Name) (key : Utf16) : Option (Option PropValue × Option PropValue) :=
  (P.intrinsics.find? x).bind fun i => i.properties.findSome? fun p => match whereItIs p with
    | .accessor k g s .. => if k == .string key then some (g, s) else none
    | _ => none

/-- The accessor properties of ECMA-402, all of them. -/
def accessors : List (Name × Utf16) :=
  (n%"Intl.Collator.prototype", u%"compare") :: (n%"Intl.DateTimeFormat.prototype", u%"format") :: (n%"Intl.NumberFormat.prototype", u%"format") ::
    [u%"baseName", u%"calendar", u%"caseFirst", u%"collation", u%"firstDayOfWeek", u%"hourCycle", u%"language", u%"numberingSystem", u%"numeric",
      u%"region", u%"script", u%"variants"].map (n%"Intl.Locale.prototype", ·)

/-- spec 010 FR5 (§10.3.3, §15.3.3 and the like): each has a get function and no set function. -/
theorem accessors_have_no_setter : (accessors.all fun (x, key) => match accessor? x key with
    | some (some _, none) => true
    | _ => false) = true := by decide +kernel

/-- Every property of an object that is an accessor. -/
def allAccessors (x : Name) : List PropKey := ((P.intrinsics.find? x).map (·.properties)).getD [] |>.filterMap fun p => match whereItIs p with
  | .accessor k .. => some k
  | _ => none

/-- They are all that there are. -/
theorem all_accessors : (constructors.all fun (_, p, _) => (allAccessors p).all fun k => accessors.any fun a => a.1 == p && k == .string a.2) = true := by
  decide +kernel

/-- The functions whose first parameter that is not needed counts for their *"length"*: constructors have 0, and so on (§7). -/
def lengthOf (x : Name) : Option Nat := (P.intrinsics.find? x).bind fun i => match i.kind with
  | .function f => some f.length
  | _ => none

/-- spec 010 FR5 (§10.1.1 and the like): the arguments of nine constructors are optional, and those of two have one or two that are not. -/
theorem lengths_of_constructors : constructors.map (fun c => lengthOf c.1) =
    [some 0, some 0, some 2, some 0, some 0, some 1, some 0, some 0, some 0, some 0] := by decide +kernel

/-- The Records that ECMA-402 has tables or sentences for. -/
def records : List Name := [n%"DateTime Format Record", n%"DateTime Range Pattern Record", n%"DateTime Range Pattern Format Record",
  n%"DateTime Range Pattern Part Record", n%"DateTime Styles Record", n%"DateTime Style Record", n%"DateTime Connector Record",
  n%"DateTime Date Range Record", n%"DateTime Time Range Record", n%"DateTime Style Range Record", n%"ToLocalTime Record", n%"Duration Record",
  n%"Duration Unit Options Record"]

/-- The names of fields that a table lists. -/
def fieldsOf (r : Name) : List Name := ((P.members.find? r).getD []).map (·.name)

/-- spec 017 FR2, spec 010 FR5 (§11.2.3.1 to §11.2.3.10, §11.5.12, §13.5.1, §13.5.6): each of them has fields. -/
theorem records_have_fields : (records.map fun r => (fieldsOf r).length) = [15, 11, 12, 2, 4, 4, 4, 4, 4, 2, 12, 10, 2] := by decide +kernel

/-- The value that a slot of an object of the realm begins with. -/
def slot? (x f : Name) : Option SlotValue := (P.intrinsics.find? x).bind fun i => i.slots.lookup f

/-- spec 017 FR9 (§8.1, §9.1): every constructor but that of locales is a service constructor: it has the internal slots that these have. That of collators
has two for its data. -/
theorem service_constructors : (constructors.filter fun (c, _, _) =>
    [n%"AvailableLocales", n%"RelevantExtensionKeys", n%"ResolutionOptionDescriptors"].all fun f => (slot? c f).isSome).map (·.1) =
      (constructors.map (·.1)).filter (!Nat.beq · n%"Intl.Locale") ∧
    (constructors.filter fun (c, _, _) => (slot? c n%"LocaleData").isSome).map (·.1) =
      (constructors.map (·.1)).filter (fun c => !Nat.beq c n%"Intl.Locale" && !Nat.beq c n%"Intl.Collator") ∧
    ([n%"SortLocaleData", n%"SearchLocaleData"].all fun f => (slot? n%"Intl.Collator" f).isSome) = true := by decide +kernel

/-- The Strings of a List that a slot begins with. -/
def stringsOf : SlotValue → Option (List String)
  | .list items => items.mapM fun
    | .lit (.string s) => some (String.ofList (s.units.map Char.ofNat))
    | _ => none
  | _ => none

/-- The constructors that `Intl.Lawful` asks data for, by their names in the program. -/
def serviceNames : List Name := [n%"Intl.Collator", n%"Intl.DateTimeFormat", n%"Intl.DisplayNames", n%"Intl.DurationFormat", n%"Intl.ListFormat",
  n%"Intl.NumberFormat", n%"Intl.PluralRules", n%"Intl.RelativeTimeFormat", n%"Intl.Segmenter"]

/-- spec 017 FR4 (§9.1): the keys that `Intl.Lawful` asks data for are [[RelevantExtensionKeys]] of each constructor. -/
theorem relevant_keys : serviceNames.map (fun x => (slot? x n%"RelevantExtensionKeys").bind stringsOf) = ("Collator" :: services).map (some ∘ relevantKeys) ∧
    serviceNames = (constructors.map (·.1)).filter (!Nat.beq · n%"Intl.Locale") := by decide +kernel

/-- The text of a literal: a String, or an integer. -/
def textOf? : Lit → Option String
  | .string s => some (String.ofList (s.units.map Char.ofNat))
  | .number (.rational n 1) | .math n 1 => some (Nat.repr n.toNat)
  | _ => none

/-- The values that the type of a field has. -/
def valuesOf : Ty → List String
  | .lit l => (textOf? l).toList
  | .either types => types.filterMap fun
    | .lit l => textOf? l
    | _ => none
  | _ => []

/-- spec 017 FR2, spec 017 FR4 (§11.2.3.1 to §11.2.3.3): the components that `Intl.Lawful` asks formats for are the fields of these Records, in their order and with the
values of Table 16, and the names of the patterns of ranges are those of theirs. -/
theorem components_are_the_fields :
    let fields (r : Name) := ((P.members.find? r).getD []).map fun m => (Name.toString m.name, valuesOf m.type)
    (fields n%"DateTime Format Record").take 11 = components.map (fun c => (c.1, c.2.1)) ∧
    (fields n%"DateTime Range Pattern Format Record").take 11 = components.map (fun c => (c.1, c.2.1)) ∧
    (fields n%"DateTime Range Pattern Record").map (·.1) =
      ["Default", "Era", "Year", "Month", "Day", "AmPm", "DayPeriod", "Hour", "Minute", "Second", "FractionalSecondDigits"] := by decide +kernel

/-- Whether a value is a Resolution Option Descriptor (§9): it has a key and a property, which are Strings, and it can have a type and values. -/
def isDescriptor : SlotValue → Bool
  | .record fields values => let field (f : Name) := (fields.zip values).lookup f
    (field n%"Key" matches some (.lit (.string _))) && (field n%"Property" matches some (.lit (.string _))) &&
      (match field n%"Type" with | none => true | some (.lit (.enum t)) => t == n%"boolean" || t == n%"string" | _ => false) &&
      (match field n%"Values" with | none | some (.list _) => true | some (.lit (.enum t)) => t == n%"empty" | _ => false) &&
      fields.all fun f => [n%"Key", n%"Property", n%"Type", n%"Values"].contains f
  | _ => false

/-- spec 017 FR10 (§9, §9.1): what every service constructor has for its options is a List of such descriptors. -/
theorem option_descriptors : (constructors.all fun (c, _, _) => match slot? c n%"ResolutionOptionDescriptors" with
    | some (.list items) => items.all isDescriptor
    | none => c == n%"Intl.Locale"
    | _ => false) = true := by decide +kernel

/-- ES2026 with Annex B alone. -/
abbrev B : Program := Ecma.Gen.Es2026.AnnexB.program

/-- spec 017 FR1 (§2): every algorithm and every object of ECMA-262 is there with ECMA-402, too. -/
theorem nothing_is_lost : (B.algs.toList.all fun p => (P.algs.find? p.1).isSome) = true ∧
    (B.intrinsics.toList.all fun p => (P.intrinsics.find? p.1).isSome) = true := by decide +kernel

/-- spec 017 FR1, spec 017 FR22 (§20, §6.5.1): the functions that ECMA-402 has in the place of ECMA-262's, and no others: the clause of each is another one. -/
theorem defined_anew : (B.algs.toList.filter fun p => (P.algs.find? p.1).all fun a => !Nat.beq a.clause p.2.clause).map (·.1) =
    [n%"%Date.prototype.toLocaleString%", n%"%Array.prototype.toLocaleString%", n%"%String.prototype.localeCompare%",
      n%"%BigInt.prototype.toLocaleString%", n%"%Number.prototype.toLocaleString%", n%"AvailableNamedTimeZoneIdentifiers",
      n%"%Date.prototype.toLocaleDateString%", n%"%Date.prototype.toLocaleTimeString%", n%"%String.prototype.toLocaleLowerCase%",
      n%"%String.prototype.toLocaleUpperCase%"] := by decide +kernel

end Intl.TextTest
