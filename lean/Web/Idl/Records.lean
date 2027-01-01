import Ecma.Machine.Prim.Run
import Web.Idl.Constructs

/-!
# What is declared, as Records in the store

Web IDL's steps read what the IDL declares from Records (`spec-data/webidl/`, `interfaces.notation` and `types.notation` say which fields these have). Here they are made: one for
each interface, callback interface, namespace, dictionary, enumeration and callback function, and one for each member, once each, since the steps compare them by identity.

A field is there only when the declaration has what it is about: a step asks “_interface_ has field [[Global]]” for “was declared with the [`Global`] extended attribute”.

The steps of a member are an algorithm of the program, called by the name that the transcription gives it: `get URL.host`, `URL.toJSON`, `new URL`. `Names` says where a text's definition has
another name. An algorithm that nothing defines stops the run with its name (spec 004 FR17).
-/

namespace Web.Bindings

open Ecma
open Web.Idl hiding Value

variable {M : Model}

/-- A text as a name: its scalar values are bytes of it, and an identifier has only ASCII ones. -/
def nameOf (text : Text) : Name := text.foldl (fun n c => n * 256 + c % 256) 0

/-- What an identifier names that has a Record of its own. -/
inductive Named where
  | construct (c : Construct)
  | dictionary (name : Text)
  | enumeration (values : List Text)
  | callbackFunction (returns : Ty) (extended : List Extended)

/-- The algorithms of the program, by the names that the steps of a member have when nothing else is said, and which of them there are. An operation that is overloaded has a number behind
its name, from the second of its declarations on: `Document.open#2`. -/
structure Names where
  /-- another name, for those that a text's definition calls otherwise -/
  other : Name → Option Name
  /-- whether the program has an algorithm -/
  isDefined : Name → Bool

def Names.of (names : Names) (one : Name) : Name := (names.other one).getD one

/-- The declarations with what is looked up in them again and again. -/
structure Declared where
  all : Fragments
  names : Names
  /-- each with its identifier, in the order of the Records in [[all]] -/
  named : List (Text × Named)
  places : Notation.NameMap Nat
  typedefs : Notation.NameMap Ty

/-- Two lists in the order of their names as one, with those of the first in front where names are the same. `fuel` bounds the sum of their lengths. -/
def merged {α : Type} : (fuel : Nat) → List (Name × α) → List (Name × α) → List (Name × α)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys => match Nat.ble x.1 y.1 with
    | true => x :: merged fuel xs (y :: ys)
    | false => y :: merged fuel (x :: xs) ys

/-- Some entries in the order of their names, and those with the same one as they were: each half by itself, and then both as one. The kernel runs it, which `List.mergeSort` is not made for. `fuel` bounds how
often a list is halved. -/
def inOrder {α : Type} : (fuel : Nat) → List (Name × α) → List (Name × α)
  | 0, all => all
  | fuel + 1, all => match all with
    | [] => []
    | [one] => [one]
    | all =>
      let half := all.length / 2
      merged all.length (inOrder fuel (all.take half)) (inOrder fuel (all.drop half))

/-- Entries in the order of their names. -/
def byName {α : Type} (all : List (Name × α)) : List (Name × α) := inOrder all.length all

theorem merged_perm {α : Type} : ∀ {fuel : Nat} (xs ys : List (Name × α)), (merged fuel xs ys).Perm (xs ++ ys)
  | 0, _, _ => .refl _
  | _ + 1, [], _ => .refl _
  | _ + 1, _ :: _, [] => by simp [merged]
  | fuel + 1, x :: xs, y :: ys => by
    unfold merged
    split
    · exact (merged_perm xs (y :: ys)).cons x
    · exact ((merged_perm (x :: xs) ys).cons y).trans List.perm_middle.symm

/-- Nothing gets lost by it, and nothing comes to it. -/
theorem byName_perm {α : Type} (all : List (Name × α)) : (byName all).Perm all := by
  have (fuel : Nat) (all : List (Name × α)) : (inOrder fuel all).Perm all := by
    induction fuel generalizing all with
    | zero => exact .refl _
    | succ fuel ih =>
      unfold inOrder
      split
      · exact .refl _
      · exact .refl _
      · next all _ _ =>
        refine (merged_perm _ _).trans (((ih _).append (ih _)).trans ?_)
        rw [List.take_append_drop]
  exact this _ _

/-- Entries in the order of their names, the first of those with the same one only. -/
def sorted {α : Type} (entries : List (Name × α)) : List (Name × α) :=
  once entries.length (byName entries)
where
  /-- `fuel` bounds the length. -/
  once : (fuel : Nat) → List (Name × α) → List (Name × α)
    | fuel + 1, a :: b :: more => match Nat.beq a.1 b.1 with
      | true => once fuel (a :: more)
      | false => a :: once fuel (b :: more)
    | _, all => all

/-- What an interface or a dictionary inherits from and no text declares. Such a one is not there itself: made without the members of what it inherits from, it would look like something that its text
does not say. “All interfaces that _A_ inherits from” (§2.2) are the same as for its steps, so an heir of such a one is not there either. -/
def undeclaredAbove (all : Fragments) : Definition → Option Text
  | .holder part => match part.kind with
    | .interface => (inheritedBy all part.identifier).find? fun up => !isDefined all .interface up
    | _ => none
  | .dictionary part => (inheritedByDictionary all part.identifier).find? fun up => !(dictionaryParts all).any fun one => !one.isPartial && one.identifier.is up
  | _ => none

/-- The definitions that have all that they inherit from. -/
def whatIsWhole (all : Fragments) : Fragments := all.filter fun one => (undeclaredAbove all one).isNone

/-- What has a Record of its own, in the order of the declarations: first what has members. -/
def namedIn (all : Fragments) : List (Text × Named) :=
  let constructs := (constructsOf all .interface ++ constructsOf all .callbackInterface ++ constructsOf all .namespace).map fun c => (c.identifier, Named.construct c)
  constructs ++ all.filterMap fun
    | .dictionary part => if part.isPartial then none else some (part.identifier, .dictionary part.identifier)
    | .enumeration name values _ => some (name, .enumeration values)
    | .callbackFunction name returns _ extended => some (name, .callbackFunction returns extended)
    | _ => none

def declared (all : Fragments) (names : Names) : Declared :=
  let all := whatIsWhole (ofItsTime all)
  let named := namedIn all
  let typedefs := all.filterMap fun | .typedef name type extended => some (nameOf name, type.annotated extended) | _ => none
  { all, names, named
    places := .ofSorted (sorted ((named.map fun one => nameOf one.1).zipIdx))
    typedefs := .ofSorted (sorted typedefs) }

/-- The place of a name in [[all]]. -/
def Declared.place (D : Declared) (name : Text) : Option Nat := D.places.find? (nameOf name)

/-! ## Values and Records -/

abbrev Make (M : Model) := StateM M.Store

def str (text : Text) : Value M := .str (M.strOfUnits (text.flatMap Utf16.unitsOfCodePoint))
def enum (text : Text) : Value M := .enum (nameOf text)

def record (fields : List (Name × Value M)) : Make M (Value M) := fun σ => match M.alloc σ n%"Record" fields with
  | (r, σ) => (.record r, σ)

def list (vs : List (Value M)) : Make M (Value M) := fun σ => match M.alloc σ n%"List" [] with
  | (r, σ) => (.list r, M.setElems σ r vs)

/-- A field that is there when the declaration has it. -/
def when (is : Bool) (field : Name) (v : Value M) : List (Name × Value M) := match is with | true => [(field, v)] | false => []

def field (name : Name) (v : Option (Value M)) : List (Name × Value M) := match v with | some v => [(name, v)] | none => []

/-- The Record of what has this name, when something has. `all` is the List of them. -/
def recordOf (D : Declared) (all : Ref) (name : Text) : Make M (Option (Value M)) := fun σ => ((D.place name).bind (M.elem σ all), σ)

/-! ## Types (§2.13) -/

/-- The extended attributes that are applicable to types (§2.13.33). -/
def applicable : List Text := [t%"AllowResizable", t%"AllowShared", t%"Clamp", t%"EnforceRange", t%"LegacyNullToEmptyString"]

/-- Those of a member, an argument or a dictionary member that its type gets: “determine the extended attributes associated with” it (§2.13.33). -/
def typeOnes (extended : List Extended) : List Extended := extended.filter fun one => one.name.among applicable

/-- The kind of a type with one parameter, by its word. -/
def kindOfGeneric (word : Text) : Option Name :=
  if word.is t%"sequence" then some n%"sequence type" else if word.is t%"async_sequence" then some n%"async sequence type"
  else if word.is t%"Promise" then some n%"promise type" else if word.is t%"FrozenArray" then some n%"frozen array type"
  else if word.is t%"ObservableArray" then some n%"observable array type" else none

mutual
/-- The Record of a type. A typedef is the type being given a new name, with the extended attributes of both. `fuel` bounds how deep a type is with its typedefs: only typedefs in a circle, which no
conforming fragments have, are deeper than there are declarations. -/
def typeRecord (D : Declared) (all : Ref) : (fuel : Nat) → Ty → Make M (Value M)
  | 0, _ => record [(n%"kind", .enum n%"typedef of itself")]
  | fuel + 1, type => match typedefOf type with
    | some meant => typeRecord D all fuel meant
    | none => do
      let own ← plain D all fuel type
      match typeOnes type.annotations with
      | [] => return own
      | some_ => record [(n%"kind", .enum n%"annotated type"), (n%"annotations", ← list (some_.map fun one => str one.name)), (n%"inner type", own)]
where
  /-- What a name is a typedef for. -/
  typedefOf : Ty → Option Ty
    | .named name a => (D.typedefs.find? (nameOf name)).map (·.annotated a)
    | _ => none

/-- The Record of a type that is no typedef, without its own extended attributes. Those are also associated with the type that a nullable one is made of, which “appears as part of” the same production, and
with each member type of a union (§2.13.33). -/
def plain (D : Declared) (all : Ref) : (fuel : Nat) → Ty → Make M (Value M)
  | 0, _ => record [(n%"kind", .enum n%"typedef of itself")]
  | fuel + 1, type => match type with
    | .plain words _ =>
      if words.among typedArrayTypes then record [(n%"kind", .enum n%"typed array type"), (n%"name", str words)] else record [(n%"kind", enum words), (n%"name", str words)]
    | .nullable inner a => do record [(n%"kind", .enum n%"nullable type"), (n%"inner type", ← typeRecord D all fuel (inner.annotated (typeOnes a)))]
    | .union members a => do record [(n%"kind", .enum n%"union type"), (n%"member types", ← list (← typeRecords D all fuel (members.map (·.annotated (typeOnes a)))))]
    | .generic word arguments _ => match arguments, kindOfGeneric word with
      | [key, value], _ => do record [(n%"kind", .enum n%"record type"), (n%"key type", ← typeRecord D all fuel key), (n%"value type", ← typeRecord D all fuel value)]
      | [one], some kind => do record [(n%"kind", .enum kind), (n%"type parameter", ← typeRecord D all fuel one)]
      | _, _ => record [(n%"kind", .enum n%"type that is not declared"), (n%"name", str word)]
    -- The IDL has `WindowProxy` for a type and declares no interface of that name: such an object does for whoever holds it what the `Window` in it does (HTML §7.2.3).
    | .named name _ => do match ← recordOf D all (if name.is t%"WindowProxy" then t%"Window" else name) with
      | some (.record r) => fun σ => match M.field σ r n%"type" with
        -- One that values are compared with has a Record that is there once.
        | .record type => (.record type, σ)
        | _ => match M.field σ r n%"construct" with
          | .enum n%"interface" => record [(n%"kind", .enum n%"interface type"), (n%"interface", .record r)] σ
          | .enum n%"dictionary" => record [(n%"kind", .enum n%"dictionary type"), (n%"dictionary", .record r)] σ
          | _ => record [(n%"kind", .enum n%"type that is not declared"), (n%"name", str name)] σ
      | _ => record [(n%"kind", .enum n%"type that is not declared"), (n%"name", str name)]

def typeRecords (D : Declared) (all : Ref) : (fuel : Nat) → List Ty → Make M (List (Value M))
  | 0, _ => return []
  | _ + 1, [] => return []
  | fuel + 1, one :: more => do return (← typeRecord D all fuel one) :: (← typeRecords D all fuel more)
end

/-- The Record of a type with the extended attributes of what has it. -/
def typeOf (D : Declared) (all : Ref) (type : Ty) (extended : List Extended := []) : Make M (Value M) :=
  let type := type.annotated (typeOnes extended)
  typeRecord D all (2 * (D.all.length + type.written.length + 2)) type

/-! ## Values of constants and default values (§2.5.1, §2.5.3) -/

/-- A String with the token as the IDL has it: a string with its quotes. -/
def quoted (value : Text) : Value M := str (0x22 :: value ++ [0x22])

def defaultRecord : Idl.Value → Make M (Ecma.Value M)
  | .boolean b => record [(n%"token", .bool b)]
  | .null => record [(n%"token", .null)]
  | .undefined => record [(n%"token", .undefined)]
  | .emptySequence => record [(n%"token", .enum n%"[]")]
  | .emptyDictionary => record [(n%"token", .enum n%"{}")]
  | .integer written => record [(n%"token", str written), (n%"integer", str written)]
  | .decimal written => record [(n%"token", str written), (n%"decimal", str written)]
  | .special written => record [(n%"token", str written), (n%"special number", str written)]
  | .string value => record [(n%"token", quoted value), (n%"string", quoted value)]

/-- The value of a constant. An integer of a type with a fractional part is a Number (§2.5.1). -/
def constantOf (type : Ty) : Idl.Value → Ecma.Value M
  | .boolean b => .bool b
  | .integer written =>
    let n := Rules.integerOf written
    if type.written.among floatingTypes then .num (M.numOf (.int n)) else .math (.int n)
  | .decimal written =>
    let (a, b) := Rules.decimalOf written
    .num (M.numOf (Machine.Prim.ratio (if startsWith written [0x2D] then -a else a) b))
  | .special written => .num (if written.is t%"NaN" then M.numNaN else if written.is t%"Infinity" then M.numOf .posInf else M.numOf .negInf)
  | _ => .null

/-! ## Members (§2.5) -/

def argumentRecord (D : Declared) (all : Ref) (one : Argument) : Make M (Value M) := do
  let type ← typeOf D all one.type one.extended
  let default ← one.default.mapM defaultRecord
  record ([(n%"identifier", str one.identifier), (n%"type", type), (n%"optional", .bool one.optional), (n%"variadic", .bool one.variadic)] ++ field n%"default value" default)

def argumentsRecord (D : Declared) (all : Ref) (arguments : List Argument) : Make M (Value M) := do list (← arguments.mapM (argumentRecord D all))

/-- What follows the `=` of an extended attribute, as the steps ask for it: a String for one identifier, a List of Strings, or ~*~ (§3.3.5). -/
def exposure (extended : List Extended) (name : Text) : Make M (Option (Value M)) := match (attributesNamed name extended).head?.map Extended.form with
  | some (.identifier one) => return some (str one)
  | some (.identifiers all) => return some (← list (all.map str))
  | some .wildcard => return some (.enum n%"*")
  | _ => return none

/-- The names of some extended attributes. -/
def namesOf (extended : List Extended) : Make M (Value M) := list (extended.map fun one => str one.name)

/-- `get URL.host`: what a member's steps are called, by its definition's name, which is that of a mixin for one of a mixin. -/
def stepsNamed (before : Text) (one : Placed) : Text := before ++ one.place.part.identifier ++ [0x2E] ++ one.identifier

/-- A name with the number of the declaration, from the second one with the same name on. -/
def numbered (text : Text) (n : Nat) : Name := match n with
  | 0 => nameOf text
  | n => nameOf (text ++ [0x23] ++ (toString (n + 1)).toList.map Char.toNat)

/-- An algorithm by the name that it has when nothing else is said. -/
def alg (D : Declared) (name : Name) : Value M := .alg (D.names.of name)

/-! ## Attributes that reflect a content attribute (HTML §2.6.2) -/

/-- The names of the “primary reflection extended attributes”, “and only one of these can be used at a time”, each with the field of a `reflected IDL attribute` that says what its attributes are besides: “treated as a
URL”, “limited to only non-negative numbers”, “limited to only positive numbers” and “limited to only positive numbers with fallback”. -/
def reflectionAttributes : List (Text × Option Name) := [
  (t%"Reflect", none), (t%"ReflectSetter", none), (t%"ReflectURL", some n%"treated as a URL"), (t%"ReflectNonNegative", some n%"limited to only non-negative numbers"),
  (t%"ReflectPositive", some n%"limited to only positive numbers"), (t%"ReflectPositiveWithFallback", some n%"limited to only positive numbers with fallback")]

/-- “`[ReflectRange]` must take an integer list limited to two values” (§2.6.2). -/
def reflectedRange (extended : List Extended) : List (Name × Value M) := match (attributesNamed t%"ReflectRange" extended).head?.map Extended.form with
  | some (.integers [low, high]) =>
    [(n%"clamped to the range", .bool true), (n%"clampedMin", .math (.int (Rules.integerOf low))), (n%"clampedMax", .math (.int (Rules.integerOf high)))]
  | _ => [(n%"clamped to the range", .bool false), (n%"clampedMin", .math (.int 0)), (n%"clampedMax", .math (.int 0))]

/-- “IDL attributes with the `[ReflectDefault]` extended attribute have a default value provided by the argument”: an integer, or a decimal for a `double`. -/
def reflectedDefault (extended : List Extended) : Value M := match (attributesNamed t%"ReflectDefault" extended).head?.map Extended.form with
  | some (.integer written) => .math (.int (Rules.integerOf written))
  | some (.decimal written) =>
    let (a, b) := Rules.decimalOf written
    .math (Machine.Prim.ratio (if startsWith written [0x2D] then -a else a) b)
  | _ => .null

/-- How an attribute reflects, when one of its extended attributes says so: “its reflected content attribute name is the string value it takes, if one is provided; otherwise it is the IDL attribute name converted to ASCII
lowercase.” The type is that of the attribute. -/
def reflectionOf (identifier : Text) (extended : List Extended) (type : Value M) : Option (List (Name × Value M)) :=
  reflectionAttributes.findSome? fun (name, limit) => (attributesNamed name extended).head?.map fun one =>
    let named := match one.form with | .string value => value | _ => identifier.map fun c => if Nat.ble 0x41 c && Nat.ble c 0x5A then c + 0x20 else c
    let limits := reflectionAttributes.filterMap fun (_, field) => field.map fun field => (field, Val.bool (match limit with | some own => Nat.beq own field | none => false))
    [(n%"reflected content attribute name", str named), (n%"type", type), (n%"limited to only known values", .bool false)] ++ limits ++ reflectedRange extended ++ [(n%"default value", reflectedDefault extended)]

/-- The getter and the setter of an attribute that reflects, which hold how it does. An algorithm with the name of the getter or of the setter goes first: those are the steps that a text has for this one attribute.
`[ReflectSetter]` is about the setter alone, “on setting must reflect”. -/
def reflecting (D : Declared) (type : Value M) (identifier : Text) (extended : List Extended) (getter setter : Value M) : Make M (Value M × Value M) := match reflectionOf identifier extended type with
  | none => return (getter, setter)
  | some fields => fun σ => match M.alloc σ n%"reflected IDL attribute" fields with
    | (r, σ) =>
      let isWritten : Value M → Bool := fun steps => match steps with | .alg id => D.names.isDefined id | _ => false
      let own : Value M := .closure n%"get and set of a reflected IDL attribute" [.record r]
      ((if isWritten getter || Idl.has t%"ReflectSetter" extended then getter else own, if isWritten setter then setter else own), σ)

/-- The Record of a member. `host` is that of the interface, the callback interface or the namespace, `on` that of the definition that the member stands in, and `n` says how many members with
the same name and of the same kind stand before it. -/
def memberRecord (D : Declared) (all : Ref) (host on : Value M) (one : Placed) (n : Nat) : Make M (Value M) := do
  let { kind, extended, identifier } := one.member
  let part := one.place.part
  let has (name : Text) : Bool := Idl.has name extended
  let steps (before : String) : Value M := alg D (nameOf (stepsNamed (before.toList.map Char.toNat) one))
  let of (before : String) (named : Text) : Value M := alg D (nameOf (before.toList.map Char.toNat ++ named))
  let construct := match part.kind with
    | .mixin => n%"interface mixin member"
    | .namespace => n%"namespace member"
    | _ => n%"interface member"
  let common := [(n%"identifier", str identifier), (n%"construct", .enum construct), (n%"declared on", on), (n%"host interface", host),
    (n%"extended attributes", ← namesOf extended), (n%"unforgeable", .bool one.isUnforgeable), (n%"static", .bool one.isStatic)] ++ field n%"Exposed" (← exposure extended t%"Exposed")
  match kind with
  | .constant type value => record (common ++ [(n%"type", ← typeOf D all type extended), (n%"value", constantOf ((typeResolved D type)) value)])
  | .attribute type readOnly inherits _ static =>
    let before := if static then "static " else ""
    let forwards := match (attributesNamed t%"PutForwards" extended).head?.map Extended.form with | some (.identifier to) => some (str to) | _ => none
    let changes (what : String) : List (Name × Value M) :=
      let name := D.names.of (nameOf (stepsNamed (what.toList.map Char.toNat) one))
      when (D.names.isDefined name) (nameOf ((what.toList.map Char.toNat).dropLast.dropLast.dropLast.dropLast)) (.alg name)
    let typed ← typeOf D all type extended
    let (getter, setter) ← reflecting D typed identifier extended (ofAHandler type n%"TheValueOfAnEventHandlerIDLAttribute" (steps ("get " ++ before)))
      (ofAHandler type n%"SetAnEventHandlerIDLAttribute" (steps ("set " ++ before)))
    record (common ++ [(n%"type", typed), (n%"read only", .bool readOnly), (n%"inherit", .bool inherits), (n%"getter steps", getter), (n%"setter steps", setter)] ++
      when (has t%"LegacyLenientThis") n%"LegacyLenientThis" (.bool true) ++ when (has t%"LegacyLenientSetter") n%"LegacyLenientSetter" (.bool true) ++
      when (has t%"Replaceable") n%"Replaceable" (.bool true) ++ field n%"PutForwards" forwards ++ changes "set an indexed value of " ++ changes "delete an indexed value of ")
  | .operation returns arguments specials static =>
    let isIndexed := match arguments with | first :: _ => (typeResolved D first.type).written.is t%"unsigned long" | [] => false
    let variety := if isIndexed then "indexed" else "named"
    let name := part.identifier
    let own : Value M := match identifier, specials.any (·.is t%"deleter") with
      | [], true => of "delete an existing named property of " name
      | [], false => of s!"determine the value of {if isIndexed then "an indexed" else "a named"} property of " name
      | _, _ => alg D (numbered (stepsNamed (if static then t%"static " else []) one) n)
    let setter := match identifier, specials.any (·.is t%"setter") with
      | [], true => [(n%"steps for a new property", of s!"set the value of a new {variety} property of " name),
          (n%"steps for an existing property", of s!"set the value of an existing {variety} property of " name)]
      | _, _ => []
    record (common ++ [(n%"arguments", ← argumentsRecord D all arguments), (n%"return type", ← typeOf D all returns extended), (n%"method steps", own)] ++
      when (has t%"Default") n%"Default" (.bool true) ++ setter)
  | .constructor arguments => record (common ++ [(n%"arguments", ← argumentsRecord D all arguments), (n%"method steps", .alg (constructorSteps part.identifier))])
  | .stringifier | .iterable .. | .asyncIterable .. | .maplike .. | .setlike .. => record common
where
  /-- “The getter of an event handler IDL attribute with name _name_, when called, must run these steps” (HTML §8.1.8.1): the steps of every attribute with one of the three types of event handlers are one
  algorithm of HTML, with its name in front of the object. One that a text has steps of its own for has those. -/
  ofAHandler (type : Ty) (shared : AlgId) (own : Value M) : Value M :=
    let isOne := match type with
      | .named name _ => name.among [t%"EventHandler", t%"OnErrorEventHandler", t%"OnBeforeUnloadEventHandler"]
      | _ => false
    let hasItsOwn := match own with | .alg id => D.names.isDefined id | _ => false
    if isOne && !hasItsOwn then .closure shared [str one.member.identifier] else own
  /-- The steps of a constructor: those with its name. “When a constructor of the `Event` interface, or of an interface that inherits from the `Event` interface, is invoked, these steps must be run”
  (DOM §2.5), and an heir of `Event` has none of its own. -/
  constructorSteps (interface : Text) : AlgId :=
    let own := D.names.of (numbered (t%"new " ++ interface) n)
    match D.names.isDefined own, Text.among t%"Event" (inheritedBy D.all interface) with
    | false, true => n%"new Event"
    | _, _ => own
  /-- The type that a name stands for, without the extended attributes. -/
  typeResolved (D : Declared) (type : Ty) : Ty := match type with
    | .named name _ => (D.typedefs.find? (nameOf name)).getD type
    | _ => type

/-- The members with their Records, each made once. -/
def memberRecords (D : Declared) (all : Ref) (host : Value M) (parts : List (Nat × Value M)) : (before : List Placed) → List Placed → Make M (List (Placed × Value M))
  | _, [] => return []
  | before, one :: more => do
    let on := (parts.lookup one.place.part.number).getD host
    let same (other : Placed) : Bool := decide (other.sort = one.sort) && other.identifier.is one.identifier
    let r ← memberRecord D all host on one (before.filter same).length
    return (one, r) :: (← memberRecords D all host parts (one :: before) more)

/-! ## Interfaces, callback interfaces and namespaces -/

/-- What an interface has besides the lists of its members (§2.5.6, §2.5.9 to §2.5.12). -/
def collections (D : Declared) (all : Ref) (c : Construct) (members : List (Placed × Value M)) : Make M (List (Name × Value M)) := do
  let name := c.identifier
  -- An algorithm that the text describes for the interface; there is none where it describes none.
  let described (what : String) (field : Name) : List (Name × Value M) :=
    let id := D.names.of (nameOf ((what ++ " of ").toList.map Char.toNat ++ name))
    when (D.names.isDefined id) field (.alg id)
  let special (keyword : Text) (isIndexed : Bool) : Option (Value M) := (members.find? fun (one, _) => match one.member.kind with
    | .operation _ (first :: _) own _ => own.any (·.is keyword) && (memberRecord.typeResolved D first.type).written.is t%"unsigned long" == isIndexed
    | _ => false).map (·.2)
  let getters := field n%"indexed property getter" (special t%"getter" true) ++ field n%"indexed property setter" (special t%"setter" true) ++
    field n%"named property getter" (special t%"getter" false) ++ field n%"named property setter" (special t%"setter" false) ++ field n%"named property deleter" (special t%"deleter" false)
  -- What the stringifier is, and the member that says it, which has the extended attributes of it: `[Exposed=Window] stringifier;`.
  let stringifier := (members.findSome? fun (one, r) => match one.member.kind with
    | .stringifier => some [(n%"stringifier", Val.enum n%"declaration"), (n%"stringifier member", r)]
    | .attribute _ _ _ true _ => some [(n%"stringifier", r), (n%"stringifier member", r)]
    | _ => none).getD []
  let mut more : List (Name × Value M) := []
  for (one, _) in members do
    match one.member.kind with
    | .iterable none _ => more := more ++ [(n%"value iterator", .bool true)]
    | .iterable (some _) _ => more := more ++ [(n%"pair iterator", .bool true)]
    | .asyncIterable key _ arguments =>
      more := more ++ [(n%"asynchronously iterable declaration", .enum (if key.isSome then n%"pair" else n%"value")),
        (n%"arguments of the asynchronously iterable declaration", ← argumentsRecord D all arguments)]
    | .maplike key value readOnly => more := more ++ [(n%"maplike declaration",
        ← record [(n%"key type", ← typeOf D all key), (n%"value type", ← typeOf D all value), (n%"read only", .bool readOnly)])]
    | .setlike value readOnly => more := more ++ [(n%"setlike declaration", ← record [(n%"value type", ← typeOf D all value), (n%"read only", .bool readOnly)])]
    | _ => pure ()
  return getters ++ stringifier ++ more ++
    described "supported property indices" n%"supported property indices" ++ described "supported property names" n%"supported property names" ++
    described "value pairs to iterate over" n%"value pairs to iterate over" ++ described "stringification behavior" n%"stringification behavior" ++
    described "asynchronous iterator initialization steps" n%"asynchronous iterator initialization steps" ++
    described "get the next iteration result steps" n%"get the next iteration result" ++ described "asynchronous iterator return steps" n%"asynchronous iterator return" ++
    described "overridden constructor steps" n%"overridden constructor steps" ++
    -- “Such interfaces must also define the following algorithms” (HTML §2.7.1, §2.7.2).
    described "serialization steps" n%"serialization steps" ++ described "deserialization steps" n%"deserialization steps" ++
    described "transfer steps" n%"transfer steps" ++ described "transfer-receiving steps" n%"transfer-receiving steps" ++
    -- “When the namespace object for the `WebAssembly` namespace is created, the following steps must be run” (WebAssembly JavaScript Interface, §4.12): `after creating WebAssembly`. An interface object can have
    -- such steps, too: “the interface object for `Module` must have as its [[Prototype]] set to %AbstractModuleSource%” (WebAssembly's proposal for ECMAScript modules, Modules).
    (let id := D.names.of (nameOf (t%"after creating " ++ name)); when (c.kind != .callbackInterface && D.names.isDefined id) n%"steps after creating it" (.alg id))

/-- The legacy factory functions of an interface (§3.4.3), each a Record as an operation has it. -/
def factories (D : Declared) (all : Ref) (extended : List Extended) : Make M (List (Value M)) :=
  (attributesNamed t%"LegacyFactoryFunction" extended).filterMapM fun one => match one.form with
    | .named name arguments => some <$> factory name arguments
    | .identifier name => some <$> factory name []
    | _ => return none
where
  factory (name : Text) (arguments : List Argument) : Make M (Value M) := do
    record [(n%"identifier", str name), (n%"arguments", ← argumentsRecord D all arguments), (n%"method steps", alg D (nameOf (t%"legacy factory function " ++ name)))]

/-- What each object of an interface has: a slot with its first value, or with the algorithm that makes it. -/
structure Slot (M : Model) where
  name : Name
  first : Option (Value M) := none
  steps : Option AlgId := none

/-- What an object of an interface has from the start: its slots, and the algorithms that give them more than a first value each, `initial Path2D`: “its path must be initialized to zero
subpaths” (HTML §4.12.5.1.6). -/
structure FirstState (M : Model) where
  slots : List (Slot M) := []
  algorithms : List AlgId := []
  /-- the slots that an asynchronous iterator of the interface has beside those of Web IDL (§3.7.10.1) -/
  ofIterators : List Name := []

def slotRecord (one : Slot M) : Make M (Value M) :=
  record ((n%"name", .enum one.name) :: field n%"first value" one.first ++ field n%"steps of its first value" (one.steps.map .alg))

/-- The fields for that, each where there is something. -/
def firstState (state : FirstState M) : Make M (List (Name × Value M)) := do
  let slots ← if state.slots.isEmpty then pure [] else do pure [(n%"slots of its objects", ← list (← state.slots.mapM slotRecord))]
  let steps ← if state.algorithms.isEmpty then pure [] else do pure [(n%"first states of its objects", ← list (state.algorithms.map .alg))]
  -- “Set _iterator_'s reader to _reader_” (Streams, the asynchronous iterator initialization steps for a `ReadableStream`): what a text says that the iterators have which Web IDL makes of its interface.
  let ofIterators ← if state.ofIterators.isEmpty then pure [] else do pure [(n%"slots of its asynchronous iterators", ← list (state.ofIterators.map .enum))]
  return slots ++ steps ++ ofIterators

/-- The Records of the definitions that aren't the whole of something: a partial one with its [[original]], and a mixin (§3.3.6). -/
def partRecords (all : Fragments) (host : Value M) (c : Construct) : Make M (List (Nat × Value M)) := do
  let mut found : List (Nat × Value M) := []
  for one in c.members do
    let part := one.place.part
    if (found.lookup part.number).isNone && !(part.kind == c.kind && !part.isPartial) then
      found := (part.number, ← definition part) :: found
  return found
where
  fields (part : Part) (construct : Name) : Make M (List (Name × Value M)) := do
    return [(n%"construct", .enum construct), (n%"identifier", str part.identifier), (n%"extended attributes", ← namesOf part.extended)] ++
      field n%"Exposed" (← exposure part.extended t%"Exposed")
  definition (part : Part) : Make M (Value M) := do
    match part.isPartial, part.kind with
    | false, _ => record (← fields part n%"interface mixin")
    | true, .mixin =>
      let original := (partsOf all .mixin part.identifier).find? fun one => !one.isPartial
      let original ← original.mapM fun one => do record (← fields one n%"interface mixin")
      record ((← fields part n%"partial interface mixin") ++ field n%"original" original)
    | true, .namespace => record ((← fields part n%"partial namespace") ++ [(n%"original", host)])
    | true, _ => record ((← fields part n%"partial interface") ++ [(n%"original", host)])

def kindOf : Holder → Name
  | .interface => n%"interface"
  | .callbackInterface => n%"callback interface"
  | .namespace => n%"namespace"
  | .mixin => n%"interface mixin"

/-- Sets fields of a Record. -/
def fill (r : Ref) (fields : List (Name × Value M)) : Make M Unit := fun σ => ((), fields.foldl (fun σ (f, v) => M.setField σ r f v) σ)

/-- The other names that a window has for an interface, but for those that an interface has for itself: they “must not be the same as … an identifier of an interface that has an interface object” (§3.4.11). Geometry
gives `DOMPoint` the name `SVGPoint`, which is an interface of SVG's, as soon as a text here declares that one. -/
def aliasesOf (D : Declared) (extended : List Extended) : List Text := match (attributesNamed t%"LegacyWindowAlias" extended).head?.map Extended.form with
  | some form => (Rules.identifiersOf form).filter fun one => (D.place one).isNone
  | none => []

/-- What the interfaces with [`Global`] inherit from. -/
def aboveTheGlobals (D : Declared) : List Text := (D.named.filter fun one => Rules.isGlobal D.all one.1).flatMap fun one => inheritedBy D.all one.1

/-- spec 020 FR2 (Web IDL §3.7.3, create an interface prototype object, “in the set of inherited interfaces of an interface that is declared with the [`Global`] extended attribute”): an interface is among them exactly when one with [`Global`] inherits from it. So the few that are global are looked up once, and not for
each of all interfaces again, which took five seconds of every start. -/
theorem mem_aboveTheGlobals (D : Declared) (name : Text) :
    name.among (aboveTheGlobals D) = D.named.any fun one => Rules.isGlobal D.all one.1 && name.among (inheritedBy D.all one.1) := by
  simp [aboveTheGlobals, Text.among, List.any_flatMap, List.any_filter]

/-- Gives the Record of an interface, a callback interface or a namespace its fields. `above` is what the interfaces with [`Global`] inherit from. -/
def fillConstruct (D : Declared) (above : List Text) (all r : Ref) (states : Text → FirstState M) (c : Construct) : Make M Unit := do
  let own : Value M := .record r
  let parts ← partRecords D.all own c
  let members ← memberRecords D all own parts [] c.members
  let of (sort : Placed.Sort_) : Make M (Value M) := list ((members.filter fun one => decide (one.1.sort = sort)).map (·.2))
  let unforgeable (sort : Placed.Sort_) : Make M (Value M) := list ((members.filter fun one => decide (one.1.sort = sort) && one.1.isUnforgeable).map (·.2))
  let extended := c.extended
  let has (name : Text) : List (Name × Value M) := when (Idl.has name extended) (nameOf name) (.bool true)
  /- “If the [`LegacyOverrideBuiltIns`] extended attribute is specified on a partial interface definition, it is considered to appear on the interface itself” (§3.4.7), as HTML has it at its part of
  `Document`. -/
  let overridesBuiltIns := Idl.has t%"LegacyOverrideBuiltIns" (Rules.extendedOfInterface D.all c.identifier)
  let parent ← match c.part.inherits with
    | some up => recordOf D all up
    | none => pure none
  let aliases := aliasesOf D extended
  let inNamespace : Option (Value M) := match (attributesNamed t%"LegacyNamespace" extended).head?.map Extended.form with | some (.identifier one) => some (str one) | _ => none
  let isInheritedByAGlobal := c.identifier.among above
  let functions ← factories D all extended
  let aliases ← if aliases.isEmpty then pure [] else do pure [(n%"LegacyWindowAlias", ← list (aliases.map str))]
  let first ← firstState (states c.identifier)
  fill r <| [(n%"construct", .enum (kindOf c.kind)), (n%"identifier", str c.identifier), (n%"inherited interface", parent.getD .null),
    (n%"is a namespace", .bool (c.kind == .namespace)), (n%"members", ← list (members.map (·.2))),
    (n%"constants", ← of .constant), (n%"regular attributes", ← of .regularAttribute), (n%"static attributes", ← of .staticAttribute),
    (n%"regular operations", ← of .regularOperation), (n%"static operations", ← of .staticOperation), (n%"constructor operations", ← of .constructor),
    (n%"unforgeable regular attributes", ← unforgeable .regularAttribute), (n%"unforgeable regular operations", ← unforgeable .regularOperation),
    (n%"unscopable members", ← list ((members.filter fun one => Idl.has t%"Unscopable" one.1.member.extended).map (·.2))),
    (n%"legacy factory functions", ← list functions), (n%"extended attributes", ← namesOf extended)] ++
    field n%"Exposed" (← exposure extended t%"Exposed") ++ field n%"Global" (← exposure extended t%"Global") ++
    has t%"LegacyNoInterfaceObject" ++ when overridesBuiltIns n%"LegacyOverrideBuiltIns" (.bool true) ++ has t%"LegacyUnenumerableNamedProperties" ++
    when (!functions.isEmpty) n%"LegacyFactoryFunction" (.bool true) ++ field n%"LegacyNamespace" inNamespace ++
    aliases ++ when isInheritedByAGlobal n%"is inherited by a global interface" (.bool true) ++ first ++ (← collections D all c members)
  -- A value of a callback interface type knows its type, which is there once, with the return type of its one operation (§3.11).
  if c.kind == .callbackInterface then
    let returns ← (c.members.findSome? fun one => match one.member.kind with | .operation returns .. => some returns | _ => none).mapM (typeOf D all ·)
    fill r [(n%"type", ← record ([(n%"kind", .enum n%"callback interface type"), (n%"interface", own)] ++ field n%"return type" returns))]

/-- Gives the Record of anything that has one its fields. -/
def fillOne (D : Declared) (above : List Text) (all r : Ref) (states : Text → FirstState M) (name : Text) : Named → Make M Unit
  | .construct c => fillConstruct D above all r states c
  | .dictionary _ => do
    let parent ← match parentOfDictionary D.all name with
      | some up => recordOf D all up
      | none => pure none
    let members ← (membersOfDictionary D.all name).mapM fun one => do
      let default ← one.default.mapM defaultRecord
      -- An algorithm that a text describes for the member, instead of the conversion to its type: a program sees what is done before the next member is read (`docs/spec-issues/wasm-js-order-of-a-descriptor.md`).
      let conversion := D.names.of (nameOf (t%"conversion of " ++ name ++ [0x2E] ++ one.identifier))
      record ([(n%"identifier", str one.identifier), (n%"type", ← typeOf D all one.type one.extended), (n%"required", .bool one.required)] ++ field n%"default value" default ++
        when (D.names.isDefined conversion) n%"conversion" (.alg conversion))
    let order := D.names.of (nameOf (t%"order of " ++ name))
    fill r ([(n%"construct", .enum n%"dictionary"), (n%"identifier", str name), (n%"inherited dictionary", parent.getD .null), (n%"members", ← list members)] ++
      when (D.names.isDefined order) n%"order" (.alg order))
  | .enumeration values => do
    fill r [(n%"construct", .enum n%"enumeration"), (n%"identifier", str name),
      (n%"type", ← record [(n%"kind", .enum n%"enumeration type"), (n%"name", str name), (n%"values", ← list (values.map str))])]
  | .callbackFunction returns extended => do
    let type ← record ([(n%"kind", .enum n%"callback function type"), (n%"name", str name), (n%"return type", ← typeOf D all returns)] ++
      when (Idl.has t%"LegacyTreatNonObjectAsNull" extended) n%"LegacyTreatNonObjectAsNull" (.bool true))
    fill r [(n%"construct", .enum n%"callback function"), (n%"identifier", str name), (n%"type", type)]

/-- Which Records come first: those whose [[type]] others take when they are made. A callback function can have another one as the type that it returns, so they stand in the order of
the declarations among themselves. -/
def comesFirst : Named → Bool | .construct c => c.kind == .callbackInterface | .dictionary _ => false | _ => true

/-- The Records of everything that is declared, in one Record: [[all]], [[interfaces]], [[callback interfaces]] and [[namespaces]]. Every Record is there before one has its fields, so declarations
name each other in any order. -/
def declare (D : Declared) (states : Text → FirstState M) : Make M (Value M) := do
  let records ← D.named.mapM fun (_, what) => record (match what with
    | .construct c => [(n%"construct", .enum (kindOf c.kind))]
    | .dictionary _ => [(n%"construct", .enum n%"dictionary")]
    | _ => [])
  let all ← list records
  let of (kind : Holder) : Make M (Value M) := list ((D.named.zip records).filterMap fun ((_, what), r) => match what with
    | .construct c => if c.kind == kind then some r else none
    | _ => none)
  let above := aboveTheGlobals D
  if let .list ref := all then
    -- The type of a callback or an enumeration is asked for by its Record, so those are filled first.
    for ((name, what), r) in D.named.zip records do
      if let (true, .record r) := (comesFirst what, r) then fillOne D above ref r states name what
    for ((name, what), r) in D.named.zip records do
      if let (false, .record r) := (comesFirst what, r) then fillOne D above ref r states name what
  record [(n%"all", all), (n%"interfaces", ← of .interface), (n%"callback interfaces", ← of .callbackInterface), (n%"namespaces", ← of .namespace)]

end Web.Bindings
