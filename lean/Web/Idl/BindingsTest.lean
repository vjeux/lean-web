import Web.Idl.Bindings
import Web.InfraRun
import Web.Meta.Fragment

/-!
# What Web IDL's steps get for a declaration

The Records that `Records.lean` makes of some IDL, and the operations of `Bindings.lean` on them, without a program: the text's steps read these fields (`spec-data/webidl/2026-09/interfaces.notation`). How they run
on the interfaces of all texts, and what a script sees then, is compared with three browsers by the suite `idl`.
-/

namespace Web.Idl.BindingsTest

open Ecma Web.InfraTest Web.Bindings

/-! ## Fragments that a build has read -/

idl_fragment ofAPage := "[Exposed=(Window,Worker)] interface Base { constructor(); readonly attribute DOMString name; const unsigned short ONE = 1; undefined go(DOMString to, optional long steps = 2); undefined go(Base other); };
[Exposed=Window] interface Heir : Base { static Heir of(any... values); getter DOMString item(unsigned long index); stringifier; };
interface mixin More { attribute boolean more; };
Heir includes More;
[Exposed=Window] partial interface Heir { [LegacyUnforgeable] readonly attribute long last; };
[Exposed=Window] namespace Tools { undefined run(Init init); };
dictionary Init { required Mode mode; double size = 0.5; };
enum Mode { \"open\", \"closed\" };
typedef (Heir or DOMString) Any;
callback Done = undefined (Any what);"

idl_fragment ofHandlers := "[Exposed=Window] interface Bell { attribute EventHandler onring; attribute OnErrorEventHandler onerror; attribute OwnEventHandler other; };
callback Handler = any (Bell bell);
typedef Handler? EventHandler;
typedef Handler? OnErrorEventHandler;
typedef Handler? OwnEventHandler;"

/-- spec 020 FR2: what a module has of a fragment is what the grammar of Web IDL reads of it, checked by the kernel for this one. -/
theorem fragments_are_what_is_read :
    (match definitions (Web.Meta.textOf "[Exposed=*] interface A { attribute long? b; };") with
      | .ok [.holder { kind := .interface, identifier, members := [{ kind := .attribute (.nullable (.plain long []) []) false false false false, identifier := b, .. }], extended := [.mk exposed .wildcard], .. }] =>
        identifier.is t%"A" && long.is t%"long" && b.is t%"b" && exposed.is t%"Exposed"
      | _ => false) = true := by decide +kernel

/-! ## Records -/

/-- The declarations of the page, for a program that has the algorithms with these names. -/
def source (algorithms : List Name) (states : List (Name × List (Name × List Name)) := []) (slots : List (Name × List Notation.Member) := []) : Source := {
  declared := declared ofAPage { other := fun _ => none, isDefined := algorithms.contains }
  slots := .ofSorted slots, firstStates := .ofSorted states
  params := fun id => if algorithms.contains id then some [{ name := n%"thisObject" }, { name := n%"to" }, { name := n%"count" }] else none }

/-- What an operation of the host gives, with the store after it. -/
def ask (S : Source) (alg : Name) (args : List (Ecma.Value M)) (σ : M.Store) (agent : Ref) : Option (Ecma.Value M × M.Store) := match bindings S agent alg args with
  | some f => match f σ with | .value v σ _ => some (v, σ) | _ => none
  | none => none

/-- A path of fields and places from the Record of an interface or a type, and what is there, as deep as two Records. -/
inductive At where
  | field (name : Name)
  | item (place : Nat)

def follow (σ : M.Store) (v : Ecma.Value M) : List At → Ecma.Value M
  | [] => v
  | .field name :: more => match v with | .record r => follow σ (M.field σ r name) more | _ => .absent
  | .item place :: more => match v with | .list r => follow σ ((M.elem σ r place).getD .absent) more | _ => .absent

/-- What stands at a path below what an operation gives for a String; nothing where the operation gives nothing. -/
def found (S : Source) (alg : Name) (name : Utf16) (path : List At) : V := match M.alloc M.empty n%"Record" [] with
  | (agent, σ) => match ask S alg [.str (M.strLit name)] σ agent with
    | some (v, σ) => show_ σ 3 (follow σ v path)
    | none => .stops (.unsupported alg)

def ofInterface (name : Utf16) (path : List At) (algorithms : List Name := []) : V := found (source algorithms) n%"TheInterface" name path
def ofType (words : Utf16) (path : List At) : V := found (source []) n%"TheIDLType" words path

/-- The identifiers of the members in a list of an interface. -/
def identifiers (name : Utf16) (list : Name) (count : Nat) : List V := (List.range count).map fun i => ofInterface name [.field list, .item i, .field n%"identifier"]

/-- spec 020 FR2 (Web IDL §2.2, §2.3): an interface has the members of its partial definitions and of its mixins too, each in the list of its kind, and names what it inherits from. -/
theorem members_of_an_interface :
    let same := Web.InfraTest.same
    same (ofInterface u%"Heir" [.field n%"inherited interface", .field n%"identifier"]) (.s u%"Base") = true ∧ same (ofInterface u%"Base" [.field n%"inherited interface"]) .null = true ∧
    sameAll (identifiers u%"Heir" n%"regular attributes" 3) [.s u%"last", .s u%"more", .other] = true ∧ sameAll (identifiers u%"Heir" n%"unforgeable regular attributes" 2) [.s u%"last", .other] = true ∧
    sameAll (identifiers u%"Heir" n%"static operations" 2) [.s u%"of", .other] = true ∧ sameAll (identifiers u%"Heir" n%"regular operations" 2) [.s u%"item", .other] = true ∧
    sameAll (identifiers u%"Base" n%"regular operations" 3) [.s u%"go", .s u%"go", .other] = true ∧
    same (ofInterface u%"Heir" [.field n%"stringifier"]) (.e n%"declaration") = true ∧ same (ofInterface u%"Heir" [.field n%"indexed property getter", .field n%"identifier"]) (.s u%"item") = true ∧
    same (ofInterface u%"Heir" [.field n%"named property getter"]) .other = true := by decide +kernel

/-- spec 020 FR2 (Web IDL §2.5.1 to §2.5.4): what the Record of a member has: its type, its value, its arguments with a default value, and the algorithm with its steps, where an overload has a number behind its
name. -/
theorem fields_of_members :
    let same := Web.InfraTest.same
    let go (i : Nat) (path : List At) := ofInterface u%"Base" ([.field n%"regular operations", .item i] ++ path)
    same (ofInterface u%"Base" [.field n%"constants", .item 0, .field n%"value"]) (.n 1) = true ∧
    same (ofInterface u%"Base" [.field n%"regular attributes", .item 0, .field n%"read only"]) (.b true) = true ∧
    same (ofInterface u%"Heir" [.field n%"regular attributes", .item 1, .field n%"construct"]) (.e n%"interface mixin member") = true ∧
    same (ofInterface u%"Heir" [.field n%"regular attributes", .item 1, .field n%"declared on", .field n%"identifier"]) (.s u%"More") = true ∧
    same (ofInterface u%"Heir" [.field n%"regular attributes", .item 1, .field n%"host interface", .field n%"identifier"]) (.s u%"Heir") = true ∧
    same (go 0 [.field n%"arguments", .item 1, .field n%"optional"]) (.b true) = true ∧ same (go 0 [.field n%"arguments", .item 1, .field n%"default value", .field n%"integer"]) (.s u%"2") = true ∧
    same (go 1 [.field n%"arguments", .item 0, .field n%"type", .field n%"interface", .field n%"identifier"]) (.s u%"Base") = true ∧
    same (ofInterface u%"Heir" [.field n%"static operations", .item 0, .field n%"arguments", .item 0, .field n%"variadic"]) (.b true) = true := by decide +kernel

/-- The algorithm that a path leads to. -/
def algorithmAt (name : Utf16) (path : List At) (algorithms : List Name := []) : Name :=
  match M.alloc M.empty n%"Record" [] with
  | (agent, σ) => match ask (source algorithms) n%"TheInterface" [.str (M.strLit name)] σ agent with
    | some (v, σ) => match follow σ v path with | .alg id => id | _ => 0
    | none => 0

/-- spec 020 FR2 (Web IDL §2.5.2, §2.5.3, §2.5.6): the steps of a member are the algorithm with its name, that of a mixin's member with the mixin's, and what an interface describes besides is there when the
program has it. -/
theorem steps_have_names :
    algorithmAt u%"Base" [.field n%"regular attributes", .item 0, .field n%"getter steps"] = n%"get Base.name" ∧ algorithmAt u%"Heir" [.field n%"regular attributes", .item 1, .field n%"setter steps"] = n%"set More.more" ∧
    algorithmAt u%"Base" [.field n%"regular operations", .item 0, .field n%"method steps"] = n%"Base.go" ∧ algorithmAt u%"Base" [.field n%"regular operations", .item 1, .field n%"method steps"] = n%"Base.go#2" ∧
    algorithmAt u%"Heir" [.field n%"static operations", .item 0, .field n%"method steps"] = n%"static Heir.of" ∧ algorithmAt u%"Base" [.field n%"constructor operations", .item 0, .field n%"method steps"] = n%"new Base" ∧
    algorithmAt u%"Heir" [.field n%"supported property indices"] [n%"supported property indices of Heir"] = n%"supported property indices of Heir" ∧ algorithmAt u%"Heir" [.field n%"supported property indices"] = 0 := by
  decide +kernel

/-- spec 020 FR1, FR2 (HTML §8.1.8.1, “The getter of an event handler IDL attribute with name _name_, when called, must run these steps”): the steps of an attribute for an event handler are those that HTML has for all of them, with its
name, whatever text declares it, and one that has steps of its own has those. Another attribute whose type only has such a name is none. -/
theorem steps_of_event_handlers :
    let D (algorithms : List Name) : Declared := declared ofHandlers { other := fun _ => none, isDefined := algorithms.contains }
    let stepsOf (at_ : Nat) (which : Name) (algorithms : List Name := []) : Ecma.Value M :=
      match M.alloc M.empty n%"Record" [] with
      | (agent, σ) => match ask { source algorithms with declared := D algorithms } n%"TheInterface" [.str (M.strLit u%"Bell")] σ agent with
        | some (v, σ) => follow σ v [.field n%"regular attributes", .item at_, .field which]
        | none => .absent
    (match stepsOf 0 n%"getter steps" with | .closure id [.str name] => Nat.beq id n%"TheValueOfAnEventHandlerIDLAttribute" && M.strUnits name == t%"onring" | _ => false) = true ∧
    (match stepsOf 0 n%"setter steps" with | .closure id [.str name] => Nat.beq id n%"SetAnEventHandlerIDLAttribute" && M.strUnits name == t%"onring" | _ => false) = true ∧
    (match stepsOf 1 n%"getter steps" with | .closure id [.str name] => Nat.beq id n%"TheValueOfAnEventHandlerIDLAttribute" && M.strUnits name == t%"onerror" | _ => false) = true ∧
    (match stepsOf 2 n%"getter steps" with | .alg id => Nat.beq id n%"get Bell.other" | _ => false) = true ∧
    (match stepsOf 0 n%"getter steps" [n%"get Bell.onring"] with | .alg id => Nat.beq id n%"get Bell.onring" | _ => false) = true := by decide +kernel

/-- spec 020 FR2 (Web IDL §3.7.1, §3.13.1): what another text says of the creation of a namespace object or of an interface object is there when the program has it. -/
theorem steps_after_a_namespace_object :
    let S := source [n%"after creating Tools", n%"after creating Base"]
    let ofANamespace : Name := match M.alloc M.empty n%"Record" [] with
      | (agent, σ) => match ask S n%"TheIDLDeclarations" [] σ agent with
        | some (v, σ) => match follow σ v [.field n%"namespaces", .item 0, .field n%"steps after creating it"] with | .alg id => id | _ => 0
        | none => 0
    ofANamespace = n%"after creating Tools" ∧ algorithmAt u%"Base" [.field n%"steps after creating it"] [n%"after creating Base"] = n%"after creating Base" ∧
    algorithmAt u%"Heir" [.field n%"steps after creating it"] [n%"after creating Base"] = 0 := by decide +kernel

/-- spec 020 FR2 (DOM §4.2.3, §4.4): the algorithms that the texts have for one purpose of the DOM are found by their names, HTML's first and the others in their order, and one of another purpose is none of them. With
HTML's elements there, a purpose of HTML's that has no steps stands in the list all the same, so that a run stops at it. Of two objects the one that was made first has the smaller address. -/
theorem algorithms_for_a_purpose :
    let S := { source [] with algorithms := [n%"removing steps of fullscreen", n%"removing steps of a", n%"insertion steps of html", n%"moving steps of html", n%"removing steps of html", n%"removing steps of html, b", n%"initial Range"] }
    let withElements := { source [n%"ElementInterfaceForAnElementWithName"] with algorithms := [n%"removing steps of fullscreen"] }
    algorithmsFor S t%"removing steps" = [n%"removing steps of html", n%"removing steps of html, b", n%"removing steps of a", n%"removing steps of fullscreen"] ∧ algorithmsFor S t%"steps" = [] ∧
    algorithmsFor withElements t%"removing steps" = [n%"removing steps of html", n%"removing steps of fullscreen"] ∧ algorithmsFor withElements t%"get the parent" = [] ∧ algorithmsFor S t%"cloning steps" = [] ∧
    (match M.alloc M.empty n%"Object" [] with
      | (a, σ) => match M.alloc σ n%"Object" [] with
        | (b, σ) => ([(a, b), (b, a), (a, a)].map fun (x, y) => match ask S n%"WasCreatedBefore" [.obj x, .obj y] σ a with | some (.bool b, _) => some b | _ => none) = [some true, some false, some false]) := by
  decide +kernel

/-- spec 020 FR1 (DOM §2.10, step 1): nobody records how long a task takes, so there are no steps for that, whatever the settings object is, and an object that is none has no answer. -/
theorem no_task_is_timed (S : Source) (settings : Ref) (σ : M.Store) (agent : Ref) :
    ask S n%"StartRecordingTaskTime" [.record settings] σ agent = some (.null, σ) ∧ ask S n%"StartRecordingTaskTime" [.obj settings] σ agent = none := ⟨rfl, rfl⟩

/-! ## Types -/

set_option exponentiation.threshold 500 in
/-- spec 020 FR2 (Web IDL §2.13): a type by the words that a text writes. A typedef is what it stands for, an extended attribute that is applicable to types makes an annotated one, and a nullable one has its inner type. -/
theorem types_by_their_words :
    let same := Web.InfraTest.same
    same (ofType u%"unsigned long long" [.field n%"kind"]) (.e n%"unsigned long long") = true ∧ same (ofType u%"sequence<long>?" [.field n%"inner type", .field n%"type parameter", .field n%"kind"]) (.e n%"long") = true ∧
    same (ofType u%"Any" [.field n%"kind"]) (.e n%"union type") = true ∧ same (ofType u%"Any" [.field n%"member types", .item 0, .field n%"interface", .field n%"identifier"]) (.s u%"Heir") = true ∧
    same (ofType u%"[EnforceRange] unsigned long" [.field n%"annotations"]) (.xs [.s u%"EnforceRange"]) = true ∧ same (ofType u%"record<DOMString, Mode>" [.field n%"value type", .field n%"values"]) (.xs [.s u%"open", .s u%"closed"]) = true ∧
    same (ofType u%"Init" [.field n%"dictionary", .field n%"members", .item 0, .field n%"required"]) (.b true) = true ∧ same (ofType u%"Done" [.field n%"return type", .field n%"kind"]) (.e n%"undefined") = true ∧
    same (ofType u%"Nobody" [.field n%"kind"]) (.e n%"type that is not declared") = true := by decide +kernel

/-- spec 020 FR2: a name that no interface has stops the run and gives nothing else, for no IDL that is here declares it. -/
theorem an_interface_that_is_not_there :
    (match M.alloc M.empty n%"Record" [] with
      | (agent, σ) => match bindings (source []) agent n%"TheInterface" [.str (M.strLit u%"Mode")] with
        | some f => (match f σ with | .stop (.unsupported name) => Nat.beq name n%"Mode" | _ => false)
        | none => false) = true := by decide +kernel

/-! ## What the objects have -/

/-- spec 020 FR1 (Web IDL §2.8.3): what the texts say that each object of an interface has: a slot with the names of the interface and its mixins, those with a first value, and those that `initial X` sets. -/
theorem slots_of_objects :
    let S := source [] [(n%"Heir", [(n%"initial Heir", [n%"path"])])] [(n%"Base", [{ name := n%"count", default := some (.math 0 1) }])]
    let slot (name : Utf16) (i : Nat) := found S n%"TheInterface" name [.field n%"slots of its objects", .item i]
    let same := Web.InfraTest.same
    same (slot u%"Base" 0) (.r n%"Record" [(n%"name", .e n%"Base")]) = true ∧ same (slot u%"Base" 1) (.r n%"Record" [(n%"name", .e n%"count"), (n%"first value", .n 0)]) = true ∧ same (slot u%"Base" 2) .other = true ∧
    same (slot u%"Heir" 0) (.r n%"Record" [(n%"name", .e n%"Heir")]) = true ∧ same (slot u%"Heir" 1) (.r n%"Record" [(n%"name", .e n%"More")]) = true ∧ same (slot u%"Heir" 2) (.r n%"Record" [(n%"name", .e n%"path")]) = true := by
  decide +kernel

/-! ## Arguments -/

/-- What an algorithm of an operation is called with, for these values: `Base.go` when it takes the object, `to` and `count`. -/
def called (this : V) (values : List V) : Option (Name × List V) := match M.alloc M.empty n%"Record" [] with
  | (agent, σ) =>
    let S := source [n%"Base.go"]
    match ask S n%"TheInterface" [.str (M.strLit u%"Base")] σ agent with
    | some (v, σ) => match makeAll (this :: values) σ with
      | (this :: values, σ) => match M.alloc σ n%"List" [] with
        | (all, σ) =>
          let σ := M.setElems σ all values
          match bindings S agent n%"PerformTheMethodSteps" [follow σ v [.field n%"regular operations", .item 0], this, .list all] with
          | some f => (match f σ with | .call id args σ _ => some (id, args.map (show_ σ 2)) | _ => none)
          | none => none
      | _ => none
    | none => none

/-- spec 020 FR2 (Web IDL §3.7.7): the steps of an operation get the object, each argument by its name, and one with another name by its place (`steps` for `count`). One that is not there is none, and an
argument that a program leaves out is ~missing~. -/
theorem arguments_by_name_and_place :
    let is (given : Option (Name × List V)) (args : List V) : Bool := match given with | some (id, own) => Nat.beq id n%"Base.go" && sameAll own args | none => false
    is (called (.s u%"it") [.s u%"there", .n 3]) [.s u%"it", .s u%"there", .n 3] = true ∧ is (called (.s u%"it") [.s u%"there", .e n%"missing"]) [.s u%"it", .s u%"there"] = true ∧
    is (called (.s u%"it") [.s u%"there"]) [.s u%"it", .s u%"there"] = true := by decide +kernel

/-! ## Passing objects to another realm (HTML §2.7) -/

/-- What `PerformTheStepsGiven` goes on with, for the algorithm `Pass(thisObject, to, count)` and a Record with these fields: the arguments, or the parameter that gets none. -/
def passed (fields : List (Name × V)) : Except Name (List V) := match M.alloc M.empty n%"Record" (fields.map fun (name, v) => (name, match v with | .n i => .math (.int i) | _ => .null)) with
  | (arguments, σ) => match bindings (source [n%"Pass"]) 0 n%"PerformTheStepsGiven" [.alg n%"Pass", .record arguments] with
    | some f => match f σ with
      | .call _ args σ _ => .ok (args.map (show_ σ 2))
      | .stop (.stuck _ _ name) => .error name
      | _ => .error n%"something else"
    | none => .error n%"no operation"

/-- spec 020 FR2 (HTML §2.7.1 to §2.7.3): the steps that a text describes for an interface get what the sentence gives them by the names of their parameters, in the order that the text has them, and what it does not ask for is left
out. A parameter that the sentence doesn't give stops the run with its name. An interface has these steps in its Record when the program has them. -/
theorem steps_for_passing :
    (match passed [(n%"count", .n 3), (n%"more", .n 4), (n%"to", .n 2), (n%"thisObject", .n 1)] with | .ok vs => sameAll vs [.n 1, .n 2, .n 3] | _ => false) = true ∧
    (match passed [(n%"count", .n 3), (n%"thisObject", .n 1)] with | .error name => Nat.beq name n%"to" | _ => false) = true ∧
    algorithmAt u%"Heir" [.field n%"transfer steps"] [n%"transfer steps of Heir"] = n%"transfer steps of Heir" ∧ algorithmAt u%"Heir" [.field n%"transfer steps"] = 0 ∧
    algorithmAt u%"Base" [.field n%"deserialization steps"] [n%"deserialization steps of Base"] = n%"deserialization steps of Base" := by decide +kernel

/-- spec 020 FR1 (HTML §2.7.3, step 22): the names of all that an object has, so that a clone can refuse one with “any internal slot other than” some. -/
theorem names_of_what_an_object_has :
    (match M.alloc M.empty n%"Object" [(n%"Prototype", .null), (n%"MapData", .null)] with
      | (o, σ) => match ask (source []) n%"NamesOfWhatAnObjectHas" [.obj o] σ 0 with
        | some (v, σ) => Web.InfraTest.same (show_ σ 2 v) (.xs [.e n%"Prototype", .e n%"MapData"])
        | none => false) = true := by decide +kernel

/-- spec 022 FR1 (CSSOM 1 §6.7.2): the letters of a keyword, which the grammar of a property has given as an enum. Any other value has none. -/
theorem names_of_enums :
    let of (v : V) := (bindings (source []) 0 n%"TheNameOfAnEnum" [match v with | .e name => .enum name | .s units => .str (M.strLit units) | _ => .null]).bind fun f => match f M.empty with
      | .value v _ _ => some (show_ M.empty 2 v)
      | _ => none
    (of (.e n%"scale-down")).any (Web.InfraTest.same · (.s u%"scale-down")) = true ∧ (of (.s u%"a")).any (Web.InfraTest.same · .null) = true := by decide +kernel

/-! ## Attributes that reflect a content attribute (HTML §2.6.2) -/

idl_fragment thatReflects := "[Exposed=Window] interface Reflecting {
  [Reflect] attribute DOMString httpEquivalent; [Reflect=\"accept-charset\"] attribute DOMString charset; [ReflectSetter] attribute long index; [ReflectURL] attribute USVString source;
  [Reflect, ReflectDefault=-2, ReflectRange=(0, 1000)] attribute unsigned long span; [ReflectPositive, ReflectDefault=1.5] attribute double most; attribute DOMString plain; };"

/-- What a path leads to below an attribute of `Reflecting`, by its place, for a program that has the algorithms with these names. -/
def reflected (place : Nat) (path : List At) (algorithms : List Name := []) : V := match M.alloc M.empty n%"Record" [] with
  | (agent, σ) =>
    let S : Source := { declared := declared thatReflects { other := fun _ => none, isDefined := algorithms.contains }, slots := .leaf, params := fun _ => none }
    match ask S n%"TheInterface" [.str (M.strLit u%"Reflecting")] σ agent with
    | some (v, σ) => match follow σ v [.field n%"regular attributes", .item place, .field n%"getter steps"], follow σ v [.field n%"regular attributes", .item place, .field n%"setter steps"], path with
      | getter, _, [] => match getter with | .closure id _ => .e id | .alg id => .e id | _ => .other
      | _, .closure _ [held], [.field n%"set"] => show_ σ 1 (follow σ held [.field n%"reflected content attribute name"])
      | _, .alg id, [.field n%"set"] => .e id
      | .closure _ [held], _, path => show_ σ 1 (follow σ held path)
      | _, _, _ => .other
    | none => .other

/-- spec 020 FR2, FR1 (HTML §2.6.2): the getter and the setter of an attribute that reflects hold how it does: the name in `[Reflect]`, or that of the attribute in ASCII lowercase; what `[ReflectURL]` and `[ReflectPositive]` limit;
the range and the default value. `[ReflectSetter]` is about the setter alone, and steps that a text has for an attribute go first. -/
theorem attributes_that_reflect :
    let same := Web.InfraTest.same
    let all := n%"get and set of a reflected IDL attribute"
    same (reflected 0 []) (.e all) = true ∧ same (reflected 0 [.field n%"reflected content attribute name"]) (.s u%"httpequivalent") = true ∧
    same (reflected 1 [.field n%"reflected content attribute name"]) (.s u%"accept-charset") = true ∧ same (reflected 1 [.field n%"set"]) (.s u%"accept-charset") = true ∧
    same (reflected 2 []) (.e n%"get Reflecting.index") = true ∧ same (reflected 2 [.field n%"set"]) (.s u%"index") = true ∧
    same (reflected 3 [.field n%"treated as a URL"]) (.b true) = true ∧ same (reflected 0 [.field n%"treated as a URL"]) (.b false) = true ∧
    same (reflected 4 [.field n%"default value"]) (.n (-2)) = true ∧ same (reflected 4 [.field n%"clamped to the range"]) (.b true) = true ∧ same (reflected 4 [.field n%"clampedMax"]) (.n 1000) = true ∧
    same (reflected 5 [.field n%"limited to only positive numbers"]) (.b true) = true ∧ same (reflected 5 [.field n%"limited to only positive numbers with fallback"]) (.b false) = true ∧
    same (reflected 6 []) (.e n%"get Reflecting.plain") = true ∧ same (reflected 0 [] [n%"get Reflecting.httpEquivalent"]) (.e n%"get Reflecting.httpEquivalent") = true := by decide +kernel

/-! ## IDL of its time -/

idl_fragment withAliases :="[Exposed=Window, LegacyWindowAlias=(Matrix, Other)] interface New { }; [Exposed=Window] interface Matrix { };"

/-- spec 020 FR2 (Web IDL §3.4.11): a window has an interface under its other names too, but for one that is the name of an interface. -/
theorem other_names_of_an_interface :
    aliasesOf (declared withAliases { other := fun _ => none, isDefined := fun _ => false }) (Rules.extendedOfInterface withAliases t%"New") = [t%"Other"] := by decide +kernel

idl_fragment ofLongAgo := "interface Old { void turn(float angle); }; interface Heir : Nobody { }; [Exposed=Worker] interface New { undefined go(); };"

/-- The names that an [`Exposed`] has which takes one identifier, and the words of the return types. -/
def exposures (all : Fragments) : List (List Text) := (parts all).map fun part => part.extended.filterMap fun | .mk _ (.identifier one) => some one | _ => none
def returns (all : Fragments) : List Text := (parts all).flatMap fun part => part.members.filterMap fun one => match one.kind with | .operation type .. => some type.written | _ => none

/-- spec 020 FR2 (Web IDL §2.2, §3.3.7): an interface that says nothing of its exposure is one of a window's, `void` is `undefined`, and nothing else changes (`docs/spec-issues/idl-of-its-time.md`). -/
theorem idl_of_its_time :
    exposures ofLongAgo = [[], [], [t%"Worker"]] ∧ exposures (ofItsTime ofLongAgo) = [[t%"Window"], [t%"Window"], [t%"Worker"]] ∧
      returns ofLongAgo = [t%"void", t%"undefined"] ∧ returns (ofItsTime ofLongAgo) = [t%"undefined", t%"undefined"] := by decide +kernel

/-- The interface `Heir` of long ago, which inherits from one that nobody declares. -/
def heir : Option Definition := ofLongAgo.find? fun | .holder part => part.identifier.is t%"Heir" | _ => false

/-- spec 020 FR2 (Web IDL §2.2): an interface that inherits from one that no text declares is not there: made without its members, it would look like something that its text does not say. -/
theorem what_is_not_whole_is_left_out : heir.bind (undeclaredAbove ofLongAgo) = some t%"Nobody" ∧ (whatIsWhole ofLongAgo).length = 2 := by decide +kernel

/-! ## Names in order -/

/-- spec 020 FR2: `sorted` keeps the first of those with the same name, so that what stands first says what a name means. -/
theorem names_in_order : sorted [(3, true), (1, false), (3, false), (2, true), (1, true)] = [(1, false), (2, true), (3, true)] := by decide +kernel

end Web.Idl.BindingsTest
