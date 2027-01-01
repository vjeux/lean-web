import Ecma.Notation.Program
import Web.Idl.Records
import Web.Ops

/-!
# What Web IDL's steps ask of the host

`spec-data/webidl/` declares these operations under `[host]`, since no steps of the text do them: the text says what the IDL *is*, and these give its steps the Records of `Records.lean`.

* `TheIDLDeclarations ( )`: all interfaces, callback interfaces and namespaces that are declared. “The set of IDL fragments that an implementation supports” (§2) is the same for all
  realms of an agent, so the Records are in the agent, made when they are asked for first; which of them a realm has is what the text's `exposed` says (§3.3.7).
* `DeclareTheInterfaces ( )`: makes them now, where somebody wants to say when.
* `TheInterface ( name )`: “the interface identified by” a name.
* `TheIDLType ( name )`: the type that a text writes with these words: `DOMString`, `sequence<long>?`, `[EnforceRange] unsigned long`, or the name of a dictionary, an enumeration, a callback or a
  typedef.
* `PerformTheMethodSteps ( operation, thisObject, values )`: “performing the method steps of _operation_ with _idlObject_ as this and _values_ as the argument values” (§3.7.7), and the steps
  of a constructor in the same way. The operation goes on as the algorithm that the transcription has for these steps.
* `OwnStringKeysInOrder ( O )`: “each own property key _P_ of _O_ that is a String, in ascending chronological order of property creation” (§3.9.6), for a legacy platform object, whose
  array indices are among them.

And three that DOM's steps ask for (`spec-data/dom/`):

* `TheAlgorithmsOfAllTexts ( purpose )`: what the texts define for one purpose of the DOM Standard, “insertion steps” or “get the parent”.
* `WasCreatedBefore ( a, b )`: which of two objects is older, for `compareDocumentPosition` of nodes that are in no tree together.
* `StartRecordingTaskTime ( settingsObject )`: the steps that record how long a task took, or null when nobody wants to know (DOM §2.10, step 1). Nobody does: only the editor's draft of Long Animation Frames has these steps.

And two for the structured clones of HTML §2.7 (`spec-data/html/`):

* `PerformTheStepsGiven ( steps, arguments )`: the serialization, deserialization, transfer or transfer-receiving steps of an interface go on, each parameter with the value that has its name.
* `NamesOfWhatAnObjectHas ( object )`: the names of its internal slots and of its own internal methods, for “any internal slot other than”.

And one for CSSOM §6.7.2 (`spec-data/cssom-1/`):

* `TheNameOfAnEnum ( value )`: the letters of an enum, which stands for a keyword in a value: “The keyword converted to ASCII lowercase”. Null for a value that is no enum.

`bindings` has them by their names, and is one place that every text's program gets them from (`Web.environment`).
-/

namespace Web.Bindings

open Ecma
open Web.Idl hiding Value

variable {M : Model}

/-- What a program is made for: what is declared, the algorithms of the program, and what each object of an interface has. -/
structure Source where
  declared : Declared
  /-- what the texts say that each object of an interface has, by the interface's name -/
  slots : Notation.NameMap (List Notation.Member)
  /-- the algorithms that give an object of an interface its first state, `initial Path2D`, each with the slots that it sets -/
  firstStates : Notation.NameMap (List (Name × List Name)) := .leaf
  /-- the parameters of an algorithm, when the program has it -/
  params : AlgId → Option (List Notation.Param)
  /-- the names of the program's algorithms that have a space in them: what texts say for one another, `insertion steps of html` -/
  algorithms : List Name := []

/-- The value of a literal that is a first value: one that has no identity, and that no realm or agent decides. -/
def valueOf : Notation.Lit → Option (Value M)
  | .undefined => some .undefined
  | .null => some .null
  | .bool b => some (.bool b)
  | .string s => some (.str (M.strLit s))
  | .number .nan => some (.num M.numNaN)
  | .number (.infinity false) => some (.num (M.numOf .posInf))
  | .number (.infinity true) => some (.num (M.numOf .negInf))
  | .number .negativeZero => some (.num M.numNegZero)
  | .number (.rational n d) => some (.num (M.numOf (Machine.Prim.ratio n d)))
  | .bigint n => some (.big (M.bigOf n))
  | .math n d => some (.math (Machine.Prim.ratio n d))
  | .infinity false => some (.math .posInf)
  | .infinity true => some (.math .negInf)
  | .enum x => some (.enum x)
  | _ => none

/-- What the objects of an interface have from the start: what a text says of the interface itself, and of each mixin that it includes, as if “a copy of each member” of that one had been declared on it
(§2.3): “An object that includes `TextDecoderCommon` has an associated: encoding …” (Encoding §7.1). There is a slot with the name of the interface or the mixin besides, by which the transcriptions ask what an
object is: “_x_ is an `A`” is `x is an Object with slot [[A]]` there (`docs/notation.md`), and an object has those of all interfaces that its own inherits from. What a text says of the asynchronous iterators of an
interface stands under `<interface> async iterator` there, as Streams calls them. -/
def Source.firstStateOf (S : Source) (interface : Text) : FirstState M :=
  let names := (interface :: mixinsOf S.declared.all interface).map nameOf
  let states := names.flatMap fun name => (S.firstStates.find? name).getD []
  { slots := names.flatMap (fun name => { name } :: ((S.slots.find? name).getD []).map fun one => { name := one.name, first := one.default.bind valueOf, steps := one.steps }) ++
      states.flatMap fun (_, slots) => slots.map fun name => { name }
    algorithms := states.map (·.1)
    ofIterators := ((S.slots.find? (nameOf (interface ++ t%" async iterator"))).getD []).map (·.name) }

/-! ## The declarations in the store -/

/-- The field of the surrounding agent's Record that has the Records of the declarations. -/
def slotOfDeclarations : Name := n%"IDL declarations"

/-- The Record with everything that is declared. `agent` is the Agent Record. -/
def declarations (S : Source) (agent : Ref) : Make M (Value M) := fun σ => match M.field σ agent slotOfDeclarations with
  | .record r => (.record r, σ)
  | _ => match declare S.declared S.firstStateOf σ with
    | (all, σ) => (all, M.setField σ agent slotOfDeclarations all)

/-- The List of the Records of all that have one. -/
def allOf (S : Source) (agent : Ref) : Make M (Option Ref) := fun σ => match declarations S agent σ with
  | (.record r, σ) => match M.field σ r n%"all" with
    | .list all => (some all, σ)
    | _ => (none, σ)
  | (_, σ) => (none, σ)

/-! ## A type by its words -/

/-- A type as a text writes it: `[EnforceRange] unsigned long`, `sequence<DOMString>`. The grammar of Web IDL has a typedef for that, which is a definition with a type in it. -/
def typeWritten (words : Text) : Option Ty :=
  let extended := match words with
    | 0x5B :: _ => words.takeWhile (fun c => !Nat.beq c 0x5D) ++ [0x5D]
    | _ => []
  match definitions (extended ++ t%" typedef " ++ words.drop extended.length ++ t%" T;") with
  | .ok [.typedef _ type own] => some (type.annotated own)
  | _ => none

/-! ## The operations -/

def pure (v : Value M) : StoreOp M := fun σ => .value v σ ()

def made (f : Make M (Value M)) : StoreOp M := fun σ => match f σ with | (v, σ) => .value v σ ()

/-- “the interface identified by” a name: its Record. “creating a Web IDL `EventListener` instance” (HTML §8.1.8.1) asks for a callback interface in the same way. A name that no interface has stops
the run: a text names one that no IDL declares. -/
def theInterface (S : Source) (agent : Ref) (name : Text) : StoreOp M := fun σ => match allOf S agent σ with
  | (some all, σ) => match S.declared.named.any (fun one => one.1.is name && match one.2 with | .construct c => c.kind == .interface || c.kind == .callbackInterface | _ => false), (S.declared.place name).bind (M.elem σ all) with
    | true, some r => .value r σ ()
    | _, _ => .stop (.unsupported (nameOf name))
  | (none, _) => .stop (.stuck n%"TheInterface" 0 n%"the declarations are not there")

/-- The Record of a type by its words. -/
def theIDLType (S : Source) (agent : Ref) (words : Text) : StoreOp M := fun σ => match allOf S agent σ, typeWritten words with
  | (some all, σ), some type => made (typeOf S.declared all type) σ
  | _, _ => .stop (.unsupported (nameOf words))

/-- The words that an alias of the notation can't be: a parameter for the argument `this` is called _thisValue_ (`crates/notation/src/bulk.rs`, `alias`). -/
def noAlias : List Text := [t%"is", t%"this", t%"not", t%"if", t%"new", t%"null", t%"true", t%"false", t%"undefined"]

/-- The arguments that the IDL of an operation has, by their names, with the values of a call: a variadic one has all that are left in a List, since the steps of a text say “each node in _nodes_”. One that
is not there is ~missing~ among the values, and has no value here. -/
def valuesOf (σ : M.Store) (operation : Ref) (values : List (Value M)) : List (Name × Value M) × M.Store := match M.field σ operation n%"arguments" with
  | .list arguments => go (M.elems σ arguments) values σ
  | _ => ([], σ)
where
  go : List (Value M) → List (Value M) → M.Store → List (Name × Value M) × M.Store
    | .record one :: more, values, σ =>
      let name := match M.field σ one n%"identifier" with
        | .str s => let name := M.strUnits s; nameOf (if Text.among name noAlias then name ++ t%"Value" else name)
        | _ => 0
      match M.field σ one n%"variadic", values with
      | .bool true, values => match list values σ with | (all, σ) => ([(name, all)], σ)
      | _, v :: values => match go more values σ with
        | (rest, σ) => ((name, match v with | .enum e => if Nat.beq e n%"missing" then .absent else v | _ => v) :: rest, σ)
      | _, [] => match go more [] σ with | (rest, σ) => ((name, .absent) :: rest, σ)
    | _, _, σ => ([], σ)

/-- What the parameters of an algorithm get: each the argument with its name, or, when there is none, the one at its place, if no other parameter has the name of that. The steps of a text can say nothing
of an argument that its IDL has, and call another one otherwise than its IDL does: “The `namedItem(key)` method steps are” (DOM §4.2.10.2). `web check` says where a parameter would get nothing. -/
def given (params : List Notation.Param) (arguments : List (Name × Value M)) : List (Value M) :=
  params.zipIdx.map fun (one, i) => match arguments.lookup one.name, arguments[i]? with
    | some v, _ => v
    | none, some (name, v) => if params.any fun other => Nat.beq other.name name then .absent else v
    | none, none => .absent

/-- Without the values that are absent at the end: an optional parameter that is not present is one that nothing is given for. -/
def withoutTheAbsent (vs : List (Value M)) : List (Value M) := (vs.reverse.dropWhile Val.isAbsent).reverse

/-- “performing the method steps of _operation_ …”: the algorithm of an operation goes on. Its first parameter is the object, whatever the text calls it, unless that is the name of an argument, or the
operation is static. -/
def runTheMethodSteps (S : Source) (operation : Ref) (this : Value M) (values : List (Value M)) : StoreOp M := fun σ => match M.field σ operation n%"method steps" with
  | .alg id => match S.params id with
    | none => .stop (.unsupported id)
    | some params => match valuesOf σ operation values with
      | (arguments, σ) =>
        let isStatic := match M.field σ operation n%"static" with | .bool b => b | _ => false
        let (own, params) := match params, isStatic with
          | one :: more, false => if arguments.any fun other => Nat.beq other.1 one.name then ([], params) else ([this], more)
          | _, _ => ([], params)
        .call id (withoutTheAbsent (own ++ given params arguments)) σ ()
  | _ => .stop (.stuck n%"PerformTheMethodSteps" 0 n%"no method steps")

/-- The keys of an object that are Strings, in the order in which their properties were made. -/
def stringKeys : List (Key M.toSorts) → List (Value M)
  | [] => []
  | .str s :: more => .str s :: stringKeys more
  | .sym _ :: more => stringKeys more

def ownStringKeysInOrder (O : Ref) : StoreOp M := fun σ => made (list (stringKeys (M.propKeys σ O))) σ

/-- What HTML has steps for, of all that the DOM Standard lets other texts define: for nodes (§2.1.4, §4.8.5, §4.12.3 and others), for attributes (§2.6.1, §8.1.8.1), for what is activated (§6.4.2), the base URL of
a document (§2.4.3) and the tokens of a `DOMTokenList` (§4.6.7). Where these are and HTML's element interface is, the steps have to be too. -/
def purposesOfHTML : List Text := [t%"insertion steps", t%"post-connection steps", t%"removing steps", t%"moving steps", t%"children changed steps", t%"adopting steps", t%"cloning steps", t%"attribute change steps",
  t%"activation behavior", t%"legacy-pre-activation behavior", t%"legacy-canceled-activation behavior", t%"get the base URL", t%"supported tokens"]

/-- “Specifications may define insertion steps for all or some nodes” (DOM §4.2.3, and more of the kind): the algorithms of all texts for one purpose, which are called by it and by their text, `insertion steps of
html`. HTML's come first and then the others in the order of their names, for no text says who comes first.

A text whose steps nobody has written yet has none in the program. That is no silent gap: the steps are about objects of interfaces that the text itself declares, and an element of HTML can be made only when HTML's
element interface is there. From then on each of its purposes stands in the list, written or not, and a run that comes to one that isn't stops with its name. -/
def algorithmsFor (S : Source) (purpose : Text) : List Name :=
  let start := purpose ++ t%" of "
  let all := S.algorithms.filter fun id => Web.Idl.startsWith id.bytes start
  let ofHTML := all.filter fun id => Web.Idl.startsWith (id.bytes.drop start.length) t%"html"
  let missing := ofHTML.isEmpty && S.declared.names.isDefined n%"ElementInterfaceForAnElementWithName" && purposesOfHTML.any (·.is purpose)
  (if missing then [nameOf (start ++ t%"html")] else ofHTML) ++ (byName ((all.filter fun id => !ofHTML.contains id).map fun id => (id, ()))).map (·.1)

/-- The bindings that DOM's steps ask for beside those of Web IDL. -/
def theAlgorithmsOfAllTexts (S : Source) (purpose : Text) : StoreOp M := made (list ((algorithmsFor S purpose).map .alg))

/-- Whether an object was created before another one: “with the constraint that this is to be consistent” (DOM §4.4). An object has a higher address than those that were there before it, for as long as it lives. -/
def wasCreatedBefore (a b : Ref) : StoreOp M := pure (.bool (Nat.blt a b))

/-- “perform the serialization steps for _value_'s primary interface, given _value_, _serialized_, and _forStorage_” (HTML §2.7.3): an algorithm that another text describes goes on, with the values that the sentence
gives it. A text names its parameters in an order of its own, and leaves out what its steps don't need: “The introduction of these steps should omit mention of the _forStorage_ argument if it is not relevant”. So each
parameter gets the value with its name, and one that the sentence gives no value for stops the run. -/
def performTheStepsGiven (S : Source) (steps : AlgId) (arguments : Ref) : StoreOp M := fun σ => match S.params steps with
  | none => .stop (.unsupported steps)
  | some params => match params.find? fun one => (M.field σ arguments one.name).isAbsent with
    | some one => .stop (.stuck steps 0 one.name)
    | none => .call steps (params.map fun one => M.field σ arguments one.name) σ ()

/-- The names of the internal slots of an object, as far as one has a value, and of the internal methods that it has for itself: “If _value_ has any internal slot other than” some (HTML §2.7.3). -/
def namesOfWhatAnObjectHas (object : Ref) : StoreOp M := fun σ => made (list ((M.fields σ object).map fun one => .enum one.1)) σ

/-- The letters of an enum, or null for any other value. -/
def nameOfAnEnum : Value M → StoreOp M
  | .enum name => pure (str (M := M) name.bytes)
  | _ => pure .null

/-- The operations by their names and arguments (`spec-data/webidl/2026-09/phrasebook.txt` and `spec-data/dom/2026-12/phrasebook.txt`, `[host]`). `agent` is the Record of the only agent that a page has. -/
def bindings (S : Source) (agent : Ref) (alg : AlgId) (args : List (Value M)) : Option (StoreOp M) :=
  match Nat.beq alg n%"TheNameOfAnEnum", args with
  | true, [value] => some (nameOfAnEnum value)
  | _, _ =>
  match args with
  | [] => called alg [
      (n%"DeclareTheInterfaces", fun σ => match declarations S agent σ with | (_, σ) => .value Host.unused σ ()),
      (n%"TheIDLDeclarations", made (declarations S agent))]
  | [.str name] => called alg [
      (n%"TheInterface", theInterface S agent (M.strUnits name)),
      (n%"TheIDLType", theIDLType S agent (M.strUnits name)),
      (n%"TheAlgorithmsOfAllTexts", theAlgorithmsOfAllTexts S (M.strUnits name))]
  | [.obj a, .obj b] => called alg [
      (n%"WasCreatedBefore", wasCreatedBefore a b)]
  | [.record operation, this, .list values] => called alg [
      (n%"PerformTheMethodSteps", fun σ => runTheMethodSteps S operation this (M.elems σ values) σ)]
  | [.obj O] => called alg [
      (n%"OwnStringKeysInOrder", ownStringKeysInOrder O),
      (n%"NamesOfWhatAnObjectHas", namesOfWhatAnObjectHas O)]
  | [.alg steps, .record arguments] => called alg [
      (n%"PerformTheStepsGiven", performTheStepsGiven S steps arguments)]
  | [.record _] => called alg [
      (n%"StartRecordingTaskTime", pure .null)]
  | _ => none
where
  /-- The one with a name, of some operations. -/
  called (alg : AlgId) : List (Name × StoreOp M) → Option (StoreOp M)
    | [] => none
    | (name, f) :: more => match Nat.beq alg name with
      | true => some f
      | false => called alg more

end Web.Bindings
