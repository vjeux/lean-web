import Ecma.Gen.Es2026.AnnexB.Program
import Ecma.Utf16
import EcmaEngine.Everywhere

/-!
# What the text says of its built-in functions

The kernel looks at every built-in function of ES2026, with Annex B and without: the number of its parameters and its name (§18), what a constructor does
when it is called without `new` (§19 to §28), which value the methods for one kind of values take as *this*, and which parameters are there for
ECMA-402 only.
-/

namespace EcmaEngine.FunctionsTest

open Ecma Ecma.Notation Everywhere

def programs : List Notation.Program := [Ecma.Gen.Es2026.program, Ecma.Gen.Es2026.AnnexB.program]

/-! ## The functions of a realm -/

/-- The function object that a property has, where it is a function: one that is created for it, or an intrinsic object. -/
def functionOf (P : Notation.Program) : PropValue → Option FunctionObject
  | .function f => some f
  | .lit (.intrinsic x) => match P.intrinsics.find? x with
    | some i => match i.kind with
      | .function f => some f
      | _ => none
    | none => none
  | _ => none

/-- Where a function stands in a realm: the key of a property that has it, and whether it is the property's getter or its setter. -/
inductive Place where
  | value (key : PropKey)
  | get (key : PropKey)
  | set (key : PropKey)
deriving DecidableEq

/-- The functions in some properties, with their places. A property that only some profiles have counts, too. -/
def functionsIn (P : Notation.Program) : List PropertyDef → List (Place × FunctionObject)
  | [] => []
  | p :: ps => (of p) ++ functionsIn P ps
where
  of : PropertyDef → List (Place × FunctionObject)
    | .data k v .. => ((functionOf P v).map fun f => (.value k, f)).toList
    | .accessor k g s .. => (((g.bind (functionOf P)).map fun f => (Place.get k, f)).toList) ++ ((s.bind (functionOf P)).map fun f => (Place.set k, f)).toList
    | .only _ _ p => of p

/-- All functions of a realm that a property has, of an intrinsic object or of the global object: with the object, `n%"global"` for that one. -/
def functions (P : Notation.Program) : List (Name × Place × FunctionObject) :=
  (P.intrinsics.toList.flatMap fun (x, i) => (functionsIn P i.properties).map fun f => (x, f)) ++ (functionsIn P P.globals).map fun f => (n%"global", f)

/-- The algorithm of a function. -/
def algOf (P : Notation.Program) (f : FunctionObject) : Option Alg := P.algs.find? f.alg

/-- "Optional parameters and rest parameters are not included in the parameter count." (§18) -/
def required (a : Alg) : Nat := a.params.countP fun p => match p.mode with | .required => true | _ => false

/-- The functions of which the text says a *"length"* that is another one than the number of their required parameters. -/
def withALength : List Name := [n%"%Date%", n%"%Array%", n%"%Int8Array%", n%"%Int16Array%", n%"%Int32Array%", n%"%Uint8Array%", n%"%Uint16Array%",
  n%"%Uint32Array%", n%"%Float16Array%", n%"%Float32Array%", n%"%Float64Array%", n%"%BigInt64Array%", n%"%BigUint64Array%", n%"%Uint8ClampedArray%",
  n%"%Date.UTC%", n%"%JSON.parse%", n%"%JSON.stringify%", n%"%Math.hypot%", n%"%Math.max%", n%"%Math.min%", n%"%Object.assign%", n%"%String.fromCharCode%",
  n%"%String.fromCodePoint%", n%"%Date.prototype.setFullYear%", n%"%Date.prototype.setHours%", n%"%Date.prototype.setMinutes%",
  n%"%Date.prototype.setMonth%", n%"%Date.prototype.setSeconds%", n%"%Date.prototype.setUTCFullYear%", n%"%Date.prototype.setUTCHours%",
  n%"%Date.prototype.setUTCMinutes%", n%"%Date.prototype.setUTCMonth%", n%"%Date.prototype.setUTCSeconds%", n%"%Array.prototype.concat%",
  n%"%Array.prototype.push%", n%"%Array.prototype.unshift%", n%"%Number.prototype.toString%", n%"%String.prototype.concat%"]

/-- spec 010 FR12 (§18): "Every built-in function object, including constructors, has a *"length"* property whose value is a non-negative integral Number. Unless
otherwise specified, this value is the number of required parameters shown in the subclause heading for the function description." It is specified
otherwise for 38 functions. -/
theorem lengths : programs.all (fun P => (functions P).all fun (_, _, f) => match algOf P f with
    | some a => Nat.beq f.length (required a) != withALength.contains a.id
    | none => false) = true := by decide +kernel

/-- A property key as the *"name"* of a function: "[" and the description of a Symbol and "]" (§10.2.9). -/
def nameOf : PropKey → List Nat
  | .string s => s.units
  | .symbol x => 0x5B :: Name.bytes x ++ [0x5D]

/-- "get " and "set ", the prefixes of accessor functions. -/
def nameAt : Place → List Nat
  | .value k => nameOf k
  | .get k => (u%"get ").units ++ nameOf k
  | .set k => (u%"set ").units ++ nameOf k

/-- The properties that have a function with the name of another one: the text says that both are the same function object, or that it is
%Function.prototype%, whose name is the empty String. -/
def aliases : List (Name × PropKey × Utf16) := [(n%"Function", .string u%"prototype", u%""), (n%"Map.prototype", .symbol n%"Symbol.iterator", u%"entries"),
  (n%"Set.prototype", .string u%"keys", u%"values"), (n%"Set.prototype", .symbol n%"Symbol.iterator", u%"values"),
  (n%"Array.prototype", .symbol n%"Symbol.iterator", u%"values"), (n%"TypedArray.prototype", .symbol n%"Symbol.iterator", u%"values"),
  (n%"Date.prototype", .string u%"toGMTString", u%"toUTCString"), (n%"String.prototype", .string u%"trimLeft", u%"trimStart"),
  (n%"String.prototype", .string u%"trimRight", u%"trimEnd")]

/-- spec 010 FR12 (§18): "For functions that are specified as properties of objects, the name value is the property name string used to access the
function. Functions that are specified as get or set accessor functions of built-in properties have *"get"* or *"set"* … passed to the _prefix_
parameter", and that of a Symbol has brackets around it. A *"constructor"* has the name of its own global property, and nine more properties have a
function that is that of another one. -/
theorem names : programs.all (fun P => (functions P).all fun (x, p, f) =>
    f.name.units == nameAt p || p == .value (.string u%"constructor") && f.constructor ||
      aliases.any fun (y, k, n) => Nat.beq x y && p == .value k && f.name == n) = true := by decide +kernel

/-! ## Constructors without `new` -/

/-- The first step of a function that throws when it is called without `new`: "If NewTarget is *undefined*, throw a *TypeError* exception." -/
def throwsWithoutNew (a : Alg) : Bool := match stepsOf a with
  | .if_ _ (.is .newTarget (.lit .undefined)) [.throw_ _ n%"TypeError"] [] :: _ => true
  | _ => false

/-- "If NewTarget is not *undefined*, throw a *TypeError* exception." -/
def throwsWithNew (a : Alg) : Bool := match stepsOf a with
  | .if_ _ (.not (.is .newTarget (.lit .undefined))) [.throw_ _ n%"TypeError"] [] :: _ => true
  | _ => false

/-- Whether something is said of NewTarget. -/
def asksNewTarget : Look Unit := { expr := fun | .newTarget => [()] | _ => [] }

/-- Whether a function does the same with `new` and without it: "If NewTarget is *undefined*, let _newTarget_ be the active function object; else let
_newTarget_ be NewTarget", and no other step asks for NewTarget; or it gives both to CreateDynamicFunction, which begins in that way. -/
def sameWithoutNew (a : Alg) : Bool := match stepsOf a with
  | .if_ _ (.is .newTarget (.lit .undefined)) [.let_ _ x (.prim .activeFunction [])] [.let_ _ y .newTarget] :: rest =>
    Nat.beq x y && (inSteps asksNewTarget rest).isEmpty
  | .let_ _ c (.prim .activeFunction []) :: .if_ _ _ [.set _ _ (.lit (.string _))] [] ::
      .return_ _ (.returnIfAbrupt (.call n%"CreateDynamicFunction" (.var d :: .newTarget :: _))) :: [] => Nat.beq c d
  | _ => false

/-- Those that throw without `new`, each by the name of its function. -/
def onlyWithNew : List Name := [n%"%Proxy%", n%"%Map%", n%"%Set%", n%"%WeakMap%", n%"%WeakSet%", n%"%ArrayBuffer%", n%"%SharedArrayBuffer%", n%"%DataView%",
  n%"%WeakRef%", n%"%FinalizationRegistry%", n%"%Promise%", n%"%Int8Array%", n%"%Int16Array%", n%"%Int32Array%", n%"%Uint8Array%", n%"%Uint16Array%",
  n%"%Uint32Array%", n%"%Float16Array%", n%"%Float32Array%", n%"%Float64Array%", n%"%BigInt64Array%", n%"%BigUint64Array%", n%"%Uint8ClampedArray%"]

/-- Those that do the same. -/
def withOrWithoutNew : List Name := [n%"%Array%", n%"%Function%", n%"%GeneratorFunction%", n%"%AsyncGeneratorFunction%", n%"%AsyncFunction%", n%"%Error%",
  n%"%EvalError%", n%"%RangeError%", n%"%ReferenceError%", n%"%SyntaxError%", n%"%TypeError%", n%"%URIError%", n%"%AggregateError%", n%"%InternalError%"]

/-- The constructors of a program. -/
def constructors (P : Notation.Program) : List Name :=
  P.intrinsics.toList.filterMap fun (_, i) => match i.kind with
    | .function f => if f.constructor then some f.alg else none
    | _ => none

/-- spec 010 FR12 (§23.2.5, §24, §25, §26, §27.2.3, §28.2.1): "is not intended to be called as a function and will throw an exception when called in that
manner": so do 23 constructors, by their first step. "creates and initializes a new Error object when called as a function rather than as a
constructor. Thus the function call `Error(…)` is equivalent to the object creation expression `new Error(…)` with the same arguments": 14 do the
same with `new` and without it, with the `InternalError` that only SpiderMonkey has. Symbol and BigInt throw with it (§20.4.1, §21.2.1). The other eight constructors do something else in each case. -/
theorem constructors_without_new : programs.all (fun P => (constructors P).all fun f => match P.algs.find? f with
    | some a => throwsWithoutNew a == onlyWithNew.contains f && sameWithoutNew a == withOrWithoutNew.contains f &&
      throwsWithNew a == [n%"%Symbol%", n%"%BigInt%"].contains f
    | none => false) = true ∧
    programs.all (fun P => (constructors P).length == 47 && (onlyWithNew ++ withOrWithoutNew).all (constructors P).contains) = true ∧
    [n%"%Object%", n%"%Boolean%", n%"%Number%", n%"%Date%", n%"%String%", n%"%RegExp%", n%"%TypedArray%", n%"%Iterator%"].length +
      onlyWithNew.length + withOrWithoutNew.length + 2 = 47 := by decide +kernel

/-! ## Methods for one kind of values -/

/-- Whether a method begins by asking its *this* value for what it needs: "Let _x_ be ? ThisNumberValue(*this* value)", "Return ? …", or "Perform ?
RequireInternalSlot(_O_, [[DateValue]])" for a slot of it. -/
def isNotGeneric (this : Name) (slot : Option Name) (a : Alg) : Bool := match stepsOf a with
  | .let_ _ _ (.returnIfAbrupt (.call f [.thisValue])) :: _ | .return_ _ (.returnIfAbrupt (.call f [.thisValue])) :: _ => Nat.beq f this
  | .let_ _ x .thisValue :: .perform _ (.returnIfAbrupt (.call f [.var y, .lit (.field s)])) :: _ => Nat.beq f this && Nat.beq x y && slot == some s
  | _ => false

/-- The methods of an object, with their keys. -/
def methodsOf (P : Notation.Program) (x : Name) : List (PropKey × Name) := match P.intrinsics.find? x with
  | some i => (functionsIn P i.properties).filterMap fun
    | (.value k, f) => if f.constructor then none else some (k, f.alg)
    | _ => none
  | none => []

/-- spec 010 FR12 (§21.1.3, §21.2.3, §21.4.4): "the methods of the Number prototype object defined below are not generic and the *this* value passed to them must
be either a Number value or an object that has a [[NumberData]] internal slot", and so for BigInt and Date: each begins by asking for it. For Date
"explicitly defined otherwise" are `toJSON` and `[%Symbol.toPrimitive%]` (§21.4.4.37, §21.4.4.45). -/
theorem methods_that_are_not_generic : programs.all (fun P =>
    let all (x this : Name) (slot : Option Name) (generic : List PropKey) := (methodsOf P x).all fun (k, f) => match P.algs.find? f with
      | some a => isNotGeneric this slot a != generic.contains k
      | none => false
    all n%"Number.prototype" n%"ThisNumberValue" none [] && all n%"BigInt.prototype" n%"ThisBigIntValue" none [] &&
      all n%"Date.prototype" n%"RequireInternalSlot" (some n%"DateValue") [.string u%"toJSON", .symbol n%"Symbol.toPrimitive"]) = true := by decide +kernel

/-- Whether some steps ask RequireObjectCoercible for a value first of all: "Perform ? RequireObjectCoercible(_O_)". -/
def asksForACoercible (value : Expr → Bool) : List Notation.Step → Bool
  | .let_ _ _ (.returnIfAbrupt (.call f [e])) :: _ | .perform _ (.returnIfAbrupt (.call f [e])) :: _ => Nat.beq f n%"RequireObjectCoercible" && value e
  | _ => false

/-- Whether a method takes any *this* value but *undefined* and *null*. TrimString (§22.1.3.32.1) and CreateHTML (§B.2.2.2.1) ask for that in the place of the methods that
hand the value on to them. -/
def isForAnyObject (P : Notation.Program) (a : Alg) : Bool :=
  let isVar (x : Name) : Expr → Bool := fun | .var y => Nat.beq x y | _ => false
  let isThis : Expr → Bool := fun | .thisValue => true | _ => false
  match stepsOf a with
  | .let_ _ x .thisValue :: rest => asksForACoercible (isVar x) rest || match rest with
    | .return_ _ (.returnIfAbrupt (.call f (.var y :: _))) :: _ => Nat.beq x y && match P.algs.find? f with
      | some b => match b.params with
        | p :: _ => asksForACoercible (isVar p.name) (stepsOf b)
        | [] => false
      | none => false
    | _ => false
  | ss => asksForACoercible isThis ss

/-- spec 010 FR12 (§22.1.3): two methods of the String prototype object ask for a String, `toString` and `valueOf`. All the others take any value but *undefined* and
*null*, those too of which no note says so (docs/spec-issues/what-instances-are.md). -/
theorem methods_of_strings : programs.all (fun P => (methodsOf P n%"String.prototype").all fun (k, f) => match P.algs.find? f with
    | some a =>
      let isForStrings := [PropKey.string u%"toString", .string u%"valueOf"].contains k
      isNotGeneric n%"ThisStringValue" none a == isForStrings && isForAnyObject P a != isForStrings
    | none => false) = true := by decide +kernel

/-! ## Parameters for ECMA-402 -/

/-- The aliases in some steps. -/
def aliasesIn : Look Name := { expr := fun
  | .var x => [x]
  | .closure _ _ captured _ => captured
  | _ => [] }

/-- spec 010 FR12 (§20.1.3.5, §21.1.3.4, §21.2.3.2, §21.4.4.38, §22.1.3.12, §23.1.3.32): "The meanings of the optional parameters to this method are defined in the
ECMA-402 specification; implementations that do not include ECMA-402 support must not use those parameter positions for anything else": no step uses
one of these parameters, which the text calls _reserved1_ and _reserved2_. -/
theorem reserved_parameters : programs.all (fun P => P.algs.toList.all fun (_, a) => [n%"reserved1", n%"reserved2"].all fun x =>
      !(found aliasesIn a).contains x) = true ∧
    programs.all (fun P => [n%"%Object.prototype.toLocaleString%", n%"%Number.prototype.toLocaleString%", n%"%BigInt.prototype.toLocaleString%",
      n%"%Date.prototype.toLocaleDateString%", n%"%Date.prototype.toLocaleString%", n%"%Date.prototype.toLocaleTimeString%",
      n%"%String.prototype.localeCompare%", n%"%String.prototype.toLocaleLowerCase%", n%"%String.prototype.toLocaleUpperCase%",
      n%"%Array.prototype.toLocaleString%", n%"%TypedArray.prototype.toLocaleString%"].all fun id => match P.algs.find? id with
        | some a => [n%"reserved1", n%"reserved2"].all (a.params.map (·.name)).contains
        | none => false) = true := by decide +kernel

/-! ## Wrong data -/

/-- An algorithm with these steps. -/
def withSteps (steps : List Step) : Alg := { id := n%"A", clause := n%"test", body := .steps steps }

/-- spec 010 FR12, spec 005 FR13 (§18, §23.2.5, §20.5.1, §21.4.4): what the theorems above look for in the first steps isn't found in others: a RangeError in the place of the
TypeError, the question the other way round, or not at the beginning; one name for _newTarget_ in one branch and another in the other, or a later step that asks
for NewTarget again; and a method that asks for the slot of another object, for another slot, or for nothing. -/
theorem other_steps_are_refused :
    let ask : Cond := .is .newTarget (.lit .undefined)
    let throw (error : Name) : List Step := [.throw_ 2 error]
    let same (x y : Name) (rest : List Step) : Alg :=
      withSteps (.if_ 1 ask [.let_ 2 x (.prim .activeFunction [])] [.let_ 2 y .newTarget] :: rest)
    let get (object slot : Name) : Alg :=
      withSteps [.let_ 1 n%"O" .thisValue, .perform 2 (.returnIfAbrupt (.call n%"RequireInternalSlot" [.var object, .lit (.field slot)]))]
    let isOfDates := isNotGeneric n%"RequireInternalSlot" (some n%"DateValue")
    throwsWithoutNew (withSteps [.if_ 1 ask (throw n%"TypeError") []]) = true ∧ throwsWithoutNew (withSteps [.if_ 1 ask (throw n%"RangeError") []]) = false ∧
      throwsWithoutNew (withSteps [.if_ 1 (.not ask) (throw n%"TypeError") []]) = false ∧
      throwsWithNew (withSteps [.if_ 1 (.not ask) (throw n%"TypeError") []]) = true ∧ throwsWithNew (withSteps [.if_ 1 ask (throw n%"TypeError") []]) = false ∧
      throwsWithoutNew (withSteps [.perform 1 (.lit .null), .if_ 2 ask (throw n%"TypeError") []]) = false ∧
      sameWithoutNew (same n%"newTarget" n%"newTarget" []) = true ∧ sameWithoutNew (same n%"newTarget" n%"other" []) = false ∧
      sameWithoutNew (same n%"newTarget" n%"newTarget" [.return_ 3 .newTarget]) = false ∧
      isOfDates (get n%"O" n%"DateValue") = true ∧ isOfDates (get n%"P" n%"DateValue") = false ∧ isOfDates (get n%"O" n%"MapData") = false ∧
      isOfDates (withSteps [.let_ 1 n%"O" .thisValue]) = false := by decide +kernel

/-- spec 010 FR12, spec 005 FR13 (§18): a parameter that can be left out or takes the rest is not counted, and a name has the prefix of an accessor and the brackets of a Symbol. -/
theorem parameters_and_names :
    required { withSteps [] with params := [{ name := n%"a" }, { name := n%"b", mode := .optional }, { name := n%"c", mode := .rest }] } = 1 ∧
      nameAt (.value (.string u%"size")) = u%"size".units ∧ nameAt (.get (.string u%"size")) = u%"get size".units ∧
      nameAt (.set (.symbol n%"Symbol.toStringTag")) = u%"set [Symbol.toStringTag]".units := by decide +kernel

end EcmaEngine.FunctionsTest
