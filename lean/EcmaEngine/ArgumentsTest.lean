import EcmaEngine.VariableTest

/-!
# The arguments object of a function, both ways

The kernel makes the arguments object of a call of `f(a, b, a)` with some arguments: with the function that knows what is in it, and with the steps of ES2026 alone. Then come functions that
would be simpler and that the steps refute (spec 005 FR13): one that maps every parameter, one that maps the first one of a name, and one that maps parameters without an argument.
-/

namespace EcmaEngine.ArgumentsTest

open Ecma Ecma.Machine KernelTest EcmaEngine.ShortcutCorrect
open EcmaEngine.VariableTest (M called)

/-! ## A call -/

abbrev str (u : Utf16) : M.Str := M.strLit u
abbrev num (n : Int) : LanguageValue M.toSorts := .num (M.numOf (.int n))

/-- The parameters `(a, b, a)`, as a parser has them, and as `(a)` and `()`. The text is `aba`. -/
def name (at_ : Nat) : ParseNode :=
  .node 1 n%"BindingIdentifier.1" 0 false at_ (at_ + 1) [.node 2 n%"Identifier.1" 0 false at_ (at_ + 1) [.node 3 n%"IdentifierName.1" 0 false at_ (at_ + 1)
    [.node 4 n%"IdentifierStart.1" 0 false at_ (at_ + 1) [.node 5 n%"IdentifierStartChar.1" 0 false at_ (at_ + 1) [.term at_ (at_ + 1)] []] []] []] []] []
def parameter (at_ : Nat) : ParseNode :=
  .node 5 n%"FormalParameter.1" 0 false at_ (at_ + 1) [.node 6 n%"BindingElement.1" 0 false at_ (at_ + 1) [.node 7 n%"SingleNameBinding.1" 0 false at_ (at_ + 1) [name at_, .absent] []] []] []
def listTo : Nat → ParseNode
  | 0 => .node 8 n%"FormalParameterList.1" 0 false 0 1 [parameter 0] []
  | i + 1 => .node 9 n%"FormalParameterList.2" 0 false 0 (i + 2) [listTo i, .term 0 0, parameter (i + 1)] []
def three : ParseNode := .node 10 n%"FormalParameters.3" 0 false 0 3 [listTo 2] []
def nothing : ParseNode := .node 10 n%"FormalParameters.1" 0 false 0 0 [] []

/-- What a call needs: a realm with three intrinsic objects, the Agent Record with a Symbol, the source text, an Environment Record, the function and the List of its arguments. -/
structure Call where
  store : M.Store
  context : Ref
  agent : Ref
  func : Ref
  tree : Ref
  env : Ref
  list : Ref

def callWith (values : List (Value M)) : Call :=
  let (op, σ) := M.alloc M.empty n%"Object" [(n%"Prototype", .null), (n%"Extensible", .bool true)]
  let (fp, σ) := M.alloc σ n%"Object" [(n%"Prototype", .obj op), (n%"Extensible", .bool true)]
  let (av, σ) := M.alloc σ n%"Object" [(n%"Prototype", .obj fp), (n%"Extensible", .bool true)]
  let (is, σ) := M.alloc σ n%"Record" [(n%"Object.prototype", .obj op), (n%"Function.prototype", .obj fp), (n%"Array.prototype.values", .obj av)]
  let (realm, σ) := M.alloc σ n%"Realm Record" [(n%"Intrinsics", .record is)]
  let (iterator, σ) := M.alloc σ n%"Symbol" [(n%"Description", .str (str u%"Symbol.iterator"))]
  let (agent, σ) := M.alloc σ n%"Agent Record" [(n%"Symbol.iterator", .sym iterator)]
  let (tree, σ) := M.alloc σ n%"Record" [(n%"Text", .text (str u%"aba"))]
  let (env, σ) := M.alloc σ n%"Function Environment Record" [(n%"OuterEnv", .null)]
  let σ := M.setBinding σ env (str u%"a") (.direct (num 30) true false false)
  let σ := M.setBinding σ env (str u%"b") (.direct (num 20) true false false)
  let (func, σ) := M.alloc σ n%"Object" [(n%"Prototype", .obj fp), (n%"Extensible", .bool true)]
  let (context, σ) := M.alloc σ n%"execution context" [(n%"Realm", .record realm)]
  match Prim.newList values σ with
  | .ok (.list list) σ => ⟨σ, context, agent, func, tree, env, list⟩
  | _ => ⟨σ, context, agent, func, tree, env, 0⟩

/-- What one of these calls gives, and how many steps it takes: `called`, with the context and the Agent Record of this store. -/
def made {α : Type} (P : Machine.Program) (formals : ParseNode) (values : List (Value M)) (look : Call → Value M → M.Store → α) (steps : Nat := 3000) : Option (α × Nat) :=
  let c := callWith values
  let args : List (Value M) := [.obj c.func, .node c.tree formals, .list c.list, .record c.env]
  let caller : Proc := { id := 1, size := 5, code := ⟨[⟨1, .call 4 (.alg n%"CreateMappedArgumentsObject") [.var 0, .var 1, .var 2, .var 3]⟩, ⟨1, .ret (.var 4)⟩]⟩ }
  let start : Machine.Config M KernelTest.host := ⟨[.alg 1 0 (initialLocals args 5) 0], [c.context], c.agent, c.store, (), 0⟩
  let defs : Notation.NameMap (List (AlgId × Def)) := .node 1 [(1, .proc caller)] .leaf P.defs
  match run steps { P with defs, index := noIndex defs } KernelTest.host start [] with
  | .done v e _ => some (look c v e.store, e.steps)
  | _ => none

/-- A property as a program sees it: its key as a text, "@" for a Symbol, the integer or nothing, and the attributes. -/
structure Shown where
  key : List Nat
  value : Option Int
  attributes : Bool × Bool × Bool
deriving DecidableEq

def show_ (σ : M.Store) (o : Ref) (k : Key M.toSorts) : Shown :=
  let key := match k with | .str s => M.strUnits s | .sym _ => [64]
  match M.prop σ o k with
  | some (.data ⟨.num x, _⟩ w e c) => ⟨key, Prim.intOfNum x, w, e, c⟩
  | some (.data _ w e c) => ⟨key, none, w, e, c⟩
  | some (.accessor _ _ e c) => ⟨key, none, false, e, c⟩
  | none => ⟨key, none, false, false, false⟩

/-- The behaviour of a getter or setter: its algorithm, and the name that it has captured. -/
def behaviourOf (σ : M.Store) : Value M → Option (AlgId × List Nat)
  | .obj f => match M.field σ f n%"Behaviour" with
    | .closure a [.str n, .record _] => some (a, M.strUnits n)
    | _ => none
  | _ => none

/-- What there is of an arguments object: its properties, those of its map with the names that their getters and setters have, and whether `callee` is the function and no two of the functions are one. -/
structure Whole where
  own : List Shown
  mapped : List (Shown × Option (AlgId × List Nat) × Option (AlgId × List Nat))
  callee : Bool
  apart : Bool
deriving DecidableEq

def wholeOf (c : Call) (v : Value M) (σ : M.Store) : Option Whole := match v with
  | .obj o => match M.field σ o n%"ParameterMap" with
    | .obj map =>
      let functions := (M.propKeys σ map).flatMap fun k => match M.prop σ map k with | some (.accessor ⟨.obj g, _⟩ ⟨.obj s, _⟩ _ _) => [g, s] | _ => []
      some {
        own := (M.propKeys σ o).map (show_ σ o)
        mapped := (M.propKeys σ map).map fun k => (show_ σ map k, match M.prop σ map k with | some (.accessor g s _ _) => (behaviourOf σ g.val, behaviourOf σ s.val) | _ => (none, none))
        callee := match M.prop σ o (.str (str u%"callee")) with | some (.data ⟨.obj f, _⟩ true false true) => f == c.func | _ => false
        apart := decide functions.Nodup && !(functions.contains o || functions.contains map) && o != map }
    | _ => none
  | _ => none

def units (u : Utf16) : List Nat := u.units
def argument (k : Utf16) (n : Int) : Shown := ⟨units k, some n, true, true, true⟩
def others (count : Int) : List Shown := [⟨units u%"length", some count, true, false, true⟩, ⟨[64], none, true, false, true⟩, ⟨units u%"callee", none, true, false, true⟩]
def pair (k name : Utf16) : Shown × Option (AlgId × List Nat) × Option (AlgId × List Nat) :=
  (⟨units k, none, false, false, true⟩, some (n%"MakeArgGetter#01", units name), some (n%"MakeArgSetter#01", units name))

set_option maxRecDepth 100000

/-- spec 011 FR4, FR14 (§10.4.4.7): the arguments object of `f(1, 2, 3, 4)`, where `f` has the parameters `(a, b, a)`, is made in two steps and in many. The third argument and `a` are the same variable, the second one and `b`,
and the first one and the fourth stand alone. -/
theorem made_both_ways : (made Es2026 three [(num 1).val, (num 2).val, (num 3).val, (num 4).val] wholeOf) =
      some (some ⟨[argument u%"0" 1, argument u%"1" 2, argument u%"2" 3, argument u%"3" 4] ++ others 4, [pair u%"2" u%"a", pair u%"1" u%"b"], true, true⟩, 2) ∧
    (made Es2026.plain three [(num 1).val, (num 2).val, (num 3).val, (num 4).val] wholeOf).map (·.1) = (made Es2026 three [(num 1).val, (num 2).val, (num 3).val, (num 4).val] wholeOf).map (·.1) ∧
    ((made Es2026.plain three [(num 1).val, (num 2).val, (num 3).val, (num 4).val] wholeOf).all fun p => Nat.blt 1000 p.2) = true := by decide +kernel

/-- spec 011 FR4, FR14: with fewer arguments than parameters: of `f(1)` the first `a` is no variable of the object, for the other one has no argument; and of `f()` for a function without parameters nothing is mapped. -/
theorem made_with_fewer : (made Es2026 three [(num 1).val] wholeOf) = some (some ⟨argument u%"0" 1 :: others 1, [], true, true⟩, 2) ∧
    (made Es2026.plain three [(num 1).val] wholeOf).map (·.1) = (made Es2026 three [(num 1).val] wholeOf).map (·.1) ∧
    (made Es2026 nothing [] wholeOf) = some (some ⟨others 0, [], true, true⟩, 2) ∧ (made Es2026.plain nothing [] wholeOf).map (·.1) = (made Es2026 nothing [] wholeOf).map (·.1) := by decide +kernel

/-! ## Functions that would be wrong -/

/-- What stands in the map for a call of `f(a, b, a)`, by the steps alone: the key of each parameter and its name. -/
noncomputable def mappedBySteps (values : List (Value M)) : Option (List (List Nat × List Nat)) :=
  ((made Es2026.plain three values wholeOf).bind (·.1)).map fun w => w.mapped.map fun p => (p.1.key, (p.2.1.map (·.2)).getD [])

/-- One that maps every parameter: then `arguments[0]` would be the variable `a`, which `arguments[2]` is. -/
def everyOne (count : Nat) (names : List Utf16) : List (Nat × Utf16) := (names.zipIdx.map fun p => (p.2, p.1)).filter (·.1 < count) |>.reverse

/-- One that maps the first parameter of each name. -/
def firstOnes (count : Nat) (names : List Utf16) : List (Nat × Utf16) := (everyOne count names).filter fun p => !(names.take p.1).any (· == p.2)

/-- One that maps the last parameter of each name, whether it has got an argument or not. -/
def withoutArguments (_ : Nat) (names : List Utf16) : List (Nat × Utf16) := (everyOne names.length names).filter fun p => !(names.drop (p.1 + 1)).any (· == p.2)

/-- The keys that a function of these says, for `count` arguments. -/
def said (f : Nat → List Utf16 → List (Nat × Utf16)) (count : Nat) : List (List Nat × List Nat) :=
  (f count [u%"a", u%"b", u%"a"]).map fun p => ([0x30 + p.1], units p.2)

/-- spec 011 FR4, spec 005 FR13 (§10.4.4.7, step 19): the steps map the last parameter of each name, and that only when it has an argument. -/
theorem not_every_parameter : mappedBySteps [(num 1).val, (num 2).val, (num 3).val] = some (said (fun count names => (lastOnes (M := M) count 0 (names.map str)).map fun p => (p.1, if M.strIs p.2 (str u%"a") then u%"a" else u%"b")) 3) ∧
    mappedBySteps [(num 1).val, (num 2).val, (num 3).val] ≠ some (said everyOne 3) := by decide +kernel

/-- spec 011 FR4, spec 005 FR13: nor the first one of each name. -/
theorem not_the_first_of_a_name : mappedBySteps [(num 1).val, (num 2).val, (num 3).val] ≠ some (said firstOnes 3) := by decide +kernel

/-- spec 011 FR4, spec 005 FR13: nor one that got no argument. -/
theorem not_without_an_argument : mappedBySteps [(num 1).val] = some [] ∧ said withoutArguments 1 ≠ [] := by decide +kernel

/-- Whether the getter and the setter that `arguments[2]` has in the map are two functions. -/
def areTwo (_ : Call) (v : Value M) (σ : M.Store) : Bool := match v with
  | .obj o => match M.field σ o n%"ParameterMap" with
    | .obj map => match M.prop σ map (.str (str u%"2")) with
      | some (.accessor ⟨.obj g, _⟩ ⟨.obj s, _⟩ _ _) => g != s
      | _ => false
    | _ => false
  | _ => false

/-- spec 011 FR4, spec 005 FR13: a function that took the getter for the setter, too, would make one function in place of two, and the steps make two. -/
theorem not_one_function_for_both : (made Es2026.plain three [(num 1).val, (num 2).val, (num 3).val] areTwo).map (·.1) = some true := by decide +kernel

end EcmaEngine.ArgumentsTest
