import EcmaEngine.ShortcutCorrect

/-!
# Variables, both ways

The kernel looks for a name in three Environment Records, reads the variable and writes it: with the functions that know the answer, and with the steps of ES2026 alone. Then
come functions that would be simpler and that the steps refute (spec 005 FR13): one that goes past the object of a `with` statement, one that reads a variable before it has a
value, and one that writes a constant.
-/

namespace EcmaEngine.VariableTest

open Ecma Ecma.Machine KernelTest EcmaEngine.ShortcutCorrect

abbrev M : Model := model .v8

/-- `x` and `y` are in the outer Environment Record, `c` is a constant there, and `z` has no value yet. The inner one has `y`, too, and between the two is that of `with (o)`,
where `o` has `x`. The addresses of the three are given, the inner one first, then that of an execution context, whose realm has what errors inherit from. -/
def scopes : M.Store × Ref × Ref × Ref × Ref :=
  let str (u : Utf16) := M.strLit u
  let num (n : Int) : LanguageValue M.toSorts := .num (M.numOf (.int n))
  let (outer, σ) := M.alloc M.empty n%"Declarative Environment Record" [(n%"OuterEnv", .null)]
  let σ := M.setBinding σ outer (str u%"x") (.direct (num 1) true false false)
  let σ := M.setBinding σ outer (str u%"y") (.direct (num 2) true false false)
  let σ := M.setBinding σ outer (str u%"c") (.direct (num 3) false true false)
  let σ := M.setBinding σ outer (str u%"z") (.uninitialized true false false)
  let (o, σ) := M.alloc σ n%"Object" [(n%"Prototype", .null), (n%"Extensible", .bool true)]
  let σ := M.setProp σ o (.str (str u%"x")) (.data (num 4) true true true)
  let (middle, σ) := M.alloc σ n%"Object Environment Record" [(n%"BindingObject", .obj o), (n%"IsWithEnvironment", .bool false), (n%"OuterEnv", .record outer)]
  let (inner, σ) := M.alloc σ n%"Function Environment Record" [(n%"OuterEnv", .record middle)]
  let σ := M.setBinding σ inner (str u%"y") (.direct (num 5) true false false)
  let (intrinsics, σ) := M.alloc σ n%"Record" [(n%"ReferenceError.prototype", .obj o), (n%"TypeError.prototype", .obj o)]
  let (realm, σ) := M.alloc σ n%"Realm Record" [(n%"Intrinsics", .record intrinsics)]
  let (context, σ) := M.alloc σ n%"execution context" [(n%"Realm", .record realm), (n%"LexicalEnvironment", .record inner)]
  (σ, inner, middle, outer, context)

/-- What a call of an algorithm gives in this store, and how many steps it takes. The first instruction of the caller is the call and the second one returns what it returned. -/
def called {α : Type} (P : Machine.Program) (a : AlgId) (args : List (Value M)) (σ : M.Store) (look : Value M → M.Store → α) (steps : Nat := 200) : Option (α × Nat) :=
  match P.def? a with
  | some (.proc _) =>
    let call : Instr := .call args.length (.alg a) ((List.range args.length).map .var)
    let caller : Proc := { id := 1, size := args.length + 1, code := ⟨[⟨1, call⟩, ⟨1, .ret (.var args.length)⟩]⟩ }
    let start : Machine.Config M KernelTest.host := ⟨[.alg 1 0 (initialLocals args (args.length + 1)) 0], [scopes.2.2.2.2], 0, σ, (), 0⟩
    let defs : Notation.NameMap (List (AlgId × Def)) := .node 1 [(1, .proc caller)] .leaf P.defs
    match run steps { P with defs, index := noIndex defs } KernelTest.host start [] with
    | .done v c _ => some (look v c.store, c.steps)
    | _ => none
  | _ => none

/-- The Environment Record that a completion with a Reference Record has. -/
def baseOf (v : Value M) (σ : M.Store) : Option Ref :=
  match v with
  | .completion _ (.record r) _ => match M.field σ r n%"Base" with
    | .record env => some env
    | _ => none
  | _ => none

/-- Where a name is found from the Environment Record `env` on. -/
def found (P : Machine.Program) (env : Ref) (name : Utf16) : Option (Option Ref × Nat) :=
  called P n%"GetIdentifierReference" [.record env, .str (M.strLit name), .bool true] scopes.1 baseOf

/-- A Reference Record to a name of the outer Environment Record, and the store with it. -/
def reference (name : Utf16) : Ref × M.Store := M.alloc scopes.1 n%"Reference Record" (referenceTo scopes.2.2.2.1 (M.strLit name) true)

/-- The type of a completion and the integer that its value is. -/
def numberOf (v : Value M) (_ : M.Store) : Option (Name × Option Int) :=
  match v with
  | .completion t (.num x) _ => some (t, Prim.intOfNum x)
  | .completion t _ _ => some (t, none)
  | _ => none

/-- What `x` is after 7 is written to `name`: the type of the completion, and the integer. -/
def written (P : Machine.Program) (name : Utf16) : Option ((Option Name × Option Int) × Nat) :=
  called P n%"PutValue" [.record (reference name).1, .num (M.numOf (.int 7))] (reference name).2 fun v σ =>
    (match v with | .completion t _ _ => some t | _ => none,
      match M.binding σ scopes.2.2.2.1 (M.strLit name) with | some (.direct ⟨.num x, _⟩ _ _ _) => Prim.intOfNum x | _ => none)

set_option maxRecDepth 100000

/-- spec 011 FR4, FR14: a name is found in the same place in two steps and in many: `y` in the inner Environment Record. From there on `x` is in the object of the `with`
statement, for which there is no answer, so both take the steps. From the outer one on it is there. -/
theorem found_both_ways :
    (found Es2026 scopes.2.1 u%"y" = some (some scopes.2.1, 2) ∧ (found Es2026.plain scopes.2.1 u%"y").map (·.1) = some (some scopes.2.1)) ∧
    (found Es2026 scopes.2.2.2.1 u%"x" = some (some scopes.2.2.2.1, 2) ∧ (found Es2026.plain scopes.2.2.2.1 u%"x").map (·.1) = some (some scopes.2.2.2.1)) ∧
    ((found Es2026.plain scopes.2.2.2.1 u%"x").all fun p => Nat.blt 5 p.2) = true := by decide +kernel

/-- spec 011 FR4, FR14: so is a value, and one that is written. -/
theorem read_and_written_both_ways :
    called Es2026 n%"GetValue" [.record (reference u%"y").1] (reference u%"y").2 numberOf = some (some (n%"normal", some 2), 2) ∧
    (called Es2026.plain n%"GetValue" [.record (reference u%"y").1] (reference u%"y").2 numberOf).map (·.1) = some (some (n%"normal", some 2)) ∧
    written Es2026 u%"y" = some ((some n%"normal", some 7), 2) ∧ (written Es2026.plain u%"y").map (·.1) = some (some n%"normal", some 7) := by decide +kernel

/-! ## Functions that would be wrong -/

/-- The first Environment Record of any kind that has a binding for the name. -/
def anyWithBinding (σ : M.Store) (name : M.Str) : Nat → Value M → Option Ref
  | n + 1, .record r => match M.binding σ r name with
    | some _ => some r
    | none => anyWithBinding σ name n (M.field σ r n%"OuterEnv")
  | _, _ => none

/-- spec 011 FR4, spec 005 FR13: `x` is not found in the outer Environment Record from the inner one on, for the object between them has it. A function that goes on past an
object says that it is. -/
theorem not_past_an_object : (found Es2026.plain scopes.2.1 u%"x").map (·.1) = some (some scopes.2.2.1) ∧
    anyWithBinding scopes.1 (M.strLit u%"x") 9 (.record scopes.2.1) = some scopes.2.2.2.1 ∧ scopes.2.2.1 ≠ scopes.2.2.2.1 := by decide +kernel

/-- spec 011 FR4, spec 005 FR13: a variable without a value throws when it is read, and a constant throws when it is written and stays what it is. So the functions have no answer
there (`variableOf`, `Shortcut.answer`), and the steps run. -/
theorem not_without_a_value_nor_to_a_constant :
    (called Es2026.plain n%"GetValue" [.record (reference u%"z").1] (reference u%"z").2 (fun v _ => (numberOf v scopes.1).map (·.1))).map (·.1) = some (some n%"throw") ∧
    (Shortcut.getValue.answer Es2026 [] 0 [.record (reference u%"z").1] (reference u%"z").2).1.isNone = true ∧
    (written Es2026.plain u%"c").map (·.1) = some (some n%"throw", some 3) ∧
    (Shortcut.putValue.answer Es2026 [] 0 [.record (reference u%"c").1, .num (M.numOf (.int 7))] (reference u%"c").2).1.isNone = true := by decide +kernel

end EcmaEngine.VariableTest
