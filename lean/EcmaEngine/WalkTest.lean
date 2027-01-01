import Ecma.Machine.Walk
import EcmaEngine.KernelProgram
import EcmaEngine.Test

/-!
# Tests of walks in one go

`run_eq` says that `runWalking` is `run` for every program. Here the kernel runs both on small trees and compares the whole configurations, so that
it is seen that walks are found, and how many of a run's configurations they leave out. And ways to walk that are wrong are refuted (spec 005 FR13).
-/

namespace EcmaEngine.WalkTest

open Ecma Ecma.Notation Ecma.Machine EcmaEngine.Test

/-! ## The operations of the standard -/

/-- spec 011 FR5 (§8.5.1, §15.7.8, §15.7.9): the three operations of ES2026 with a default definition that goes over all child nodes
are walks. If the text of one, or what lowering makes of it, is another one some day, this fails, and not only the time that it takes. -/
theorem the_standard's_walks : (walksOf KernelTest.es2026).map (fun p => (p.1, p.2.op)) =
    [(n%"Contains@otherwise", n%"Contains"), (n%"ContainsArguments@otherwise", n%"ContainsArguments"),
      (n%"AllPrivateIdentifiersValid@otherwise", n%"AllPrivateIdentifiersValid")] := by
  decide +kernel

/-! ## Small operations -/

/-- "For each child node _child_ of this Parse Node, do": the default definition of an operation. `stop` is what ends it. -/
def default (id op : Name) (params : List Name) (first : List Notation.Step) (stop : Bool) : Alg :=
  { id, clause := n%"test", params := params.map fun x => { name := x }, body := .steps [
      .forEach 1 n%"child" (.prim .children [.thisNode]) (first ++ [
        .if_ 0x0101 (.isA (var n%"child") (.kind .nonterminalInstance)) [
          .if_ 0x010101 (.is (.sdo op (var n%"child") (params.map var)) (.lit (.bool stop))) [.return_ 0x01010100 (.lit (.bool stop))] []] []]),
      .return_ 2 (.lit (.bool !stop))] }

def rule (id : Name) (params : List Name) (body : List Notation.Step) : SdoCase :=
  { alg := { id, clause := n%"test", params := params.map fun x => { name := x }, body := .steps body } }

/-- Contains, and a rule of its own for the alternative `F.1`, which stands for a function. -/
def has : Sdo where
  id := n%"Has"
  clause := n%"test"
  params := [{ name := n%"symbol" }]
  returns := .boolean
  rules := .ofEntries [(n%"F.1", [rule n%"Has@F.1" [n%"symbol"] [.return_ 1 (.lit (.bool false))]])]
  otherwise := some (default n%"Has@otherwise" n%"Has" [n%"symbol"]
    [.if_ 0x0101 (.pred .isInstanceOf [var n%"child", var n%"symbol"]) [.return_ 0x010100 (.lit (.bool true))] []] true)

/-- ContainsArguments: no parameter. A rule for `N.2` says *true*, and one for `N.3` reaches a limit. -/
def hasTwo : Sdo where
  id := n%"HasTwo"
  clause := n%"test"
  returns := .boolean
  rules := .ofEntries [(n%"N.2", [rule n%"HasTwo@N.2" [] [.return_ 1 (.lit (.bool true))]]),
    (n%"N.3", [rule n%"HasTwo@N.3" [] [.return_ 1 (.prim .replicate [num 0, num 5000000])]])]
  otherwise := some (default n%"HasTwo@otherwise" n%"HasTwo" [] [] true)

/-- AllPrivateIdentifiersValid: a parameter, and *false* ends it. -/
def valid : Sdo where
  id := n%"Valid"
  clause := n%"test"
  params := [{ name := n%"names" }]
  returns := .boolean
  rules := .ofEntries [(n%"N.2", [rule n%"Valid@N.2" [n%"names"] [.return_ 1 (.lit (.bool false))]])]
  otherwise := some (default n%"Valid@otherwise" n%"Valid" [n%"names"] [] false)

/-- A program with these operations, whose main algorithms ask one of them about a tree. -/
def program : Machine.Program :=
  lower { sdos := .ofEntries ([has, hasTwo, valid].map fun o => (o.id, o))
          algs := .ofEntries ([
            alg n%"AskHas" [n%"node", n%"symbol"] [.return_ 1 (.sdo n%"Has" (var n%"node") [var n%"symbol"])],
            alg n%"AskHasTwo" [n%"node"] [.return_ 1 (.sdo n%"HasTwo" (var n%"node") [])],
            alg n%"AskValid" [n%"node"] [.return_ 1 (.sdo n%"Valid" (var n%"node") [num 7])]].map fun a => (a.id, a)) }
    { parse := fun goal _ _ _ => .error (.unsupported goal) }

/-! ## Trees -/

def leaf (at_ : Nat) : ParseNode := .term at_ (at_ + 1)
def tree (alt : Name) (kids : List ParseNode) : ParseNode := .node 0 alt 0 false 0 0 kids []

/-- `depth` nodes in one another, each with a terminal, an optional symbol that is not there and one more node beside the next one. -/
def nested (inner : ParseNode) : (depth : Nat) → ParseNode
  | 0 => inner
  | n + 1 => tree n%"N.1" [leaf 0, .absent, nested inner n, tree n%"M.1" [leaf 1]]

/-- The trees that are asked about: nothing in them is what is looked for, or it is deep inside, or in a function, or the last child. -/
def trees : List ParseNode :=
  [tree n%"N.1" [], nested (tree n%"M.1" []) 4, nested (tree n%"S.1" [leaf 3]) 4, nested (tree n%"F.1" [tree n%"S.1" []]) 3,
    nested (tree n%"N.2" []) 3, nested (tree n%"N.3" []) 2, tree n%"N.1" [tree n%"F.1" [], tree n%"N.1" [tree n%"S.1" [], tree n%"N.2" []]]]

/-- What the algorithms are asked: a nonterminal, the text of a terminal, and a value that is no symbol, about which the question has no
meaning, so the run stops at the first child. -/
def questions : List (Name × ParseNode × List (Value (model .v8))) :=
  trees.flatMap fun t => [(n%"AskHas", t, [.enum n%"S"]), (n%"AskHas", t, [.text ((model .v8).strLit u%"d")]), (n%"AskHas", t, [.bool true]),
    (n%"AskHasTwo", t, []), (n%"AskValid", t, [])]

/-- The store with a source text for the trees. -/
def source : Ref × (model .v8).Store :=
  (model .v8).alloc (model .v8).empty n%"Source Text" [(n%"Text", .text ((model .v8).strLit u%"abcd"))]

/-- Where the run for a question begins. -/
def begin_ (q : Name × ParseNode × List (Value (model .v8))) : Option (Config (model .v8) (host .v8)) :=
  match start program (host .v8) q.1 (.node source.1 q.2.1 :: q.2.2) (0 : Nat) with
  | .ok c => some { c with store := source.2 }
  | .error _ => none

/-! ## The same run -/

/-- How a run ended, with its configuration. -/
def seen : RunResult (model .v8) (host .v8) → Option (Stop ⊕ Value (model .v8)) × Config (model .v8) (host .v8)
  | .done v c _ => (some (.inr v), c)
  | .stop why c _ => (some (.inl why), c)
  | .needsChoice c => (none, c)
  | .outOfSteps c _ => (none, c)

/-- Whether two ways to run a program come to the same configuration for all questions, with these budgets. -/
def agree (budgets : List Nat) : Bool :=
  questions.all fun q => match begin_ q with
    | none => false
    | some c => budgets.all fun n =>
      let (a, c₁) := seen (run n program (host .v8) c [])
      let (b, c₂) := seen (runWalking n program (host .v8) c [])
      a.isSome == b.isSome && decide (c₁ = c₂)

set_option maxRecDepth 100000 in
/-- spec 011 FR5, FR14, spec 001 FR1: what `run_eq` says, seen by the kernel on 35 runs with seven budgets each: they come to the same configuration, down to
the locals of every activation, with enough steps and where the budget ends in the middle of a walk. -/
theorem walks_are_the_same_runs : questions.length = 35 ∧ agree [1000, 100, 61, 33, 17, 8, 3] = true := by decide +kernel

/-- How many configurations `runWalking` goes through, where `run` goes through one for each step. -/
def visited : (fuel : Nat) → (ws : List (AlgId × Walk)) → Config (model .v8) (host .v8) → Nat × Nat
  | 0, _, c => (0, c.steps)
  | fuel + 1, ws, c => match walked ws 1000 c.store c.frames with
    | some (frames, k + 1) => match visited fuel ws { c with frames, steps := c.steps + (k + 1) } with
      | (n, steps) => (n + 1, steps)
    | _ => match step program (host .v8) c with
      | .next c' => match visited fuel ws c' with
        | (n, steps) => (n + 1, steps)
      | _ => (1, c.steps + 1)

/-- spec 011 FR5: a run of 525 steps that goes over 41 nodes comes to four configurations: the call, all of the walk, and the two returns. -/
theorem walks_are_one_step : (begin_ (n%"AskHas", nested (tree n%"M.1" []) 20, [.enum n%"S"])).map (visited 1000 (walksOf program)) =
    some (4, 525) := by
  decide +kernel

/-! ## Deep trees

A walk goes a thousand levels down at once. What is below is only counted, when nothing in it stops the walk; and otherwise it goes on from there. -/

/-- A chain of 2,300 nodes around one that no rule is for, one with a rule of its own, and one that is looked for. -/
def deep : List ParseNode := [tree n%"M.1" [], tree n%"F.1" [tree n%"S.1" []], tree n%"S.1" [leaf 3]].map fun inner => nested inner 2300

/-- spec 011 FR19, FR5: both ways to run come to the same configuration for a question about these trees, with enough steps and where the budget ends above, in and below what is only counted. -/
def deep_trees_are_counted : Bool :=
  deep.all fun t => match begin_ (n%"AskHas", t, [.enum n%"S"]) with
    | none => false
    | some c => [100000, 30000, 20000, 9000].all fun n =>
      let (a, c₁) := seen (run n program (host .v8) c [])
      let (b, c₂) := seen (runKeeping n 0 program (host .v8) [] c []).1
      -- and a walk that goes on past the end of the budget says by how much
      let (r, _, more) := runKeeping n 50000 program (host .v8) [] c []
      let (d, c₃) := seen r
      let (e, c₄) := seen (run (n + more) program (host .v8) c [])
      a.isSome == b.isSome && decide (c₁ = c₂) && d.isSome == e.isSome && decide (c₃ = c₄)

#guard deep_trees_are_counted

/-! ## What is refused -/

/-- A way to walk: from the frames of a configuration, the frames that it goes on with, and the number of steps. -/
abbrev Way := (P : Machine.Program) → (limit : Nat) → (model .v8).Store → List (Frame (model .v8).toSorts) →
  Option (List (Frame (model .v8).toSorts) × Nat)

/-- What it has to be: the frames are those that the machine comes to in as many steps, and nothing else changes. -/
def TakesSteps (f : Way) : Prop := ∀ P limit σ fs fs' k, f P limit σ fs = some (fs', k) → Goes P (host .v8) σ k fs fs'

/-- spec 011 FR5, spec 001 FR1, spec 002 FR3: the walks that compiled code takes are steps of the machine. -/
theorem walks_take_steps : TakesSteps fun P limit σ fs => walked (walksOf P) limit σ fs :=
  fun _ _ _ _ _ _ h => walked_spec (fun _ _ => walksOf_spec) h

/-- One that also goes into the nodes with a rule of their own: into the functions that Contains leaves out. -/
def intoFunctions : Way := fun P limit σ fs => walked ((walksOf P).map fun (a, w) => (a, { w with table := { w.table with rules := .leaf } })) limit σ fs

/-- One that counts a step for each child that is not there. -/
def countsAbsent : Way := fun P limit σ fs => (walked (walksOf P) limit σ fs).map fun (fs, k) => (fs, k + 1)

/-- One that says of each child that it isn't what is looked for. -/
def neverFinds : Way := fun P limit σ fs => walked ((walksOf P).map fun (a, w) => (a, { w with sym := false })) limit σ fs

/-- Whether a way to walk is right for a question: the machine comes to the same configuration with as many steps. -/
def isRight (f : Way) (q : Name × ParseNode × List (Value (model .v8))) : Bool :=
  match begin_ q with
  | none => true
  | some c => match step program (host .v8) c with
    | .next c => match f program 1000 c.store c.frames with
      | none => true
      | some (fs, k) => decide ((seen (run k program (host .v8) c [])).2 = { c with frames := fs, steps := c.steps + k })
    | _ => true

theorem not_takesSteps_of {f : Way} (q : Name × ParseNode × List (Value (model .v8))) (h : isRight f q = false) : ¬ TakesSteps f := by
  intro hf
  unfold isRight at h
  split at h
  · cases h
  · split at h
    · next c _ =>
      split at h
      · cases h
      · next fs k hk =>
        have := hf _ _ _ _ _ _ hk c.context c.agent c.host c.steps 0 []
        rw [Nat.add_zero] at this
        rw [this] at h
        simp [seen, run] at h
    · cases h

/-- spec 005 FR13, spec 011 FR5: `TakesSteps` refuses to go into functions, a wrong number of steps, and to miss what is looked for. -/
theorem not_takesSteps : ¬ TakesSteps intoFunctions ∧ ¬ TakesSteps countsAbsent ∧ ¬ TakesSteps neverFinds := by
  refine ⟨not_takesSteps_of (n%"AskHas", tree n%"N.1" [tree n%"F.1" [tree n%"M.1" []]], [.enum n%"S"]) ?_,
    not_takesSteps_of (n%"AskHas", tree n%"N.1" [.absent, tree n%"M.1" []], [.enum n%"S"]) ?_,
    not_takesSteps_of (n%"AskHas", tree n%"N.1" [tree n%"S.1" []], [.enum n%"S"]) ?_⟩ <;> decide +kernel

end EcmaEngine.WalkTest
