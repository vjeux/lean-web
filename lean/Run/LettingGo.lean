import Ecma.Machine.Again
import Ecma.Machine.Run
import Run.Search

/-!
# Runs that let go of what they can't reach

`runLettingGo` is `Machine.run` in pieces. Between two of them it has the model drop what the run can't get to any more (`Ops.forget`), so that a run of a billion steps takes the memory of what it has, and not of all that it
ever made. It is the same run (`runLettingGo_eq`): a store without a cell that nobody can reach is equal to the one before, and what the search for it missed would be computed again. `Run.Turns` does the same for the
agents of the test host.
-/

namespace Run.LettingGo

open Ecma Ecma.Machine

variable {M : Model} {H : HostOps M}

/-- Where a run is between two pieces of it: its configuration, and the choices that are left. -/
structure Between (M : Model) (H : HostOps M) where
  config : Config M H
  left : List H.Choice

/-- How a piece of a run ended. -/
inductive Came (M : Model) where
  | done (v : Value M)
  | stop (why : Stop)
  | outOfSteps
  | needsChoice

/-- What a run gives, as how it ended and where it is then. -/
def cameTo : RunResult M H → Came M × Between M H
  | .done v c cs => (.done v, ⟨c, cs⟩)
  | .stop why c cs => (.stop why, ⟨c, cs⟩)
  | .outOfSteps c cs => (.outOfSteps, ⟨c, cs⟩)
  | .needsChoice c => (.needsChoice, ⟨c, []⟩)

/-- And back. -/
def asResult : Came M → Between M H → RunResult M H
  | .done v, ⟨c, cs⟩ => .done v c cs
  | .stop why, ⟨c, cs⟩ => .stop why c cs
  | .outOfSteps, ⟨c, cs⟩ => .outOfSteps c cs
  | .needsChoice, ⟨c, _⟩ => .needsChoice c

theorem asResult_cameTo (r : RunResult M H) : asResult (cameTo r).1 (cameTo r).2 = r := by cases r <;> rfl

/-- A piece of a run. -/
def onePiece (P : Machine.Program) (size : Nat) : Between M H → Came M × Between M H
  | ⟨c, cs⟩ => cameTo (Machine.run size P H c cs)

/-- The addresses that a run can go on from: those of its algorithms, and of what the host and the runner have. -/
def rootsOfRun (values : H.State → List (Value M)) (held : List (Value M)) (c : Config M H) : Been × List Ref :=
  c.frames.foldl (Frame.addRefsBy look) ((values c.host).foldl (Val.addRefsBy look) (held.foldl (Val.addRefsBy look) ({}, c.agent :: c.context)))

def storeBetween (b : Between M H) : M.Store := b.config.store

def withStoreBetween (b : Between M H) (σ : M.Store) : Between M H := { b with config := { b.config with store := σ } }

theorem withStoreBetween_storeBetween (b : Between M H) : withStoreBetween b (storeBetween b) = b := rfl

/-- The least number of steps between two searches for what a run can reach: about a second of it. A search takes about a step's time for each thing that it looks at, and a page has some hundred thousand from its start. -/
def leastPiece : Nat := 2000000

/-- Let go of what the run can't reach, and how much there was to look at. -/
def letGo (values : H.State → List (Value M)) (held : List (Value M)) (r : Again (Between M H)) : Nat × Again (Between M H) :=
  let activations := r.state.config.frames.length
  let (been, roots) := rootsOfRun values held r.state.config
  match r.forget storeBetween withStoreBetween withStoreBetween_storeBetween counted (fun _ => rfl) look been roots with
  | ((_, stayed), r) => (activations + stayed, r)

/-- spec 011 FR15, spec 002 FR3: letting go of values changes no state. -/
theorem state_letGo (values : H.State → List (Value M)) (held : List (Value M)) (r : Again (Between M H)) : (letGo values held r).2.state = r.state :=
  Again.forget_state (x := r) (withStore := withStoreBetween) (h := withStoreBetween_storeBetween) (hw := fun _ => rfl)

/-- `Machine.run`, which lets go of what it can't reach after every piece, the first one of `size` steps and the later ones by how much there is. `pieces` bounds how many there are. -/
def lettingGo (P : Machine.Program) (values : H.State → List (Value M)) (held : List (Value M)) : (pieces budget size : Nat) → Again (Between M H) → RunResult M H
  | 0, budget, _, r => match r.state with | ⟨c, cs⟩ => Machine.run budget P H c cs
  | pieces + 1, budget, size, r => match Nat.ble budget size with
    | true => match r.state with | ⟨c, cs⟩ => Machine.run budget P H c cs
    | false => match r.run (onePiece P size) with
      | (.outOfSteps, r) => match letGo values held r with
        | (much, r) => lettingGo P values held pieces (budget - size) (max leastPiece (8 * much)) r
      | (came, r) => asResult came r.state

/-- A run of more steps is one of some of them, and then of the others. -/
theorem run_add (P : Machine.Program) (m n : Nat) (c : Config M H) (cs : List H.Choice) :
    Machine.run (m + n) P H c cs = match Machine.run m P H c cs with
      | .outOfSteps c cs => Machine.run n P H c cs
      | r => r := by
  induction m generalizing c cs with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    have first (k : Nat) : Machine.run (k + 1) P H c cs = match Machine.step P H c with
        | .next c' => Machine.run k P H c' cs
        | .needs c k' => match cs with
          | [] => .needsChoice c
          | x :: cs => match k' x with
            | some c' => Machine.run k P H c' cs
            | none => .stop .invalidChoice c cs
        | .done v c' => .done v c' cs
        | .stop why c' => .stop why c' cs := rfl
    rw [Nat.succ_add, first (m + n), first m]
    cases Machine.step P H c with
    | next c' => exact ih c' cs
    | needs c' k => cases cs with
      | nil => rfl
      | cons x cs => cases hx : k x with
        | none => simp only [hx]
        | some c'' => simp only [hx]; exact ih c'' cs
    | done v c' => rfl
    | stop why c' => rfl

/-- spec 011 FR15, spec 002 FR3: a run that lets go of what it can't reach is the run. -/
theorem lettingGo_eq (P : Machine.Program) (values : H.State → List (Value M)) (held : List (Value M)) (pieces budget size : Nat) (r : Again (Between M H)) :
    lettingGo P values held pieces budget size r = Machine.run budget P H r.state.config r.state.left := by
  induction pieces generalizing budget size r with
  | zero => rfl
  | succ pieces ih =>
    unfold lettingGo
    split
    · rfl
    · next hb =>
      have hb : size ≤ budget := Nat.le_of_lt (Nat.lt_of_not_le fun h => by rw [Nat.ble_eq_true_of_le h] at hb; cases hb)
      have whole := run_add P size (budget - size) r.state.config r.state.left
      rw [Nat.add_sub_cancel' hb] at whole
      -- What the piece gives, and the state behind it.
      have came : r.run (onePiece P size) = ((cameTo (Machine.run size P H r.state.config r.state.left)).1, (r.run (onePiece P size)).2) ∧
          (r.run (onePiece P size)).2.state = (cameTo (Machine.run size P H r.state.config r.state.left)).2 := ⟨rfl, rfl⟩
      rw [whole]
      split
      · next r' hr =>
        rw [hr] at came
        have h₁ : (cameTo (Machine.run size P H r.state.config r.state.left)).1 = .outOfSteps := (congrArg Prod.fst came.1).symm
        have h₂ : r'.state = (cameTo (Machine.run size P H r.state.config r.state.left)).2 := came.2
        simp only
        rw [ih, state_letGo, h₂]
        cases hm : Machine.run size P H r.state.config r.state.left with
        | outOfSteps c cs => rfl
        | done v c cs => rw [hm] at h₁; cases h₁
        | stop why c cs => rw [hm] at h₁; cases h₁
        | needsChoice c => rw [hm] at h₁; cases h₁
      · next came' r' hn hr =>
        rw [hr] at came
        have h₁ : came' = (cameTo (Machine.run size P H r.state.config r.state.left)).1 := congrArg Prod.fst came.1
        have h₂ : r'.state = (cameTo (Machine.run size P H r.state.config r.state.left)).2 := came.2
        rw [h₁, h₂, asResult_cameTo]
        cases hm : Machine.run size P H r.state.config r.state.left with
        | outOfSteps c cs => exact (hn (by rw [h₁, hm]; rfl)).elim
        | done v c cs => rfl
        | stop why c cs => rfl
        | needsChoice c => rfl

/-- `Machine.run` with the memory of what it can reach. `values` are those of the host, and `held` those of the runner. -/
def runLettingGo (budget : Nat) (P : Machine.Program) (values : H.State → List (Value M)) (held : List (Value M)) (c : Config M H) (cs : List H.Choice) : RunResult M H :=
  lettingGo P values held budget budget leastPiece (.of ⟨c, cs⟩)

/-- spec 011 FR15, spec 002 FR3: whatever the host and the runner say that they have, it is the run. -/
theorem runLettingGo_eq (budget : Nat) (P : Machine.Program) (values : H.State → List (Value M)) (held : List (Value M)) (c : Config M H) (cs : List H.Choice) :
    runLettingGo budget P values held c cs = Machine.run budget P H c cs := lettingGo_eq P values held budget budget leastPiece _

end Run.LettingGo
