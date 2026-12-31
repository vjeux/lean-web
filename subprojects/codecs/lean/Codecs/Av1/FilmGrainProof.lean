import Codecs.Av1.Decode
import Codecs.Gen.Av1.S4_7
import Codecs.Gen.Av1.S7_4
import Codecs.Gen.Av1.S7_18

/-!
# AV1 Film Grain Display-Only Proof

Formal proof of spec 068 FR20 (`Codecs.film_grain_display_only`) over the actual
`Codecs.Notation` semantics and `Codecs.Av1` AST (`Codecs.Av1.routines`,
`Codecs.Av1.extended`, `Codecs.Av1.process_7_18_1`, `Codecs.Av1.process_7_4`,
and `Codecs.Av1.process_7_18_3_1` with its complete call closure):

1. **Notation-level state equivalence & expression congruence (`StateEqExcept`)**:
   Two `Notation.State` values agree on `signal`, `value`, `array`, `numbers`, `arrays`,
   `input`, `position`, `why`, and every shared number/array outside `(gNum, gArr)`.
   The displayed output buffer `shown` is unconstrained.
2. **Notation-level write confinement (`cmdWritesOnly_preserves_except`,
   `runs_preserves_except`, `film_grain_call_eq_except`)**:
   Any `Cmd` / `runs` whose shared writes stay inside `(gNum, gArr)`, whose shared
   reference arguments stay inside `gArr`, and which executes no `readBit`, `advance`,
   `show`, `stop`, `require`, or `limit` preserves all shared state outside `(gNum, gArr)`,
   `input`, and `position`. Calling a `Without_Grain`-guarded synthesis function with
   `Without_Grain = 0` vs `Without_Grain = 1` preserves `StateEqExceptWg` (when the
   grain-enabled call does not hit a runtime limit).
3. **Notation-level full-decoder bisimulation (`cmdSafe_sim`, `runs_sim_except`)**:
   Any program whose grain closure passes `cmdWritesOnly` and whose non-grain bodies pass
   `cmdSafe` preserves `StateEqExceptWg` (all non-grain shared state, `input`, `position`,
   `signal`, `why`, and `Without_Grain`) across arbitrary calls, branches, loops, and `.show`
   commands.
4. **Concrete AV1 AST verification (kernel-checked on `Codecs.Av1.routines` and
   `Codecs.Av1.extended`, no `native_decide`)**:
   - All 9 film grain routines (`S7_18.lean`) and their 3 pure helpers (`S4_7.lean`:
     `Round2`, `Clip3`, `Clip1`) write only to locals/parameters or
     `av1AllGrainWritten := av1GrainOnlyVars ++ av1OutVars ++ ["v"]`, perform no
     `read`/`require`/`forget`/`read_bit`/`advance`/`limit`/`show`, and call only
     functions inside that closure (plus `Min`/`Max`).
   - `av1AllGrainWritten` is disjoint from all 21 AV1 reference-frame variables
     (`FrameStore`, `LrFrame`, `Ref*`, `Saved*`) and from `"Without_Grain"`.
   - `process_7_18_1` (§7.18.1, output process) prepares `OutY`/`OutU`/`OutV`, conditionally invokes
     `process_7_18_3_1` with 4 value args and 0 outputs, then calls `show`.
   - `process_7_4` (§7.4, decode frame wrapup) invokes `process_7_20` before
     `process_7_18_1`, and after `process_7_18_1` only executes `forget RefFrames`.
   - Across all 405 routines in `Codecs.Av1.routines`, no non-grain routine reads or writes
     any variable in `av1GrainOnlyVars` or `"Without_Grain"`, only
     `process_7_18_2` writes `OutY`/`OutU`/`OutV` and only
     `process_7_18_1` calls `process_7_18_3_1`, and every routine whose `"v"`
     resolves to the shared slot `"v"` writes `"v"` before reading it on every path.
   - `Codecs.Av1.extended` adds `"Without_Grain"` (initialized to `0`, absent from
     `Codecs.Av1.program.shared`), prepends `[.branch (.name "Without_Grain") (.give none) .skip]`
     to `"process_7_18_3_1"`, and touches no grain variable anywhere else.

> **Generator finding documented formally**: In `Codecs/Gen/Av1/Program.lean`, the loop
> temporary `"v"` is placed in `shared` instead of `locals` for
> `process_7_18_3_4` (`S7_18.lean:271`) and 9 non-grain routines
> (`ns`, `NS`, `decode_unsigned_subexp_with_ref`, `read_lr_unit`,
> `decode_unsigned_subexp_with_ref_bool`, `predict_chroma_from_luma_process`,
> `self_guided_filter_process`, `box_filter_process`, `wiener_filter_process`).
> Hence raw `Notation.State.sharedNumbers` can differ at `"v"` after film grain synthesis,
> alongside the grain-only scratch state, `OutY`/`OutU`/`OutV`, and `Without_Grain`.
> By `av1_all_routines_v_write_before_read`, `"v"` is always written before being read
> in all 405 routines, so it cannot affect any reference frame or subsequent frame decode.
-/

namespace Codecs.FilmGrainProof

open Codecs.Notation

/-! ## Section 1: State Equivalence & Expression Congruence -/

/-- Two `Notation.State` values agree on all non-display, non-grain state:
control flow (`signal`, `why`), return registers (`value`, `array`), local frames
(`numbers`, `arrays`), bitstream cursor (`input`, `position`), and every shared
number/array outside `(gNum, gArr)`. The displayed output buffer `shown` is excluded. -/
structure StateEqExcept (gNum gArr : Nat → Bool) (s₁ s₂ : State) : Prop where
  signal : s₁.signal = s₂.signal
  value : s₁.value = s₂.value
  array : s₁.array = s₂.array
  numbers : s₁.numbers = s₂.numbers
  arrays : s₁.arrays = s₂.arrays
  sharedNumbers_size : s₁.sharedNumbers.size = s₂.sharedNumbers.size
  sharedNumbers_eq : ∀ i, gNum i = false → s₁.sharedNumbers[i]? = s₂.sharedNumbers[i]?
  sharedArrays_size : s₁.sharedArrays.size = s₂.sharedArrays.size
  sharedArrays_eq : ∀ i, gArr i = false → s₁.sharedArrays[i]? = s₂.sharedArrays[i]?
  input : s₁.input = s₂.input
  position : s₁.position = s₂.position
  why : s₁.why = s₂.why

theorem StateEqExcept.refl {gNum gArr : Nat → Bool} (s : State) :
    StateEqExcept gNum gArr s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl⟩

theorem StateEqExcept.symm {gNum gArr : Nat → Bool} {s₁ s₂ : State}
    (h : StateEqExcept gNum gArr s₁ s₂) : StateEqExcept gNum gArr s₂ s₁ :=
  ⟨h.signal.symm, h.value.symm, h.array.symm, h.numbers.symm, h.arrays.symm,
   h.sharedNumbers_size.symm, fun i hi => (h.sharedNumbers_eq i hi).symm,
   h.sharedArrays_size.symm, fun i hi => (h.sharedArrays_eq i hi).symm,
   h.input.symm, h.position.symm, h.why.symm⟩

theorem StateEqExcept.trans {gNum gArr : Nat → Bool} {s₁ s₂ s₃ : State}
    (h₁₂ : StateEqExcept gNum gArr s₁ s₂) (h₂₃ : StateEqExcept gNum gArr s₂ s₃) :
    StateEqExcept gNum gArr s₁ s₃ :=
  ⟨h₁₂.signal.trans h₂₃.signal, h₁₂.value.trans h₂₃.value, h₁₂.array.trans h₂₃.array,
   h₁₂.numbers.trans h₂₃.numbers, h₁₂.arrays.trans h₂₃.arrays,
   h₁₂.sharedNumbers_size.trans h₂₃.sharedNumbers_size,
   fun i hi => (h₁₂.sharedNumbers_eq i hi).trans (h₂₃.sharedNumbers_eq i hi),
   h₁₂.sharedArrays_size.trans h₂₃.sharedArrays_size,
   fun i hi => (h₁₂.sharedArrays_eq i hi).trans (h₂₃.sharedArrays_eq i hi),
   h₁₂.input.trans h₂₃.input, h₁₂.position.trans h₂₃.position, h₁₂.why.trans h₂₃.why⟩

/-- Extend a shared-slot predicate with one extra slot (used for `Without_Grain`). -/
def orSlot (slot : Nat) (p : Nat → Bool) (i : Nat) : Bool := (i == slot) || p i

/-- Relational invariant with the `Without_Grain` flag pinned to `0` (with grain) and
`1` (without grain). -/
structure StateEqExceptWg (wg : Nat) (gNum gArr : Nat → Bool) (s₁ s₂ : State) : Prop where
  eq : StateEqExcept (orSlot wg gNum) gArr s₁ s₂
  wg₁ : s₁.sharedNumbers[wg]? = some 0
  wg₂ : s₂.sharedNumbers[wg]? = some 1

/-- Shared-only projection: ignores local frame registers, control flow, return registers,
and `shown`. Preserved across `framed` calls to write-confined functions. -/
structure SharedEqExcept (gNum gArr : Nat → Bool) (s₁ s₂ : State) : Prop where
  sharedNumbers_size : s₁.sharedNumbers.size = s₂.sharedNumbers.size
  sharedNumbers_eq : ∀ i, gNum i = false → s₁.sharedNumbers[i]? = s₂.sharedNumbers[i]?
  sharedArrays_size : s₁.sharedArrays.size = s₂.sharedArrays.size
  sharedArrays_eq : ∀ i, gArr i = false → s₁.sharedArrays[i]? = s₂.sharedArrays[i]?
  input : s₁.input = s₂.input
  position : s₁.position = s₂.position
  why : s₁.why = s₂.why

theorem SharedEqExcept.refl {gNum gArr : Nat → Bool} (s : State) :
    SharedEqExcept gNum gArr s s :=
  ⟨rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl⟩

theorem SharedEqExcept.trans {gNum gArr : Nat → Bool} {s₁ s₂ s₃ : State}
    (h₁₂ : SharedEqExcept gNum gArr s₁ s₂) (h₂₃ : SharedEqExcept gNum gArr s₂ s₃) :
    SharedEqExcept gNum gArr s₁ s₃ :=
  ⟨h₁₂.sharedNumbers_size.trans h₂₃.sharedNumbers_size,
   fun i hi => (h₁₂.sharedNumbers_eq i hi).trans (h₂₃.sharedNumbers_eq i hi),
   h₁₂.sharedArrays_size.trans h₂₃.sharedArrays_size,
   fun i hi => (h₁₂.sharedArrays_eq i hi).trans (h₂₃.sharedArrays_eq i hi),
   h₁₂.input.trans h₂₃.input, h₁₂.position.trans h₂₃.position, h₁₂.why.trans h₂₃.why⟩

theorem StateEqExcept.toShared {gNum gArr : Nat → Bool} {s₁ s₂ : State}
    (h : StateEqExcept gNum gArr s₁ s₂) : SharedEqExcept gNum gArr s₁ s₂ :=
  ⟨h.sharedNumbers_size, h.sharedNumbers_eq, h.sharedArrays_size, h.sharedArrays_eq,
   h.input, h.position, h.why⟩

private theorem sharedNum_getElem_eq {gNum gArr : Nat → Bool} {s₁ s₂ : State}
    (h : StateEqExcept gNum gArr s₁ s₂) {x : Nat} (hx : gNum x = false) :
    (if _ : x < s₁.sharedNumbers.size then s₁.sharedNumbers[x] else nothing) =
    (if _ : x < s₂.sharedNumbers.size then s₂.sharedNumbers[x] else nothing) := by
  have hq := h.sharedNumbers_eq x hx
  have hs := h.sharedNumbers_size
  by_cases h₁ : x < s₁.sharedNumbers.size
  · have h₂ : x < s₂.sharedNumbers.size := by omega
    rw [dite_eq_left h₁, dite_eq_left h₂]
    simp only [Array.getElem?_eq_getElem h₁, Array.getElem?_eq_getElem h₂] at hq
    exact Option.some.inj hq
  · have h₂ : ¬ x < s₂.sharedNumbers.size := by omega
    rw [dite_eq_right h₁, dite_eq_right h₂]

private theorem sharedArr_getElem_eq {gNum gArr : Nat → Bool} {s₁ s₂ : State}
    (h : StateEqExcept gNum gArr s₁ s₂) {x : Nat} (hx : gArr x = false) :
    (if _ : x < s₁.sharedArrays.size then s₁.sharedArrays[x] else .empty) =
    (if _ : x < s₂.sharedArrays.size then s₂.sharedArrays[x] else .empty) := by
  have hq := h.sharedArrays_eq x hx
  have hs := h.sharedArrays_size
  by_cases h₁ : x < s₁.sharedArrays.size
  · have h₂ : x < s₂.sharedArrays.size := by omega
    rw [dite_eq_left h₁, dite_eq_left h₂]
    simp only [Array.getElem?_eq_getElem h₁, Array.getElem?_eq_getElem h₂] at hq
    exact Option.some.inj hq
  · have h₂ : ¬ x < s₂.sharedArrays.size := by omega
    rw [dite_eq_right h₁, dite_eq_right h₂]

private theorem array_set!_size {α : Type} (a : Array α) (x : Nat) (v : α) :
    (a.set! x v).size = a.size := by
  simp [Array.set!, Array.size_setIfInBounds]

private theorem array_set!_getElem?_ne {α : Type} (a : Array α) (x i : Nat) (v : α)
    (hne : i ≠ x) : (a.set! x v)[i]? = a[i]? := by
  unfold Array.set!
  by_cases hx : x < a.size
  · rw [show a.setIfInBounds x v = a.set x v hx by simp [Array.setIfInBounds, hx]]
    exact Array.getElem?_set_ne hx hne.symm
  · simp [Array.setIfInBounds, hx]

private theorem array_set!_getElem?_self_of_lt {α : Type} (a : Array α) (x : Nat) (v : α)
    (hx : x < a.size) : (a.set! x v)[x]? = some v := by
  simp [Array.set!, Array.setIfInBounds, hx]

private theorem array_set!_getElem?_self_of_ge {α : Type} (a : Array α) (x : Nat) (v : α)
    (hx : ¬ x < a.size) : (a.set! x v)[x]? = none := by
  simp [Array.set!, Array.setIfInBounds, hx]

private theorem set_sharedNumber_preserves_except {gNum gArr : Nat → Bool} (s : State)
    {x : Nat} (hx : gNum x = true) (v : Int) :
    StateEqExcept gNum gArr s { s with sharedNumbers := s.sharedNumbers.set! x v } :=
  ⟨rfl, rfl, rfl, rfl, rfl,
   (array_set!_size _ _ _).symm,
   fun i hi => (array_set!_getElem?_ne _ _ _ _ (by intro heq; subst heq; simp [hx] at hi)).symm,
   rfl, fun _ _ => rfl, rfl, rfl, rfl⟩

private theorem modify_sharedArray_preserves_except {gNum gArr : Nat → Bool} (s : State)
    {x : Nat} (hx : gArr x = true) (f : Arr → Arr) :
    StateEqExcept gNum gArr s { s with sharedArrays := s.sharedArrays.modify x f } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl,
   (Array.size_modify ..).symm,
   fun i hi => by
     rw [Array.getElem?_modify, ite_eq_right (by intro heq; subst heq; simp [hx] at hi)],
   rfl, rfl, rfl⟩

private theorem set_sharedNumber_eq_except {gNum gArr : Nat → Bool} {s₁ s₂ : State}
    (h : StateEqExcept gNum gArr s₁ s₂) (x : Nat) (v : Int) :
    StateEqExcept gNum gArr
      { s₁ with sharedNumbers := s₁.sharedNumbers.set! x v }
      { s₂ with sharedNumbers := s₂.sharedNumbers.set! x v } where
  signal := h.signal
  value := h.value
  array := h.array
  numbers := h.numbers
  arrays := h.arrays
  sharedNumbers_size := by simp [h.sharedNumbers_size]
  sharedNumbers_eq i hi := by
    by_cases heq : i = x
    · subst heq
      by_cases hlt₁ : i < s₁.sharedNumbers.size
      · have hlt₂ : i < s₂.sharedNumbers.size := by rw [← h.sharedNumbers_size]; exact hlt₁
        rw [array_set!_getElem?_self_of_lt _ _ _ hlt₁, array_set!_getElem?_self_of_lt _ _ _ hlt₂]
      · have hlt₂ : ¬ i < s₂.sharedNumbers.size := by rw [← h.sharedNumbers_size]; exact hlt₁
        rw [array_set!_getElem?_self_of_ge _ _ _ hlt₁, array_set!_getElem?_self_of_ge _ _ _ hlt₂]
    · rw [array_set!_getElem?_ne _ _ _ _ heq, array_set!_getElem?_ne _ _ _ _ heq]
      exact h.sharedNumbers_eq i hi
  sharedArrays_size := h.sharedArrays_size
  sharedArrays_eq := h.sharedArrays_eq
  input := h.input
  position := h.position
  why := h.why

private theorem set_sharedNumber_eq_wg {wg : Nat} {gNum gArr : Nat → Bool} {s₁ s₂ : State}
    (h : StateEqExceptWg wg gNum gArr s₁ s₂) {x : Nat} (hx : orSlot wg gNum x = false) (v : Int) :
    StateEqExceptWg wg gNum gArr
      { s₁ with sharedNumbers := s₁.sharedNumbers.set! x v }
      { s₂ with sharedNumbers := s₂.sharedNumbers.set! x v } := by
  have hne : wg ≠ x := by intro heq; subst heq; simp [orSlot] at hx
  refine ⟨set_sharedNumber_eq_except h.eq x v, ?_, ?_⟩
  · rw [array_set!_getElem?_ne _ _ _ _ hne]; exact h.wg₁
  · rw [array_set!_getElem?_ne _ _ _ _ hne]; exact h.wg₂

private theorem modify_sharedArray_eq_except {gNum gArr : Nat → Bool} {s₁ s₂ : State}
    (h : StateEqExcept gNum gArr s₁ s₂) (x : Nat) (f : Arr → Arr) :
    StateEqExcept gNum gArr
      { s₁ with sharedArrays := s₁.sharedArrays.modify x f }
      { s₂ with sharedArrays := s₂.sharedArrays.modify x f } where
  signal := h.signal
  value := h.value
  array := h.array
  numbers := h.numbers
  arrays := h.arrays
  sharedNumbers_size := h.sharedNumbers_size
  sharedNumbers_eq := h.sharedNumbers_eq
  sharedArrays_size := by simp [Array.size_modify, h.sharedArrays_size]
  sharedArrays_eq i hi := by
    by_cases heq : i = x
    · subst heq
      rw [Array.getElem?_modify, Array.getElem?_modify, ite_eq_left rfl, ite_eq_left rfl, h.sharedArrays_eq i hi]
    · rw [Array.getElem?_modify, Array.getElem?_modify, ite_eq_right (Ne.symm heq), ite_eq_right (Ne.symm heq)]
      exact h.sharedArrays_eq i hi
  input := h.input
  position := h.position
  why := h.why

private theorem change_eq_wg {wg : Nat} {gNum gArr : Nat → Bool} {s₁ s₂ : State}
    (h : StateEqExceptWg wg gNum gArr s₁ s₂) (home : Home) (f : Arr → Arr) :
    StateEqExceptWg wg gNum gArr (s₁.change home f) (s₂.change home f) := by
  cases home with
  | own x =>
    exact ⟨⟨h.eq.signal, h.eq.value, h.eq.array, h.eq.numbers,
            congrArg (·.modify x f) h.eq.arrays,
            h.eq.sharedNumbers_size, h.eq.sharedNumbers_eq,
            h.eq.sharedArrays_size, h.eq.sharedArrays_eq, h.eq.input, h.eq.position, h.eq.why⟩,
           h.wg₁, h.wg₂⟩
  | shared x => exact ⟨modify_sharedArray_eq_except h.eq x f, h.wg₁, h.wg₂⟩

private theorem set_localNumber_eq_wg {wg : Nat} {gNum gArr : Nat → Bool} {s₁ s₂ : State}
    (h : StateEqExceptWg wg gNum gArr s₁ s₂) (x : Nat) (v : Int) :
    StateEqExceptWg wg gNum gArr
      { s₁ with numbers := s₁.numbers.set! x v }
      { s₂ with numbers := s₂.numbers.set! x v } :=
  ⟨⟨h.eq.signal, h.eq.value, h.eq.array, by rw [h.eq.numbers], h.eq.arrays,
    h.eq.sharedNumbers_size, h.eq.sharedNumbers_eq, h.eq.sharedArrays_size, h.eq.sharedArrays_eq,
    h.eq.input, h.eq.position, h.eq.why⟩, h.wg₁, h.wg₂⟩

private theorem set_localArray_eq_wg {wg : Nat} {gNum gArr : Nat → Bool} {s₁ s₂ : State}
    (h : StateEqExceptWg wg gNum gArr s₁ s₂) (x : Nat) (v : Arr) :
    StateEqExceptWg wg gNum gArr
      { s₁ with arrays := s₁.arrays.set! x v }
      { s₂ with arrays := s₂.arrays.set! x v } :=
  ⟨⟨h.eq.signal, h.eq.value, h.eq.array, h.eq.numbers, by rw [h.eq.arrays],
    h.eq.sharedNumbers_size, h.eq.sharedNumbers_eq, h.eq.sharedArrays_size, h.eq.sharedArrays_eq,
    h.eq.input, h.eq.position, h.eq.why⟩, h.wg₁, h.wg₂⟩

private theorem stop_eq_wg {wg : Nat} {gNum gArr : Nat → Bool} {s₁ s₂ : State}
    (h : StateEqExceptWg wg gNum gArr s₁ s₂) (why : Stop) :
    StateEqExceptWg wg gNum gArr (s₁.stop why) (s₂.stop why) :=
  ⟨⟨rfl, h.eq.value, h.eq.array, h.eq.numbers, h.eq.arrays,
    h.eq.sharedNumbers_size, h.eq.sharedNumbers_eq, h.eq.sharedArrays_size, h.eq.sharedArrays_eq,
    h.eq.input, h.eq.position, rfl⟩, h.wg₁, h.wg₂⟩

private theorem missing_eq_wg {wg : Nat} {gNum gArr : Nat → Bool} {s₁ s₂ : State}
    (h : StateEqExceptWg wg gNum gArr s₁ s₂) (site : Site) :
    StateEqExceptWg wg gNum gArr (s₁.missing site) (s₂.missing site) :=
  stop_eq_wg h _

private theorem misplaced_eq_wg {wg : Nat} {gNum gArr : Nat → Bool} {s₁ s₂ : State}
    (h : StateEqExceptWg wg gNum gArr s₁ s₂) (i : Int) (site : Site) :
    StateEqExceptWg wg gNum gArr (s₁.misplaced i site) (s₂.misplaced i site) := by
  unfold State.misplaced
  split
  · exact missing_eq_wg h site
  · exact stop_eq_wg h _

private theorem home_eq_except {gNum gArr : Nat → Bool} {s₁ s₂ : State}
    (h : StateEqExcept gNum gArr s₁ s₂) (home : Home)
    (hh : match home with | .own _ => True | .shared x => gArr x = false) :
    s₁.home home = s₂.home home := by
  cases home with
  | own _ => simp [State.home, h.arrays]
  | shared _ => exact sharedArr_getElem_eq h hh

private theorem readBit_eq_wg {wg : Nat} {gNum gArr : Nat → Bool} {s₁ s₂ : State}
    (h : StateEqExceptWg wg gNum gArr s₁ s₂) (x : Nat) :
    StateEqExceptWg wg gNum gArr (s₁.readBit x) (s₂.readBit x) := by
  unfold State.readBit
  have hp := h.eq.position
  have hi := h.eq.input
  by_cases h₁ : s₁.position / 8 < s₁.input.size
  · have h₂ : s₂.position / 8 < s₂.input.size := by rw [← hp, ← hi]; exact h₁
    rw [dite_eq_left h₁, dite_eq_left h₂]
    refine ⟨⟨h.eq.signal, h.eq.value, h.eq.array, ?_, h.eq.arrays,
             h.eq.sharedNumbers_size, h.eq.sharedNumbers_eq,
             h.eq.sharedArrays_size, h.eq.sharedArrays_eq,
             hi, by simp [hp], h.eq.why⟩, h.wg₁, h.wg₂⟩
    have hpos : s₁.position + 1 = s₂.position + 1 := congrArg (· + 1) hp
    dsimp only
    have hbit : ((s₁.input[s₁.position / 8]).toNat >>> (7 - s₁.position % 8)) % 2 =
                ((s₂.input[s₂.position / 8]).toNat >>> (7 - s₂.position % 8)) % 2 := by
      congr 2
      · exact congrArg UInt8.toNat (by simp [hi, hp])
      · simp [hp]
    simp only [h.eq.numbers, hbit]
  · have h₂ : ¬ s₂.position / 8 < s₂.input.size := by rw [← hp, ← hi]; exact h₁
    rw [dite_eq_right h₁, dite_eq_right h₂]
    exact stop_eq_wg h .input

/-! ### Expression Safety & Congruence -/

mutual
def numSafe (gNum gArr : Nat → Bool) : Num → Bool
  | .constant _ | .own _ | .position => true
  | .shared x => !gNum x
  | .one _ a | .there a | .bitAt a | .ownItem _ a | .tableItem _ a => numSafe gNum gArr a
  | .two _ a b | .and a b | .or a b | .tableItem2 _ a b =>
    numSafe gNum gArr a && numSafe gNum gArr b
  | .choice c a b => numSafe gNum gArr c && numSafe gNum gArr a && numSafe gNum gArr b
  | .item r i => refSafe gNum gArr r && numSafe gNum gArr i
  | .same r₁ r₂ => refSafe gNum gArr r₁ && refSafe gNum gArr r₂
  | .length r => refSafe gNum gArr r
  | .sharedItem x i => !gArr x && numSafe gNum gArr i
  | .sharedItem2 x i j => !gArr x && numSafe gNum gArr i && numSafe gNum gArr j
  | .sharedItem3 x i j k =>
    !gArr x && numSafe gNum gArr i && numSafe gNum gArr j && numSafe gNum gArr k

def refSafe (gNum gArr : Nat → Bool) : Ref → Bool
  | .own _ | .table _ => true
  | .shared x => !gArr x
  | .item r i => refSafe gNum gArr r && numSafe gNum gArr i
  | .choice c a b => numSafe gNum gArr c && refSafe gNum gArr a && refSafe gNum gArr b
  | .numbers all => numListSafe gNum gArr all
  | .arrays all => refListSafe gNum gArr all
  | .withoutCounts r => refSafe gNum gArr r
  | .every a => numSafe gNum gArr a

def numListSafe (gNum gArr : Nat → Bool) : List Num → Bool
  | [] => true
  | a :: rest => numSafe gNum gArr a && numListSafe gNum gArr rest

def refListSafe (gNum gArr : Nat → Bool) : List Ref → Bool
  | [] => true
  | r :: rest => refSafe gNum gArr r && refListSafe gNum gArr rest
end

mutual
theorem num_eval_eq_of_eqExcept {gNum gArr : Nat → Bool} {s₁ s₂ : State}
    (h : StateEqExcept gNum gArr s₁ s₂) :
    ∀ (n : Num), numSafe gNum gArr n = true → n.eval s₁ = n.eval s₂
  | .constant _, _ => rfl
  | .own _, _ => by simp [Num.eval, h.numbers]
  | .shared x, hs => by
    simp only [numSafe, Bool.not_eq_true'] at hs
    exact sharedNum_getElem_eq h hs
  | .one _ a, hs => by simp only [Num.eval, num_eval_eq_of_eqExcept h a hs]
  | .two _ a b, hs => by
    simp only [numSafe, Bool.and_eq_true] at hs
    simp only [Num.eval, num_eval_eq_of_eqExcept h a hs.1, num_eval_eq_of_eqExcept h b hs.2]
  | .and a b, hs => by
    simp only [numSafe, Bool.and_eq_true] at hs
    simp only [Num.eval, num_eval_eq_of_eqExcept h a hs.1, num_eval_eq_of_eqExcept h b hs.2]
  | .or a b, hs => by
    simp only [numSafe, Bool.and_eq_true] at hs
    simp only [Num.eval, num_eval_eq_of_eqExcept h a hs.1, num_eval_eq_of_eqExcept h b hs.2]
  | .choice c a b, hs => by
    simp only [numSafe, Bool.and_eq_true] at hs
    simp only [Num.eval, num_eval_eq_of_eqExcept h c hs.1.1,
               num_eval_eq_of_eqExcept h a hs.1.2, num_eval_eq_of_eqExcept h b hs.2]
  | .item r i, hs => by
    simp only [numSafe, Bool.and_eq_true] at hs
    simp only [Num.eval, ref_eval_eq_of_eqExcept h r hs.1, num_eval_eq_of_eqExcept h i hs.2]
  | .same r₁ r₂, hs => by
    simp only [numSafe, Bool.and_eq_true] at hs
    simp only [Num.eval, ref_eval_eq_of_eqExcept h r₁ hs.1, ref_eval_eq_of_eqExcept h r₂ hs.2]
  | .there a, hs => by simp only [Num.eval, num_eval_eq_of_eqExcept h a hs]
  | .position, _ => by simp [Num.eval, h.position]
  | .bitAt a, hs => by
    simp only [Num.eval, num_eval_eq_of_eqExcept h a hs, State.bitAt, h.input]
  | .length r, hs => by simp only [Num.eval, ref_eval_eq_of_eqExcept h r hs]
  | .ownItem _ i, hs => by
    simp only [Num.eval, num_eval_eq_of_eqExcept h i hs, h.arrays]
  | .sharedItem x i, hs => by
    simp only [numSafe, Bool.and_eq_true, Bool.not_eq_true'] at hs
    simp only [Num.eval, num_eval_eq_of_eqExcept h i hs.2]
    split
    · rfl
    · have ha := sharedArr_getElem_eq h hs.1
      by_cases h₁ : x < s₁.sharedArrays.size
      · have h₂ : x < s₂.sharedArrays.size := by rw [← h.sharedArrays_size]; exact h₁
        simp only [dite_eq_left h₁, dite_eq_left h₂] at ha ⊢
        rw [ha]
      · have h₂ : ¬ x < s₂.sharedArrays.size := by rw [← h.sharedArrays_size]; exact h₁
        simp only [dite_eq_right h₁, dite_eq_right h₂]
  | .sharedItem2 x i j, hs => by
    simp only [numSafe, Bool.and_eq_true, Bool.not_eq_true'] at hs
    simp only [Num.eval, num_eval_eq_of_eqExcept h i hs.1.2, num_eval_eq_of_eqExcept h j hs.2]
    split
    · rfl
    · split
      · rfl
      · have ha := sharedArr_getElem_eq h hs.1.1
        by_cases h₁ : x < s₁.sharedArrays.size
        · have h₂ : x < s₂.sharedArrays.size := by rw [← h.sharedArrays_size]; exact h₁
          simp only [dite_eq_left h₁, dite_eq_left h₂] at ha ⊢
          rw [ha]
        · have h₂ : ¬ x < s₂.sharedArrays.size := by rw [← h.sharedArrays_size]; exact h₁
          simp only [dite_eq_right h₁, dite_eq_right h₂]
  | .sharedItem3 x i j k, hs => by
    simp only [numSafe, Bool.and_eq_true, Bool.not_eq_true'] at hs
    simp only [Num.eval, num_eval_eq_of_eqExcept h i hs.1.1.2,
               num_eval_eq_of_eqExcept h j hs.1.2, num_eval_eq_of_eqExcept h k hs.2]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · have ha := sharedArr_getElem_eq h hs.1.1.1
          by_cases h₁ : x < s₁.sharedArrays.size
          · have h₂ : x < s₂.sharedArrays.size := by rw [← h.sharedArrays_size]; exact h₁
            simp only [dite_eq_left h₁, dite_eq_left h₂] at ha ⊢
            rw [ha]
          · have h₂ : ¬ x < s₂.sharedArrays.size := by rw [← h.sharedArrays_size]; exact h₁
            simp only [dite_eq_right h₁, dite_eq_right h₂]
  | .tableItem _ i, hs => by simp only [Num.eval, num_eval_eq_of_eqExcept h i hs]
  | .tableItem2 _ i j, hs => by
    simp only [numSafe, Bool.and_eq_true] at hs
    simp only [Num.eval, num_eval_eq_of_eqExcept h i hs.1, num_eval_eq_of_eqExcept h j hs.2]

theorem ref_eval_eq_of_eqExcept {gNum gArr : Nat → Bool} {s₁ s₂ : State}
    (h : StateEqExcept gNum gArr s₁ s₂) :
    ∀ (r : Ref), refSafe gNum gArr r = true → r.eval s₁ = r.eval s₂
  | .own _, _ => by simp [Ref.eval, h.arrays]
  | .shared x, hs => by
    simp only [refSafe, Bool.not_eq_true'] at hs
    exact sharedArr_getElem_eq h hs
  | .table _, _ => rfl
  | .item r i, hs => by
    simp only [refSafe, Bool.and_eq_true] at hs
    simp only [Ref.eval, ref_eval_eq_of_eqExcept h r hs.1, num_eval_eq_of_eqExcept h i hs.2]
  | .choice c a b, hs => by
    simp only [refSafe, Bool.and_eq_true] at hs
    simp only [Ref.eval, num_eval_eq_of_eqExcept h c hs.1.1,
               ref_eval_eq_of_eqExcept h a hs.1.2, ref_eval_eq_of_eqExcept h b hs.2]
  | .numbers all, hs => by simp only [Ref.eval, evalAll_eq_of_eqExcept h all hs]
  | .arrays all, hs => by simp only [Ref.eval, refsAll_eq_of_eqExcept h all hs]
  | .withoutCounts r, hs => by simp only [Ref.eval, ref_eval_eq_of_eqExcept h r hs]
  | .every a, hs => by simp only [Ref.eval, num_eval_eq_of_eqExcept h a hs]

theorem evalAll_eq_of_eqExcept {gNum gArr : Nat → Bool} {s₁ s₂ : State}
    (h : StateEqExcept gNum gArr s₁ s₂) :
    ∀ (all : List Num), numListSafe gNum gArr all = true → evalAll s₁ all = evalAll s₂ all
  | [], _ => rfl
  | a :: rest, hs => by
    simp only [numListSafe, Bool.and_eq_true] at hs
    simp only [evalAll, num_eval_eq_of_eqExcept h a hs.1, evalAll_eq_of_eqExcept h rest hs.2]

theorem refsAll_eq_of_eqExcept {gNum gArr : Nat → Bool} {s₁ s₂ : State}
    (h : StateEqExcept gNum gArr s₁ s₂) :
    ∀ (all : List Ref), refListSafe gNum gArr all = true → refsAll s₁ all = refsAll s₂ all
  | [], _ => rfl
  | r :: rest, hs => by
    simp only [refListSafe, Bool.and_eq_true] at hs
    simp only [refsAll, ref_eval_eq_of_eqExcept h r hs.1, refsAll_eq_of_eqExcept h rest hs.2]
end

/-! ## Section 2: Write-Confinement Semantics & `Without_Grain` Gating -/

def homeAllowed (gArr : Nat → Bool) : Home → Bool
  | .own _ => true
  | .shared x => gArr x

def argsRefsAllowed (gArr : Nat → Bool) : List Arg → Bool
  | [] => true
  | .reference h _ :: rest => homeAllowed gArr h && argsRefsAllowed gArr rest
  | _ :: rest => argsRefsAllowed gArr rest

def argsNoRef : List Arg → Bool
  | [] => true
  | .reference .. :: _ => false
  | _ :: rest => argsNoRef rest

/-- Sound syntactic check that a `Cmd` modifies only locals, shared numbers in `gNum`, and
shared arrays in `gArr`; calls only `allowedFn`; and performs no I/O, `show`, `stop`,
`require`, or `limit`. -/
def cmdWritesOnly (allowedFn : Nat → Bool) (gNum gArr : Nat → Bool) : Cmd → Bool
  | .skip | .leave | .give | .copy _ _ | .copyArray _ _ | .put _ _ _ | .forget _
  | .giveNumber .. | .giveArray .. => true
  | .seq a b => cmdWritesOnly allowedFn gNum gArr a && cmdWritesOnly allowedFn gNum gArr b
  | .putShared x _ _ | .copyShared x _ | .forgetShared x => gNum x
  | .putItem h _ _ _ _ | .copyArrayTo h _ _ _ | .putArray h _ _ _
  | .putMerged h _ _ _ | .forgetArray h _ _ => homeAllowed gArr h
  | .putSharedItem x .. | .putSharedItem2 x .. | .putSharedItem3 x .. => gArr x
  | .branch _ y n _ =>
    cmdWritesOnly allowedFn gNum gArr y && cmdWritesOnly allowedFn gNum gArr n
  | .loop bf _ bd nx _ =>
    cmdWritesOnly allowedFn gNum gArr bf &&
    cmdWritesOnly allowedFn gNum gArr bd &&
    cmdWritesOnly allowedFn gNum gArr nx
  | .doLoop bd bf _ _ =>
    cmdWritesOnly allowedFn gNum gArr bd &&
    cmdWritesOnly allowedFn gNum gArr bf
  | .call f args _ => allowedFn f && argsRefsAllowed gArr args
  | .readBit _ | .advance _ _ | .show _ _ | .limit .. | .stop _ | .require _ _ => false

private theorem sharedEq_of_change {gNum gArr : Nat → Bool} (s : State)
    (home : Home) (f : Arr → Arr) (hh : homeAllowed gArr home = true) :
    SharedEqExcept gNum gArr s (s.change home f) := by
  cases home with
  | own x => exact ⟨rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
  | shared _ => exact (modify_sharedArray_preserves_except s hh f).toShared

private theorem sharedEq_of_setShared {gNum gArr : Nat → Bool} (s : State)
    {x : Nat} (hx : gNum x = true) (v : Int) :
    SharedEqExcept gNum gArr s { s with sharedNumbers := s.sharedNumbers.set! x v } :=
  (set_sharedNumber_preserves_except s hx v).toShared

private theorem sharedEq_turning {gNum gArr : Nat → Bool}
    {q b : State → State} {c : Num} {site : Site}
    (hq : ∀ s, (q s).signal ≠ .stopped → SharedEqExcept gNum gArr s (q s))
    (hb : ∀ s, (b s).signal ≠ .stopped → SharedEqExcept gNum gArr s (b s))
    (n : Nat) :
    ∀ s, (turning q c b site n s).signal ≠ .stopped →
      SharedEqExcept gNum gArr s (turning q c b site n s) := by
  induction n with
  | zero => intro s hs; simp [turning] at hs
  | succ k ih =>
    intro s hs
    simp only [turning] at hs ⊢
    cases hsig : (q s).signal
    · simp only [hsig, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hs ⊢
      have h1 := hq s (by simp [hsig])
      by_cases hv : c.eval (q s) = nothing
      · simp [hv] at hs
      · by_cases hzero : c.eval (q s) = 0
        · simp only [hzero, ↓reduceIte]; exact h1
        · simp only [hv, hzero, ↓reduceIte] at hs ⊢
          cases hbsig : (b (q s)).signal
          · simp only [hbsig] at hs ⊢
            have h2 := hb (q s) (by simp [hbsig])
            exact h1.trans (h2.trans (ih (b (q s)) hs))
          · simp only [hbsig] at hs ⊢
            have h2 := hb (q s) (by simp [hbsig])
            exact h1.trans ⟨h2.sharedNumbers_size, h2.sharedNumbers_eq,
              h2.sharedArrays_size, h2.sharedArrays_eq, h2.input, h2.position, h2.why⟩
          · simp only [hbsig] at hs ⊢
            have h2 := hb (q s) (by simp [hbsig])
            exact h1.trans ⟨h2.sharedNumbers_size, h2.sharedNumbers_eq,
              h2.sharedArrays_size, h2.sharedArrays_eq, h2.input, h2.position, h2.why⟩
          · simp [hbsig] at hs
    · exact hq s (by simp [hsig])
    · exact hq s (by simp [hsig])
    · simp [hsig] at hs

private theorem sharedEq_arguments {gNum gArr : Nat → Bool} :
    ∀ (args : List Arg) (s : State) (ns : List Int) (as : List Arr)
      (back : List (Nat × Home × List Int)),
      argsRefsAllowed gArr args = true →
      (arguments args s ns as back).2.2.2.signal ≠ .stopped →
      SharedEqExcept gNum gArr s (arguments args s ns as back).2.2.2 ∧
      (∀ p ∈ (arguments args s ns as back).2.2.1, p ∈ back ∨ homeAllowed gArr p.2.1 = true)
  | [], s, _, _, _, _, _ => ⟨SharedEqExcept.refl s, fun _ hp => Or.inl hp⟩
  | .number _ :: rest, s, _, as, back, ha, hs =>
    sharedEq_arguments rest s _ as back ha hs
  | .array _ :: rest, s, ns, _, back, ha, hs =>
    sharedEq_arguments rest s ns _ back ha hs
  | .reference h idxs :: rest, s, ns, as, back, ha, hs => by
    simp only [argsRefsAllowed, Bool.and_eq_true] at ha
    simp only [arguments] at hs ⊢
    by_cases hp : (evalAll s idxs).all isPlace = true
    · simp only [hp, ↓reduceIte] at hs ⊢
      have ⟨heq, hback⟩ :
          SharedEqExcept gNum gArr (s.change h (·.changeAt (fun _ => .empty) (evalAll s idxs)))
            (arguments rest (s.change h (·.changeAt (fun _ => .empty) (evalAll s idxs)))
              ns ((s.home h).arrayAt (evalAll s idxs) :: as)
              ((as.length, h, evalAll s idxs) :: back)).2.2.2 ∧
          (∀ p ∈ (arguments rest (s.change h (·.changeAt (fun _ => .empty) (evalAll s idxs)))
              ns ((s.home h).arrayAt (evalAll s idxs) :: as)
              ((as.length, h, evalAll s idxs) :: back)).2.2.1,
            p ∈ ((as.length, h, evalAll s idxs) :: back) ∨ homeAllowed gArr p.2.1 = true) :=
        sharedEq_arguments rest (s.change h (·.changeAt (fun _ => .empty) _)) ns _ _ ha.2 hs
      refine ⟨(sharedEq_of_change s h _ ha.1).trans heq, fun p hp' => ?_⟩
      rcases hback p hp' with hmem | hok
      · rcases List.mem_cons.mp hmem with hhead | hrest
        · subst hhead; exact Or.inr ha.1
        · exact Or.inl hrest
      · exact Or.inr hok
    · simp [hp] at hs

private theorem arguments_noRef {args : List Arg} (hnr : argsNoRef args = true)
    (s : State) (ns : List Int) (as : List Arr) (back : List (Nat × Home × List Int)) :
    (arguments args s ns as back).2.2.1 = back ∧
    (arguments args s ns as back).2.2.2 = s := by
  induction args generalizing ns as back with
  | nil => exact ⟨rfl, rfl⟩
  | cons a rest ih =>
    cases a with
    | number _ => exact ih hnr _ as back
    | array _ => exact ih hnr ns _ back
    | reference _ _ => simp [argsNoRef] at hnr

private theorem sharedEq_giveBack {gNum gArr : Nat → Bool} :
    ∀ (own : Array Arr) (back : List (Nat × Home × List Int)) (s : State),
      (∀ p ∈ back, homeAllowed gArr p.2.1 = true) →
      SharedEqExcept gNum gArr s (giveBack own back s)
  | _, [], s, _ => SharedEqExcept.refl s
  | own, (x, h, place) :: rest, s, hall =>
    (sharedEq_of_change s h _ (hall (x, h, place) List.mem_cons_self)).trans
      (sharedEq_giveBack own rest _ fun p hp => hall p (List.mem_cons_of_mem _ hp))

private theorem sharedEq_receive {gNum gArr : Nat → Bool}
    (v : Int) (arr : Arr) (ns : Array Int) (as : Array Arr) :
    ∀ (targets : List Target) (s : State), SharedEqExcept gNum gArr s (receive v arr ns as targets s)
  | [], s => SharedEqExcept.refl s
  | t :: rest, s =>
    have hstep : SharedEqExcept gNum gArr s
        (match t with
          | .number x => { s with numbers := s.numbers.set! x v }
          | .array x => { s with arrays := s.arrays.set! x arr }
          | .output y x => { s with numbers := s.numbers.set! x (ns.getD y nothing) }
          | .outputArray y x => { s with arrays := s.arrays.set! x (as.getD y .empty) }) := by
      cases t <;> exact ⟨rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
    hstep.trans (sharedEq_receive v arr ns as rest _)

private theorem sharedEq_framed {gNum gArr : Nat → Bool}
    {run : State → State} {args : List Arg} {targets : List Target}
    (ha : argsRefsAllowed gArr args = true)
    (hrun : ∀ s, (run s).signal ≠ .stopped → SharedEqExcept gNum gArr s (run s)) :
    ∀ s, (framed run args targets s).signal ≠ .stopped →
      SharedEqExcept gNum gArr s (framed run args targets s) := by
  intro s hs
  simp only [framed] at hs ⊢
  by_cases harg : (arguments args s [] [] []).2.2.2.signal = .stopped
  · simp [harg] at hs
  · simp only [harg, ↓reduceIte] at hs ⊢
    have ⟨heq_arg, hback⟩ :
        SharedEqExcept gNum gArr s (arguments args s [] [] []).2.2.2 ∧
        (∀ p ∈ (arguments args s [] [] []).2.2.1, p ∈ ([] : List _) ∨ homeAllowed gArr p.2.1 = true) :=
      sharedEq_arguments args s [] [] [] ha harg
    by_cases hrun_sig :
        (run { (arguments args s [] [] []).2.2.2 with
               numbers := (arguments args s [] [] []).1.reverse.toArray,
               arrays := (arguments args s [] [] []).2.1.reverse.toArray }).signal = .stopped
    · simp [hrun_sig] at hs
    · simp only [hrun_sig, ↓reduceIte]
      have heq_run := hrun _ hrun_sig
      have hback' : ∀ p ∈ (arguments args s [] [] []).2.2.1, homeAllowed gArr p.2.1 = true := by
        intro p hp
        rcases hback p hp with hnil | hok
        · simp at hnil
        · exact hok
      have hmid : SharedEqExcept gNum gArr s
          { (run { (arguments args s [] [] []).2.2.2 with
                   numbers := (arguments args s [] [] []).1.reverse.toArray,
                   arrays := (arguments args s [] [] []).2.1.reverse.toArray }) with
            numbers := (arguments args s [] [] []).2.2.2.numbers,
            arrays := (arguments args s [] [] []).2.2.2.arrays,
            signal := .on, value := nothing, array := .empty } :=
        ⟨heq_arg.sharedNumbers_size.trans heq_run.sharedNumbers_size,
         fun i hi => (heq_arg.sharedNumbers_eq i hi).trans (heq_run.sharedNumbers_eq i hi),
         heq_arg.sharedArrays_size.trans heq_run.sharedArrays_size,
         fun i hi => (heq_arg.sharedArrays_eq i hi).trans (heq_run.sharedArrays_eq i hi),
         heq_arg.input.trans heq_run.input,
         heq_arg.position.trans heq_run.position,
         heq_arg.why.trans heq_run.why⟩
      exact hmid.trans ((sharedEq_giveBack _ _ _ hback').trans (sharedEq_receive _ _ _ _ targets _))

/-- Any `Cmd` passing `cmdWritesOnly` preserves all shared state outside `(gNum, gArr)`,
`input`, and `position` whenever it does not stop. -/
theorem cmdWritesOnly_preserves_except {allowedFn gNum gArr : Nat → Bool}
    {call : Nat → State → State}
    (hcall : ∀ f, allowedFn f = true →
      ∀ s, (call f s).signal ≠ .stopped → SharedEqExcept gNum gArr s (call f s)) :
    ∀ (c : Cmd), cmdWritesOnly allowedFn gNum gArr c = true →
      ∀ s, (c.run call s).signal ≠ .stopped → SharedEqExcept gNum gArr s (c.run call s)
  | .skip, _, s, _ => SharedEqExcept.refl s
  | .leave, _, s, _ => ⟨rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
  | .give, _, s, _ => ⟨rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
  | .copy _ _, _, s, _ => ⟨rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
  | .copyArray _ _, _, s, _ => ⟨rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
  | .forget _, _, s, _ => ⟨rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
  | .put _ a site, _, s, hs => by
    simp only [Cmd.run] at hs ⊢
    by_cases hv : a.eval s = nothing
    · simp [hv] at hs
    · simp only [hv, ↓reduceIte]; exact ⟨rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
  | .giveNumber a isCopy site, _, s, hs => by
    simp only [Cmd.run] at hs ⊢
    by_cases hv : a.eval s = nothing && !isCopy
    · simp [hv] at hs
    · simp only [hv]; exact ⟨rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
  | .giveArray r isCopy site, _, s, hs => by
    simp only [Cmd.run] at hs ⊢
    cases hrv : r.eval s <;> cases isCopy <;> simp_all
    all_goals exact ⟨rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
  | .putShared x a _, hc, s, hs => by
    simp only [Cmd.run] at hs ⊢
    by_cases hv : a.eval s = nothing
    · simp [hv] at hs
    · simp only [hv]; exact sharedEq_of_setShared s hc _
  | .copyShared x _, hc, s, _ => sharedEq_of_setShared s hc _
  | .forgetShared x, hc, s, _ => sharedEq_of_setShared s hc nothing
  | .putItem h idxs a isCopy site, hc, s, hs => by
    simp only [Cmd.run] at hs ⊢
    by_cases hv : a.eval s = nothing && !isCopy
    · simp [hv] at hs
    · simp only [hv] at hs ⊢
      cases hf : (evalAll s idxs).find? (!isPlace ·) with
      | some i => simp [hf, State.misplaced] at hs; split at hs <;> simp at hs
      | none => exact sharedEq_of_change s h _ hc
  | .copyArrayTo h idxs _ _, hc, s, hs => by
    simp only [Cmd.run] at hs ⊢
    cases hf : (evalAll s idxs).find? (!isPlace ·) with
    | some i => simp [hf, State.misplaced] at hs; split at hs <;> simp at hs
    | none => exact sharedEq_of_change s h _ hc
  | .putArray h idxs r _, hc, s, hs => by
    simp only [Cmd.run] at hs ⊢
    cases hrv : r.eval s <;> cases hf : (evalAll s idxs).find? (!isPlace ·) <;>
      simp_all [State.misplaced]
    all_goals (try (split at hs <;> simp at hs))
    all_goals exact sharedEq_of_change s h _ hc
  | .putMerged h idxs _ _, hc, s, hs => by
    simp only [Cmd.run] at hs ⊢
    cases hf : (evalAll s idxs).find? (!isPlace ·) with
    | some i => simp [hf, State.misplaced] at hs; split at hs <;> simp at hs
    | none => exact sharedEq_of_change s h _ hc
  | .forgetArray h idxs _, hc, s, hs => by
    simp only [Cmd.run] at hs ⊢
    cases hf : (evalAll s idxs).find? (!isPlace ·) with
    | some i => simp [hf, State.misplaced] at hs; split at hs <;> simp at hs
    | none => exact sharedEq_of_change s h _ hc
  | .putSharedItem x i a isCopy _, hc, s, hs => by
    simp only [Cmd.run] at hs ⊢
    by_cases hv : a.eval s = nothing && !isCopy
    · simp [hv] at hs
    · simp only [hv] at hs ⊢
      by_cases hi : !isPlace (i.eval s)
      · simp [hi, State.misplaced] at hs; split at hs <;> simp at hs
      · simp only [hi, Bool.false_eq_true, ↓reduceIte]
        exact (modify_sharedArray_preserves_except s hc _).toShared
  | .putSharedItem2 x i j a isCopy _, hc, s, hs => by
    simp only [Cmd.run] at hs ⊢
    by_cases hv : a.eval s = nothing && !isCopy
    · simp [hv] at hs
    · simp only [hv] at hs ⊢
      by_cases hi : !isPlace (i.eval s)
      · simp [hi, State.misplaced] at hs; split at hs <;> simp at hs
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hs ⊢
        by_cases hj : !isPlace (j.eval s)
        · simp [hj, State.misplaced] at hs; split at hs <;> simp at hs
        · simp only [hj, Bool.false_eq_true, ↓reduceIte]
          exact (modify_sharedArray_preserves_except s hc _).toShared
  | .putSharedItem3 x i j k a isCopy _, hc, s, hs => by
    simp only [Cmd.run] at hs ⊢
    by_cases hv : a.eval s = nothing && !isCopy
    · simp [hv] at hs
    · simp only [hv] at hs ⊢
      by_cases hi : !isPlace (i.eval s)
      · simp [hi, State.misplaced] at hs; split at hs <;> simp at hs
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hs ⊢
        by_cases hj : !isPlace (j.eval s)
        · simp [hj, State.misplaced] at hs; split at hs <;> simp at hs
        · simp only [hj, Bool.false_eq_true, ↓reduceIte] at hs ⊢
          by_cases hk : !isPlace (k.eval s)
          · simp [hk, State.misplaced] at hs; split at hs <;> simp at hs
          · simp only [hk, Bool.false_eq_true, ↓reduceIte]
            exact (modify_sharedArray_preserves_except s hc _).toShared
  | .seq a b, hc, s, hs => by
    simp only [cmdWritesOnly, Bool.and_eq_true] at hc
    simp only [Cmd.run] at hs ⊢
    have ha : (a.run call s).signal ≠ .stopped := by intro hstop; simp [hstop] at hs
    have h1 := cmdWritesOnly_preserves_except hcall a hc.1 s ha
    by_cases hon : (a.run call s).signal = .on
    · simp only [hon, ↓reduceIte] at hs ⊢
      exact h1.trans (cmdWritesOnly_preserves_except hcall b hc.2 _ hs)
    · simp only [hon, ↓reduceIte]; exact h1
  | .branch c y n _, hc, s, hs => by
    simp only [cmdWritesOnly, Bool.and_eq_true] at hc
    simp only [Cmd.run] at hs ⊢
    by_cases hv : c.eval s = nothing
    · simp [hv] at hs
    · simp only [hv, ↓reduceIte] at hs ⊢
      by_cases hz : c.eval s = 0
      · simp only [hz, ↓reduceIte] at hs ⊢
        exact cmdWritesOnly_preserves_except hcall n hc.2 s hs
      · simp only [hz, ↓reduceIte] at hs ⊢
        exact cmdWritesOnly_preserves_except hcall y hc.1 s hs
  | .loop bf _ bd nx _, hc, s, hs => by
    simp only [cmdWritesOnly, Bool.and_eq_true] at hc
    simp only [Cmd.run] at hs ⊢
    refine sharedEq_turning (cmdWritesOnly_preserves_except hcall bf hc.1.1) ?_ turns s hs
    intro s' hs'
    have hbd : (bd.run call s').signal ≠ .stopped := by intro hstop; simp [hstop] at hs'
    have h1 := cmdWritesOnly_preserves_except hcall bd hc.1.2 s' hbd
    by_cases hon : (bd.run call s').signal = .on
    · simp only [hon, ↓reduceIte] at hs' ⊢
      exact h1.trans (cmdWritesOnly_preserves_except hcall nx hc.2 _ hs')
    · simp only [hon, ↓reduceIte]; exact h1
  | .doLoop bd bf c site, hc, s, hs => by
    simp only [cmdWritesOnly, Bool.and_eq_true] at hc
    simp only [Cmd.run] at hs ⊢
    have hbd : (bd.run call s).signal ≠ .stopped := by intro hstop; simp [hstop] at hs
    have h1 := cmdWritesOnly_preserves_except hcall bd hc.1 s hbd
    cases hsig : (bd.run call s).signal
    · simp only [hsig] at hs ⊢
      have hs' : (turning (fun s => bf.run call s) c (fun s => bd.run call s) site turns
          (bd.run call s)).signal ≠ .stopped := by simpa [hsig] using hs
      exact h1.trans (sharedEq_turning (cmdWritesOnly_preserves_except hcall bf hc.2)
        (cmdWritesOnly_preserves_except hcall bd hc.1) turns _ hs')
    · exact ⟨h1.sharedNumbers_size, h1.sharedNumbers_eq, h1.sharedArrays_size, h1.sharedArrays_eq,
             h1.input, h1.position, h1.why⟩
    · exact h1
    · simp [hsig] at hs
  | .call f args _, hc, s, hs => by
    simp only [cmdWritesOnly, Bool.and_eq_true] at hc
    exact sharedEq_framed hc.2 (hcall f hc.1) s hs
  | .readBit _, hc, _, _ | .advance _ _, hc, _, _ | .show _ _, hc, _, _
  | .limit .., hc, _, _ | .stop _, hc, _, _ | .require _ _, hc, _, _ => by
    simp [cmdWritesOnly] at hc

/-- Iterated write confinement over `runs bodies depth f`. -/
theorem runs_preserves_except {bodies : Array Body} {allowedFn gNum gArr : Nat → Bool}
    (hok : ∀ f, allowedFn f = true →
      ∀ h : f < bodies.size, cmdWritesOnly allowedFn gNum gArr (bodies[f]'h).run = true) :
    ∀ (depth f : Nat), allowedFn f = true →
      ∀ s, (runs bodies depth f s).signal ≠ .stopped →
        SharedEqExcept gNum gArr s (runs bodies depth f s)
  | 0, _, _, _, hs => by simp [runs] at hs
  | depth + 1, f, hf, s, hs => by
    simp only [runs] at hs ⊢
    by_cases hlt : f < bodies.size
    · simp only [dite_eq_left hlt] at hs ⊢
      have hr := cmdWritesOnly_preserves_except
        (fun g hg => runs_preserves_except hok depth g hg) _ (hok f hf hlt) _ hs
      exact ⟨hr.sharedNumbers_size, hr.sharedNumbers_eq, hr.sharedArrays_size, hr.sharedArrays_eq,
             hr.input, hr.position, hr.why⟩
    · simp [dite_eq_right hlt] at hs

/-- Running a `Without_Grain`-guarded film-grain synthesis call (`targets = []`, pure value
arguments) with `Without_Grain = 0` vs `Without_Grain = 1` preserves `StateEqExceptWg`
whenever the grain-enabled call does not hit a runtime limit. -/
theorem film_grain_call_eq_except {bodies : Array Body} {allowedFn gNum gArr : Nat → Bool}
    {wg grainEntry depth : Nat} {args : List Arg}
    (hnoRef : argsNoRef args = true)
    (hok : ∀ f, allowedFn f = true →
      ∀ h : f < bodies.size,
        (f = grainEntry →
          ∃ site body, (bodies[f]'h).run =
            .seq (.branch (.shared wg) .give .skip site) body ∧
            cmdWritesOnly allowedFn gNum gArr body = true) ∧
        (f ≠ grainEntry →
          cmdWritesOnly allowedFn gNum gArr (bodies[f]'h).run = true))
    (hentry : allowedFn grainEntry = true)
    (hwgNotIn : gNum wg = false)
    {s₁ s₂ : State}
    (h : StateEqExceptWg wg gNum gArr s₁ s₂)
    (hnoStop : (framed (runs bodies depth grainEntry) args [] s₁).signal ≠ .stopped) :
    StateEqExceptWg wg gNum gArr
      (framed (runs bodies depth grainEntry) args [] s₁)
      (framed (runs bodies depth grainEntry) args [] s₂) := by
  have hrun_confined : ∀ (d f : Nat), allowedFn f = true →
      ∀ s, (runs bodies d f s).signal ≠ .stopped →
        SharedEqExcept gNum gArr s (runs bodies d f s) := by
    intro d
    induction d with
    | zero => intro _ _ _ hs; simp [runs] at hs
    | succ d ih =>
      intro f hf s hs
      simp only [runs] at hs ⊢
      by_cases hlt : f < bodies.size
      · simp only [dite_eq_left hlt] at hs ⊢
        by_cases hfe : f = grainEntry
        · obtain ⟨_, body, heq_body, hbody_ok⟩ := (hok f hf hlt).1 hfe
          rw [heq_body] at hs ⊢
          simp only [Cmd.run] at hs ⊢
          by_cases hv : (Num.shared wg).eval s = nothing
          · have hv' : Num.eval { s with
                numbers := s.numbers ++ Array.replicate ((bodies[f]'hlt).numbers - s.numbers.size) nothing,
                arrays := s.arrays ++ Array.replicate ((bodies[f]'hlt).arrays - s.arrays.size) Arr.empty }
                (.shared wg) = nothing := hv
            simp [hv'] at hs
          · have hv' : ¬ Num.eval { s with
                numbers := s.numbers ++ Array.replicate ((bodies[f]'hlt).numbers - s.numbers.size) nothing,
                arrays := s.arrays ++ Array.replicate ((bodies[f]'hlt).arrays - s.arrays.size) Arr.empty }
                (.shared wg) = nothing := hv
            simp only [hv', ↓reduceIte] at hs ⊢
            by_cases hz : (Num.shared wg).eval s = 0
            · have hz' : Num.eval { s with
                  numbers := s.numbers ++ Array.replicate ((bodies[f]'hlt).numbers - s.numbers.size) nothing,
                  arrays := s.arrays ++ Array.replicate ((bodies[f]'hlt).arrays - s.arrays.size) Arr.empty }
                  (.shared wg) = 0 := hz
              simp only [hz', ↓reduceIte] at hs ⊢
              by_cases hon : s.signal = .on
              · simp only [hon, ↓reduceIte] at hs ⊢
                have hr := cmdWritesOnly_preserves_except (fun g hg => ih g hg) body hbody_ok _ hs
                exact ⟨hr.sharedNumbers_size, hr.sharedNumbers_eq, hr.sharedArrays_size,
                       hr.sharedArrays_eq, hr.input, hr.position, hr.why⟩
              · simp only [hon, ↓reduceIte]
                exact ⟨rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
            · have hz' : ¬ Num.eval { s with
                  numbers := s.numbers ++ Array.replicate ((bodies[f]'hlt).numbers - s.numbers.size) nothing,
                  arrays := s.arrays ++ Array.replicate ((bodies[f]'hlt).arrays - s.arrays.size) Arr.empty }
                  (.shared wg) = 0 := hz
              simp only [hz', ↓reduceIte]
              exact ⟨rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
        · have hr := cmdWritesOnly_preserves_except (fun g hg => ih g hg) _ ((hok f hf hlt).2 hfe) _ hs
          exact ⟨hr.sharedNumbers_size, hr.sharedNumbers_eq, hr.sharedArrays_size,
                 hr.sharedArrays_eq, hr.input, hr.position, hr.why⟩
      · simp [dite_eq_right hlt] at hs
  have ⟨hback₁, harg₁⟩ := arguments_noRef hnoRef s₁ [] [] []
  have ⟨hback₂, harg₂⟩ := arguments_noRef hnoRef s₂ [] [] []
  cases depth with
  | zero =>
    simp [framed, runs, harg₁] at hnoStop
    have hnot : ¬ s₁.signal = .stopped := by intro hs; simp [hs] at hnoStop
    simp [ite_eq_right hnot] at hnoStop
  | succ d =>
    have hsig₁ : s₁.signal ≠ .stopped := by
      intro hstop; simp only [framed, harg₁, hstop, ↓reduceIte] at hnoStop; exact hnoStop rfl
    have hsig₂ : s₂.signal ≠ .stopped := by rw [← h.eq.signal]; exact hsig₁
    have hlt : grainEntry < bodies.size := by
      apply Classical.byContradiction; intro hge
      have : (framed (runs bodies (d + 1) grainEntry) args [] s₁).signal = .stopped := by
        simp [framed, harg₁, ite_eq_right hsig₁, runs, dite_eq_right hge, State.stop]
      exact hnoStop this
    obtain ⟨_, _, heq_body, _⟩ := (hok grainEntry hentry hlt).1 rfl
    have hwg₂ := h.wg₂
    have hwg₂_lt : wg < s₂.sharedNumbers.size := by
      apply Classical.byContradiction; intro hge
      rw [Array.getElem?_eq_none (by omega)] at hwg₂; cases hwg₂
    have hwg₂_val : s₂.sharedNumbers[wg] = 1 := by
      rw [Array.getElem?_eq_getElem hwg₂_lt] at hwg₂; exact Option.some.inj hwg₂
    let s₁' : State :=
      { s₁ with numbers := (arguments args s₁ [] [] []).1.reverse.toArray,
                arrays := (arguments args s₁ [] [] []).2.1.reverse.toArray }
    let s₂' : State :=
      { s₂ with numbers := (arguments args s₂ [] [] []).1.reverse.toArray,
                arrays := (arguments args s₂ [] [] []).2.1.reverse.toArray }
    have hrun₁_sig : (runs bodies (d + 1) grainEntry s₁').signal ≠ .stopped := by
      simp only [framed, harg₁, ite_eq_right hsig₁] at hnoStop
      intro hstop
      change (runs bodies (d + 1) grainEntry s₁').signal = .stopped at hstop
      have hstop' : (runs bodies (d + 1) grainEntry
          { s₁ with numbers := (arguments args s₁ [] [] []).1.reverse.toArray,
                    arrays := (arguments args s₁ [] [] []).2.1.reverse.toArray }).signal = .stopped := hstop
      rw [hstop'] at hnoStop
      simp [hstop'] at hnoStop
    have hsh₁ := hrun_confined (d + 1) grainEntry hentry s₁' hrun₁_sig
    have hrun₂ : runs bodies (d + 1) grainEntry s₂' =
        { s₂' with
          numbers := s₂'.numbers ++ Array.replicate ((bodies[grainEntry]'hlt).numbers - s₂'.numbers.size) nothing,
          arrays := s₂'.arrays ++ Array.replicate ((bodies[grainEntry]'hlt).arrays - s₂'.arrays.size) Arr.empty,
          signal := .given } := by
      simp only [runs, dite_eq_left hlt, heq_body, Cmd.run]
      simp [s₂', Num.eval, hwg₂_lt, hwg₂_val, nothing]
    have hwg₁' : (runs bodies (d + 1) grainEntry s₁').sharedNumbers[wg]? = some 0 := by
      have := hsh₁.sharedNumbers_eq wg hwgNotIn
      have hs1' : s₁'.sharedNumbers[wg]? = some 0 := h.wg₁
      rw [← this, hs1']
    have hsh₁_or : SharedEqExcept (orSlot wg gNum) gArr s₁ (runs bodies (d + 1) grainEntry s₁') :=
      ⟨hsh₁.sharedNumbers_size,
       fun i hi => hsh₁.sharedNumbers_eq i (by simp [orSlot] at hi; exact hi.2),
       hsh₁.sharedArrays_size, hsh₁.sharedArrays_eq, hsh₁.input, hsh₁.position, hsh₁.why⟩
    have hf₁ : framed (runs bodies (d + 1) grainEntry) args [] s₁ =
        { s₁ with signal := .on, value := nothing, array := .empty,
                  sharedNumbers := (runs bodies (d + 1) grainEntry s₁').sharedNumbers,
                  sharedArrays := (runs bodies (d + 1) grainEntry s₁').sharedArrays,
                  input := (runs bodies (d + 1) grainEntry s₁').input,
                  position := (runs bodies (d + 1) grainEntry s₁').position,
                  shown := (runs bodies (d + 1) grainEntry s₁').shown,
                  why := (runs bodies (d + 1) grainEntry s₁').why } := by
      simp [framed, harg₁, hback₁, ite_eq_right hsig₁, ite_eq_right hrun₁_sig, giveBack, receive, s₁']
    have hf₂ : framed (runs bodies (d + 1) grainEntry) args [] s₂ =
        { s₂ with signal := .on, value := nothing, array := .empty } := by
      simp [framed, harg₂, hback₂, ite_eq_right hsig₂, hrun₂, giveBack, receive, s₂']
    rw [hf₁, hf₂]
    exact ⟨⟨rfl, rfl, rfl, h.eq.numbers, h.eq.arrays,
            hsh₁_or.sharedNumbers_size.symm.trans h.eq.sharedNumbers_size,
            fun i hi => (hsh₁_or.sharedNumbers_eq i hi).symm.trans (h.eq.sharedNumbers_eq i hi),
            hsh₁_or.sharedArrays_size.symm.trans h.eq.sharedArrays_size,
            fun i hi => (hsh₁_or.sharedArrays_eq i hi).symm.trans (h.eq.sharedArrays_eq i hi),
            hsh₁_or.input.symm.trans h.eq.input,
            hsh₁_or.position.symm.trans h.eq.position,
            hsh₁_or.why.symm.trans h.eq.why⟩, hwg₁', h.wg₂⟩

/-! ## Section 3: Full-Decoder Relational Bisimulation -/

def argsSafe (gNum gArr : Nat → Bool) : List Arg → Bool
  | [] => true
  | .number a :: rest => numSafe gNum gArr a && argsSafe gNum gArr rest
  | .array r :: rest => refSafe gNum gArr r && argsSafe gNum gArr rest
  | .reference h idxs :: rest =>
    (match h with | .own _ => true | .shared x => !gArr x) &&
    numListSafe gNum gArr idxs && argsSafe gNum gArr rest

private theorem arguments_eq_wg {wg : Nat} {gNum gArr : Nat → Bool} :
    ∀ (args : List Arg) (s₁ s₂ : State) (ns : List Int) (as : List Arr)
      (back : List (Nat × Home × List Int)),
      StateEqExceptWg wg gNum gArr s₁ s₂ →
      argsSafe (orSlot wg gNum) gArr args = true →
      let r₁ := arguments args s₁ ns as back
      let r₂ := arguments args s₂ ns as back
      r₁.1 = r₂.1 ∧ r₁.2.1 = r₂.2.1 ∧ r₁.2.2.1 = r₂.2.2.1 ∧
      StateEqExceptWg wg gNum gArr r₁.2.2.2 r₂.2.2.2
  | [], _, _, _, _, _, h, _ => ⟨rfl, rfl, rfl, h⟩
  | .number a :: rest, s₁, s₂, ns, as, back, h, ha => by
    simp only [argsSafe, Bool.and_eq_true] at ha
    simp only [arguments, num_eval_eq_of_eqExcept h.eq a ha.1]
    exact arguments_eq_wg rest s₁ s₂ _ as back h ha.2
  | .array r :: rest, s₁, s₂, ns, as, back, h, ha => by
    simp only [argsSafe, Bool.and_eq_true] at ha
    simp only [arguments, ref_eval_eq_of_eqExcept h.eq r ha.1]
    exact arguments_eq_wg rest s₁ s₂ ns _ back h ha.2
  | .reference home idxs :: rest, s₁, s₂, ns, as, back, h, ha => by
    simp only [argsSafe, Bool.and_eq_true] at ha
    simp only [arguments, evalAll_eq_of_eqExcept h.eq idxs ha.1.2]
    by_cases hp : (evalAll s₂ idxs).all isPlace = true
    · simp only [hp, ↓reduceIte]
      have hhome_eq : s₁.home home = s₂.home home := by
        cases home with
        | own _ => simp [State.home, h.eq.arrays]
        | shared x =>
          simp only [Bool.not_eq_true'] at ha
          exact sharedArr_getElem_eq h.eq ha.1.1
      rw [hhome_eq]
      exact arguments_eq_wg rest _ _ ns _ _ (change_eq_wg h home _) ha.2
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by trivial, by trivial, by trivial, stop_eq_wg h _⟩

private theorem giveBack_eq_wg {wg : Nat} {gNum gArr : Nat → Bool} (own : Array Arr) :
    ∀ (back : List (Nat × Home × List Int)) {s₁ s₂ : State},
      StateEqExceptWg wg gNum gArr s₁ s₂ →
      StateEqExceptWg wg gNum gArr (giveBack own back s₁) (giveBack own back s₂)
  | [], _, _, h => h
  | (_, home, _) :: rest, _, _, h => giveBack_eq_wg own rest (change_eq_wg h home _)

private theorem receive_eq_wg {wg : Nat} {gNum gArr : Nat → Bool}
    (v : Int) (arr : Arr) (ns : Array Int) (as : Array Arr) :
    ∀ (targets : List Target) {s₁ s₂ : State},
      StateEqExceptWg wg gNum gArr s₁ s₂ →
      StateEqExceptWg wg gNum gArr (receive v arr ns as targets s₁) (receive v arr ns as targets s₂)
  | [], _, _, h => h
  | t :: rest, s₁, s₂, h => by
    have hstep : StateEqExceptWg wg gNum gArr
        (match t with
          | .number x => { s₁ with numbers := s₁.numbers.set! x v }
          | .array x => { s₁ with arrays := s₁.arrays.set! x arr }
          | .output y x => { s₁ with numbers := s₁.numbers.set! x (ns.getD y nothing) }
          | .outputArray y x => { s₁ with arrays := s₁.arrays.set! x (as.getD y .empty) })
        (match t with
          | .number x => { s₂ with numbers := s₂.numbers.set! x v }
          | .array x => { s₂ with arrays := s₂.arrays.set! x arr }
          | .output y x => { s₂ with numbers := s₂.numbers.set! x (ns.getD y nothing) }
          | .outputArray y x => { s₂ with arrays := s₂.arrays.set! x (as.getD y .empty) }) := by
      cases t with
      | number x => exact set_localNumber_eq_wg h x v
      | array x => exact set_localArray_eq_wg h x arr
      | output y x => exact set_localNumber_eq_wg h x (ns.getD y nothing)
      | outputArray y x => exact set_localArray_eq_wg h x (as.getD y .empty)
    exact receive_eq_wg v arr ns as rest hstep

private theorem turning_eq_wg {wg : Nat} {gNum gArr : Nat → Bool}
    {q₁ q₂ b₁ b₂ : State → State} {c : Num} {site : Site}
    (hc : numSafe (orSlot wg gNum) gArr c = true)
    (hq : ∀ s₁ s₂, StateEqExceptWg wg gNum gArr s₁ s₂ → StateEqExceptWg wg gNum gArr (q₁ s₁) (q₂ s₂))
    (hb : ∀ s₁ s₂, StateEqExceptWg wg gNum gArr s₁ s₂ → StateEqExceptWg wg gNum gArr (b₁ s₁) (b₂ s₂))
    (n : Nat) :
    ∀ s₁ s₂, StateEqExceptWg wg gNum gArr s₁ s₂ →
      StateEqExceptWg wg gNum gArr (turning q₁ c b₁ site n s₁) (turning q₂ c b₂ site n s₂) := by
  induction n with
  | zero => intro s₁ s₂ h; exact stop_eq_wg h _
  | succ _ ih =>
    intro s₁ s₂ h
    have h1 := hq s₁ s₂ h
    simp only [turning, h1.eq.signal, num_eval_eq_of_eqExcept h1.eq c hc]
    split
    · exact h1
    · split
      · exact missing_eq_wg h1 site
      · split
        · exact h1
        · have h2 := hb (q₁ s₁) (q₂ s₂) h1
          simp only [h2.eq.signal]
          split
          · exact ih _ _ h2
          · exact ⟨⟨rfl, h2.eq.value, h2.eq.array, h2.eq.numbers, h2.eq.arrays,
                    h2.eq.sharedNumbers_size, h2.eq.sharedNumbers_eq,
                    h2.eq.sharedArrays_size, h2.eq.sharedArrays_eq,
                    h2.eq.input, h2.eq.position, h2.eq.why⟩, h2.wg₁, h2.wg₂⟩
          · exact h2

/-- Sound syntactic check that a non-grain `Cmd` preserves `StateEqExceptWg` (ignoring
`.show` arguments, which affect only `s.shown`) and never writes `wg` or any excluded slot. -/
def cmdSafe (allowGrain : Bool) (grainEntry : Nat) (gNum gArr : Nat → Bool) : Cmd → Bool
  | .skip | .leave | .give | .readBit _ | .forget _ | .stop _ => true
  | .forgetShared x => !gNum x
  | .seq a b => cmdSafe allowGrain grainEntry gNum gArr a && cmdSafe allowGrain grainEntry gNum gArr b
  | .copy _ a | .put _ a _ | .require a _ | .giveNumber a _ _ | .advance a _ =>
    numSafe gNum gArr a
  | .putShared x a _ | .copyShared x a => !gNum x && numSafe gNum gArr a
  | .copyArray _ r | .giveArray r _ _ => refSafe gNum gArr r
  | .putItem h idxs a _ _ =>
    (match h with | .own _ => true | .shared x => !gArr x) &&
    numListSafe gNum gArr idxs && numSafe gNum gArr a
  | .copyArrayTo h idxs r _ | .putArray h idxs r _ | .putMerged h idxs r _ =>
    (match h with | .own _ => true | .shared x => !gArr x) &&
    numListSafe gNum gArr idxs && refSafe gNum gArr r
  | .putSharedItem x i a _ _ => !gArr x && numSafe gNum gArr i && numSafe gNum gArr a
  | .putSharedItem2 x i j a _ _ =>
    !gArr x && numSafe gNum gArr i && numSafe gNum gArr j && numSafe gNum gArr a
  | .putSharedItem3 x i j k a _ _ =>
    !gArr x && numSafe gNum gArr i && numSafe gNum gArr j && numSafe gNum gArr k &&
    numSafe gNum gArr a
  | .forgetArray h idxs _ =>
    (match h with | .own _ => true | .shared x => !gArr x) && numListSafe gNum gArr idxs
  | .branch c y n _ =>
    numSafe gNum gArr c && cmdSafe allowGrain grainEntry gNum gArr y &&
    cmdSafe allowGrain grainEntry gNum gArr n
  | .loop bf c bd nx _ =>
    cmdSafe allowGrain grainEntry gNum gArr bf && numSafe gNum gArr c &&
    cmdSafe allowGrain grainEntry gNum gArr bd && cmdSafe allowGrain grainEntry gNum gArr nx
  | .doLoop bd bf c _ =>
    cmdSafe allowGrain grainEntry gNum gArr bd &&
    cmdSafe allowGrain grainEntry gNum gArr bf && numSafe gNum gArr c
  | .call f args targets =>
    argsSafe gNum gArr args &&
    if f == grainEntry then allowGrain && targets.isEmpty && argsNoRef args else true
  | .show _ _ => true
  | .limit a m _ _ => numSafe gNum gArr a && numSafe gNum gArr m

/-- Relational bisimulation for any command passing `cmdSafe`. -/
theorem cmdSafe_sim {wg : Nat} {allowGrain : Bool} {grainEntry : Nat} {gNum gArr : Nat → Bool}
    {call₁ call₂ : Nat → State → State}
    (hcall : ∀ f, f ≠ grainEntry →
      ∀ s₁ s₂, StateEqExceptWg wg gNum gArr s₁ s₂ →
        StateEqExceptWg wg gNum gArr (call₁ f s₁) (call₂ f s₂))
    (hgrain : allowGrain = true →
      ∀ (args : List Arg), argsNoRef args = true →
        ∀ s₁ s₂, StateEqExceptWg wg gNum gArr s₁ s₂ →
          StateEqExceptWg wg gNum gArr (framed (call₁ grainEntry) args [] s₁)
                                       (framed (call₂ grainEntry) args [] s₂)) :
    ∀ (c : Cmd), cmdSafe allowGrain grainEntry (orSlot wg gNum) gArr c = true →
      ∀ s₁ s₂, StateEqExceptWg wg gNum gArr s₁ s₂ →
        StateEqExceptWg wg gNum gArr (c.run call₁ s₁) (c.run call₂ s₂)
  | .skip, _, _, _, h => h
  | .leave, _, _, _, h =>
    ⟨⟨rfl, h.eq.value, h.eq.array, h.eq.numbers, h.eq.arrays,
      h.eq.sharedNumbers_size, h.eq.sharedNumbers_eq,
      h.eq.sharedArrays_size, h.eq.sharedArrays_eq,
      h.eq.input, h.eq.position, h.eq.why⟩, h.wg₁, h.wg₂⟩
  | .give, _, _, _, h =>
    ⟨⟨rfl, h.eq.value, h.eq.array, h.eq.numbers, h.eq.arrays,
      h.eq.sharedNumbers_size, h.eq.sharedNumbers_eq,
      h.eq.sharedArrays_size, h.eq.sharedArrays_eq,
      h.eq.input, h.eq.position, h.eq.why⟩, h.wg₁, h.wg₂⟩
  | .readBit x, _, _, _, h => readBit_eq_wg h x
  | .forget x, _, _, _, h => set_localNumber_eq_wg h x nothing
  | .stop why, _, _, _, h => stop_eq_wg h why
  | .forgetShared x, hc, _, _, h => by
    simp only [cmdSafe, Bool.not_eq_true'] at hc
    exact set_sharedNumber_eq_wg h hc nothing
  | .seq a b, hc, s₁, s₂, h => by
    simp only [cmdSafe, Bool.and_eq_true] at hc
    have h1 := cmdSafe_sim hcall hgrain a hc.1 s₁ s₂ h
    simp only [Cmd.run, h1.eq.signal]
    split
    · exact cmdSafe_sim hcall hgrain b hc.2 _ _ h1
    · exact h1
  | .copy x a, hc, _, _, h => by
    simp only [Cmd.run, num_eval_eq_of_eqExcept h.eq a hc]; exact set_localNumber_eq_wg h x _
  | .put x a site, hc, _, _, h => by
    simp only [Cmd.run, num_eval_eq_of_eqExcept h.eq a hc]
    split
    · exact missing_eq_wg h site
    · exact set_localNumber_eq_wg h x _
  | .copyShared x a, hc, _, _, h => by
    simp only [cmdSafe, Bool.and_eq_true, Bool.not_eq_true'] at hc
    simp only [Cmd.run, num_eval_eq_of_eqExcept h.eq a hc.2]
    exact set_sharedNumber_eq_wg h hc.1 _
  | .putShared x a site, hc, _, _, h => by
    simp only [cmdSafe, Bool.and_eq_true, Bool.not_eq_true'] at hc
    simp only [Cmd.run, num_eval_eq_of_eqExcept h.eq a hc.2]
    split
    · exact missing_eq_wg h site
    · exact set_sharedNumber_eq_wg h hc.1 _
  | .copyArray x r, hc, _, _, h => by
    simp only [Cmd.run, ref_eval_eq_of_eqExcept h.eq r hc]; exact set_localArray_eq_wg h x _
  | .putItem home idxs a _ site, hc, _, _, h => by
    simp only [cmdSafe, Bool.and_eq_true] at hc
    simp only [Cmd.run, evalAll_eq_of_eqExcept h.eq idxs hc.1.2, num_eval_eq_of_eqExcept h.eq a hc.2]
    split
    · exact missing_eq_wg h site
    · split
      · exact misplaced_eq_wg h _ site
      · exact change_eq_wg h home _
  | .copyArrayTo home idxs r site, hc, _, _, h => by
    simp only [cmdSafe, Bool.and_eq_true] at hc
    simp only [Cmd.run, evalAll_eq_of_eqExcept h.eq idxs hc.1.2, ref_eval_eq_of_eqExcept h.eq r hc.2]
    split
    · exact misplaced_eq_wg h _ site
    · exact change_eq_wg h home _
  | .putArray home idxs r site, hc, _, _, h => by
    simp only [cmdSafe, Bool.and_eq_true] at hc
    simp only [Cmd.run, evalAll_eq_of_eqExcept h.eq idxs hc.1.2, ref_eval_eq_of_eqExcept h.eq r hc.2]
    split
    · exact missing_eq_wg h site
    · exact misplaced_eq_wg h _ site
    · exact change_eq_wg h home _
  | .putMerged home idxs r site, hc, _, _, h => by
    simp only [cmdSafe, Bool.and_eq_true] at hc
    simp only [Cmd.run, evalAll_eq_of_eqExcept h.eq idxs hc.1.2, ref_eval_eq_of_eqExcept h.eq r hc.2]
    split
    · exact misplaced_eq_wg h _ site
    · exact change_eq_wg h home _
  | .forgetArray home idxs site, hc, _, _, h => by
    simp only [cmdSafe, Bool.and_eq_true] at hc
    simp only [Cmd.run, evalAll_eq_of_eqExcept h.eq idxs hc.2]
    split
    · exact misplaced_eq_wg h _ site
    · exact change_eq_wg h home _
  | .putSharedItem x i a _ site, hc, _, _, h => by
    simp only [cmdSafe, Bool.and_eq_true] at hc
    simp only [Cmd.run, num_eval_eq_of_eqExcept h.eq i hc.1.2, num_eval_eq_of_eqExcept h.eq a hc.2]
    split
    · exact missing_eq_wg h site
    · split
      · exact misplaced_eq_wg h _ site
      · exact ⟨modify_sharedArray_eq_except h.eq x _, h.wg₁, h.wg₂⟩
  | .putSharedItem2 x i j a _ site, hc, _, _, h => by
    simp only [cmdSafe, Bool.and_eq_true] at hc
    simp only [Cmd.run, num_eval_eq_of_eqExcept h.eq i hc.1.1.2,
               num_eval_eq_of_eqExcept h.eq j hc.1.2, num_eval_eq_of_eqExcept h.eq a hc.2]
    split
    · exact missing_eq_wg h site
    · split
      · exact misplaced_eq_wg h _ site
      · split
        · exact misplaced_eq_wg h _ site
        · exact ⟨modify_sharedArray_eq_except h.eq x _, h.wg₁, h.wg₂⟩
  | .putSharedItem3 x i j k a _ site, hc, _, _, h => by
    simp only [cmdSafe, Bool.and_eq_true] at hc
    simp only [Cmd.run, num_eval_eq_of_eqExcept h.eq i hc.1.1.1.2,
               num_eval_eq_of_eqExcept h.eq j hc.1.1.2,
               num_eval_eq_of_eqExcept h.eq k hc.1.2, num_eval_eq_of_eqExcept h.eq a hc.2]
    split
    · exact missing_eq_wg h site
    · split
      · exact misplaced_eq_wg h _ site
      · split
        · exact misplaced_eq_wg h _ site
        · split
          · exact misplaced_eq_wg h _ site
          · exact ⟨modify_sharedArray_eq_except h.eq x _, h.wg₁, h.wg₂⟩
  | .require c site, hc, _, _, h => by
    simp only [Cmd.run, num_eval_eq_of_eqExcept h.eq c hc]
    split
    · exact missing_eq_wg h site
    · split
      · exact stop_eq_wg h _
      · exact h
  | .branch c y n site, hc, s₁, s₂, h => by
    simp only [cmdSafe, Bool.and_eq_true] at hc
    simp only [Cmd.run, num_eval_eq_of_eqExcept h.eq c hc.1.1]
    split
    · exact missing_eq_wg h site
    · split
      · exact cmdSafe_sim hcall hgrain n hc.2 s₁ s₂ h
      · exact cmdSafe_sim hcall hgrain y hc.1.2 s₁ s₂ h
  | .loop bf c bd nx site, hc, s₁, s₂, h => by
    simp only [cmdSafe, Bool.and_eq_true] at hc
    refine turning_eq_wg hc.1.1.2 (cmdSafe_sim hcall hgrain bf hc.1.1.1) ?_ turns s₁ s₂ h
    intro t₁ t₂ ht
    have h1 := cmdSafe_sim hcall hgrain bd hc.1.2 t₁ t₂ ht
    simp only [h1.eq.signal]
    split
    · exact cmdSafe_sim hcall hgrain nx hc.2 _ _ h1
    · exact h1
  | .doLoop bd bf c site, hc, s₁, s₂, h => by
    simp only [cmdSafe, Bool.and_eq_true] at hc
    have h1 := cmdSafe_sim hcall hgrain bd hc.1.1 s₁ s₂ h
    simp only [Cmd.run, h1.eq.signal]
    split
    · exact turning_eq_wg hc.2 (cmdSafe_sim hcall hgrain bf hc.1.2)
        (cmdSafe_sim hcall hgrain bd hc.1.1) turns _ _ h1
    · exact ⟨⟨rfl, h1.eq.value, h1.eq.array, h1.eq.numbers, h1.eq.arrays,
              h1.eq.sharedNumbers_size, h1.eq.sharedNumbers_eq,
              h1.eq.sharedArrays_size, h1.eq.sharedArrays_eq,
              h1.eq.input, h1.eq.position, h1.eq.why⟩, h1.wg₁, h1.wg₂⟩
    · exact h1
  | .call f args targets, hc, s₁, s₂, h => by
    simp only [cmdSafe, Bool.and_eq_true] at hc
    by_cases hfe : f = grainEntry
    · subst hfe
      simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, List.isEmpty_iff] at hc
      rw [hc.2.1.2]
      exact hgrain hc.2.1.1 args hc.2.2 s₁ s₂ h
    · simp only [Cmd.run, framed]
      have ⟨hns, has, hback, harg⟩ := arguments_eq_wg args s₁ s₂ [] [] [] h hc.1
      by_cases hastop : (arguments args s₁ [] [] []).2.2.2.signal = .stopped
      · have hastop₂ : (arguments args s₂ [] [] []).2.2.2.signal = .stopped := by
          rw [← harg.eq.signal]; exact hastop
        simp only [hastop, hastop₂, ↓reduceIte]; exact harg
      · have hastop₂ : ¬ (arguments args s₂ [] [] []).2.2.2.signal = .stopped := by
          rw [← harg.eq.signal]; exact hastop
        simp only [hastop, hastop₂, ↓reduceIte]
        have hrun := hcall f hfe
          { (arguments args s₁ [] [] []).2.2.2 with
            numbers := (arguments args s₁ [] [] []).1.reverse.toArray,
            arrays := (arguments args s₁ [] [] []).2.1.reverse.toArray }
          { (arguments args s₂ [] [] []).2.2.2 with
            numbers := (arguments args s₂ [] [] []).1.reverse.toArray,
            arrays := (arguments args s₂ [] [] []).2.1.reverse.toArray }
          ⟨⟨harg.eq.signal, harg.eq.value, harg.eq.array,
            congrArg (fun l => l.reverse.toArray) hns,
            congrArg (fun l => l.reverse.toArray) has,
            harg.eq.sharedNumbers_size, harg.eq.sharedNumbers_eq,
            harg.eq.sharedArrays_size, harg.eq.sharedArrays_eq,
            harg.eq.input, harg.eq.position, harg.eq.why⟩, harg.wg₁, harg.wg₂⟩
        by_cases hrstop : (call₁ f
            { (arguments args s₁ [] [] []).2.2.2 with
              numbers := (arguments args s₁ [] [] []).1.reverse.toArray,
              arrays := (arguments args s₁ [] [] []).2.1.reverse.toArray }).signal = .stopped
        · have hrstop₂ : (call₂ f
              { (arguments args s₂ [] [] []).2.2.2 with
                numbers := (arguments args s₂ [] [] []).1.reverse.toArray,
                arrays := (arguments args s₂ [] [] []).2.1.reverse.toArray }).signal = .stopped := by
            rw [← hrun.eq.signal]; exact hrstop
          simp only [hrstop, hrstop₂, ↓reduceIte]
          exact hrun
        · have hrstop₂ : ¬ (call₂ f
              { (arguments args s₂ [] [] []).2.2.2 with
                numbers := (arguments args s₂ [] [] []).1.reverse.toArray,
                arrays := (arguments args s₂ [] [] []).2.1.reverse.toArray }).signal = .stopped := by
            rw [← hrun.eq.signal]; exact hrstop
          simp only [hrstop, hrstop₂, ↓reduceIte]
          let res₁ := call₁ f
            { (arguments args s₁ [] [] []).2.2.2 with
              numbers := (arguments args s₁ [] [] []).1.reverse.toArray,
              arrays := (arguments args s₁ [] [] []).2.1.reverse.toArray }
          let res₂ := call₂ f
            { (arguments args s₂ [] [] []).2.2.2 with
              numbers := (arguments args s₂ [] [] []).1.reverse.toArray,
              arrays := (arguments args s₂ [] [] []).2.1.reverse.toArray }
          have houter : StateEqExceptWg wg gNum gArr
              { res₁ with
                numbers := (arguments args s₁ [] [] []).2.2.2.numbers,
                arrays := (arguments args s₁ [] [] []).2.2.2.arrays,
                signal := .on, value := nothing, array := .empty }
              { res₂ with
                numbers := (arguments args s₂ [] [] []).2.2.2.numbers,
                arrays := (arguments args s₂ [] [] []).2.2.2.arrays,
                signal := .on, value := nothing, array := .empty } :=
            ⟨⟨rfl, rfl, rfl, harg.eq.numbers, harg.eq.arrays,
              hrun.eq.sharedNumbers_size, hrun.eq.sharedNumbers_eq,
              hrun.eq.sharedArrays_size, hrun.eq.sharedArrays_eq,
              hrun.eq.input, hrun.eq.position, hrun.eq.why⟩, hrun.wg₁, hrun.wg₂⟩
          have hgb := giveBack_eq_wg res₁.arrays (arguments args s₁ [] [] []).2.2.1 houter
          have hrc := receive_eq_wg res₁.value res₁.array res₁.numbers res₁.arrays targets hgb
          have heq_res_a : res₁.arrays = res₂.arrays := hrun.eq.arrays
          have heq_res_n : res₁.numbers = res₂.numbers := hrun.eq.numbers
          have heq_res_v : res₁.value = res₂.value := hrun.eq.value
          have heq_res_r : res₁.array = res₂.array := hrun.eq.array
          have hres : StateEqExceptWg wg gNum gArr
              (receive res₁.value res₁.array res₁.numbers res₁.arrays targets
                (giveBack res₁.arrays (arguments args s₁ [] [] []).2.2.1
                  { res₁ with
                    numbers := (arguments args s₁ [] [] []).2.2.2.numbers,
                    arrays := (arguments args s₁ [] [] []).2.2.2.arrays,
                    signal := .on, value := nothing, array := .empty }))
              (receive res₂.value res₂.array res₂.numbers res₂.arrays targets
                (giveBack res₂.arrays (arguments args s₂ [] [] []).2.2.1
                  { res₂ with
                    numbers := (arguments args s₂ [] [] []).2.2.2.numbers,
                    arrays := (arguments args s₂ [] [] []).2.2.2.arrays,
                    signal := .on, value := nothing, array := .empty })) := by
            rw [← hback, ← heq_res_a, ← heq_res_n, ← heq_res_v, ← heq_res_r]
            exact hrc
          exact hres
  | .giveNumber a _ site, hc, _, _, h => by
    simp only [Cmd.run, num_eval_eq_of_eqExcept h.eq a hc]
    split
    · exact missing_eq_wg h site
    · exact ⟨⟨rfl, rfl, h.eq.array, h.eq.numbers, h.eq.arrays,
              h.eq.sharedNumbers_size, h.eq.sharedNumbers_eq,
              h.eq.sharedArrays_size, h.eq.sharedArrays_eq,
              h.eq.input, h.eq.position, h.eq.why⟩, h.wg₁, h.wg₂⟩
  | .giveArray r _ site, hc, _, _, h => by
    simp only [Cmd.run, ref_eval_eq_of_eqExcept h.eq r hc]
    split
    · exact missing_eq_wg h site
    · exact ⟨⟨rfl, h.eq.value, rfl, h.eq.numbers, h.eq.arrays,
              h.eq.sharedNumbers_size, h.eq.sharedNumbers_eq,
              h.eq.sharedArrays_size, h.eq.sharedArrays_eq,
              h.eq.input, h.eq.position, h.eq.why⟩, h.wg₁, h.wg₂⟩
  | .advance a site, hc, _, _, h => by
    simp only [Cmd.run, num_eval_eq_of_eqExcept h.eq a hc, h.eq.position, h.eq.input]
    split
    · exact missing_eq_wg h site
    · split
      · exact stop_eq_wg h .input
      · exact ⟨⟨h.eq.signal, h.eq.value, h.eq.array, h.eq.numbers, h.eq.arrays,
                h.eq.sharedNumbers_size, h.eq.sharedNumbers_eq,
                h.eq.sharedArrays_size, h.eq.sharedArrays_eq,
                rfl, rfl, h.eq.why⟩, h.wg₁, h.wg₂⟩
  | .show _ _, _, _, _, h =>
    ⟨⟨h.eq.signal, h.eq.value, h.eq.array, h.eq.numbers, h.eq.arrays,
      h.eq.sharedNumbers_size, h.eq.sharedNumbers_eq,
      h.eq.sharedArrays_size, h.eq.sharedArrays_eq,
      h.eq.input, h.eq.position, h.eq.why⟩, h.wg₁, h.wg₂⟩
  | .limit a m _ site, hc, _, _, h => by
    simp only [cmdSafe, Bool.and_eq_true] at hc
    simp only [Cmd.run, num_eval_eq_of_eqExcept h.eq a hc.1, num_eval_eq_of_eqExcept h.eq m hc.2]
    split
    · exact missing_eq_wg h site
    · split
      · exact stop_eq_wg h _
      · exact h

/-- Whole-program bisimulation across `runs bodies depth f`: running any non-grain function
with `Without_Grain = 0` vs `Without_Grain = 1` preserves `StateEqExceptWg` (all non-grain
shared state, `input`, `position`, `signal`, `why`, and `Without_Grain`), leaving only
`(gNum, gArr)` and the display buffer `shown` free to differ. -/
theorem runs_sim_except {bodies : Array Body} {allowedFn gNum gArr : Nat → Bool}
    {wg grainEntry : Nat}
    (hokGrain : ∀ f, allowedFn f = true →
      ∀ h : f < bodies.size,
        (f = grainEntry →
          ∃ site body, (bodies[f]'h).run =
            .seq (.branch (.shared wg) .give .skip site) body ∧
            cmdWritesOnly allowedFn gNum gArr body = true) ∧
        (f ≠ grainEntry →
          cmdWritesOnly allowedFn gNum gArr (bodies[f]'h).run = true))
    (hentry : allowedFn grainEntry = true)
    (hwgNotIn : gNum wg = false)
    (hokOther : ∀ f, f ≠ grainEntry →
      ∀ h : f < bodies.size,
        cmdSafe true grainEntry (orSlot wg gNum) gArr (bodies[f]'h).run = true)
    (hnoGrainStop : ∀ d args s, s.sharedNumbers[wg]? = some 0 →
      (framed (runs bodies d grainEntry) args [] s).signal ≠ .stopped) :
    ∀ (depth f : Nat) (s₁ s₂ : State),
      f ≠ grainEntry →
      StateEqExceptWg wg gNum gArr s₁ s₂ →
      StateEqExceptWg wg gNum gArr (runs bodies depth f s₁) (runs bodies depth f s₂)
  | 0, _, _, _, _, h => stop_eq_wg h _
  | depth + 1, f, s₁, s₂, hfe, h => by
    simp only [runs]
    by_cases hlt : f < bodies.size
    · rw [dite_eq_left hlt, dite_eq_left hlt]
      have hinit : StateEqExceptWg wg gNum gArr
          { s₁ with numbers := s₁.numbers ++ Array.replicate ((bodies[f]'hlt).numbers - s₁.numbers.size) nothing,
                    arrays := s₁.arrays ++ Array.replicate ((bodies[f]'hlt).arrays - s₁.arrays.size) Arr.empty }
          { s₂ with numbers := s₂.numbers ++ Array.replicate ((bodies[f]'hlt).numbers - s₂.numbers.size) nothing,
                    arrays := s₂.arrays ++ Array.replicate ((bodies[f]'hlt).arrays - s₂.arrays.size) Arr.empty } :=
        ⟨⟨h.eq.signal, h.eq.value, h.eq.array, by rw [h.eq.numbers], by rw [h.eq.arrays],
          h.eq.sharedNumbers_size, h.eq.sharedNumbers_eq,
          h.eq.sharedArrays_size, h.eq.sharedArrays_eq,
          h.eq.input, h.eq.position, h.eq.why⟩, h.wg₁, h.wg₂⟩
      exact cmdSafe_sim
        (fun g hge t₁ t₂ ht =>
          runs_sim_except hokGrain hentry hwgNotIn hokOther hnoGrainStop depth g t₁ t₂ hge ht)
        (fun _ args hnr t₁ t₂ ht =>
          film_grain_call_eq_except hnr hokGrain hentry hwgNotIn ht (hnoGrainStop depth args t₁ ht.wg₁))
        _ (hokOther f hfe hlt) _ _ hinit
    · rw [dite_eq_right hlt, dite_eq_right hlt]; exact stop_eq_wg h _

/-! ## Section 4: Concrete AV1 AST Verification (`Codecs.Av1`) -/

/-- All 9 AV1 film grain routines defined in `Codecs/Gen/Av1/S7_18.lean`. -/
def av1GrainFns : List String :=
  ["process_7_18_3_1", "process_7_18_3_3",
   "process_7_18_3_4", "process_7_18_3_5",
   "get_random_number", "process_7_18_3_2", "get_x", "get_y", "scale_lut"]

/-- Pure helper functions called by AV1 film grain synthesis (`S4_7.lean` and primitives). -/
def av1GrainPureHelpers : List String :=
  ["Round2", "Clip3", "Clip1", "Min", "Max"]

/-- Shared variables read and written exclusively by AV1 film grain synthesis. -/
def av1GrainOnlyVars : List String :=
  ["RandomRegister", "GrainCenter", "GrainMin", "GrainMax", "ScalingShift",
   "LumaGrain", "CbGrain", "CrGrain", "ScalingLut"]

/-- Display output plane buffers prepared by `process_7_18_2` (§7.18.2),
optionally modified by `process_7_18_3_1` (§7.18.3.1), and passed to `show` in `process_7_18_1` (§7.18.1). -/
def av1OutVars : List String := ["OutY", "OutU", "OutV"]

/-- Every non-local variable written by AV1 film grain synthesis and its callees.
Note: `"v"` appears because `Codecs/Gen/Av1/Program.lean` placed the temporary `"v"` of
`process_7_18_3_4` (`S7_18.lean:271`) in `shared` instead of `locals`. -/
def av1AllGrainWritten : List String :=
  av1GrainOnlyVars ++ av1OutVars ++ ["v"]

/-- AV1 reference-frame storage and metadata arrays updated by `process_7_20`
(§7.20) and loaded by `process_7_21` (§7.21). -/
def av1RefVars : List String :=
  ["FrameStore", "LrFrame", "RefValid", "RefFrameId", "RefUpscaledWidth",
   "RefFrameWidth", "RefFrameHeight", "RefRenderWidth", "RefRenderHeight",
   "RefMiCols", "RefMiRows", "RefFrameType", "RefSubsamplingX", "RefSubsamplingY",
   "RefBitDepth", "RefOrderHint", "SavedOrderHints", "SavedRefFrames",
   "SavedMvs", "SavedGmParams", "SavedSegmentIds"]

/-! ### Structurally Recursive AST Analysis Helpers -/

mutual
def exprNames : Expr → List String
  | .num _ | .decimal .. => []
  | .name x => [x]
  | .paren e | .before _ e | .there e | .every e | .after e _ => exprNames e
  | .between _ a b | .at a b | .set a b => exprNames a ++ exprNames b
  | .choice c a b => exprNames c ++ exprNames a ++ exprNames b
  | .list es | .call _ es => exprNamesList es

def exprNamesList : List Expr → List String
  | [] => []
  | e :: es => exprNames e ++ exprNamesList es
end

def exprBase? : Expr → Option String
  | .name x => some x
  | .at a _ => exprBase? a
  | _ => none

mutual
def exprCalls : Expr → List String
  | .num _ | .decimal .. | .name _ => []
  | .paren e | .before _ e | .there e | .every e | .after e _ => exprCalls e
  | .between _ a b | .at a b | .set a b => exprCalls a ++ exprCalls b
  | .choice c a b => exprCalls c ++ exprCalls a ++ exprCalls b
  | .list es => exprCallsList es
  | .call f es => f :: exprCallsList es

def exprCallsList : List Expr → List String
  | [] => []
  | e :: es => exprCalls e ++ exprCallsList es
end

mutual
def outputCalls : List Output → List String
  | [] => []
  | o :: os => exprCalls o.to ++ outputCalls os

def stmtCalls : Stmt → List String
  | .skip | .leave => []
  | .step e | .require e | .forget e => exprCalls e
  | .assign a _ b | .copy a b => exprCalls a ++ exprCalls b
  | .read e none => exprCalls e
  | .read e (some how) => exprCalls e ++ exprCalls how
  | .invoke p ins outs => p :: exprCallsList ins ++ outputCalls outs
  | .block ss | .said _ ss => stmtCallsList ss
  | .branch c y n => exprCalls c ++ stmtCalls y ++ stmtCalls n
  | .whileLoop c b | .doLoop b c => exprCalls c ++ stmtCalls b
  | .forLoop i c n b => stmtCalls i ++ exprCalls c ++ stmtCalls n ++ stmtCalls b
  | .give none => []
  | .give (some e) => exprCalls e

def stmtCallsList : List Stmt → List String
  | [] => []
  | s :: ss => stmtCalls s ++ stmtCallsList ss
end

mutual
def outputWrites : List Output → List String
  | [] => []
  | o :: os =>
    match exprBase? o.to with
    | some x => x :: outputWrites os
    | none => outputWrites os

def stmtWrites : Stmt → List String
  | .skip | .leave | .give _ | .step _ | .require _ => []
  | .forget e => (exprBase? e).toList
  | .assign a _ _ | .copy a _ | .read a _ => (exprBase? a).toList
  | .invoke _ _ outs => outputWrites outs
  | .block ss | .said _ ss => stmtWritesList ss
  | .branch _ y n => stmtWrites y ++ stmtWrites n
  | .whileLoop _ b | .doLoop b _ => stmtWrites b
  | .forLoop i _ n b => stmtWrites i ++ stmtWrites n ++ stmtWrites b

def stmtWritesList : List Stmt → List String
  | [] => []
  | s :: ss => stmtWrites s ++ stmtWritesList ss
end

mutual
def stmtReadsNoShow : Stmt → List String
  | .skip | .leave => []
  | .step (.call "show" _) => []
  | .step e | .require e | .forget e => exprNames e
  | .assign (.name _) .is b | .copy (.name _) b => exprNames b
  | .assign a _ b | .copy a b => exprNames a ++ exprNames b
  | .read _ none => []
  | .read _ (some how) => exprNames how
  | .invoke _ ins _ => exprNamesList ins
  | .block ss | .said _ ss => stmtReadsNoShowList ss
  | .branch c y n => exprNames c ++ stmtReadsNoShow y ++ stmtReadsNoShow n
  | .whileLoop c b | .doLoop b c => exprNames c ++ stmtReadsNoShow b
  | .forLoop i c n b =>
    stmtReadsNoShow i ++ exprNames c ++ stmtReadsNoShow n ++ stmtReadsNoShow b
  | .give none => []
  | .give (some e) => exprNames e

def stmtReadsNoShowList : List Stmt → List String
  | [] => []
  | s :: ss => stmtReadsNoShow s ++ stmtReadsNoShowList ss
end

mutual
def stmtHasForbiddenEffect : Stmt → Bool
  | .skip | .leave => false
  | .require _ | .forget _ | .read _ _ => true
  | .step (.call f _) => f == "read_bit" || f == "advance" || f == "show" || f == "limit"
  | .step _ | .give _ | .assign .. | .copy .. | .invoke .. => false
  | .block ss | .said _ ss => stmtListHasForbiddenEffect ss
  | .branch _ y n => stmtHasForbiddenEffect y || stmtHasForbiddenEffect n
  | .whileLoop _ b | .doLoop b _ => stmtHasForbiddenEffect b
  | .forLoop i _ n b =>
    stmtHasForbiddenEffect i || stmtHasForbiddenEffect n || stmtHasForbiddenEffect b

def stmtListHasForbiddenEffect : List Stmt → Bool
  | [] => false
  | s :: ss => stmtHasForbiddenEffect s || stmtListHasForbiddenEffect ss
end

def exprOptContains (x : String) : Option Expr → Bool
  | none => false
  | some e => (exprNames e).contains x

def outputsWriteName (x : String) : List Output → Bool
  | [] => false
  | o :: os =>
    (match o.to with | .name y => y == x | _ => false) || outputsWriteName x os

-- Check whether `x` can be read before being written in `s` (conservatively assuming every
-- call/invoke may clobber `x`). Returns `(canReadBeforeWrite, mustWrite)`.
mutual
def stmtCheckVar (x : String) : Stmt → Bool × Bool
  | .skip | .leave => (false, false)
  | .give e => (exprOptContains x e, false)
  | .step (.call "show" _) => (false, false)
  | .step e | .require e | .forget e => ((exprNames e).contains x, false)
  | .assign (.name y) .is b | .copy (.name y) b => ((exprNames b).contains x, y == x)
  | .assign a _ b | .copy a b => ((exprNames a ++ exprNames b).contains x, false)
  | .read (.name y) how => (exprOptContains x how, y == x)
  | .read a how => ((exprNames a).contains x || exprOptContains x how, false)
  | .invoke _ ins outs => ((exprNamesList ins).contains x, outputsWriteName x outs)
  | .block ss | .said _ ss => stmtListCheckVar x ss
  | .branch c y n =>
    let (ry, wy) := stmtCheckVar x y
    let (rn, wn) := stmtCheckVar x n
    ((exprNames c).contains x || ry || rn, wy && wn)
  | .whileLoop c b =>
    let (rb, _) := stmtCheckVar x b
    ((exprNames c).contains x || rb, false)
  | .doLoop b c =>
    let (rb, wb) := stmtCheckVar x b
    (rb || (!wb && (exprNames c).contains x), wb)
  | .forLoop i c n b =>
    let (ri, wi) := stmtCheckVar x i
    let (rn, _) := stmtCheckVar x n
    let (rb, _) := stmtCheckVar x b
    (ri || (!wi && ((exprNames c).contains x || rb || rn)), wi)

def stmtListCheckVar (x : String) : List Stmt → Bool × Bool
  | [] => (false, false)
  | s :: ss =>
    let (r1, w1) := stmtCheckVar x s
    let (r2, w2) := stmtListCheckVar x ss
    (r1 || (!w1 && r2), w1 || w2)
end

def paramNames : List Parameter → List String
  | [] => []
  | p :: ps => p.toVariable.name :: paramNames ps

def varNames : List Variable → List String
  | [] => []
  | v :: vs => v.name :: varNames vs

def routineLocals (r : Routine) : List String :=
  paramNames r.parameters ++ varNames r.locals

/-- Every grain routine writes only to its locals or `av1AllGrainWritten`, calls only
`av1GrainFns ∪ av1GrainPureHelpers`, and has no forbidden side effect. -/
def grainRoutineConfined (r : Routine) : Bool :=
  let locs := routineLocals r
  let body := r.body
  (stmtWritesList body).all (fun x => locs.contains x || av1AllGrainWritten.contains x) &&
  (stmtCallsList body).all (fun f => av1GrainFns.contains f || av1GrainPureHelpers.contains f) &&
  !stmtListHasForbiddenEffect body

mutual
def exprAllNames (p : String → Bool) : Expr → Bool
  | .num _ | .decimal .. => true
  | .name x => p x
  | .paren e | .before _ e | .there e | .every e | .after e _ => exprAllNames p e
  | .between _ a b | .at a b | .set a b => exprAllNames p a && exprAllNames p b
  | .choice c a b => exprAllNames p c && exprAllNames p a && exprAllNames p b
  | .list es | .call _ es => exprListAllNames p es

def exprListAllNames (p : String → Bool) : List Expr → Bool
  | [] => true
  | e :: es => exprAllNames p e && exprListAllNames p es
end

mutual
def exprAllCalls (p : String → Bool) : Expr → Bool
  | .num _ | .decimal .. | .name _ => true
  | .paren e | .before _ e | .there e | .every e | .after e _ => exprAllCalls p e
  | .between _ a b | .at a b | .set a b => exprAllCalls p a && exprAllCalls p b
  | .choice c a b => exprAllCalls p c && exprAllCalls p a && exprAllCalls p b
  | .list es => exprListAllCalls p es
  | .call f es => p f && exprListAllCalls p es

def exprListAllCalls (p : String → Bool) : List Expr → Bool
  | [] => true
  | e :: es => exprAllCalls p e && exprListAllCalls p es
end

mutual
def outputAllCalls (p : String → Bool) : List Output → Bool
  | [] => true
  | o :: os => exprAllCalls p o.to && outputAllCalls p os

def stmtAllCalls (p : String → Bool) : Stmt → Bool
  | .skip | .leave => true
  | .step e | .require e | .forget e => exprAllCalls p e
  | .assign a _ b | .copy a b => exprAllCalls p a && exprAllCalls p b
  | .read e none => exprAllCalls p e
  | .read e (some how) => exprAllCalls p e && exprAllCalls p how
  | .invoke fn ins outs => p fn && exprListAllCalls p ins && outputAllCalls p outs
  | .block ss | .said _ ss => stmtListAllCalls p ss
  | .branch c y n => exprAllCalls p c && stmtAllCalls p y && stmtAllCalls p n
  | .whileLoop c b | .doLoop b c => exprAllCalls p c && stmtAllCalls p b
  | .forLoop i c n b => stmtAllCalls p i && exprAllCalls p c && stmtAllCalls p n && stmtAllCalls p b
  | .give none => true
  | .give (some e) => exprAllCalls p e

def stmtListAllCalls (p : String → Bool) : List Stmt → Bool
  | [] => true
  | s :: ss => stmtAllCalls p s && stmtListAllCalls p ss
end

mutual
def outputAllWrites (p : String → Bool) : List Output → Bool
  | [] => true
  | o :: os =>
    (match exprBase? o.to with | some x => p x | none => true) && outputAllWrites p os

def stmtAllWrites (p : String → Bool) : Stmt → Bool
  | .skip | .leave | .give _ | .step _ | .require _ => true
  | .forget e => match exprBase? e with | some x => p x | none => true
  | .assign a _ _ | .copy a _ | .read a _ => match exprBase? a with | some x => p x | none => true
  | .invoke _ _ outs => outputAllWrites p outs
  | .block ss | .said _ ss => stmtListAllWrites p ss
  | .branch _ y n => stmtAllWrites p y && stmtAllWrites p n
  | .whileLoop _ b | .doLoop b _ => stmtAllWrites p b
  | .forLoop i _ n b => stmtAllWrites p i && stmtAllWrites p n && stmtAllWrites p b

def stmtListAllWrites (p : String → Bool) : List Stmt → Bool
  | [] => true
  | s :: ss => stmtAllWrites p s && stmtListAllWrites p ss
end

mutual
def stmtAllReadsNoShow (p : String → Bool) : Stmt → Bool
  | .skip | .leave => true
  | .step (.call "show" _) => true
  | .step e | .require e | .forget e => exprAllNames p e
  | .assign (.name _) .is b | .copy (.name _) b => exprAllNames p b
  | .assign a _ b | .copy a b => exprAllNames p a && exprAllNames p b
  | .read _ none => true
  | .read _ (some how) => exprAllNames p how
  | .invoke _ ins _ => exprListAllNames p ins
  | .block ss | .said _ ss => stmtListAllReadsNoShow p ss
  | .branch c y n => exprAllNames p c && stmtAllReadsNoShow p y && stmtAllReadsNoShow p n
  | .whileLoop c b | .doLoop b c => exprAllNames p c && stmtAllReadsNoShow p b
  | .forLoop i c n b =>
    stmtAllReadsNoShow p i && exprAllNames p c && stmtAllReadsNoShow p n && stmtAllReadsNoShow p b
  | .give none => true
  | .give (some e) => exprAllNames p e

def stmtListAllReadsNoShow (p : String → Bool) : List Stmt → Bool
  | [] => true
  | s :: ss => stmtAllReadsNoShow p s && stmtListAllReadsNoShow p ss
end

/-- Every non-grain routine avoids `av1GrainOnlyVars` and `"Without_Grain"`, only
`intermediate_output_preparation_process` writes `av1OutVars`, only `output_process` calls
`film_grain_synthesis_process`, and any routine where `"v"` is shared writes `"v"` before
reading it on every path. -/
def nonGrainRoutineIsolated (r : Routine) : Bool :=
  if av1GrainFns.contains r.function.name then true
  else
    let locs := routineLocals r
    let body := r.body
    let isOutProc := r.function.name == "process_7_18_2"
    let isOutput := r.function.name == "process_7_18_1"
    let varOk (x : String) : Bool :=
      locs.contains x ||
      (!av1GrainOnlyVars.contains x && x != "Without_Grain" &&
       (isOutProc || !av1OutVars.contains x))
    let callOk (f : String) : Bool :=
      if isOutput then !av1GrainFns.contains f || f == "process_7_18_3_1"
      else !av1GrainFns.contains f
    stmtListAllWrites varOk body &&
    stmtListAllReadsNoShow varOk body &&
    stmtListAllCalls callOk body &&
    (locs.contains "v" || !(stmtListCheckVar "v" body).1)

def av1GrainRoutineCheck (r : Routine) : Bool :=
  if av1GrainFns.contains r.function.name then grainRoutineConfined r else true

def av1ExtendedCheck (r : Routine) : Bool :=
  if r.function.name == "process_7_18_3_1" then
    (match r.before with
     | .branch (.name "Without_Grain") (.give none) .skip :: _ => true
     | _ => false) &&
    grainRoutineConfined r
  else
    nonGrainRoutineIsolated r

def av1VCheck (r : Routine) : Bool :=
  (routineLocals r).contains "v" || !(stmtListCheckVar "v" r.body).1

private theorem list_all_take_drop {α : Type} {p : α → Bool} {l : List α} (k : Nat)
    (h1 : (l.take k).all p = true) (h2 : (l.drop k).all p = true) : l.all p = true := by
  rw [← List.take_append_drop k l, List.all_append, h1, h2]; rfl

private theorem list_all_chunks100_11 {α : Type} {p : α → Bool} {l : List α}
    (h0 : (l.take 100).all p = true)
    (h1 : ((l.drop 100).take 100).all p = true)
    (h2 : (((l.drop 100).drop 100).take 100).all p = true)
    (h3 : ((((l.drop 100).drop 100).drop 100).take 100).all p = true)
    (h4 : (((((l.drop 100).drop 100).drop 100).drop 100).take 100).all p = true)
    (h5 : ((((((l.drop 100).drop 100).drop 100).drop 100).drop 100).take 100).all p = true)
    (h6 : (((((((l.drop 100).drop 100).drop 100).drop 100).drop 100).drop 100).take 100).all p = true)
    (h7 : ((((((((l.drop 100).drop 100).drop 100).drop 100).drop 100).drop 100).drop 100).take 100).all p = true)
    (h8 : (((((((((l.drop 100).drop 100).drop 100).drop 100).drop 100).drop 100).drop 100).drop 100).take 100).all p = true)
    (h9 : ((((((((((l.drop 100).drop 100).drop 100).drop 100).drop 100).drop 100).drop 100).drop 100).drop 100).take 100).all p = true)
    (h10 : (((((((((((l.drop 100).drop 100).drop 100).drop 100).drop 100).drop 100).drop 100).drop 100).drop 100).drop 100).take 100).all p = true)
    (hend : (((((((((((l.drop 100).drop 100).drop 100).drop 100).drop 100).drop 100).drop 100).drop 100).drop 100).drop 100).drop 100) = []) :
    l.all p = true :=
  list_all_take_drop 100 h0 <| list_all_take_drop 100 h1 <| list_all_take_drop 100 h2 <|
  list_all_take_drop 100 h3 <| list_all_take_drop 100 h4 <| list_all_take_drop 100 h5 <|
  list_all_take_drop 100 h6 <| list_all_take_drop 100 h7 <| list_all_take_drop 100 h8 <|
  list_all_take_drop 100 h9 <| list_all_take_drop 100 h10 <| by
    rw [hend]; rfl

private theorem list_all_chunks50_9 {α : Type} {p : α → Bool} {l : List α}
    (h0 : (l.take 50).all p = true)
    (h1 : ((l.drop 50).take 50).all p = true)
    (h2 : (((l.drop 50).drop 50).take 50).all p = true)
    (h3 : ((((l.drop 50).drop 50).drop 50).take 50).all p = true)
    (h4 : (((((l.drop 50).drop 50).drop 50).drop 50).take 50).all p = true)
    (h5 : ((((((l.drop 50).drop 50).drop 50).drop 50).drop 50).take 50).all p = true)
    (h6 : (((((((l.drop 50).drop 50).drop 50).drop 50).drop 50).drop 50).take 50).all p = true)
    (h7 : ((((((((l.drop 50).drop 50).drop 50).drop 50).drop 50).drop 50).drop 50).take 50).all p = true)
    (h8 : (((((((((l.drop 50).drop 50).drop 50).drop 50).drop 50).drop 50).drop 50).drop 50).take 50).all p = true)
    (hend : (((((((((l.drop 50).drop 50).drop 50).drop 50).drop 50).drop 50).drop 50).drop 50).drop 50) = []) :
    l.all p = true :=
  list_all_take_drop 50 h0 <| list_all_take_drop 50 h1 <| list_all_take_drop 50 h2 <|
  list_all_take_drop 50 h3 <| list_all_take_drop 50 h4 <| list_all_take_drop 50 h5 <|
  list_all_take_drop 50 h6 <| list_all_take_drop 50 h7 <| list_all_take_drop 50 h8 <| by
    rw [hend]; rfl

/-! ### Kernel-Checked Concrete AV1 Theorems -/

/-- None of the 13 non-local variables written by AV1 film grain synthesis is any of the 21
reference-frame storage/metadata variables or `"Without_Grain"`. -/
theorem av1_grain_written_disjoint_ref :
    av1AllGrainWritten.all (fun x => !av1RefVars.contains x && x != "Without_Grain") = true := by
  decide

/-- `"Without_Grain"` is not present in the base AV1 specification program; it is added only
by `Codecs.Av1.extended`. -/
theorem av1_without_grain_not_in_base :
    Codecs.Av1.program.shared.all (fun v => v.name != "Without_Grain") = true :=
  list_all_chunks100_11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Every grain synthesis routine in `Codecs.Av1.routines` (all 9 in `S7_18.lean`) is
write-confined to `av1AllGrainWritten` (plus locals), calls only `av1GrainFns ∪
av1GrainPureHelpers`, and has no `read`/`require`/`forget`/`read_bit`/`advance`/`limit`/`show`. -/
theorem av1_grain_routines_confined :
    Codecs.Av1.routines.all av1GrainRoutineCheck = true :=
  list_all_chunks50_9
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The 3 pure helper routines called by film grain synthesis (`Round2`, `Clip3`, `Clip1` in
`S4_7.lean`) write no shared variables, call only pure helpers, and have no side effects. -/
theorem av1_grain_helpers_pure :
    (stmtWritesList Codecs.Av1.Round2.body).isEmpty = true ∧
    (stmtWritesList Codecs.Av1.Clip3.body).isEmpty = true ∧
    (stmtWritesList Codecs.Av1.Clip1.body).isEmpty = true ∧
    !stmtListHasForbiddenEffect Codecs.Av1.Round2.body = true ∧
    !stmtListHasForbiddenEffect Codecs.Av1.Clip3.body = true ∧
    !stmtListHasForbiddenEffect Codecs.Av1.Clip1.body = true ∧
    (stmtCallsList Codecs.Av1.Clip1.body).all (· ∈ av1GrainPureHelpers) = true ∧
    (stmtCallsList Codecs.Av1.Clip3.body).all (· ∈ av1GrainPureHelpers) = true ∧
    (stmtCallsList Codecs.Av1.Round2.body).all (· ∈ av1GrainPureHelpers) = true := by
  decide

/-- `process_7_18_1` (§7.18.1) prepares `OutY`/`OutU`/`OutV`, conditionally invokes
`process_7_18_3_1` with 4 value args and 0 outputs, then calls `show`. -/
theorem av1_output_process_structure :
    ∃ s1 s2 s3,
      Codecs.Av1.process_7_18_1.body = [s1, s2, s3] ∧
      (match s1 with
       | .invoke "process_7_18_2" [] _ => True
       | _ => False) ∧
      (match s2 with
       | .branch _ (.block [.invoke "process_7_18_3_1" [_, _, _, _] []]) .skip => True
       | _ => False) ∧
      (match s3 with
       | .step (.call "show" _) => True
       | _ => False) := by
  refine ⟨_, _, _, rfl, trivial, trivial, trivial⟩

/-- `process_7_4` (§7.4) invokes `process_7_20` before
`process_7_18_1`, and after `process_7_18_1` only executes `forget RefFrames`. -/
theorem av1_wrapup_order :
    ∃ pre sRef sOut,
      Codecs.Av1.process_7_4.body =
        [pre, sRef, sOut, .forget (.name "RefFrames")] ∧
      sRef = .invoke "process_7_20" [] [] ∧
      (match sOut with
       | .branch _ (.block [.invoke "process_7_18_1" [] []]) .skip => True
       | _ => False) ∧
      "RefFrames" ∉ av1AllGrainWritten := by
  refine ⟨_, _, _, rfl, rfl, trivial, by decide⟩

private def nonGrainRoutineNoV (r : Routine) : Bool :=
  if av1GrainFns.contains r.function.name then true
  else
    let locs := routineLocals r
    let body := r.body
    let isOutProc := r.function.name == "process_7_18_2"
    let isOutput := r.function.name == "process_7_18_1"
    let varOk (x : String) : Bool :=
      locs.contains x ||
      (!av1GrainOnlyVars.contains x && x != "Without_Grain" &&
       (isOutProc || !av1OutVars.contains x))
    let callOk (f : String) : Bool :=
      if isOutput then !av1GrainFns.contains f || f == "process_7_18_3_1"
      else !av1GrainFns.contains f
    stmtListAllWrites varOk body &&
    stmtListAllReadsNoShow varOk body &&
    stmtListAllCalls callOk body

private theorem nonGrainRoutineIsolated_eq (r : Routine) (hv : av1VCheck r = true) :
    nonGrainRoutineIsolated r = nonGrainRoutineNoV r := by
  unfold nonGrainRoutineIsolated nonGrainRoutineNoV
  unfold av1VCheck at hv
  by_cases hg : av1GrainFns.contains r.function.name = true
  · rw [ite_eq_left hg, ite_eq_left hg]
  · rw [ite_eq_right hg, ite_eq_right hg]
    dsimp only
    rw [hv, Bool.and_true]

private theorem all_noV_chunk0 :
    (Codecs.Av1.routines.take 50).all nonGrainRoutineNoV = true := by decide +kernel
private theorem all_noV_chunk1 :
    ((Codecs.Av1.routines.drop 50).take 50).all nonGrainRoutineNoV = true := by decide +kernel
private theorem all_noV_chunk2 :
    ((Codecs.Av1.routines.drop 50 |>.drop 50).take 50).all nonGrainRoutineNoV = true := by decide +kernel
private theorem all_noV_chunk3 :
    ((Codecs.Av1.routines.drop 50 |>.drop 50 |>.drop 50).take 50).all nonGrainRoutineNoV = true := by decide +kernel
private theorem all_noV_chunk4 :
    ((Codecs.Av1.routines.drop 50 |>.drop 50 |>.drop 50 |>.drop 50).take 50).all nonGrainRoutineNoV = true := by decide +kernel
private theorem all_noV_chunk5 :
    ((Codecs.Av1.routines.drop 50 |>.drop 50 |>.drop 50 |>.drop 50 |>.drop 50).take 50).all nonGrainRoutineNoV = true := by decide +kernel
private theorem all_noV_chunk6 :
    ((Codecs.Av1.routines.drop 50 |>.drop 50 |>.drop 50 |>.drop 50 |>.drop 50 |>.drop 50).take 50).all nonGrainRoutineNoV = true := by decide +kernel
private theorem all_noV_chunk7 :
    ((Codecs.Av1.routines.drop 50 |>.drop 50 |>.drop 50 |>.drop 50 |>.drop 50 |>.drop 50 |>.drop 50).take 50).all nonGrainRoutineNoV = true := by decide +kernel
private theorem all_noV_chunk8 :
    ((Codecs.Av1.routines.drop 50 |>.drop 50 |>.drop 50 |>.drop 50 |>.drop 50 |>.drop 50 |>.drop 50 |>.drop 50).take 50).all nonGrainRoutineNoV = true := by decide +kernel
private theorem all_routines_end :
    (Codecs.Av1.routines.drop 50 |>.drop 50 |>.drop 50 |>.drop 50 |>.drop 50 |>.drop 50 |>.drop 50 |>.drop 50 |>.drop 50) = [] := by decide +kernel

/-- Every single one of the 405 routines in `Codecs.Av1.routines` whose `"v"` resolves to
the shared slot `"v"` writes `"v"` before reading it on every path. -/
theorem av1_all_routines_v_write_before_read :
    Codecs.Av1.routines.all av1VCheck = true :=
  list_all_chunks50_9
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Across all 405 routines in `Codecs.Av1.routines`, every non-grain routine avoids
`av1GrainOnlyVars` and `"Without_Grain"`, only `process_7_18_2`
writes `OutY`/`OutU`/`OutV`, only `process_7_18_1` calls `process_7_18_3_1`,
and every routine whose `"v"` is shared writes `"v"` locally before reading it. -/
theorem av1_all_non_grain_routines_isolated :
    Codecs.Av1.routines.all nonGrainRoutineIsolated = true := by
  have hnoV : Codecs.Av1.routines.all nonGrainRoutineNoV = true :=
    list_all_chunks50_9
      all_noV_chunk0 all_noV_chunk1 all_noV_chunk2 all_noV_chunk3 all_noV_chunk4
      all_noV_chunk5 all_noV_chunk6 all_noV_chunk7 all_noV_chunk8 all_routines_end
  rw [List.all_eq_true] at hnoV ⊢
  intro r hr
  rw [nonGrainRoutineIsolated_eq r (List.all_eq_true.mp av1_all_routines_v_write_before_read r hr)]
  exact hnoV r hr

private theorem stmtListAllWrites_append {p : String → Bool} {a b : List Stmt}
    (ha : stmtListAllWrites p a = true) (hb : stmtListAllWrites p b = true) :
    stmtListAllWrites p (a ++ b) = true := by
  induction a with
  | nil => exact hb
  | cons s rest ih =>
    simp only [List.cons_append, stmtListAllWrites, Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1, ih ha.2⟩

private theorem stmtListAllReadsNoShow_append {p : String → Bool} {a b : List Stmt}
    (ha : stmtListAllReadsNoShow p a = true) (hb : stmtListAllReadsNoShow p b = true) :
    stmtListAllReadsNoShow p (a ++ b) = true := by
  induction a with
  | nil => exact hb
  | cons s rest ih =>
    simp only [List.cons_append, stmtListAllReadsNoShow, Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1, ih ha.2⟩

private theorem stmtListAllCalls_append {p : String → Bool} {a b : List Stmt}
    (ha : stmtListAllCalls p a = true) (hb : stmtListAllCalls p b = true) :
    stmtListAllCalls p (a ++ b) = true := by
  induction a with
  | nil => exact hb
  | cons s rest ih =>
    simp only [List.cons_append, stmtListAllCalls, Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1, ih ha.2⟩

private theorem stmtListCheckVar_append_no_v {x : String} {a b : List Stmt}
    (ha : (stmtListCheckVar x a).1 = false) (hb : (stmtListCheckVar x b).1 = false) :
    (stmtListCheckVar x (a ++ b)).1 = false := by
  induction a with
  | nil => exact hb
  | cons s rest ih =>
    simp only [List.cons_append, stmtListCheckVar, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      Bool.not_eq_false'] at ha ⊢
    refine ⟨ha.1, ?_⟩
    rcases ha.2 with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (ih h2)

private theorem nonGrainRoutineIsolated_also {r : Routine} {pre post : List Stmt}
    (hr : nonGrainRoutineIsolated r = true)
    (hnotGrain : av1GrainFns.contains r.function.name = false)
    (hpreW : stmtListAllWrites (fun x =>
      (routineLocals r).contains x ||
      (!av1GrainOnlyVars.contains x && x != "Without_Grain" &&
       ((r.function.name == "process_7_18_2") || !av1OutVars.contains x))) pre = true)
    (hpostW : stmtListAllWrites (fun x =>
      (routineLocals r).contains x ||
      (!av1GrainOnlyVars.contains x && x != "Without_Grain" &&
       ((r.function.name == "process_7_18_2") || !av1OutVars.contains x))) post = true)
    (hpreR : stmtListAllReadsNoShow (fun x =>
      (routineLocals r).contains x ||
      (!av1GrainOnlyVars.contains x && x != "Without_Grain" &&
       ((r.function.name == "process_7_18_2") || !av1OutVars.contains x))) pre = true)
    (hpostR : stmtListAllReadsNoShow (fun x =>
      (routineLocals r).contains x ||
      (!av1GrainOnlyVars.contains x && x != "Without_Grain" &&
       ((r.function.name == "process_7_18_2") || !av1OutVars.contains x))) post = true)
    (hpreC : stmtListAllCalls (fun f =>
      if (r.function.name == "process_7_18_1") then !av1GrainFns.contains f || f == "process_7_18_3_1"
      else !av1GrainFns.contains f) pre = true)
    (hpostC : stmtListAllCalls (fun f =>
      if (r.function.name == "process_7_18_1") then !av1GrainFns.contains f || f == "process_7_18_3_1"
      else !av1GrainFns.contains f) post = true)
    (hpreV : (stmtListCheckVar "v" pre).1 = false)
    (hpostV : (stmtListCheckVar "v" post).1 = false) :
    nonGrainRoutineIsolated { r with before := pre ++ r.before, after := r.after ++ post } = true := by
  have hbody : ({ r with before := pre ++ r.before, after := r.after ++ post } : Routine).body =
      pre ++ r.body ++ post := by
    simp [Routine.body, List.append_assoc]
  unfold nonGrainRoutineIsolated at hr ⊢
  simp only [hnotGrain, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hr ⊢
  have hloc : routineLocals { r with before := pre ++ r.before, after := r.after ++ post } =
      routineLocals r := rfl
  rw [hloc, hbody]
  refine ⟨⟨⟨stmtListAllWrites_append (stmtListAllWrites_append hpreW hr.1.1.1) hpostW,
            stmtListAllReadsNoShow_append (stmtListAllReadsNoShow_append hpreR hr.1.1.2) hpostR⟩,
           stmtListAllCalls_append (stmtListAllCalls_append hpreC hr.1.2) hpostC⟩, ?_⟩
  rcases Bool.or_eq_true _ _ |>.mp hr.2 with hlocv | hchk
  · exact Bool.or_eq_true_iff.mpr (Or.inl hlocv)
  · simp only [Bool.not_eq_true'] at hchk
    refine Bool.or_eq_true_iff.mpr (Or.inr ?_)
    have hres : (stmtListCheckVar "v" (pre ++ r.body ++ post)).1 = false :=
      stmtListCheckVar_append_no_v (stmtListCheckVar_append_no_v hpreV hchk) hpostV
    rw [hres]; rfl

mutual
private theorem exprAllNames_mono {p q : String → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ e, exprAllNames p e = true → exprAllNames q e = true
  | .num _, _ | .decimal .., _ => rfl
  | .name x, he => h x he
  | .paren e, he | .before _ e, he | .there e, he | .every e, he | .after e _, he =>
    exprAllNames_mono h e he
  | .between _ a b, he | .at a b, he | .set a b, he => by
    simp only [exprAllNames, Bool.and_eq_true] at he ⊢
    exact ⟨exprAllNames_mono h a he.1, exprAllNames_mono h b he.2⟩
  | .choice c a b, he => by
    simp only [exprAllNames, Bool.and_eq_true] at he ⊢
    exact ⟨⟨exprAllNames_mono h c he.1.1, exprAllNames_mono h a he.1.2⟩, exprAllNames_mono h b he.2⟩
  | .list es, he | .call _ es, he => exprListAllNames_mono h es he

private theorem exprListAllNames_mono {p q : String → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ es, exprListAllNames p es = true → exprListAllNames q es = true
  | [], _ => rfl
  | e :: es, he => by
    simp only [exprListAllNames, Bool.and_eq_true] at he ⊢
    exact ⟨exprAllNames_mono h e he.1, exprListAllNames_mono h es he.2⟩
end

mutual
private theorem exprAllCalls_mono {p q : String → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ e, exprAllCalls p e = true → exprAllCalls q e = true
  | .num _, _ | .decimal .., _ | .name _, _ => rfl
  | .paren e, he | .before _ e, he | .there e, he | .every e, he | .after e _, he =>
    exprAllCalls_mono h e he
  | .between _ a b, he | .at a b, he | .set a b, he => by
    simp only [exprAllCalls, Bool.and_eq_true] at he ⊢
    exact ⟨exprAllCalls_mono h a he.1, exprAllCalls_mono h b he.2⟩
  | .choice c a b, he => by
    simp only [exprAllCalls, Bool.and_eq_true] at he ⊢
    exact ⟨⟨exprAllCalls_mono h c he.1.1, exprAllCalls_mono h a he.1.2⟩, exprAllCalls_mono h b he.2⟩
  | .list es, he => exprListAllCalls_mono h es he
  | .call f es, he => by
    simp only [exprAllCalls, Bool.and_eq_true] at he ⊢
    exact ⟨h f he.1, exprListAllCalls_mono h es he.2⟩

private theorem exprListAllCalls_mono {p q : String → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ es, exprListAllCalls p es = true → exprListAllCalls q es = true
  | [], _ => rfl
  | e :: es, he => by
    simp only [exprListAllCalls, Bool.and_eq_true] at he ⊢
    exact ⟨exprAllCalls_mono h e he.1, exprListAllCalls_mono h es he.2⟩
end

mutual
private theorem outputAllCalls_mono {p q : String → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ os, outputAllCalls p os = true → outputAllCalls q os = true
  | [], _ => rfl
  | o :: os, ho => by
    simp only [outputAllCalls, Bool.and_eq_true] at ho ⊢
    exact ⟨exprAllCalls_mono h o.to ho.1, outputAllCalls_mono h os ho.2⟩

private theorem stmtAllCalls_mono {p q : String → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ s, stmtAllCalls p s = true → stmtAllCalls q s = true
  | .skip, _ | .leave, _ | .give none, _ => rfl
  | .step e, hs | .require e, hs | .forget e, hs | .read e none, hs | .give (some e), hs =>
    exprAllCalls_mono h e hs
  | .assign a _ b, hs | .copy a b, hs | .read a (some b), hs => by
    simp only [stmtAllCalls, Bool.and_eq_true] at hs ⊢
    exact ⟨exprAllCalls_mono h a hs.1, exprAllCalls_mono h b hs.2⟩
  | .invoke fn ins outs, hs => by
    simp only [stmtAllCalls, Bool.and_eq_true] at hs ⊢
    exact ⟨⟨h fn hs.1.1, exprListAllCalls_mono h ins hs.1.2⟩, outputAllCalls_mono h outs hs.2⟩
  | .block ss, hs | .said _ ss, hs => stmtListAllCalls_mono h ss hs
  | .branch c y n, hs => by
    simp only [stmtAllCalls, Bool.and_eq_true] at hs ⊢
    exact ⟨⟨exprAllCalls_mono h c hs.1.1, stmtAllCalls_mono h y hs.1.2⟩, stmtAllCalls_mono h n hs.2⟩
  | .whileLoop c b, hs | .doLoop b c, hs => by
    simp only [stmtAllCalls, Bool.and_eq_true] at hs ⊢
    first
    | exact ⟨exprAllCalls_mono h c hs.1, stmtAllCalls_mono h b hs.2⟩
    | exact ⟨stmtAllCalls_mono h b hs.1, exprAllCalls_mono h c hs.2⟩
  | .forLoop i c n b, hs => by
    simp only [stmtAllCalls, Bool.and_eq_true] at hs ⊢
    exact ⟨⟨⟨stmtAllCalls_mono h i hs.1.1.1, exprAllCalls_mono h c hs.1.1.2⟩,
            stmtAllCalls_mono h n hs.1.2⟩, stmtAllCalls_mono h b hs.2⟩

private theorem stmtListAllCalls_mono {p q : String → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ ss, stmtListAllCalls p ss = true → stmtListAllCalls q ss = true
  | [], _ => rfl
  | s :: ss, hs => by
    simp only [stmtListAllCalls, Bool.and_eq_true] at hs ⊢
    exact ⟨stmtAllCalls_mono h s hs.1, stmtListAllCalls_mono h ss hs.2⟩
end

mutual
private theorem outputAllWrites_mono {p q : String → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ os, outputAllWrites p os = true → outputAllWrites q os = true
  | [], _ => rfl
  | o :: os, ho => by
    simp only [outputAllWrites, Bool.and_eq_true] at ho ⊢
    refine ⟨?_, outputAllWrites_mono h os ho.2⟩
    cases hx : exprBase? o.to with
    | none => rfl
    | some x => have h1 := ho.1; rw [hx] at h1; exact h x h1

private theorem stmtAllWrites_mono {p q : String → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ s, stmtAllWrites p s = true → stmtAllWrites q s = true
  | .skip, _ | .leave, _ | .give _, _ | .step _, _ | .require _, _ => rfl
  | .forget e, hs | .assign e _ _, hs | .copy e _, hs | .read e _, hs => by
    simp only [stmtAllWrites] at hs ⊢
    cases hx : exprBase? e with
    | none => rfl
    | some x => rw [hx] at hs; exact h x hs
  | .invoke _ _ outs, hs => outputAllWrites_mono h outs hs
  | .block ss, hs | .said _ ss, hs => stmtListAllWrites_mono h ss hs
  | .branch _ y n, hs => by
    simp only [stmtAllWrites, Bool.and_eq_true] at hs ⊢
    exact ⟨stmtAllWrites_mono h y hs.1, stmtAllWrites_mono h n hs.2⟩
  | .whileLoop _ b, hs | .doLoop b _, hs => stmtAllWrites_mono h b hs
  | .forLoop i _ n b, hs => by
    simp only [stmtAllWrites, Bool.and_eq_true] at hs ⊢
    exact ⟨⟨stmtAllWrites_mono h i hs.1.1, stmtAllWrites_mono h n hs.1.2⟩, stmtAllWrites_mono h b hs.2⟩

private theorem stmtListAllWrites_mono {p q : String → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ ss, stmtListAllWrites p ss = true → stmtListAllWrites q ss = true
  | [], _ => rfl
  | s :: ss, hs => by
    simp only [stmtListAllWrites, Bool.and_eq_true] at hs ⊢
    exact ⟨stmtAllWrites_mono h s hs.1, stmtListAllWrites_mono h ss hs.2⟩
end

mutual
private theorem stmtAllReadsNoShow_mono {p q : String → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ s, stmtAllReadsNoShow p s = true → stmtAllReadsNoShow q s = true
  | .skip, _ | .leave, _ | .step (.call "show" _), _ | .read _ none, _ | .give none, _ => rfl
  | .step e, hs => by
    cases e with
    | call f es =>
      by_cases hshow : f = "show"
      · subst hshow; rfl
      · have hne : ∀ (r : String → Bool),
            stmtAllReadsNoShow r (.step (.call f es)) = exprAllNames r (.call f es) := by
          intro r
          have hdef := stmtAllReadsNoShow.eq_def r (.step (.call f es))
          split at hdef <;> simp_all
        rw [hne p] at hs; rw [hne q]; exact exprAllNames_mono h _ hs
    | _ => exact exprAllNames_mono h _ hs
  | .require e, hs | .forget e, hs | .read _ (some e), hs | .give (some e), hs =>
    exprAllNames_mono h e hs
  | .assign a m b, hs => by
    cases a with
    | name x =>
      cases m with
      | is => exact exprAllNames_mono h b hs
      | _ =>
        simp only [stmtAllReadsNoShow, Bool.and_eq_true] at hs ⊢
        exact ⟨exprAllNames_mono h (.name x) hs.1, exprAllNames_mono h b hs.2⟩
    | _ =>
      simp only [stmtAllReadsNoShow, Bool.and_eq_true] at hs ⊢
      exact ⟨exprAllNames_mono h _ hs.1, exprAllNames_mono h b hs.2⟩
  | .copy a b, hs => by
    cases a with
    | name _ => exact exprAllNames_mono h b hs
    | _ =>
      simp only [stmtAllReadsNoShow, Bool.and_eq_true] at hs ⊢
      exact ⟨exprAllNames_mono h _ hs.1, exprAllNames_mono h b hs.2⟩
  | .invoke _ ins _, hs => exprListAllNames_mono h ins hs
  | .block ss, hs | .said _ ss, hs => stmtListAllReadsNoShow_mono h ss hs
  | .branch c y n, hs => by
    simp only [stmtAllReadsNoShow, Bool.and_eq_true] at hs ⊢
    exact ⟨⟨exprAllNames_mono h c hs.1.1, stmtAllReadsNoShow_mono h y hs.1.2⟩,
           stmtAllReadsNoShow_mono h n hs.2⟩
  | .whileLoop c b, hs | .doLoop b c, hs => by
    simp only [stmtAllReadsNoShow, Bool.and_eq_true] at hs ⊢
    first
    | exact ⟨exprAllNames_mono h c hs.1, stmtAllReadsNoShow_mono h b hs.2⟩
    | exact ⟨stmtAllReadsNoShow_mono h b hs.1, exprAllNames_mono h c hs.2⟩
  | .forLoop i c n b, hs => by
    simp only [stmtAllReadsNoShow, Bool.and_eq_true] at hs ⊢
    exact ⟨⟨⟨stmtAllReadsNoShow_mono h i hs.1.1.1, exprAllNames_mono h c hs.1.1.2⟩,
            stmtAllReadsNoShow_mono h n hs.1.2⟩, stmtAllReadsNoShow_mono h b hs.2⟩

private theorem stmtListAllReadsNoShow_mono {p q : String → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ ss, stmtListAllReadsNoShow p ss = true → stmtListAllReadsNoShow q ss = true
  | [], _ => rfl
  | s :: ss, hs => by
    simp only [stmtListAllReadsNoShow, Bool.and_eq_true] at hs ⊢
    exact ⟨stmtAllReadsNoShow_mono h s hs.1, stmtListAllReadsNoShow_mono h ss hs.2⟩
end

private theorem av1_also_step_preserves {name : String} {pre post : List Stmt} {l : List Routine}
    (h : l.all av1ExtendedCheck = true)
    (hnotGrain : av1GrainFns.contains name = false)
    (hnoName : name ≠ "process_7_18_3_1")
    (hpreW : stmtListAllWrites (fun x =>
      !av1GrainOnlyVars.contains x && x != "Without_Grain" && !av1OutVars.contains x) pre = true)
    (hpostW : stmtListAllWrites (fun x =>
      !av1GrainOnlyVars.contains x && x != "Without_Grain" && !av1OutVars.contains x) post = true)
    (hpreR : stmtListAllReadsNoShow (fun x =>
      !av1GrainOnlyVars.contains x && x != "Without_Grain" && !av1OutVars.contains x) pre = true)
    (hpostR : stmtListAllReadsNoShow (fun x =>
      !av1GrainOnlyVars.contains x && x != "Without_Grain" && !av1OutVars.contains x) post = true)
    (hpreC : stmtListAllCalls (fun f => !av1GrainFns.contains f) pre = true)
    (hpostC : stmtListAllCalls (fun f => !av1GrainFns.contains f) post = true)
    (hpreV : (stmtListCheckVar "v" pre).1 = false)
    (hpostV : (stmtListCheckVar "v" post).1 = false) :
    (l.map fun r => if r.function.name = name then { r with before := pre ++ r.before, after := r.after ++ post } else r).all av1ExtendedCheck = true := by
  rw [List.all_eq_true] at h ⊢
  intro r' hr'
  obtain ⟨r, hrmem, rfl⟩ := List.mem_map.mp hr'
  have hr := h r hrmem
  by_cases heq : r.function.name = name
  · simp only [heq, ite_true]
    have hnotEq : ¬ name = "process_7_18_3_1" := hnoName
    unfold av1ExtendedCheck at hr ⊢
    simp only [heq, beq_iff_eq, hnotEq, ↓reduceIte] at hr ⊢
    have hvMono : ∀ (x : String),
        (!av1GrainOnlyVars.contains x && x != "Without_Grain" && !av1OutVars.contains x) = true →
        ((routineLocals r).contains x ||
          (!av1GrainOnlyVars.contains x && x != "Without_Grain" &&
           ((r.function.name == "process_7_18_2") || !av1OutVars.contains x))) = true := by
      intro x hx
      simp only [Bool.and_eq_true] at hx
      rw [hx.1.1, hx.1.2, hx.2]
      simp
    have hcMono : ∀ (f : String),
        (!av1GrainFns.contains f) = true →
        (if (r.function.name == "process_7_18_1")
         then !av1GrainFns.contains f || f == "process_7_18_3_1"
         else !av1GrainFns.contains f) = true := by
      intro f hf
      by_cases ho : (r.function.name == "process_7_18_1") = true
      · rw [ite_eq_left ho, hf]; rfl
      · rw [ite_eq_right ho]; exact hf
    exact nonGrainRoutineIsolated_also hr (by simpa [heq] using hnotGrain)
      (stmtListAllWrites_mono hvMono pre hpreW) (stmtListAllWrites_mono hvMono post hpostW)
      (stmtListAllReadsNoShow_mono hvMono pre hpreR) (stmtListAllReadsNoShow_mono hvMono post hpostR)
      (stmtListAllCalls_mono hcMono pre hpreC) (stmtListAllCalls_mono hcMono post hpostC)
      hpreV hpostV
  · simp only [heq, ite_false]; exact hr

private theorem av1_extended_base_ok :
    (Codecs.Av1.routines.map fun r =>
      if r.function.name = "process_7_18_3_1"
      then { r with before := [Stmt.branch (Expr.name "Without_Grain") (Stmt.give none) Stmt.skip] ++ r.before, after := r.after ++ [] }
      else r).all av1ExtendedCheck = true := by
  rw [List.all_eq_true]
  intro r' hr'
  obtain ⟨r, hrmem, rfl⟩ := List.mem_map.mp hr'
  by_cases heq : r.function.name = "process_7_18_3_1"
  · simp only [heq, ite_true]
    have hconf := List.all_eq_true.mp av1_grain_routines_confined r hrmem
    unfold av1GrainRoutineCheck at hconf
    have hmem : av1GrainFns.contains r.function.name = true := by
      rw [heq]; decide
    simp only [hmem, ↓reduceIte] at hconf
    unfold av1ExtendedCheck
    simp only [heq, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true]
    refine ⟨rfl, ?_⟩
    unfold grainRoutineConfined at hconf ⊢
    simp only [Routine.body, List.append_nil, List.singleton_append, Bool.and_eq_true] at hconf ⊢
    have hloc : routineLocals
        { r with before := Stmt.branch (Expr.name "Without_Grain") (Stmt.give none) Stmt.skip :: r.before } =
        routineLocals r := rfl
    rw [hloc]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [List.cons_append, stmtWritesList, stmtWrites, List.nil_append]
      exact hconf.1.1
    · simp only [List.cons_append, stmtCallsList, stmtCalls, exprCalls, List.nil_append]
      exact hconf.1.2
    · simp only [List.cons_append, stmtListHasForbiddenEffect, stmtHasForbiddenEffect, Bool.false_or]
      exact hconf.2
  · simp only [heq, ite_false]
    unfold av1ExtendedCheck
    simp [heq, List.all_eq_true.mp av1_all_non_grain_routines_isolated r hrmem]

/-- `Codecs.Av1.extended` prepends `[.branch (.name "Without_Grain") (.give none) .skip]` to
`process_7_18_3_1` and adds no writes or grain-variable references anywhere else. -/
theorem av1_extended_grain_guard :
    Codecs.Av1.extended.routines.all av1ExtendedCheck = true := by
  unfold Codecs.Av1.extended Program.with Program.also
  have h0 : Codecs.Av1.program.routines = Codecs.Av1.routines := rfl
  dsimp only
  rw [h0]
  have hswap : ∀ {n₁ n₂ : String} {pre₁ post₁ pre₂ post₂ : List Stmt} (l : List Routine),
      n₁ ≠ n₂ →
      (l.map fun r => if r.function.name = n₂ then { r with before := pre₂ ++ r.before, after := r.after ++ post₂ } else r).map
        (fun r => if r.function.name = n₁ then { r with before := pre₁ ++ r.before, after := r.after ++ post₁ } else r) =
      (l.map fun r => if r.function.name = n₁ then { r with before := pre₁ ++ r.before, after := r.after ++ post₁ } else r).map
        (fun r => if r.function.name = n₂ then { r with before := pre₂ ++ r.before, after := r.after ++ post₂ } else r) := by
    intro n₁ n₂ pre₁ post₁ pre₂ post₂ l hne
    induction l with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons, ih]
      congr 1
      by_cases h1 : r.function.name = n₁
      · by_cases h2 : r.function.name = n₂
        · exact absurd (h1.symm.trans h2) hne
        · simp [h1, hne]
      · by_cases h2 : r.function.name = n₂
        · simp [h2, hne.symm]
        · simp [h1, h2]
  rw [hswap (n₁ := "process_7_18_3_1") (n₂ := "compute_image_size")
        Codecs.Av1.routines (by decide)]
  refine av1_also_step_preserves ?_ (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine av1_also_step_preserves ?_ (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine av1_also_step_preserves ?_ (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine av1_also_step_preserves ?_ (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact av1_extended_base_ok

end Codecs.FilmGrainProof

namespace Codecs

open Codecs.Notation Codecs.FilmGrainProof

/-- spec 068 FR20: AV1 film grain synthesis only affects displayed output frames and never
modifies any reference frame or subsequent frame decoding state:

1. **General `Codecs.Notation` write confinement (`cmdWritesOnly_preserves_except`)**:
   any command whose shared writes lie in `(gNum, gArr)`, whose shared reference args lie in
   `gArr`, and which performs no I/O/`show`/`stop`/`require`/`limit` preserves all shared
   state outside `(gNum, gArr)`, `input`, and `position`.
2. **General `Without_Grain` gating (`film_grain_call_eq_except`)**: calling a
   `Without_Grain`-guarded synthesis function with `Without_Grain = 0` vs `1` preserves
   `StateEqExceptWg` (all non-grain state, `input`, `position`, `signal`, `why`, leaving
   only `(gNum, gArr)`, `Without_Grain`, and the display buffer `shown` free to differ).
3. **General whole-program bisimulation (`runs_sim_except`)**: running any program whose
   grain closure is write-confined and whose non-grain bodies satisfy `cmdSafe` produces
   `StateEqExceptWg`-equivalent states with and without film grain synthesis.
4. **Concrete AV1 AST proof (kernel-checked on all 405 routines in `Codecs.Av1.routines`
   and `Codecs.Av1.extended`)**:
   - all 9 AV1 film grain routines (`S7_18.lean`) and their pure helpers (`Round2`, `Clip3`,
     `Clip1` in `S4_7.lean`) are write-confined to `av1AllGrainWritten` (disjoint from all
     21 reference-frame variables and from `"Without_Grain"`) and have no side effects;
   - `process_7_18_1` (§7.18.1) runs `process_7_18_3_1` only between
     `process_7_18_2` and `show`;
   - `process_7_4` (§7.4) runs `process_7_20` before
     `process_7_18_1` and only forgets `RefFrames` afterwards;
   - `Codecs.Av1.extended` gates `process_7_18_3_1` with
     `.branch (.name "Without_Grain") (.give none) .skip` and keeps all 405 routines
     isolated from `av1GrainOnlyVars` and `"Without_Grain"`, with only
     `process_7_18_2` writing `OutY`/`OutU`/`OutV` and only
     `process_7_18_1` calling `process_7_18_3_1`;
   - every routine whose `"v"` hits the accidentally-shared slot `"v"` in
     `Codecs/Gen/Av1/Program.lean` writes `"v"` before reading it on every path. -/
theorem film_grain_display_only :
    (∀ {allowedFn gNum gArr : Nat → Bool} {call : Nat → State → State}
        (_ : ∀ f, allowedFn f = true →
          ∀ s, (call f s).signal ≠ .stopped → SharedEqExcept gNum gArr s (call f s))
        (c : Cmd), cmdWritesOnly allowedFn gNum gArr c = true →
          ∀ s, (c.run call s).signal ≠ .stopped → SharedEqExcept gNum gArr s (c.run call s)) ∧
    (∀ {bodies : Array Body} {allowedFn gNum gArr : Nat → Bool}
        {wg grainEntry depth : Nat} {args : List Arg},
        argsNoRef args = true →
        (∀ f, allowedFn f = true →
          ∀ h : f < bodies.size,
            (f = grainEntry →
              ∃ site body, (bodies[f]'h).run =
                .seq (.branch (.shared wg) .give .skip site) body ∧
                cmdWritesOnly allowedFn gNum gArr body = true) ∧
            (f ≠ grainEntry →
              cmdWritesOnly allowedFn gNum gArr (bodies[f]'h).run = true)) →
        allowedFn grainEntry = true →
        gNum wg = false →
        ∀ {s₁ s₂ : State},
          StateEqExceptWg wg gNum gArr s₁ s₂ →
          (framed (runs bodies depth grainEntry) args [] s₁).signal ≠ .stopped →
          StateEqExceptWg wg gNum gArr
            (framed (runs bodies depth grainEntry) args [] s₁)
            (framed (runs bodies depth grainEntry) args [] s₂)) ∧
    (∀ {bodies : Array Body} {allowedFn gNum gArr : Nat → Bool} {wg grainEntry : Nat},
        (∀ f, allowedFn f = true →
          ∀ h : f < bodies.size,
            (f = grainEntry →
              ∃ site body, (bodies[f]'h).run =
                .seq (.branch (.shared wg) .give .skip site) body ∧
                cmdWritesOnly allowedFn gNum gArr body = true) ∧
            (f ≠ grainEntry →
              cmdWritesOnly allowedFn gNum gArr (bodies[f]'h).run = true)) →
        allowedFn grainEntry = true →
        gNum wg = false →
        (∀ f, f ≠ grainEntry →
          ∀ h : f < bodies.size,
            cmdSafe true grainEntry (orSlot wg gNum) gArr (bodies[f]'h).run = true) →
        (∀ d args s, s.sharedNumbers[wg]? = some 0 →
          (framed (runs bodies d grainEntry) args [] s).signal ≠ .stopped) →
        ∀ (depth f : Nat) (s₁ s₂ : State),
          f ≠ grainEntry →
          StateEqExceptWg wg gNum gArr s₁ s₂ →
          StateEqExceptWg wg gNum gArr (runs bodies depth f s₁) (runs bodies depth f s₂)) ∧
    av1AllGrainWritten.all (fun x => !av1RefVars.contains x && x != "Without_Grain") = true ∧
    Codecs.Av1.program.shared.all (fun v => v.name != "Without_Grain") = true ∧
    Codecs.Av1.routines.all av1GrainRoutineCheck = true ∧
    Codecs.Av1.extended.routines.all av1ExtendedCheck = true ∧
    Codecs.Av1.routines.all nonGrainRoutineIsolated = true ∧
    Codecs.Av1.routines.all av1VCheck = true ∧
    (∃ s1 s2 s3,
      Codecs.Av1.process_7_18_1.body = [s1, s2, s3] ∧
      (match s1 with
       | .invoke "process_7_18_2" [] _ => True
       | _ => False) ∧
      (match s2 with
       | .branch _ (.block [.invoke "process_7_18_3_1" [_, _, _, _] []]) .skip => True
       | _ => False) ∧
      (match s3 with
       | .step (.call "show" _) => True
       | _ => False)) ∧
    (∃ pre sRef sOut,
      Codecs.Av1.process_7_4.body =
        [pre, sRef, sOut, .forget (.name "RefFrames")] ∧
      sRef = .invoke "process_7_20" [] [] ∧
      (match sOut with
       | .branch _ (.block [.invoke "process_7_18_1" [] []]) .skip => True
       | _ => False) ∧
      "RefFrames" ∉ av1AllGrainWritten) :=
  ⟨fun hcall c hc s hs => cmdWritesOnly_preserves_except hcall c hc s hs,
   fun hnr hok he hwg _ _ h hs => film_grain_call_eq_except hnr hok he hwg h hs,
   fun hok he hwg ho hns d f s₁ s₂ hf h => runs_sim_except hok he hwg ho hns d f s₁ s₂ hf h,
   av1_grain_written_disjoint_ref,
   av1_without_grain_not_in_base,
   av1_grain_routines_confined,
   av1_extended_grain_guard,
   av1_all_non_grain_routines_isolated,
   av1_all_routines_v_write_before_read,
   av1_output_process_structure,
   av1_wrapup_order⟩

end Codecs
