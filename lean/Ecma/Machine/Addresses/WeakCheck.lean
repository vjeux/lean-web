import Ecma.Machine.Addresses.WeakLines

/-!
# Whether a program keeps to what it has to

`isGood` is one test of a definition, from which both `Keeps` and `Weakly` follow. It looks at the algorithms one by one that have to do with what is held weakly. Every other one may name none of the fields that
hold something weakly, which is more than `Keeps` asks.
-/

namespace Ecma.Machine.Addresses

open Ecma Ecma.Machine Ecma.Notation Reach

section
set_option linter.unusedSectionVars false
variable {hides hides' : Name → Bool} (h : ∀ f, hides' f = true → hides f = true)
include h

theorem shown_less {f : Name} (hf : (!hides f) = true) : (!hides' f) = true := by
  cases hh : hides' f with
  | false => rfl
  | true => rw [h f hh] at hf; cases hf

theorem isNamed_mono {e : Exp} (he : isNamed (fun g => !hides g) e = true) : isNamed (fun g => !hides' g) e = true := by
  unfold isNamed at he ⊢
  split at he
  · exact shown_less h he
  · exact shown_less h he
  · cases he

theorem namesWell_mono {p : Notation.Prim} {es : List Exp} (hp : namesWell hides p es = true) : namesWell hides' p es = true := by
  unfold namesWell at hp ⊢
  split at hp
  · split at hp
    · exact isNamed_mono h hp
    · cases hp
  · exact hp
  · exact hp

mutual
/-- What names no hidden field names none when fewer are hidden. -/
theorem exp_mono : ∀ e : Exp, e.isPlain hides = true → e.isPlain hides' = true
  | .var _, _ | .lit _, _ | .closure _ _, _ => by unfold Exp.isPlain; rfl
  | .list es, he | .childNodes es, he => by unfold Exp.isPlain at he ⊢; exact exps_mono es he
  | .record _ fs es, he => by unfold Exp.isPlain at he ⊢; rw [Bool.and_eq_true] at he ⊢; exact ⟨he.1, exps_mono es he.2⟩
  | .field e f, he => by unfold Exp.isPlain at he ⊢; rw [Bool.and_eq_true] at he ⊢; exact ⟨shown_less h he.1, exp_mono e he.2⟩
  | .index a b, he | .parse a b, he => by unfold Exp.isPlain at he ⊢; rw [Bool.and_eq_true] at he ⊢; exact ⟨exp_mono a he.1, exp_mono b he.2⟩
  | .same _ a b, he => by
    unfold Exp.isPlain at he ⊢
    simp only [Bool.and_eq_true, Bool.or_eq_true] at he ⊢
    exact ⟨he.1.imp id (exp_mono a), he.2.imp id (exp_mono b)⟩
  | .prim p es, he => by unfold Exp.isPlain at he ⊢; rw [Bool.and_eq_true] at he ⊢; exact ⟨namesWell_mono h he.1, exps_mono es he.2⟩
  | .byValue p es, he => by unfold Exp.isPlain at he ⊢; rw [Bool.and_eq_true] at he ⊢; exact ⟨he.1, exps_mono es he.2⟩
  | .elements e, he | .asCompletion e, he | .earlyErrors e, he => by unfold Exp.isPlain at he ⊢; exact exp_mono e he
theorem exps_mono : ∀ es : List Exp, allPlain hides es = true → allPlain hides' es = true
  | [], _ => by unfold allPlain; rfl
  | e :: es, he => by unfold allPlain at he ⊢; rw [Bool.and_eq_true] at he ⊢; exact ⟨exp_mono e he.1, exps_mono es he.2⟩
end

theorem seen_mono {e : Exp} (he : isSeen hides e = true) : isSeen hides' e = true := by
  unfold isSeen at he ⊢
  rw [Bool.or_eq_true] at he ⊢
  exact he.imp id (exp_mono h e)

mutual
theorem test_mono : ∀ c : Test, c.isPlain hides = true → c.isPlain hides' = true
  | .is a b, hc => by unfold Test.isPlain at hc ⊢; rw [Bool.and_eq_true] at hc ⊢; exact ⟨seen_mono h hc.1, seen_mono h hc.2⟩
  | .compare _ a b, hc | .contains a b, hc | .compareByValue _ a b, hc | .containsByValue a b, hc => by unfold Test.isPlain at hc ⊢; rw [Bool.and_eq_true] at hc ⊢; exact ⟨exp_mono h a hc.1, exp_mono h b hc.2⟩
  | .isOneOf a bs, hc | .isByValue a bs, hc => by unfold Test.isPlain at hc ⊢; rw [Bool.and_eq_true] at hc ⊢; exact ⟨exp_mono h a hc.1, exps_mono h bs hc.2⟩
  | .isA a _, hc | .isPresent a, hc | .isInstanceOf a _, hc | .isAByValue a _, hc | .hasField a _, hc | .hasSlot a _, hc | .hasInternalMethod a _, hc => by unfold Test.isPlain at hc ⊢; exact exp_mono h a hc
  | .not c, hc => by unfold Test.isPlain at hc ⊢; exact test_mono c hc
  | .and cs, hc | .or cs, hc => by unfold Test.isPlain at hc ⊢; exact tests_mono cs hc
  | .implies c d, hc => by unfold Test.isPlain at hc ⊢; rw [Bool.and_eq_true] at hc ⊢; exact ⟨test_mono c hc.1, test_mono d hc.2⟩
  | .pred _ es, hc => by unfold Test.isPlain at hc ⊢; exact exps_mono h es hc
theorem tests_mono : ∀ cs : List Test, allPlainTests hides cs = true → allPlainTests hides' cs = true
  | [], _ => by unfold allPlainTests; rfl
  | c :: cs, hc => by unfold allPlainTests at hc ⊢; rw [Bool.and_eq_true] at hc ⊢; exact ⟨test_mono c hc.1, tests_mono cs hc.2⟩
end

theorem callsWell_mono {f : Callee} (hf : callsWell hides f = true) : callsWell hides' f = true := by
  cases f <;> first | exact shown_less h hf | rfl

theorem instr_mono {i : Instr} (hi : i.isPlain hides = true) : i.isPlain hides' = true := by
  unfold Instr.isPlain at hi ⊢
  cases i <;> simp only [Bool.and_eq_true] at hi ⊢ <;> first
    | exact exp_mono h _ hi
    | exact ⟨⟨exp_mono h _ hi.1.1, exp_mono h _ hi.1.2⟩, hi.2⟩
    | exact ⟨⟨exp_mono h _ hi.1.1, exp_mono h _ hi.1.2⟩, exp_mono h _ hi.2⟩
    | exact ⟨hi.1, exps_mono h _ hi.2⟩
    | exact ⟨callsWell_mono h hi.1, exps_mono h _ hi.2⟩
    | exact ⟨exp_mono h _ hi.1, exp_mono h _ hi.2⟩
    | exact test_mono h _ hi
    | exact ⟨exp_mono h _ hi.1, test_mono h _ hi.2⟩
    | rfl

end

/-! ## The test -/

/-- Whether an algorithm is one of those that have to do with what is held weakly. -/
def isSpecial (a : AlgId) : Bool := [n%"WeakRefDeref", n%"#collectGarbage", n%"%WeakMap.prototype.get%", n%"%WeakMap.prototype.has%", n%"%WeakMap.prototype.delete%", n%"%WeakMap.prototype.set%",
  n%"%WeakMap.prototype.getOrInsert%", n%"%WeakMap.prototype.getOrInsertComputed%", n%"%WeakSet.prototype.has%", n%"%WeakSet.prototype.add%", n%"%WeakSet.prototype.delete%"].any (Nat.beq a)

def allShapes (a : AlgId) : Nat → List Line → Bool
  | _, [] => true
  | pc, l :: ls => isShape a pc l.instr && l.instr.isFine && allShapes a (pc + 1) ls

/-- Whether a definition keeps to what both proofs ask. -/
def isGood (p : AlgId × Def) : Bool := match p.2 with
  | .proc q => Nat.beq q.id p.1 && match isSpecial p.1 with
    | true => q.node.isNone && allShapes p.1 0 q.code.toList
    | false => q.code.toList.all fun l => l.instr.isPlain weakly
  | .host => true

theorem clear_of {a : AlgId} (h : isSpecial a = false) (pc : Nat) : isLooking a pc = false ∧ left a pc = none := by
  simp only [isSpecial, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at h
  obtain ⟨_, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h
  refine ⟨by unfold isLooking collector; rw [h₀]; rfl, ?_⟩
  unfold left
  rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉]
  rfl

theorem allShapes_spec {a : AlgId} : ∀ {ls : List Line} {k pc : Nat} {l : Line}, allShapes a k ls = true → ls[pc]? = some l → isShape a (k + pc) l.instr = true ∧ l.instr.isFine = true
  | [], _, _, _, _, h => by cases h
  | m :: ls, k, pc, l, ha, h => by
    unfold allShapes at ha
    simp only [Bool.and_eq_true] at ha
    cases pc with
    | zero => cases h; exact ha.1
    | succ pc => have := allShapes_spec (pc := pc) ha.2 h; rw [show k + (pc + 1) = k + 1 + pc by omega]; exact this

section
variable {P : Program} (h : ∀ {a d}, P.def? a = some d → isGood (a, d) = true)
include h

/-- spec 013 FR5: each instruction has a shape, and is fine after a collection. -/
theorem lines_of {a : AlgId} {pc : Nat} {l : Line} (hf : fetch P a pc = some l) : Shape a pc l.instr ∧ l.instr.isFine = true := by
  unfold fetch at hf
  split at hf
  · next q hq =>
    have hg := h hq
    simp only [isGood, Bool.and_eq_true] at hg
    rw [item?_eq] at hf
    have hl : q.code.toList[pc]? = some l := by rw [Array.getElem?_toList]; exact hf
    cases hs : isSpecial a with
    | true =>
      rw [hs, Bool.and_eq_true] at hg
      have := allShapes_spec hg.2.2 hl
      rw [Nat.zero_add] at this
      exact ⟨shape_of this.1, this.2⟩
    | false =>
      rw [hs] at hg
      have hp := List.all_eq_true.1 hg.2 l (List.mem_of_getElem? hl)
      refine ⟨.ordinary ?_, ?_⟩
      · unfold isOrdinary
        rw [hp, Bool.true_and]
        exact List.all_eq_true.2 fun pc' _ => by rw [(clear_of hs pc').1, (clear_of hs pc').2]; rfl
      · unfold Instr.isFine
        rw [instr_mono (fun f hf => ?_) hp]; rfl
        change Nat.beq f n%"UnregisterToken" = true at hf
        rw [Nat.eq_of_beq_eq_true hf]; rfl
  · cases hf

/-- spec 013 FR5: a program keeps to what an execution before a collection needs. -/
theorem weakly_of (intrinsics : P.intrinsics.all intrinsicIsPlain = true) (hosts : P.def? n%"#garbageToTake" = some .host ∧ P.def? n%"#hostReferences" = some .host) : Weakly P where
  shape hf := (lines_of h hf).1
  ids hq := by have hg := h hq; simp only [isGood, Bool.and_eq_true] at hg; exact Nat.eq_of_beq_eq_true hg.1
  nodes {a q} hq hn pc := by
    have hg := h hq
    simp only [isGood, Bool.and_eq_true] at hg
    cases hs : isSpecial a with
    | true => rw [hs, Bool.and_eq_true] at hg; exact absurd (Option.isNone_iff_eq_none.1 hg.2.1) hn
    | false => exact clear_of hs pc
  intrinsics := intrinsics
  hosts := hosts

end

end Ecma.Machine.Addresses
