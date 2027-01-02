import EcmaEngine.Intrinsics

/-!
# What MakeBasicObject and ToPropertyDescriptor leave

The check of the code relies on two operations for what their callers write to: the object that the one makes is new, and what the other returns is a Record (`specs`).
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.Additions KernelTest

variable {M : Model} {H : HostOps M} {P : Machine.Program} {a : AlgId} {L₀ L L' : Locals M} {σ₀ b b' σ σ₁ σ₂ σ' : M.Store} {pc pc' n m : Nat} {E : Env M}

/-- What a return shows that is nothing that `posts` has. -/
theorem post_leaves {g : AlgId} {v : Value M} (hs : says P (M := M) g = fun _ _ _ _ => True) (h : leavesFor P g σ₀ v σ') : (specs P).post g L₀ σ₀ v σ' := ⟨fun _ _ _ _ _ => by rw [hs]; trivial, h⟩

/-- A new object, and everything else as it was. -/
theorem newObject_since {E : Env M} {vs : List (Value M)} {v : Value M} (h : Prim.newObject E vs σ = .ok v σ') : ∃ o, v = .obj o ∧ Since σ σ' o := by
  unfold Prim.newObject at h
  split at h
  · split at h
    · split at h
      next o σ₁ ha => cases h; exact ⟨o, rfl, .alloc (.refl _) ha⟩
    · cases h
  · cases h

/-- A write to the object that has just been made. -/
theorem since_put {o x : Ref} {e : Exp} {v : Value M} {i : Nat} (ha : Answers M) (h : Since σ₀ σ o) (hi : local? L i = .obj o) (he : evalAll E L [.var i, e] σ = .ok [.record x, v] σ₁ ∨ evalAll E L [.var i, e] σ = .ok [.obj x, v] σ₁) :
    x = o ∧ ∀ f, Since σ₀ (M.setField σ₁ x f v) o := by
  have hg : Grows σ σ₁ := by rcases he with he | he <;> exact grows_ok (evalAll_adds ha _ _ _ _) he
  have hx : x = o := by
    rcases he with he | he <;>
      (obtain ⟨y, σ₂, ws, h₁, h₂, h₃⟩ := evalAll_cons_ok he
       obtain ⟨h₁, _⟩ := eval_var_ok h₁
       injection h₃ with h₃ _
       rw [hi] at h₁
       rw [← h₁] at h₃
       cases h₃)
    rfl
  subst hx
  exact ⟨rfl, fun f => (h.later hg).setField f v⟩

section
variable (s : Setting M P H)
include s

/-- MakeBasicObject (§7.3.1): an object that is new, and everything else is as it was. -/
theorem makeBasicObject_returns (hl : PassesOn P H (specs P) n%"MakeBasicObject") : ReturnsWell P H (specs P) n%"MakeBasicObject" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  clear hlen
  have at_ := s.has.fetch (a := n%"MakeBasicObject") (by decide)
  refine .eval s.answers (at_ 0) fun E v₁ σ₁ hE he => .eval s.answers (at_ 1) fun E₂ o₁ σ₂ hE₂ he₂ => ?_
  have h₁ : Grows σ₀ σ₁ := grows_ok (eval_adds s.answers _ _ _ _) he
  obtain ⟨vs, σ₃, h₃, h₄⟩ := eval_prim_ok he₂
  have h₂ : Grows σ₀ σ₃ := h₁.trans (grows_ok (evalArgs_adds s.answers _ _ _ _) h₃)
  obtain ⟨o, rfl, hm⟩ := newObject_since (E := E₂) h₄
  -- it is new since the beginning
  have since : Since σ₀ σ₂ o := by
    refine ⟨h₂.trans hm.keeps, Classical.byContradiction fun hn => ?_, hm.kind⟩
    exact hn ((h₂.keeps o hn).symm.trans hm.new)
  have done {n : Nat} {b σ : M.Store} {L : Locals M} (h : Since σ₀ σ o) (h1 : local? L 1 = .obj o) : FineFor P H (specs P) n%"MakeBasicObject" False (initialLocals [v] 2) σ₀ n b 6 L σ := by
    refine .gives (at_ 6) rfl fun _ r _ he _ _ => ?_
    obtain ⟨rfl, _⟩ := eval_var_ok he
    rw [h1]
    exact post_leaves (g := n%"MakeBasicObject") rfl ⟨fun _ => ⟨.of_grows h.keeps, .of_grows h.keeps, .inr ⟨o, rfl, fun hk => by
      rw [show M.kind σ₀ o = none from congrArg Contents.kind h.new] at hk; cases hk⟩⟩, fun e => absurd e (by decide)⟩
  refine .put s.answers (at_ 2) fun E₃ u x σ₄ _ he₃ _ => ⟨False.elim, ?_⟩
  obtain ⟨rfl, h₅⟩ := since_put s.answers since (i := 1) rfl (he₃.imp id (·.1))
  refine .act s.answers (at_ 3) nofun nofun fun E₄ ws σ₅ cx σ₆ cx' _ he₄ hr _ => ⟨False.elim, ?_⟩
  have h₆ : Since σ₀ σ₆ x := by
    obtain ⟨_, hw, _⟩ := evalArgs_var_ok he₄
    obtain ⟨_, rfl⟩ := evalArgs_nil_ok hw
    replace hr : Act.setOrdinaryMethods E₄ ws _ cx = .ok σ₆ cx' := hr
    unfold Act.setOrdinaryMethods at hr
    split at hr
    · cases hr; exact h₅ _
    · cases hr
  refine .branch s.answers (at_ 4) (fun _ σ₇ _ ht => ?_) fun _ σ₇ _ ht => ?_
  · refine .put s.answers (at_ 5) fun E₅ u x' σ₈ _ he₅ _ => ⟨False.elim, ?_⟩
    obtain ⟨rfl, h₇⟩ := since_put s.answers (h₆.later (grows_ok (test_adds s.answers _ _ _ _) ht)) (i := 1) rfl (he₅.imp id (·.1))
    exact done (h₇ _) rfl
  · exact done (h₆.later (grows_ok (test_adds s.answers _ _ _ _) ht)) rfl

omit s in
/-- A question about each line of an algorithm, and where it stands. -/
def everyLine (t : Nat → Instr → Bool) : Nat → List Line → Bool
  | _, [] => true
  | n, l :: ls => t n l.instr && everyLine t (n + 1) ls

omit s in
theorem everyLine_at {t : Nat → Instr → Bool} {p : Notation.StepPath} {i : Instr} : ∀ {ls : List Line} {n k : Nat}, everyLine t n ls = true → ls[k]? = some ⟨p, i⟩ → t (n + k) i = true
  | [], _, _, _, h => by cases h
  | l :: ls, n, 0, hl, h => by cases h; unfold everyLine at hl; rw [Bool.and_eq_true] at hl; exact hl.1
  | l :: ls, n, k + 1, hl, h => by
    unfold everyLine at hl
    rw [Bool.and_eq_true] at hl
    have := everyLine_at (n := n + 1) (k := k) hl.2 h
    rwa [show n + 1 + k = n + (k + 1) by omega] at this

omit s in
/-- What a line of ToPropertyDescriptor returns: a throw, or the local that has the Record. -/
def returnsIt (pc : Nat) : Instr → Bool
  | .ret (.record schema (f :: _) (.lit (.enum t) :: _)) => Nat.beq schema n%"Completion Record" && Nat.beq f n%"Type" && !Nat.beq t n%"normal"
  | .ret (.asCompletion (.var x)) => Nat.beq x 1 && Nat.ble 3 pc && Nat.ble pc 51
  | .ret _ => false
  | _ => true

/-- What ToPropertyDescriptor returns is a Completion Record, a normal one only with the Record that it has made. -/
theorem toPropertyDescriptor_returns : ReturnsWell P H (specs (M := M) P) n%"ToPropertyDescriptor" := by
  have hq := s.has.def? (a := n%"ToPropertyDescriptor") (by decide) rfl
  refine ⟨fun {L₀ σ₀ b pc L σ p e E v σ'} hf hE hi he => ?_, fun _ _ _ _ ht => .inr (post_leaves rfl ⟨fun e => absurd e (by decide), fun _ => .inr ⟨_, _, _, rfl, fun e => absurd e ht⟩⟩)⟩
  refine post_leaves rfl ⟨fun e => absurd e (by decide), fun _ => ?_⟩
  have hr : returnsIt (0 + pc) (.ret e) = true := everyLine_at (t := returnsIt) (by rfl) (fetch_line hq hi)
  rw [Nat.zero_add] at hr
  unfold returnsIt at hr
  split at hr
  · next schema f fs t vs heq =>
    cases heq
    simp only [Bool.and_eq_true] at hr
    obtain ⟨⟨hs, hf'⟩, hn⟩ := hr
    have hn := ne_of_not_beq hn
    have hf' := Nat.eq_of_beq_eq_true hf'
    subst hf'
    -- a Completion Record with that type
    have he : makeRecord schema (n%"Type" :: fs) (evalAll E L (.lit (.enum t) :: vs) σ) = .ok v σ' := by unfold eval at he; exact he
    cases hv : evalAll E L (.lit (.enum t) :: vs) σ with
    | fail _ _ => rw [hv] at he; cases he
    | ok us σ₁ =>
      rw [hv] at he
      obtain ⟨u, σ₂, us', h₁, h₂, rfl⟩ := evalAll_cons_ok hv
      have h₁ : u = .enum t := by cases h₁; rfl
      subst h₁
      unfold makeRecord at he
      rw [hs] at he
      replace he : makeCompletion ((n%"Type", .enum t) :: fs.zip us') σ₁ = .ok v σ' := he
      unfold makeCompletion at he
      rw [show find? n%"Type" ((n%"Type", (.enum t : Value M)) :: fs.zip us') = some (.enum t) from by unfold find?; rw [Nat.beq_refl]] at he
      split at he
      · cases he
      · next h₁ _ _ => cases h₁; cases he; exact .inr ⟨_, _, _, rfl, fun e => absurd e hn⟩
      · cases he
  · next x heq =>
    cases heq
    simp only [Bool.and_eq_true] at hr
    obtain ⟨⟨hx, h₃⟩, h₄⟩ := hr
    obtain rfl := Nat.eq_of_beq_eq_true hx
    have hal := (flows_holds s.answers s.host s.plain s.checked s.fit hq (by rfl) (fun _ _ h => h.1) hf).2.2.2
    have hk := hal ⟨3, 51, 1, .record⟩ (List.Mem.head _) (by unfold Entry.covers; simp only [Bool.and_eq_true]; exact ⟨h₃, h₄⟩)
    have hk : Known.record.Holds b σ (local? L 1) := hk
    have hs := eval_same (e := .asCompletion (.var 1)) rfl he
    subst hs
    rcases hk with hk | ⟨r, hk, hrec⟩
    · have he : toCompletion (readLocal (local? L 1) σ') = .ok v σ' := he
      rw [hk] at he; cases he
    · rcases completion_ok he hk with ⟨_, _, _, _, e⟩ | ⟨rfl, _⟩
      · cases e
      · exact .inr ⟨_, _, _, rfl, fun _ => ⟨r, rfl, hrec⟩⟩
  · cases hr
  · next h => exact absurd rfl (h _)

end

end EcmaEngine.Invariants
