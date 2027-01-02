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

/-- The slots of a new object that are named have no value. -/
theorem slots_blank : ∀ {vs : List (Value M)} {fs : List (Name × Value M)}, Prim.slots vs = some fs → ∀ f, (find? f (present fs)).getD .absent = .undefined ∨ (find? f (present fs)).getD .absent = .absent
  | [], _, h, f => by cases h; exact .inr rfl
  | v :: vs, fs, h, f => by
    unfold Prim.slots at h
    split at h
    · next e => cases e
    · next g ws e =>
      cases e
      split at h
      · next gs hg =>
        cases h
        show (find? f ((g, .undefined) :: present gs)).getD .absent = _ ∨ (find? f ((g, .undefined) :: present gs)).getD .absent = _
        unfold find?
        split
        · exact .inl rfl
        · exact slots_blank hg f
      · cases h
    · cases h

theorem newObject_blank {E : Env M} {vs : List (Value M)} {o : Ref} (h : Prim.newObject E vs σ = .ok (.obj o) σ') : ∀ f, M.field σ' o f = .undefined ∨ M.field σ' o f = .absent := by
  unfold Prim.newObject at h
  split at h
  · split at h
    · next fs hs =>
      split at h
      next o' σ₁ ha =>
      cases h
      intro f
      have made := (M.laws.alloc_contents σ n%"Object" fs (M.alloc σ n%"Object" fs).1).trans (ite_eq_left rfl)
      rw [ha] at made
      rw [M.laws.fields_eq, show M.fields _ _ = present fs from congrArg Contents.fields made]
      exact slots_blank hs f
    · cases h
  · cases h

/-- It stays one while other slots are written, and while nothing else than new things come. -/
theorem IsRaw.put {o : Ref} (h : IsRaw σ o) (r : Ref) {f : Name} (v : Value M) (hf : isBuffering f = false) : IsRaw (M.setField σ r f v) o :=
  ⟨by rw [(setField_calm _ _ _ _).kinds o h.there]; exact h.there, fun g hg => by rw [field_set, ite_eq_right fun e => by rw [e.2.1, hf] at hg; cases hg]; exact h.slots g hg⟩

theorem IsRaw.keeps {o : Ref} (h : IsRaw σ o) (hk : Keeps σ σ') : IsRaw σ' o :=
  ⟨by rw [Properties.kept_kind hk (there_of_kind h.there)]; exact h.there, fun f hf => by rw [Properties.kept_field hk (there_of_kind h.there)]; exact h.slots f hf⟩

/-- A write to the object that has just been made. -/
theorem since_put {o x : Ref} {e : Exp} {v : Value M} {i : Nat} (ha : Answers M) (h : Since σ₀ σ o) (hi : local? L i = .obj o) (he : evalAll E L [.var i, e] σ = .ok [.record x, v] σ₁ ∨ evalAll E L [.var i, e] σ = .ok [.obj x, v] σ₁) :
    x = o ∧ (∀ f, Since σ₀ (M.setField σ₁ x f v) o) ∧ Grows σ σ₁ := by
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
  exact ⟨rfl, fun f => (h.later hg).setField f v, hg⟩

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
  -- and it has nothing that speaks of a buffer
  have raw : IsRaw σ₂ o := ⟨since.kind, fun f _ => newObject_blank (E := E₂) h₄ f⟩
  have done {n : Nat} {b σ : M.Store} {L : Locals M} (h : Since σ₀ σ o) (hr : IsRaw σ o) (h1 : local? L 1 = .obj o) : FineFor P H (specs P) n%"MakeBasicObject" False (initialLocals [v] 2) σ₀ n b 6 L σ := by
    refine .gives (at_ 6) rfl fun _ r _ he _ _ => ?_
    obtain ⟨rfl, _⟩ := eval_var_ok he
    rw [h1]
    have hnew : M.kind σ₀ o ≠ some n%"Object" := by rw [show M.kind σ₀ o = none from congrArg Contents.kind h.new]; exact nofun
    exact post_leaves (g := n%"MakeBasicObject") rfl ⟨fun _ => ⟨⟨.of_grows h.keeps, .of_grows h.keeps, .inr ⟨o, rfl, hnew, h.kind⟩⟩, .inr ⟨o, rfl, hr⟩⟩, fun e => absurd e (by decide)⟩
  refine .put s.answers (at_ 2) fun E₃ u x σ₄ _ he₃ _ => ⟨False.elim, ?_⟩
  obtain ⟨rfl, h₅, hg₅⟩ := since_put s.answers since (i := 1) rfl (he₃.imp id (·.1))
  have raw := (raw.keeps hg₅.keeps).put x u (show isBuffering n%"PrivateElements" = false by decide)
  refine .act s.answers (at_ 3) nofun nofun fun E₄ ws σ₅ cx σ₆ cx' _ he₄ hr _ => ⟨False.elim, ?_⟩
  have h₆ : Since σ₀ σ₆ x ∧ IsRaw σ₆ x := by
    obtain ⟨_, hw, _⟩ := evalArgs_var_ok he₄
    obtain ⟨_, rfl⟩ := evalArgs_nil_ok hw
    replace hr : Act.setOrdinaryMethods E₄ ws _ cx = .ok σ₆ cx' := hr
    unfold Act.setOrdinaryMethods at hr
    split at hr
    · cases hr; exact ⟨h₅ _, raw⟩
    · cases hr
  obtain ⟨h₆, raw⟩ := h₆
  refine .branch s.answers (at_ 4) (fun _ σ₇ _ ht => ?_) fun _ σ₇ _ ht => ?_ <;> have hg₇ := grows_ok (test_adds s.answers _ _ _ _) ht
  · refine .put s.answers (at_ 5) fun E₅ u x' σ₈ _ he₅ _ => ⟨False.elim, ?_⟩
    obtain ⟨rfl, h₇, hg₈⟩ := since_put s.answers (h₆.later hg₇) (i := 1) rfl (he₅.imp id (·.1))
    exact done (h₇ _) (((raw.keeps hg₇.keeps).keeps hg₈.keeps).put _ _ (by decide)) rfl
  · exact done (h₆.later hg₇) (raw.keeps hg₇.keeps) rfl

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
    obtain ⟨x, y, rfl⟩ := completion_record_ok hs he
    exact .inr ⟨_, _, _, rfl, fun e => absurd e hn⟩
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
