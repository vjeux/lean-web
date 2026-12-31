import EcmaEngine.Binary64.Unique
import EcmaEngine.ComparisonCorrect
import EcmaEngine.PropertyCorrect

/-!
# What the steps for Numbers calculate

`x < y` and `x + y` ask of two Numbers whether one is *NaN*, an infinity or a zero before they calculate (§6.1.6.1.7, §6.1.6.1.12), and before that what kind of values they are (§7.2.12, §7.1.3).
Of two Numbers all this gives what the model says of them, whose laws are those of IEEE 754-2019.
-/

namespace EcmaEngine.ShortcutCorrect.Numbers

open Ecma Ecma.Machine KernelTest Dates
open Properties (test_isA test_pred)

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ σ' : M.Store} {cx : List Ref} {ag : Ref} {K : List (Frame M.toSorts) → Prop}

/-- A program has the steps of ES2026 for these operations. -/
structure HasNumbers (P : Machine.Program) : Prop where
  steps : ∀ a ∈ calculating, P.def? a = (Es2026.def? a).map Def.plain
  keys : Keys.HasKeys P

theorem HasNumbers.fetch (has : HasNumbers P) {a : AlgId} (ha : a ∈ calculating) (pc : Nat) : Machine.fetch P a pc = Machine.fetch Es2026 a pc := fetch_same (has.steps a ha) pc

/-! ## What a Number is -/

theorem numIs_of_view {x y : M.Number} {v w : NumberView} (hx : M.numView x = v) (hy : M.numView y = w) : M.numIs x y = decide (v = w) := by
  rw [Bool.eq_iff_iff, M.laws.numIs_iff, hx, hy, decide_eq_true_eq]

theorem numLt_of_view {x y : M.Number} {v w : NumberView} (hx : M.numView x = v) (hy : M.numView y = w) {b : Bool} (h : v.Lt w ↔ b = true) : M.numLt x y = b := by
  rw [Bool.eq_iff_iff, M.laws.numLt_iff, hx, hy]; exact h

theorem eq_of_view {x y : M.Number} {v : NumberView} (hx : M.numView x = v) (hy : M.numView y = v) : x = y := M.laws.numView_inj x y (hx.trans hy.symm)

theorem view_zero : M.numView (M.numOf (.int 0)) = .real 0 := view_int (n := 0) (by decide)

/-- `x is y` of Numbers that stand in locals or in the text. -/
theorem test_num {E : Env M} {L : Locals M} {e f : Exp} {x y : M.Number} {v w : NumberView} (he : eval E L e σ = .ok (.num x) σ) (hf : eval E L f σ = .ok (.num y) σ)
    (hx : M.numView x = v) (hy : M.numView y = w) : test E L (.is e f) σ = .ok (decide (v = w)) σ :=
  (test_is he hf).trans (congrArg (Res.ok · σ) (numIs_of_view hx hy))

/-- ℝ(_x_) of a finite Number. -/
theorem math_of {x : M.Number} {v : NumberView} (hx : M.numView x = v) (hv : (∃ q, v = .real q) ∨ v = .negZero) : ∃ m, M.numMath x = some m ∧ m.rat? = some v.value := by
  rcases hv with ⟨q, rfl⟩ | rfl
  · exact ⟨_, by rw [M.laws.numMath_eq, hx], Math.rat?_ofRat q⟩
  · exact ⟨_, by rw [M.laws.numMath_eq, hx], rfl⟩

theorem eval_math {E : Env M} {L : Locals M} {e : Exp} {x : M.Number} {m : Math} (he : eval E L e σ = .ok (.num x) σ) (hm : M.numMath x = some m) :
    eval E L (.prim .toMath [e]) σ = .ok (.math m) σ := by
  rw [eval_prim (evalArgs_one he rfl)]
  show Prim.defined (M.numMath x) σ = _
  rw [hm]; rfl

/-- "_x_ is finite" -/
theorem test_finite {E : Env M} {L : Locals M} {i : Nat} {x : M.Number} {v : NumberView} (hi : local? L i = .num x) (hx : M.numView x = v) (hv : (∃ q, v = .real q) ∨ v = .negZero) :
    test E L (.pred .isFinite [.var i]) σ = .ok true σ := by
  refine test_pred (vs := [.num x]) ?_ ?_
  · show andThen (.ok []) (readLocal (local? L i) σ) = _
    rw [hi]; rfl
  · show (match M.numView x with | .real _ | .negZero => Except.ok true | _ => .ok false) = _
    rw [hx]
    rcases hv with ⟨q, rfl⟩ | rfl <;> rfl

/-- Of two Numbers that aren't both finite and different this can be said without what they are. -/
theorem less_iff {v w : NumberView} (hv : (∃ q, v = .real q) ∨ v = .negZero) (hw : (∃ q, w = .real q) ∨ w = .negZero) : v.Lt w ↔ v.value < w.value := by
  rcases hv with ⟨q, rfl⟩ | rfl <;> rcases hw with ⟨r, rfl⟩ | rfl <;> exact Iff.rfl

theorem finite_or (v : NumberView) : v = .nan ∨ v = .posInf ∨ v = .negInf ∨ (∃ q, v = .real q) ∨ v = .negZero := by
  cases v with
  | nan => exact .inl rfl
  | posInf => exact .inr (.inl rfl)
  | negInf => exact .inr (.inr (.inl rfl))
  | real q => exact .inr (.inr (.inr (.inl ⟨q, rfl⟩)))
  | negZero => exact .inr (.inr (.inr (.inr rfl)))

/-! ## The operations of §6.1.6.1 -/

section
variable (has : HasNumbers P)
include has

/-- Number::lessThan (§6.1.6.1.12) -/
theorem less_than (x y : M.Number) : EndsIn P H cx ag σ n%"Number::lessThan" [.num x, .num y] fun v σ' => v = numbersLess x y ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"Number::lessThan") (by decide)
  refine ⟨_, has.steps n%"Number::lessThan" (by decide), rfl, rfl, ?_⟩
  generalize hx : M.numView x = v
  generalize hy : M.numView y = w
  have nan : M.numView (M.numNaN) = .nan := M.laws.numView_nan
  have neg : M.numView (M.numNegZero) = .negZero := M.laws.numView_negZero
  have inf := M.laws.numView_of_inf
  have says (b : Bool) (h : v.Lt w ↔ b = true) (hv : v ≠ .nan) (hw : w ≠ .nan) : Val.bool b = numbersLess x y := by
    unfold numbersLess
    rw [numIs_of_view hx nan, numIs_of_view hy nan, decide_eq_false hv, decide_eq_false hw, numLt_of_view hx hy h]; rfl
  refine .branch (at_ 0) (fun E _ => test_num rfl rfl hx nan) (fun h => .ret (at_ 1) (fun E _ => rfl) ⟨?_, rfl⟩) fun hv => ?_
  · unfold numbersLess; rw [numIs_of_view hx nan, h]; rfl
  have hv := of_decide_eq_false hv
  refine .branch (at_ 2) (fun E _ => test_num rfl rfl hy nan) (fun h => .ret (at_ 3) (fun E _ => rfl) ⟨?_, rfl⟩) fun hw => ?_
  · unfold numbersLess; rw [numIs_of_view hy nan, h, Bool.or_true]
  have hw := of_decide_eq_false hw
  refine .branch (at_ 4) (fun E _ => test_num rfl rfl hx hy) (fun h => .ret (at_ 5) (fun E _ => rfl) ⟨says false ⟨fun h' => ?_, nofun⟩ hv hw, rfl⟩) fun same => ?_
  · obtain rfl := of_decide_eq_true h
    cases v <;> first | exact h'.elim | exact absurd rfl h' | exact absurd h' Std.lt_irrefl
  have same := of_decide_eq_false same
  -- the two zeros
  refine .branch (at_ 6) (fun E _ => test_and (σ₁ := σ) (σ₂ := σ) (test_num rfl rfl hx view_zero) (fun _ => test_num rfl rfl hy neg) fun _ => rfl)
    (fun h => .ret (at_ 7) (fun E _ => rfl) ⟨says false ⟨fun h' => ?_, nofun⟩ hv hw, rfl⟩) fun _ => ?_
  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h; exact absurd h' Std.lt_irrefl
  refine .branch (at_ 8) (fun E _ => test_and (σ₁ := σ) (σ₂ := σ) (test_num rfl rfl hx neg) (fun _ => test_num rfl rfl hy view_zero) fun _ => rfl)
    (fun h => .ret (at_ 9) (fun E _ => rfl) ⟨says false ⟨fun h' => ?_, nofun⟩ hv hw, rfl⟩) fun _ => ?_
  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h; exact absurd h' Std.lt_irrefl
  -- the infinities
  refine .branch (at_ 10) (fun E _ => test_num rfl rfl hx inf.1) (fun h => .ret (at_ 11) (fun E _ => rfl) ⟨says false ⟨fun h' => ?_, nofun⟩ hv hw, rfl⟩) fun v₁ => ?_
  · obtain rfl := of_decide_eq_true h; cases w <;> exact h'.elim
  have v₁ := of_decide_eq_false v₁
  refine .branch (at_ 12) (fun E _ => test_num rfl rfl hy inf.1) (fun h => .ret (at_ 13) (fun E _ => rfl) ⟨says true ⟨fun _ => rfl, fun _ => ?_⟩ hv hw, rfl⟩) fun w₁ => ?_
  · obtain rfl := of_decide_eq_true h
    cases v <;> first | exact absurd rfl hv | exact absurd rfl v₁ | exact trivial | exact nofun
  have w₁ := of_decide_eq_false w₁
  refine .branch (at_ 14) (fun E _ => test_num rfl rfl hy inf.2) (fun h => .ret (at_ 15) (fun E _ => rfl) ⟨says false ⟨fun h' => ?_, nofun⟩ hv hw, rfl⟩) fun w₂ => ?_
  · obtain rfl := of_decide_eq_true h
    cases v <;> first | exact absurd rfl same | exact h'.elim
  have w₂ := of_decide_eq_false w₂
  refine .branch (at_ 16) (fun E _ => test_num rfl rfl hx inf.2) (fun h => .ret (at_ 17) (fun E _ => rfl) ⟨says true ⟨fun _ => rfl, fun _ => ?_⟩ hv hw, rfl⟩) fun v₂ => ?_
  · obtain rfl := of_decide_eq_true h
    cases w <;> first | exact absurd rfl hw | exact absurd rfl w₂ | exact nofun
  have v₂ := of_decide_eq_false v₂
  -- two finite ones
  have fv : (∃ q, v = .real q) ∨ v = .negZero := by
    rcases finite_or v with h | h | h | h <;> first | exact absurd h ‹_› | exact h
  have fw : (∃ q, w = .real q) ∨ w = .negZero := by
    rcases finite_or w with h | h | h | h <;> first | exact absurd h ‹_› | exact h
  obtain ⟨m, hm, rm⟩ := math_of hx fv
  obtain ⟨n, hn, rn⟩ := math_of hy fw
  have less : v.Lt w ↔ Math.lt m n = true := (less_iff fv fw).trans (Math.lt_iff rm rn).symm
  refine .assert (at_ 18) (fun E _ => test_and (b := true) (b' := true) (σ₁ := σ) (σ₂ := σ) (test_finite rfl hx fv) (fun _ => test_finite rfl hy fw) nofun) ?_
  refine .branch (at_ 19) (b := Math.lt m n) (fun E _ => ?_) (fun h => .ret (at_ 20) (fun E _ => rfl) ⟨says true (less.trans (by rw [h])) hv hw, rfl⟩)
    fun h => .ret (at_ 21) (fun E _ => rfl) ⟨says false (less.trans (by rw [h])) hv hw, rfl⟩
  show aboutAll (compareTwo .lt) (evalAll E _ [.prim .toMath [.var 0], .prim .toMath [.var 1]] σ) = _
  rw [evalAll_two (eval_math rfl hm) (eval_math rfl hn)]; cases m <;> rfl

omit has in
/-- "_x_ is one of" the infinities. -/
theorem test_infinite {E : Env M} {L : Locals M} {i : Nat} {x : M.Number} {v : NumberView} (hi : local? L i = .num x) (hx : M.numView x = v) :
    test E L (.isOneOf (.var i) [.lit (.number (.infinity false)), .lit (.number (.infinity true))]) σ = .ok (decide (v = .posInf) || decide (v = .negInf)) σ := by
  show aboutAll firstIsAmong (andThen (evalAll E L [.lit (.number (.infinity false)), .lit (.number (.infinity true))]) (readLocal (local? L i) σ)) = _
  rw [hi]
  show Res.ok (isAmong (Val.num x) [.num (M.numOf .posInf), .num (M.numOf .negInf)]) σ = _
  have inf := M.laws.numView_of_inf
  unfold isAmong isAmong isAmong
  rw [show isSame (Val.num x : Value M) (.num (M.numOf .posInf)) = decide (v = .posInf) from numIs_of_view hx inf.1,
    show isSame (Val.num x : Value M) (.num (M.numOf .negInf)) = decide (v = .negInf) from numIs_of_view hx inf.2]
  cases decide (v = .posInf) <;> cases decide (v = .negInf) <;> rfl

/-- Number::add (§6.1.6.1.7) -/
theorem sum (x y : M.Number) : EndsIn P H cx ag σ n%"Number::add" [.num x, .num y] fun v σ' => v = .num (M.numAdd x y) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"Number::add") (by decide)
  refine ⟨_, has.steps n%"Number::add" (by decide), rfl, rfl, ?_⟩
  generalize hx : M.numView x = v
  generalize hy : M.numView y = w
  have nan : M.numView (M.numNaN) = .nan := M.laws.numView_nan
  have neg : M.numView (M.numNegZero) = .negZero := M.laws.numView_negZero
  have inf := M.laws.numView_of_inf
  have add := M.laws.numView_add x y
  rw [hx, hy] at add
  refine .branch (at_ 0) (fun E _ => test_or (test_num rfl rfl hx nan) (test_num rfl rfl hy nan)) (fun h => .ret (at_ 1) (fun E _ => rfl) ⟨congrArg Val.num (eq_of_view nan ?_), rfl⟩) fun h => ?_
  · rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    rcases h with rfl | rfl
    · exact add
    · cases v <;> exact add
  rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not] at h
  obtain ⟨hv, hw⟩ := h
  refine .branch (at_ 2) (fun E _ => test_and (σ₁ := σ) (σ₂ := σ) (test_num rfl rfl hx inf.1) (fun _ => test_num rfl rfl hy inf.2) fun _ => rfl)
    (fun h => .ret (at_ 3) (fun E _ => rfl) ⟨congrArg Val.num (eq_of_view nan ?_), rfl⟩) fun h₁ => ?_
  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h; exact add
  refine .branch (at_ 4) (fun E _ => test_and (σ₁ := σ) (σ₂ := σ) (test_num rfl rfl hx inf.2) (fun _ => test_num rfl rfl hy inf.1) fun _ => rfl)
    (fun h => .ret (at_ 5) (fun E _ => rfl) ⟨congrArg Val.num (eq_of_view nan ?_), rfl⟩) fun h₂ => ?_
  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h; exact add
  rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not] at h₁ h₂
  refine .branch (at_ 6) (fun E _ => test_infinite rfl hx) (fun h => .ret (at_ 7) (fun E _ => rfl) ⟨congrArg Val.num (eq_of_view hx ?_), rfl⟩) fun h₃ => ?_
  · rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    rcases h with rfl | rfl
    · cases w <;> first | exact absurd rfl hw | exact absurd rfl (h₁.resolve_left fun h => h rfl) | exact add
    · cases w <;> first | exact absurd rfl hw | exact absurd rfl (h₂.resolve_left fun h => h rfl) | exact add
  rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not] at h₃
  refine .branch (at_ 8) (fun E _ => test_infinite rfl hy) (fun h => .ret (at_ 9) (fun E _ => rfl) ⟨congrArg Val.num (eq_of_view hy ?_), rfl⟩) fun h₄ => ?_
  · rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    rcases h with rfl | rfl <;> cases v <;> first | exact absurd rfl hv | exact absurd rfl h₃.1 | exact absurd rfl h₃.2 | exact add
  rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not] at h₄
  -- two finite ones
  have fv : (∃ q, v = .real q) ∨ v = .negZero := by
    rcases finite_or v with h | h | h | h <;> first | exact absurd h hv | exact absurd h h₃.1 | exact absurd h h₃.2 | exact h
  have fw : (∃ q, w = .real q) ∨ w = .negZero := by
    rcases finite_or w with h | h | h | h <;> first | exact absurd h hw | exact absurd h h₄.1 | exact absurd h h₄.2 | exact h
  refine .assert (at_ 10) (fun E _ => test_and (b := true) (b' := true) (σ₁ := σ) (σ₂ := σ) (test_finite rfl hx fv) (fun _ => test_finite rfl hy fw) nofun) ?_
  refine .branch (at_ 11) (fun E _ => test_and (σ₁ := σ) (σ₂ := σ) (test_num rfl rfl hx neg) (fun _ => test_num rfl rfl hy neg) fun _ => rfl)
    (fun h => .ret (at_ 12) (fun E _ => rfl) ⟨congrArg Val.num (eq_of_view neg ?_), rfl⟩) fun h₅ => ?_
  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h; exact add
  rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not] at h₅
  obtain ⟨m, hm, rm⟩ := math_of hx fv
  obtain ⟨n, hn, rn⟩ := math_of hy fw
  have both := Math.rat?_add rm rn
  cases hs : m.add n with
  | none => rw [hs] at both; cases both
  | some s =>
    rw [hs] at both
    refine .ret (at_ 13) (v := .num (M.numOf s)) (fun E _ => ?_) ⟨congrArg Val.num (M.laws.numView_inj _ _ ?_), rfl⟩
    · have whole : eval E (initialLocals [.num x, .num y] 2) (.prim .add [.prim .toMath [.var 0], .prim .toMath [.var 1]]) σ = .ok (.math s) σ := by
        rw [eval_prim (evalArgs_two (eval_math rfl hm) (eval_math rfl hn))]
        show Prim.defined (m.add n) σ = _
        rw [hs]; rfl
      rw [eval_prim (evalArgs_one whole rfl)]; rfl
    · have add : NumberValueFor (v.value + w.value) (M.numView (M.numAdd x y)) := by
        rcases fv with ⟨q, rfl⟩ | rfl <;> rcases fw with ⟨r, rfl⟩ | rfl <;> first | exact add | (rcases h₅ with h | h <;> exact absurd rfl h)
      exact Binary64.numberValueFor_unique (M.laws.numView_of s _ both) add

/-! ## What comes before them -/

/-- ToPrimitive, ToNumber and ToNumeric (§7.1.1, §7.1.4, §7.1.3) of a Number are the Number. -/
theorem primitive {x : M.Number} : EndsIn P H cx ag σ n%"ToPrimitive" [.num x, .enum n%"number"] fun v σ' => v = .normal (.num x) ∧ σ' = σ := by
  have at_ := has.keys.fetch (a := n%"ToPrimitive") (by decide)
  exact ⟨_, has.keys.steps n%"ToPrimitive" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => rfl) (.ret (at_ 22) (fun E _ => rfl) ⟨rfl, rfl⟩)⟩

theorem number {x : M.Number} : EndsIn P H cx ag σ n%"ToNumber" [.num x] fun v σ' => v = .normal (.num x) ∧ σ' = σ := by
  have at_ := has.keys.fetch (a := n%"ToNumber") (by decide)
  exact ⟨_, has.keys.steps n%"ToNumber" (by decide), rfl, rfl, .yes (at_ 0) (fun E _ => rfl) (.ret (at_ 1) (fun E _ => rfl) ⟨rfl, rfl⟩)⟩

theorem numeric {x : M.Number} : EndsIn P H cx ag σ n%"ToNumeric" [.num x] fun v σ' => v = .normal (.num x) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"ToNumeric") (by decide)
  refine ⟨_, has.steps n%"ToNumeric" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.num x, .enum n%"number"]) (fun E _ => rfl) (primitive has) fun v σ₁ ⟨e, k⟩ => ?_⟩
  subst e; subst k
  refine .unwrap (at_ 1) rfl (.no (at_ 2) (fun E _ => rfl) (.gives (at_ 4) (vs := [.num x]) (fun E _ => rfl) (number has) fun v σ₂ ⟨e, k⟩ => ?_))
  subst e; subst k
  exact .unwrap (at_ 5) rfl (.ret (at_ 6) (fun E _ => rfl) ⟨rfl, rfl⟩)

/-- IsLessThan (§7.2.12) of two Numbers. -/
theorem is_less (x y : M.Number) (leftFirst : Bool) : EndsIn P H cx ag σ n%"IsLessThan" [.num x, .num y, .bool leftFirst] fun v σ' => v = .normal (numbersLess x y) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"IsLessThan") (by decide)
  -- from step 3 on
  have last {L : Locals M} (hs : L.size = 13) (h3 : local? L 3 = .num x) (h4 : local? L 4 = .num y) :
      Ends P H cx ag anywhere σ n%"IsLessThan" 10 L fun v σ' => v = .normal (numbersLess x y) ∧ σ' = σ := by
    have no {t u : Notation.Ty} (ht : ∀ E : Env M, isA E σ t (.num x) = false) : ∀ E : Env M, test E L (.and [.isA (.var 3) t, .isA (.var 4) u]) σ = .ok false σ := fun E =>
      test_and (b := false) (b' := false) (test_isA (eval_var h3 nofun) (ht E)) nofun fun _ => rfl
    refine .no (at_ 10) (fun E _ => no (fun _ => rfl) E) (.no (at_ 25) (fun E _ => no (fun _ => rfl) E) (.no (at_ 31) (fun E _ => no (fun _ => rfl) E) (.gives (at_ 37) (vs := [.num x]) (fun E _ => ?_) (numeric has)
      fun v σ₁ ⟨e, k⟩ => ?_)))
    · show prependTo (local? L 3) (.ok [] σ) = _; rw [h3]; rfl
    subst e; subst k
    refine .unwrap (v := .num x) (at_ 38) (by locals) (.gives (at_ 39) (vs := [.num y]) (fun E _ => ?_) (numeric has) fun v σ₂ ⟨e, k⟩ => ?_)
    · show prependTo (local? _ 4) (.ok [] σ₁) = _; rw [local?_apart _ (by decide), local?_apart _ (by decide), h4]; rfl
    subst e; subst k
    refine .unwrap (v := .num y) (at_ 40) (by locals) ?_
    have h11 : local? (setLocal (setLocal (setLocal (setLocal L 12 (.normal (.num x))) 11 (.num x)) 12 (.normal (.num y))) 10 (.num y)) 11 = .num x := by locals
    have h10 : local? (setLocal (setLocal (setLocal (setLocal L 12 (.normal (.num x))) 11 (.num x)) 12 (.normal (.num y))) 10 (.num y)) 10 = .num y := by locals
    refine .yes (at_ 41) (fun E _ => test_is (v := .bool true) (w := .bool true) ?_ rfl) (.yes (at_ 42) (fun E _ => test_isA (eval_var h11 nofun) rfl) (.gives (at_ 43) (vs := [.num x, .num y]) (fun E _ => ?_)
      (less_than has x y) fun v σ₃ ⟨e, k⟩ => ?_))
    · show compareTwoValues .type (andThen (fun σ => andThen (.ok []) (readLocal (local? _ 10) σ)) (readLocal (local? _ 11) σ₂)) = _
      rw [h10, h11]; rfl
    · show prependTo (local? _ 11) (prependTo (local? _ 10) (.ok [] σ₂)) = _
      rw [h10, h11]; rfl
    subst e; subst k
    refine .ret (at_ 44) (fun E _ => ?_) ⟨rfl, rfl⟩
    show toCompletion (readLocal (local? _ 12) σ₃) = _
    rw [local?_same _ (by simp only [size_setLocal, hs]; decide)]
    unfold numbersLess
    split <;> rfl
  refine ⟨_, has.steps n%"IsLessThan" (by decide), rfl, rfl, ?_⟩
  cases leftFirst with
  | true =>
    refine .yes (at_ 0) (fun E _ => rfl) (.gives (at_ 1) (vs := [.num x, .enum n%"number"]) (fun E _ => rfl) (primitive has) fun v σ₁ ⟨e, k⟩ => ?_)
    subst e; subst k
    refine .unwrap (at_ 2) rfl (.gives (at_ 3) (vs := [.num y, .enum n%"number"]) (fun E _ => rfl) (primitive has) fun v σ₂ ⟨e, k⟩ => ?_)
    subst e; subst k
    exact .unwrap (at_ 4) rfl (.jump (at_ 5) (last rfl rfl rfl))
  | false =>
    refine .no (at_ 0) (fun E _ => rfl) (.gives (at_ 6) (vs := [.num y, .enum n%"number"]) (fun E _ => rfl) (primitive has) fun v σ₁ ⟨e, k⟩ => ?_)
    subst e; subst k
    refine .unwrap (at_ 7) rfl (.gives (at_ 8) (vs := [.num x, .enum n%"number"]) (fun E _ => rfl) (primitive has) fun v σ₂ ⟨e, k⟩ => ?_)
    subst e; subst k
    exact .unwrap (at_ 9) rfl (last rfl rfl rfl)

/-! ## What the functions answer -/

/-- spec 011 FR4, spec 002 FR3 (§7.2.12, §6.1.6.1.12): of two Numbers IsLessThan returns what the function says. -/
theorem less_is_the_steps {P' : Machine.Program} {vs : List (Value M)} {v : Value M} (ha : Shortcut.less.answer P' cx ag vs σ = (some v, σ')) : StepsGive P H cx ag σ n%"IsLessThan" vs v σ' := by
  unfold Shortcut.answer at ha
  simp only at ha
  split at ha
  · next x y b =>
    cases ha
    refine EndsIn.steps ((is_less has x y b).imp fun w σ₁ ⟨e, k⟩ => ?_)
    subst e; subst k
    exact .normal (.alone (by unfold numbersLess; split <;> rfl) (.refl _))
  · cases ha

/-- spec 011 FR4, spec 002 FR3 (§7.1.3, §7.1.4): ToNumeric and ToNumber of a Number return it. -/
theorem numeric_is_the_steps {P' : Machine.Program} {vs : List (Value M)} {v : Value M} (ha : Shortcut.numeric.answer P' cx ag vs σ = (some v, σ')) :
    StepsGive P H cx ag σ n%"ToNumeric" vs v σ' ∧ StepsGive P H cx ag σ n%"ToNumber" vs v σ' := by
  unfold Shortcut.answer at ha
  simp only at ha
  split at ha
  · next x =>
    cases ha
    constructor
    · refine EndsIn.steps ((numeric has).imp fun w σ₁ ⟨e, k⟩ => ?_)
      subst e; subst k; exact .normal (.alone rfl (.refl _))
    · refine EndsIn.steps ((number has).imp fun w σ₁ ⟨e, k⟩ => ?_)
      subst e; subst k; exact .normal (.alone rfl (.refl _))
  · cases ha

/-- spec 011 FR4, spec 002 FR3 (§6.1.6.1.7): Number::add returns the sum that IEEE 754-2019 says. -/
theorem sum_is_the_steps {P' : Machine.Program} {vs : List (Value M)} {v : Value M} (ha : Shortcut.addNumbers.answer P' cx ag vs σ = (some v, σ')) : StepsGive P H cx ag σ n%"Number::add" vs v σ' := by
  unfold Shortcut.answer at ha
  simp only at ha
  split at ha
  · next x y =>
    cases ha
    refine EndsIn.steps ((sum has x y).imp fun w σ₁ ⟨e, k⟩ => ?_)
    subst e; subst k; exact .alone rfl (.refl _)
  · cases ha
end

end EcmaEngine.ShortcutCorrect.Numbers
