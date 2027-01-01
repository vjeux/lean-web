import Wasm.Operators.Open
import Wasm.Steps.Plain

/-!
# The instructions on numbers

What an operator can give by the machine (`Wasm.Operators.Open`) is what the rules for its instruction give (spec 016 FR16).
-/

namespace Wasm.Machine

open Steps Operators.Open

variable {H : Host} {P : Profile} {c : Config}

theorem num?_some {nt : NumType} {v : Val} {n : Num_ nt} (h : num? nt v = some n) : v = .CONST nt n := by
  cases v <;> simp only [num?, reduceCtorEq] at h
  split at h
  · next e => subst e; cases h; rfl
  · cases h

theorem num?_const {nt : NumType} (n : Num_ nt) : num? nt (.CONST nt n) = some n := by simp [num?]

/-- The answer of an instruction that only computes. -/
theorem compute_eq (P : Profile) (i : Instr) (c : Config) : compute P i c = (numeric P.choices i c.frame.vals).bind fun p => match p.1 with
    | .error why => some (.done c.store (.trap why))
    | .ok r => if r.count = 1 then (r.get 0).map fun v => .step (c.put (v :: p.2)) else some (.ask (r.map fun v => c.put (v :: p.2))) := by
  unfold compute
  cases numeric P.choices i c.frame.vals with
  | none => rfl
  | some p =>
    obtain ⟨out, vs⟩ := p
    cases out with
    | error why => rfl
    | ok r =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      split
      · cases r.get 0 <;> rfl
      · rfl

/-- What the machine makes of the results that an operator has: they are as those of the rules, `gives`, and without one it traps where the rules do. -/
theorem right_results {i : Instr} {vs below : List Val} (e : c.frame.vals = vs.reverse ++ below) (r : Results Val) (why : Trap)
    (only : ∀ ws' vs' z' o, c.frame.vals = vs'.reverse ++ ws' → Redex H P.choices c.state vs' i z' o → ws' = below ∧ z' = c.state ∧ ((∃ v, r.Has v ∧ o = [v.toInstr]) ∨ r.count = 0 ∧ o = [.TRAP]))
    (each : ∀ v, r.Has v → Redex H P.choices c.state vs i c.state [v.toInstr]) (none_ : r.count = 0 → Redex H P.choices c.state vs i c.state [.TRAP]) (total : ∀ k, k < r.count → (r.get k).isSome) :
    Right H P.choices c i (some (if r.count = 0 then .done c.store (.trap why) else if r.count = 1 then ((r.get 0).map fun v => Next.step (c.put (v :: below))).getD (.stuck "") else .ask (r.map fun v => c.put (v :: below)))) := by
  by_cases zero : r.count = 0
  · rw [ite_eq_left zero]
    refine right_trap e (none_ zero) (fun ws' vs' z' o e' r' => ?_) rfl
    obtain ⟨-, rfl, ⟨v, ⟨k, less, -⟩, -⟩ | ⟨-, rfl⟩⟩ := only _ _ _ _ e' r'
    · omega
    · exact ⟨rfl, rfl⟩
  · rw [ite_eq_right zero]
    by_cases one : r.count = 1
    · rw [ite_eq_left one]
      obtain ⟨v, get⟩ := Option.isSome_iff_exists.mp (total 0 (by omega))
      have has : r.Has v := ⟨0, by omega, get⟩
      rw [get]
      refine right_one (rs := [v]) e (each v has) (fun ws' vs' z' o e' r' => ?_) rfl rfl
      obtain ⟨rfl, rfl, ⟨v', ⟨k, less, get'⟩, rfl⟩ | ⟨none', -⟩⟩ := only _ _ _ _ e' r'
      · obtain rfl : k = 0 := by omega
        rw [get] at get'; cases get'
        exact ⟨rfl, rfl, rfl⟩
      · omega
    · rw [ite_eq_right one]
      refine ⟨fun ws' vs' z' o e' r' => ⟨_, rfl, ?_⟩, fun n h no => by cases h; exact (no _ rfl).elim, fun cs h c' has => ?_⟩
      · obtain ⟨rfl, rfl, ⟨v, has, rfl⟩ | ⟨none', -⟩⟩ := only _ _ _ _ e' r'
        · exact ⟨_, Results.has_map.mpr ⟨v, has, rfl⟩, same_put (rs := [v]) rfl rfl⟩
        · omega
      · cases h
        obtain ⟨v, one_of, rfl⟩ := Results.has_map.mp has
        exact ⟨below, vs, _, _, e, each v one_of, same_put (rs := [v]) rfl rfl⟩

theorem same_empty {α : Type} {r : Results α} {l : List α} (s : Same (some r) (some l)) (total : ∀ k, k < r.count → (r.get k).isSome) : r.count = 0 ↔ l = [] := by
  constructor
  · intro zero
    refine List.eq_nil_iff_forall_not_mem.mpr fun a m => ?_
    obtain ⟨k, less, -⟩ := (s a).mpr m
    omega
  · rintro rfl
    refine Nat.eq_zero_of_not_pos fun pos => ?_
    obtain ⟨a, get⟩ := Option.isSome_iff_exists.mp (total 0 pos)
    have := (s a).mp ⟨0, pos, get⟩
    cases this

/-- Each number below the count has a result. -/
def Total {α : Type} : Option (Results α) → Prop
  | some r => ∀ k, k < r.count → (r.get k).isSome
  | none => True

theorem total_list {α : Type} (l : Option (List α)) : Total (l.map .ofList) := by
  cases l with
  | none => trivial
  | some l => intro k less; simpa [Results.ofList] using less

theorem total_one {α : Type} (a : α) : Total (some (.one a)) := fun _ _ => rfl

theorem total_map {α β : Type} {f : α → β} {r : Results α} (h : ∀ k, k < r.count → (r.get k).isSome) : ∀ k, k < (r.map f).count → ((r.map f).get k).isSome := by
  intro k less; simpa [Results.map] using h k less

/-- **An operator on numbers** that the source has a list for: the values on the stack are its operands, and the machine has the results of the list. -/
theorem right_list {i : Instr} {nt : NumType} {vs below : List Val} (e : c.frame.vals = vs.reverse ++ below) (why : Trap) {r : Option (Results (Num_ nt))} {l : Option (List (Num_ nt))} (s : Same r l) (total : Total r)
    (only : ∀ ws' vs' z' o, c.frame.vals = vs'.reverse ++ ws' → Redex H P.choices c.state vs' i z' o → ws' = below ∧ z' = c.state ∧ ∃ out, l = some out ∧ ((∃ n ∈ out, o = [.CONST nt n]) ∨ out = [] ∧ o = [.TRAP]))
    (each : ∀ out, l = some out → ∀ n ∈ out, Redex H P.choices c.state vs i c.state [.CONST nt n]) (none_ : l = some [] → Redex H P.choices c.state vs i c.state [.TRAP])
    {answer : Option Next} (a : answer = ((numbers nt why r).map (·, below)).bind fun p => match p.1 with
      | .error why => some (.done c.store (.trap why))
      | .ok r => if r.count = 1 then (r.get 0).map fun v => .step (c.put (v :: p.2)) else some (.ask (r.map fun v => c.put (v :: p.2)))) : Right H P.choices c i answer := by
  subst a
  cases r with
  | none =>
    cases l with
    | some l => exact s.elim
    | none => exact right_none fun ws vs z' o e' r => by obtain ⟨-, -, out, h, -⟩ := only _ _ _ _ e' r; cases h
  | some r =>
    cases l with
    | none => exact s.elim
    | some l =>
      have empty := same_empty s total
      have := right_results (P := P) (H := H) (i := i) e (r.map (.CONST nt)) why (fun ws' vs' z' o e' r' => by
          obtain ⟨rfl, rfl, out, h, ⟨n, m, rfl⟩ | ⟨rfl, rfl⟩⟩ := only _ _ _ _ e' r'
          · cases h; exact ⟨rfl, rfl, .inl ⟨.CONST nt n, Results.has_map.mpr ⟨n, (s n).mpr m, rfl⟩, rfl⟩⟩
          · cases h; exact ⟨rfl, rfl, .inr ⟨empty.mpr rfl, rfl⟩⟩)
        (fun v has => by obtain ⟨n, one_of, rfl⟩ := Results.has_map.mp has; exact each l rfl n ((s n).mp one_of)) (fun zero => none_ (by rw [empty.mp zero])) (total_map total)
      simp only [numbers]
      by_cases zero : r.count = 0
      · simpa [zero, Results.map] using this
      · by_cases one : r.count = 1
        · obtain ⟨n, get⟩ := Option.isSome_iff_exists.mp (total 0 (by omega))
          simpa [one, Results.map, get] using this
        · simpa [zero, one, Results.map, Function.comp_def] using this

/-! ## Each result has a number -/

theorem total_nans {N M E B : Nat} {P : Choices} (w : Numbers.Width N M E B) (zs : List (fN N)) : Total (nansOf P zs) := by
  unfold nansOf
  split
  · rw [Nans.canon_eq w]
    intro k less
    have half : 2 ^ M = 2 ^ (M - 1) + 2 ^ (M - 1) := by
      have := Nat.pow_succ 2 (M - 1); rw [show (M - 1).succ = M by have := w.digits_pos; omega] at this; omega
    have pos := Nat.two_pow_pos (M - 1)
    simp only at less ⊢
    split
    · unfold nan?; rw [dite_eq_left (w.nan.mpr ⟨by omega, by omega⟩)]; rfl
    · unfold nan?; rw [dite_eq_left (w.nan.mpr ⟨by omega, by omega⟩)]; rfl
  · exact total_list _

theorem total_computed {N M E B : Nat} {P : Choices} (w : Numbers.Width N M E B) (zs : List (fN N)) (out : Unit → Option (List (fN N))) : Total (computed P zs out) := by
  unfold computed
  split
  · exact total_nans w zs
  · exact total_list _

theorem total_resized {N N' M E B : Nat} {P : Choices} (w : Numbers.Width N' M E B) (z : fN N) (out : Unit → Option (List (fN N'))) : Total (resized P N' z out) := by
  unfold resized
  split
  · simp only [nan?, dite_eq_left (Nans.one_ok w)]; exact total_nans w _
  · exact total_list _

theorem total_unop {P : Choices} {nt : NumType} {op : UnOp nt} {n : Num_ nt} : Total (unop P nt op n) := by
  cases nt with
  | I32 => exact total_list _
  | I64 => exact total_list _
  | F32 => cases op with
    | ABS => exact total_list (Spec.unop_ P .F32 .ABS n)
    | NEG => exact total_list (Spec.unop_ P .F32 .NEG n)
    | SQRT => exact total_computed (P := P) Numbers.width_32 [n] fun _ => Spec.fsqrt_ P 32 n
    | CEIL => exact total_computed (P := P) Numbers.width_32 [n] fun _ => Spec.fceil_ P 32 n
    | FLOOR => exact total_computed (P := P) Numbers.width_32 [n] fun _ => Spec.ffloor_ P 32 n
    | TRUNC => exact total_computed (P := P) Numbers.width_32 [n] fun _ => Spec.ftrunc_ P 32 n
    | NEAREST => exact total_computed (P := P) Numbers.width_32 [n] fun _ => Spec.fnearest_ P 32 n
  | F64 => cases op with
    | ABS => exact total_list (Spec.unop_ P .F64 .ABS n)
    | NEG => exact total_list (Spec.unop_ P .F64 .NEG n)
    | SQRT => exact total_computed (P := P) Numbers.width_64 [n] fun _ => Spec.fsqrt_ P 64 n
    | CEIL => exact total_computed (P := P) Numbers.width_64 [n] fun _ => Spec.fceil_ P 64 n
    | FLOOR => exact total_computed (P := P) Numbers.width_64 [n] fun _ => Spec.ffloor_ P 64 n
    | TRUNC => exact total_computed (P := P) Numbers.width_64 [n] fun _ => Spec.ftrunc_ P 64 n
    | NEAREST => exact total_computed (P := P) Numbers.width_64 [n] fun _ => Spec.fnearest_ P 64 n

theorem total_binop {P : Choices} {nt : NumType} {op : BinOp nt} {n m : Num_ nt} : Total (binop P nt op n m) := by
  cases nt with
  | I32 => exact total_list _
  | I64 => exact total_list _
  | F32 => cases op with
    | ADD => exact total_computed (P := P) Numbers.width_32 [n, m] fun _ => Spec.fadd_ P 32 n m
    | SUB => exact total_computed (P := P) Numbers.width_32 [n, m] fun _ => Spec.fsub_ P 32 n m
    | MUL => exact total_computed (P := P) Numbers.width_32 [n, m] fun _ => Spec.fmul_ P 32 n m
    | DIV => exact total_computed (P := P) Numbers.width_32 [n, m] fun _ => Spec.fdiv_ P 32 n m
    | MIN => exact total_computed (P := P) Numbers.width_32 [n, m] fun _ => Spec.fmin_ P 32 n m
    | MAX => exact total_computed (P := P) Numbers.width_32 [n, m] fun _ => Spec.fmax_ P 32 n m
    | COPYSIGN => exact total_list (Spec.binop_ P .F32 .COPYSIGN n m)
  | F64 => cases op with
    | ADD => exact total_computed (P := P) Numbers.width_64 [n, m] fun _ => Spec.fadd_ P 64 n m
    | SUB => exact total_computed (P := P) Numbers.width_64 [n, m] fun _ => Spec.fsub_ P 64 n m
    | MUL => exact total_computed (P := P) Numbers.width_64 [n, m] fun _ => Spec.fmul_ P 64 n m
    | DIV => exact total_computed (P := P) Numbers.width_64 [n, m] fun _ => Spec.fdiv_ P 64 n m
    | MIN => exact total_computed (P := P) Numbers.width_64 [n, m] fun _ => Spec.fmin_ P 64 n m
    | MAX => exact total_computed (P := P) Numbers.width_64 [n, m] fun _ => Spec.fmax_ P 64 n m
    | COPYSIGN => exact total_list (Spec.binop_ P .F64 .COPYSIGN n m)

theorem total_cvtop {P : Choices} {nt_1 nt_2 : NumType} {op : CvtOp nt_1 nt_2} {n : Num_ nt_1} : Total (cvtop P nt_1 nt_2 op n) := by
  cases nt_1 <;> cases nt_2
  case F32.F64 => exact total_resized (P := P) Numbers.width_64 n fun _ => Spec.cvtop__ P .F32 .F64 op n
  case F64.F32 => exact total_resized (P := P) Numbers.width_32 n fun _ => Spec.cvtop__ P .F64 .F32 op n
  all_goals exact total_list _

/-! ## The instructions -/

/-- The values on a stack of which the first one is a number of this type. -/
inductive TopNum (nt : NumType) : List Val → Prop where
  | num (n : Num_ nt) (vs : List Val) : TopNum nt (.CONST nt n :: vs)
  | none_ {vs : List Val} : (∀ n ws, vs ≠ .CONST nt n :: ws) → (∀ v ws, vs = v :: ws → num? nt v = none) → TopNum nt vs

theorem topNum (nt : NumType) (vs : List Val) : TopNum nt vs := by
  rcases vs with _ | ⟨v, vs⟩
  · exact .none_ (by simp) (by simp)
  · cases e : num? nt v with
    | some n => rw [num?_some e]; exact .num n vs
    | none =>
      refine .none_ (fun n ws h => ?_) (fun v' ws h => by cases h; exact e)
      cases h
      rw [num?_const] at e; cases e

theorem right_unop {nt : NumType} {op : UnOp nt} : Right H P.choices c (.UNOP nt op) (compute P (.UNOP nt op) c) := by
  rw [compute_eq]
  cases h : c.frame.vals with
  | nil => exact right_none fun ws vs z' o e r => by cases r <;> simp [h] at e
  | cons v vs =>
    cases e : num? nt v with
    | none =>
      have : numeric P.choices (.UNOP nt op) (v :: vs) = none := by simp [numeric, e]
      rw [this]
      refine right_none fun ws vs' z' o e' r => ?_
      cases r <;> (rw [h] at e'; simp at e'; obtain ⟨rfl, -⟩ := e'; rw [num?_const] at e; cases e)
    | some n =>
      obtain rfl := num?_some e
      refine right_list (vs := [.CONST nt n]) (below := vs) (by simpa using h) .integerOverflow (unop_same nt op n) total_unop (fun ws' vs' z' o e' r' => ?_)
        (fun out e n' m => .unop_val _ e m) (fun e => .unop_trap _ e) ?_
      · rw [h] at e'
        cases r'
        case unop_val => cases e'; exact ⟨rfl, rfl, _, ‹Spec.unop_ _ _ _ _ = _›, .inl ⟨_, ‹_ ∈ _›, rfl⟩⟩
        case unop_trap => cases e'; exact ⟨rfl, rfl, _, ‹Spec.unop_ _ _ _ _ = _›, .inr ⟨rfl, rfl⟩⟩
      · simp only [numeric, num?_const, Option.bind_eq_bind, Option.bind_some]
        cases numbers nt .integerOverflow (unop P.choices nt op n) <;> rfl

/-- spec 016 FR16: a conversion has the results of its rules, and traps where they do. -/
theorem right_cvtop {nt_1 nt_2 : NumType} {op : CvtOp nt_1 nt_2} : Right H P.choices c (.CVTOP nt_2 nt_1 op) (compute P (.CVTOP nt_2 nt_1 op) c) := by
  rw [compute_eq]
  cases h : c.frame.vals with
  | nil => exact right_none fun ws vs z' o e r => by cases r <;> simp [h] at e
  | cons v vs =>
    cases e : num? nt_1 v with
    | none =>
      have : numeric P.choices (.CVTOP nt_2 nt_1 op) (v :: vs) = none := by simp [numeric, e]
      rw [this]
      refine right_none fun ws vs' z' o e' r => ?_
      cases r <;> (rw [h] at e'; simp at e'; obtain ⟨rfl, -⟩ := e'; rw [num?_const] at e; cases e)
    | some n =>
      obtain rfl := num?_some e
      refine right_list (vs := [.CONST nt_1 n]) (below := vs) (by simpa using h) (conversionTrap nt_1 n) (cvtop_same nt_1 nt_2 op n) total_cvtop (fun ws' vs' z' o e' r' => ?_)
        (fun out e n' m => .cvtop_val _ e m) (fun e => .cvtop_trap _ e) ?_
      · rw [h] at e'
        cases r'
        case cvtop_val => cases e'; exact ⟨rfl, rfl, _, ‹Spec.cvtop__ _ _ _ _ _ = _›, .inl ⟨_, ‹_ ∈ _›, rfl⟩⟩
        case cvtop_trap => cases e'; exact ⟨rfl, rfl, _, ‹Spec.cvtop__ _ _ _ _ _ = _›, .inr ⟨rfl, rfl⟩⟩
      · simp only [numeric, num?_const, Option.bind_eq_bind, Option.bind_some]
        cases numbers nt_2 (conversionTrap nt_1 n) (cvtop P.choices nt_1 nt_2 op n) <;> rfl

/-- The values on a stack of which the first two are numbers of this type, the second operand first. -/
inductive TopNums (nt : NumType) : List Val → Prop where
  | nums (n_2 n_1 : Num_ nt) (vs : List Val) : TopNums nt (.CONST nt n_2 :: .CONST nt n_1 :: vs)
  | none_ {vs : List Val} : (∀ n_2 n_1 ws, vs ≠ .CONST nt n_2 :: .CONST nt n_1 :: ws) → (∀ v_2 v_1 ws, vs = v_2 :: v_1 :: ws → num? nt v_1 = none ∨ num? nt v_2 = none) → TopNums nt vs

theorem topNums (nt : NumType) (vs : List Val) : TopNums nt vs := by
  rcases vs with _ | ⟨v_2, _ | ⟨v_1, vs⟩⟩
  · exact .none_ (by simp) (by simp)
  · exact .none_ (by simp) (by simp)
  · cases e : num? nt v_1 with
    | none =>
      refine .none_ (fun n_2 n_1 ws h => ?_) (fun v_2 v_1 ws h => by cases h; exact .inl e)
      cases h; rw [num?_const] at e; cases e
    | some n_1 =>
      cases e' : num? nt v_2 with
      | none =>
        refine .none_ (fun n_2 n_1 ws h => ?_) (fun v_2 v_1 ws h => by cases h; exact .inr e')
        cases h; rw [num?_const] at e'; cases e'
      | some n_2 => rw [num?_some e, num?_some e']; exact .nums n_2 n_1 vs

theorem right_binop {nt : NumType} {op : BinOp nt} : Right H P.choices c (.BINOP nt op) (compute P (.BINOP nt op) c) := by
  rw [compute_eq]
  generalize h : c.frame.vals = vals
  cases topNums nt vals with
  | none_ no why =>
    have : numeric P.choices (.BINOP nt op) vals = none := by
      rcases vals with _ | ⟨v_2, _ | ⟨v_1, vs⟩⟩
      · rfl
      · rfl
      · rcases why v_2 v_1 vs rfl with e | e
        · simp [numeric, e]
        · simp only [numeric, e, Option.bind_eq_bind]; cases num? nt v_1 <;> rfl
    rw [this]
    refine right_none fun ws vs' z' o e' r => ?_
    rw [h] at e'
    cases r <;> exact no _ _ _ e'
  | nums n_2 n_1 vs =>
    refine right_list (vs := [.CONST nt n_1, .CONST nt n_2]) (below := vs) (by simpa using h) (divisionTrap nt n_2) (binop_same nt op n_1 n_2) total_binop (fun ws' vs' z' o e' r' => ?_)
      (fun out e n' m => .binop_val _ e m) (fun e => .binop_trap _ e) ?_
    · rw [h] at e'
      cases r'
      case binop_val => cases e'; exact ⟨rfl, rfl, _, ‹Spec.binop_ _ _ _ _ _ = _›, .inl ⟨_, ‹_ ∈ _›, rfl⟩⟩
      case binop_trap => cases e'; exact ⟨rfl, rfl, _, ‹Spec.binop_ _ _ _ _ _ = _›, .inr ⟨rfl, rfl⟩⟩
    · simp only [numeric, num?_const, Option.bind_eq_bind, Option.bind_some]
      cases numbers nt (divisionTrap nt n_2) (binop P.choices nt op n_1 n_2) <;> rfl

/-! ## One result -/

/-- An operator that gives one value, or has none. -/
theorem right_value {i : Instr} {vs below : List Val} (e : c.frame.vals = vs.reverse ++ below) (v? : Option Val)
    (only : ∀ ws' vs' z' o, c.frame.vals = vs'.reverse ++ ws' → Redex H P.choices c.state vs' i z' o → ws' = below ∧ z' = c.state ∧ ∃ v, v? = some v ∧ o = [v.toInstr])
    (each : ∀ v, v? = some v → Redex H P.choices c.state vs i c.state [v.toInstr]) : Right H P.choices c i (v?.map fun v => .step (c.put (v :: below))) := by
  cases v? with
  | none => exact right_none fun ws vs z' o e' r => by obtain ⟨-, -, v, h, -⟩ := only _ _ _ _ e' r; cases h
  | some v =>
    refine right_one (rs := [v]) e (each v rfl) (fun ws' vs' z' o e' r' => ?_) rfl rfl
    obtain ⟨rfl, rfl, v', h, rfl⟩ := only _ _ _ _ e' r'
    cases h; exact ⟨rfl, rfl, rfl⟩

theorem right_testop {nt : NumType} {op : TestOp nt} : Right H P.choices c (.TESTOP nt op) (compute P (.TESTOP nt op) c) := by
  rw [compute_eq]
  generalize h : c.frame.vals = vals
  cases topNum nt vals with
  | none_ no why =>
    have : numeric P.choices (.TESTOP nt op) vals = none := by
      rcases vals with _ | ⟨v, vs⟩
      · rfl
      · simp [numeric, why v vs rfl]
    rw [this]
    refine right_none fun ws vs' z' o e' r => ?_
    rw [h] at e'
    cases r <;> exact no _ _ e'
  | num n vs =>
    have := right_value (H := H) (P := P) (i := .TESTOP nt op) (vs := [.CONST nt n]) (below := vs) (by simpa using h) ((Spec.testop_ nt op n).map (.CONST .I32)) (fun ws' vs' z' o e' r' => by
        rw [h] at e'; cases r' with | testop _ e => cases e'; exact ⟨rfl, rfl, _, by rw [e]; rfl, rfl⟩)
      (fun v e => by obtain ⟨b, e₁, rfl⟩ := Option.map_eq_some_iff.mp e; exact .testop _ e₁)
    simp only [numeric, num?_const, Option.bind_eq_bind, Option.bind_some]
    cases e : Spec.testop_ nt op n with
    | none => rw [e] at this; exact this
    | some b => rw [e] at this; exact this

theorem right_relop {nt : NumType} {op : RelOp nt} : Right H P.choices c (.RELOP nt op) (compute P (.RELOP nt op) c) := by
  rw [compute_eq]
  generalize h : c.frame.vals = vals
  cases topNums nt vals with
  | none_ no why =>
    have : numeric P.choices (.RELOP nt op) vals = none := by
      rcases vals with _ | ⟨v_2, _ | ⟨v_1, vs⟩⟩
      · rfl
      · rfl
      · rcases why v_2 v_1 vs rfl with e | e
        · simp [numeric, e]
        · simp only [numeric, e, Option.bind_eq_bind]; cases num? nt v_1 <;> rfl
    rw [this]
    refine right_none fun ws vs' z' o e' r => ?_
    rw [h] at e'
    cases r <;> exact no _ _ _ e'
  | nums n_2 n_1 vs =>
    have := right_value (H := H) (P := P) (i := .RELOP nt op) (vs := [.CONST nt n_1, .CONST nt n_2]) (below := vs) (by simpa using h) ((Spec.relop_ nt op n_1 n_2).map (.CONST .I32)) (fun ws' vs' z' o e' r' => by
        rw [h] at e'; cases r' with | relop _ e => cases e'; exact ⟨rfl, rfl, _, by rw [e]; rfl, rfl⟩)
      (fun v e => by obtain ⟨b, e₁, rfl⟩ := Option.map_eq_some_iff.mp e; exact .relop _ e₁)
    simp only [numeric, num?_const, Option.bind_eq_bind, Option.bind_some]
    cases e : Spec.relop_ nt op n_1 n_2 with
    | none => rw [e] at this; exact this
    | some b => rw [e] at this; exact this

end Wasm.Machine
