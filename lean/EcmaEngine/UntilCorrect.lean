import EcmaEngine.Binary64.Count
import EcmaEngine.Binary64.Unique
import EcmaEngine.DateCorrect
import EcmaEngine.StringCorrect

/-!
# The steps of CalendarDateUntil

CalendarDateUntil (Temporal, `sec-temporal-calendardateuntil`) counts from one date of the ISO 8601 calendar to another, in every model, with every host and store.
-/

namespace EcmaEngine.ShortcutCorrect.Dates

open Ecma Ecma.Machine KernelTest
open Ecma.Machine.IsoDate (isPast signed Counts)

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ : M.Store}

/-! ## Integers as Numbers -/

theorem isFinite_int {n : Int} (h : n.natAbs ≤ 2 ^ 53) : IsFinite (n : Rat) := by
  obtain ⟨x, hx, hv⟩ := Binary64.integers n h
  cases x with
  | nan => cases hx
  | inf s => cases hx
  | finite s m e hc =>
    rcases Binary64.view_finite s m e hc with h0 | ⟨q, hq⟩
    · rw [h0] at hv; exact .inl hv.symm
    · rw [hq] at hv
      have hv : q = n := hv
      rw [← hv]; exact Binary64.numView_finite hq

theorem two_pow_lt {j k : Nat} (h : j < k) : ((2 ^ j : Nat) : Rat) < 2 ^ k := by
  rw [show (2 : Rat) ^ k = ((2 ^ k : Nat) : Rat) from (Rat.natCast_pow 2 k).symm, Rat.natCast_lt_natCast]
  exact Nat.pow_lt_pow_right (by decide) h

/-- An integer with at most 53 bits has a Number of its own (§6.1.6.1), in every model. -/
theorem view_int {n : Int} (h : n.natAbs ≤ 2 ^ 53) : M.numView (M.numOf (.int n)) = .real n := by
  have big := two_pow_lt (j := 53) (k := 1024) (by decide)
  have small : -((2 ^ 53 : Nat) : Rat) ≤ n ∧ (n : Rat) ≤ ((2 ^ 53 : Nat) : Rat) := by
    generalize 2 ^ 53 = k at h ⊢
    rw [show ((k : Nat) : Rat) = ((k : Int) : Rat) from rfl, ← Rat.intCast_neg, Rat.intCast_le_intCast, Rat.intCast_le_intCast]
    omega
  have ne : (n : Rat) ≠ 2 ^ 1024 ∧ (n : Rat) ≠ -2 ^ 1024 := by
    generalize (2 : Rat) ^ 1024 = top at big ⊢
    generalize ((2 ^ 53 : Nat) : Rat) = k at big small
    constructor <;> grind
  have chosen : Chosen (n : Rat) (n : Rat) := by
    have zero : ((n : Rat) - n).abs = 0 := by rw [Rat.sub_self]; rfl
    refine ⟨.inl (isFinite_int h), fun r _ => ?_, fun r _ hr e => absurd ?_ hr⟩
    · rw [zero]; have := Binary64.abs_cases ((n : Rat) - r); grind
    · rw [zero] at e; have := Binary64.abs_cases ((n : Rat) - r); grind
  refine Binary64.numberValueFor_unique (M.laws.numView_of (.int n) n rfl) ⟨n, chosen, ?_⟩
  rw [ite_eq_right ne.1, ite_eq_right ne.2, ite_eq_right (fun e => by have := e.2; rw [e.1] at this; exact absurd this (by decide))]

theorem math_int {n : Int} (h : n.natAbs ≤ 2 ^ 53) : M.numMath (M.numOf (.int n)) = some (.int n) := by
  rw [M.laws.numMath_eq, view_int h]
  show some (Math.ofRat n) = _
  rw [Math.ofRat_of_rat? (x := .int n) rfl]

theorem has_day : HasDay M := math_int (by decide)

/-! ## Dates in the store -/

/-- An ISO Date Record that is this date. -/
structure HasDate (σ : M.Store) (r : Ref) (d : IsoDate) : Prop where
  year : M.field σ r n%"Year" = int d.year
  month : M.field σ r n%"Month" = int d.month
  day : M.field σ r n%"Day" = int d.day

section
variable {σ' : M.Store} {r : Ref} {d : IsoDate}

theorem HasDate.keeps (h : HasDate σ r d) (hk : Keeps σ σ') : HasDate σ' r d :=
  ⟨hk.field h.year nofun, hk.field h.month nofun, hk.field h.day nofun⟩

variable {E : Env M} {L : Locals M} {x : Nat}

theorem HasDate.eval_year (h : HasDate σ r d) (hx : local? L x = .record r) : Machine.eval E L (.field (.var x) n%"Year") σ = .ok (int d.year) σ :=
  eval_field (eval_var hx nofun) h.year nofun
theorem HasDate.eval_month (h : HasDate σ r d) (hx : local? L x = .record r) : Machine.eval E L (.field (.var x) n%"Month") σ = .ok (int d.month) σ :=
  eval_field (eval_var hx nofun) h.month nofun
theorem HasDate.eval_day (h : HasDate σ r d) (hx : local? L x = .record r) : Machine.eval E L (.field (.var x) n%"Day") σ = .ok (int d.day) σ :=
  eval_field (eval_var hx nofun) h.day nofun
end

/-! ## The algorithms, from the inner ones on -/

section
variable (has : HasDates P)
include has

omit has in
/-- `a` before `b`: -1, behind it: 1. -/
def compared (a b : IsoDate) : Int := if b.isBefore a then 1 else if a.isBefore b then -1 else 0

/-- `sec-temporal-compareisodate` -/
theorem compares {r s : Ref} {a b : IsoDate} (ha : HasDate σ r a) (hb : HasDate σ s b) :
    Gives P H σ n%"CompareISODate" [.record r, .record s] fun v _ => v = int (compared a b) := by
  refine ⟨_, has n%"CompareISODate" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"CompareISODate") (by decide)
  have before (a b : IsoDate) : a.isBefore b = true ↔ a.year < b.year ∨ (a.year = b.year ∧ (a.month < b.month ∨ (a.month = b.month ∧ a.day < b.day))) := by
    unfold IsoDate.isBefore; simp
  have one (h : b.isBefore a = true) : int 1 = (int (compared a b) : Value M) := by unfold compared; rw [ite_eq_left h]
  have less (h : a.isBefore b = true) (h' : ¬b.isBefore a = true) : int (-1) = (int (compared a b) : Value M) := by
    unfold compared; rw [ite_eq_right h', ite_eq_left h]
  refine .branch (at_ 0) (fun E => test_compare .gt (ha.eval_year rfl) (hb.eval_year rfl)) (fun h => .int (at_ 1) (fun E => rfl) (one ?_)) (fun h1 => ?_)
  · rw [before]; simp only [decide_eq_true_eq] at h; omega
  refine .branch (at_ 2) (fun E => test_compare .lt (ha.eval_year rfl) (hb.eval_year rfl)) (fun h => .int (at_ 3) (fun E => eval_neg rfl) (less ?_ ?_)) (fun h2 => ?_)
  · rw [before]; simp only [decide_eq_true_eq] at h; omega
  · rw [before]; simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h h1; omega
  refine .branch (at_ 4) (fun E => test_compare .gt (ha.eval_month rfl) (hb.eval_month rfl)) (fun h => .int (at_ 5) (fun E => rfl) (one ?_)) (fun h3 => ?_)
  · rw [before]; simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h h1 h2; omega
  refine .branch (at_ 6) (fun E => test_compare .lt (ha.eval_month rfl) (hb.eval_month rfl)) (fun h => .int (at_ 7) (fun E => eval_neg rfl) (less ?_ ?_)) (fun h4 => ?_)
  · rw [before]; simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h h1 h2; omega
  · rw [before]; simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h h1 h2; omega
  refine .branch (at_ 8) (fun E => test_compare .gt (ha.eval_day rfl) (hb.eval_day rfl)) (fun h => .int (at_ 9) (fun E => rfl) (one ?_)) (fun h5 => ?_)
  · rw [before]; simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h h1 h2 h3 h4; omega
  refine .branch (at_ 10) (fun E => test_compare .lt (ha.eval_day rfl) (hb.eval_day rfl)) (fun h => .int (at_ 11) (fun E => eval_neg rfl) (less ?_ ?_)) (fun h6 => ?_)
  · rw [before]; simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h h1 h2 h3 h4; omega
  · rw [before]; simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h h1 h2 h3 h4; omega
  refine .int (at_ 12) (n := 0) (fun E => rfl) (congrArg int ?_)
  unfold compared
  simp only [decide_eq_false_iff_not] at h1 h2 h3 h4 h5 h6
  rw [ite_eq_right (by rw [before]; omega), ite_eq_right (by rw [before]; omega)]

/-- ISODateToEpochDays of a date, as the text calls it. -/
theorem days_of_date (d : IsoDate) (h : 1 ≤ d.month ∧ d.month ≤ 12) (σ : M.Store) :
    Gives P H σ n%"ISODateToEpochDays" [int d.year, int (d.month - 1), int d.day] fun v _ => v = int d.toDay := by
  rw [show ((d.month : Int) - 1) = ((d.month - 1 : Nat) : Int) by omega]
  exact date_to_days has has_day d.year (by omega) d.day σ

/-- `sec-temporal-isodayofweek`: Monday is 1, and Sunday 7. -/
theorem day_of_week {r : Ref} {d : IsoDate} (hr : HasDate σ r d) (h : 1 ≤ d.month ∧ d.month ≤ 12) :
    Gives P H σ n%"ISODayOfWeek" [.record r] fun v _ => ∃ n, v = int n := by
  refine ⟨_, has n%"ISODayOfWeek" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"ISODayOfWeek") (by decide)
  refine .value (at_ 0) (fun E => evalArgs_one (hr.eval_year rfl) (evalArgs_one (eval_sub (hr.eval_month rfl) rfl) (evalArgs_one (hr.eval_day rfl) rfl))) (days_of_date has d h σ) fun σ₁ _ => ?_
  refine .value (at_ 1) (vs := [int _, int 0]) (fun E => rfl) (days_to_ms has has_day _ σ₁) fun σ₂ _ => ?_
  refine .value (at_ 2) (vs := [int _]) (fun E => rfl) (week_day has has_day _ σ₂) fun σ₃ _ => ?_
  exact .branch (at_ 3) (fun E => test_compare .eq rfl rfl) (fun _ => .int (at_ 4) (fun E => rfl) ⟨_, rfl⟩) fun _ => .int (at_ 5) (fun E => rfl) ⟨_, rfl⟩

/-- `sec-temporal-isodayofyear` -/
theorem day_of_year {r : Ref} {d : IsoDate} (hr : HasDate σ r d) (h : 1 ≤ d.month ∧ d.month ≤ 12) :
    Gives P H σ n%"ISODayOfYear" [.record r] fun v _ => ∃ n, v = int n := by
  refine ⟨_, has n%"ISODayOfYear" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"ISODayOfYear") (by decide)
  refine .value (at_ 0) (fun E => evalArgs_one (hr.eval_year rfl) (evalArgs_one (eval_sub (hr.eval_month rfl) rfl) (evalArgs_one (hr.eval_day rfl) rfl))) (days_of_date has d h σ) fun σ₁ _ => ?_
  refine .value (at_ 1) (vs := [int _, int 0]) (fun E => rfl) (days_to_ms has has_day _ σ₁) fun σ₂ _ => ?_
  refine .value (at_ 2) (vs := [int _]) (fun E => rfl) (day_in_year has has_day rfl σ₂) fun σ₃ _ => ?_
  exact .int (at_ 3) (fun E => eval_add rfl rfl) ⟨_, rfl⟩

/-- `sec-temporal-isvalidisodate` -/
theorem is_valid_date (d : IsoDate) (h : 1 ≤ d.month ∧ d.month ≤ 12) (σ : M.Store) :
    Gives P H σ n%"IsValidISODate" [int d.year, int d.month, int d.day] fun v _ =>
      v = .bool (decide (1 ≤ d.day ∧ (d.day : Int) ≤ IsoDate.daysInMonth d.year d.month)) := by
  refine ⟨_, has n%"IsValidISODate" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"IsValidISODate") (by decide)
  refine .no (at_ 0) (fun E => (test_or (test_compare .lt (a := d.month) (b := 1) rfl rfl) (test_compare .gt (a := d.month) (b := 12) rfl rfl)).trans ?_) ?_
  · congr 1; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  refine .value (at_ 2) (vs := [int d.year, int d.month]) (fun E => rfl) (days_in_month has has_day d.year h σ) fun σ₁ _ => ?_
  refine .branch (at_ 3) (fun E => test_or (test_compare .lt (a := d.day) (b := 1) rfl rfl) (test_compare .gt (a := d.day) rfl rfl)) (fun hb => ?_) (fun hb => ?_)
  · refine .ret (at_ 4) (v := .bool false) (fun E => rfl) (.refl _) (congrArg _ (Eq.symm ?_))
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hb
    rw [decide_eq_false_iff_not]; omega
  · refine .ret (at_ 6) (v := .bool true) (fun E => rfl) (.refl _) (congrArg _ (Eq.symm ?_))
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hb
    rw [decide_eq_true_eq]; omega

/-- `sec-temporal-create-iso-date-record`, for a date that there is -/
theorem creates_date (d : IsoDate) (h : d.IsReal) (σ : M.Store) :
    Gives P H σ n%"CreateISODateRecord" [int d.year, int d.month, int d.day] fun v σ' => ∃ r, v = .record r ∧ HasDate σ' r d := by
  refine ⟨_, has n%"CreateISODateRecord" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"CreateISODateRecord") (by decide)
  refine .value (at_ 0) (vs := [int d.year, int d.month, int d.day]) (fun E => rfl) (is_valid_date has d ⟨h.1, h.2.1⟩ σ) fun σ₁ _ => ?_
  refine .assert (at_ 1) (fun E => (test_bool rfl).trans ?_) ?_
  · rw [decide_eq_true ⟨h.2.2.1, h.2.2.2⟩]; rfl
  refine .ret (at_ 2) (fun E => eval_record (vs := [int d.year, int d.month, int d.day]) rfl rfl) (Keeps.alloc _ _ _) ⟨_, rfl, ?_⟩
  exact ⟨field_new (by decide) (Nat.le_refl _) _, field_new (by decide) (Nat.le_refl _) _, field_new (by decide) (Nat.le_refl _) _⟩

omit has in
theorem first_day (y : Int) : (⟨y, 1, 1⟩ : IsoDate).IsReal := by
  have := IsoDate.daysInMonth_ge y (m := 1) (by decide)
  refine ⟨Nat.le_refl 1, Nat.le_of_ble_eq_true rfl, Nat.le_refl 1, ?_⟩
  show ((1 : Nat) : Int) ≤ IsoDate.daysInMonth y 1; omega

/-- ISOWeekOfYear, for a day that is in the last week of the year before. -/
theorem week_before {y : Int} {L : Locals M} (hs : L.size = 19) (h1 : local? L 1 = int y) (h4 : local? L 4 = int 5) (h5 : local? L 5 = int 6) (h7 : local? L 7 = int 53) :
    Returns P H σ n%"ISOWeekOfYear" 11 L fun v _ => ∃ s, v = .record s := by
  have at_ := has.fetch (a := n%"ISOWeekOfYear") (by decide)
  refine .gives (at_ 11) (vs := [int y, int 1, int 1]) (fun E => evalArgs_one (by the_local) rfl) (creates_date has ⟨y, 1, 1⟩ (first_day y) σ) fun _ σ₃ _ ⟨s, hs', hd⟩ => ?_
  subst hs'
  refine .gives (at_ 12) (vs := [.record s]) (fun E => evalArgs_one (by the_local) rfl) (day_of_week has hd ⟨Nat.le_refl 1, Nat.le_of_ble_eq_true rfl⟩) fun _ σ₄ _ ⟨n, hn⟩ => ?_
  subst hn
  refine .branch (at_ 13) (fun E => test_compare .eq (a := n) (b := 5) (by the_local) (by the_local)) (fun _ => ?_) (fun _ => ?_)
  · exact .ret (at_ 14) (fun E => eval_record rfl (evalAll_two (v := int 53) (by the_local) (eval_sub (a := y) (by the_local) rfl))) (Keeps.alloc _ _ _) ⟨_, rfl⟩
  have last {b : Bool} {σ : M.Store} {L : Locals M} (hb : local? L 18 = .bool b) (h1 : local? L 1 = int y) (h7 : local? L 7 = int 53) :
      Returns P H σ n%"ISOWeekOfYear" 24 L fun v _ => ∃ s, v = .record s := by
    refine .branch (at_ 24) (fun E => test_bool hb) (fun _ => ?_) (fun _ => ?_)
    · exact .ret (at_ 25) (fun E => eval_record rfl (evalAll_two (eval_var h7 nofun) (eval_sub (eval_var h1 nofun) rfl))) (Keeps.alloc _ _ _) ⟨_, rfl⟩
    · exact .ret (at_ 26) (fun E => eval_record rfl (evalAll_two (eval_sub (eval_var h7 nofun) rfl) (eval_sub (eval_var h1 nofun) rfl))) (Keeps.alloc _ _ _) ⟨_, rfl⟩
  refine .branch (at_ 15) (fun E => test_compare .eq (a := n) (b := 6) (by the_local) (by the_local)) (fun _ => ?_) (fun _ => ?_)
  · refine .value (at_ 16) (vs := [int (y - 1)]) (fun E => evalArgs_one (eval_sub (by the_local) rfl) rfl) (time_for_year has has_day _ σ₄) fun σ₅ _ => ?_
    refine .value (at_ 17) (vs := [int _]) (fun E => evalArgs_one (by the_local) rfl) (in_leap_year has has_day (year_of_first _) σ₅) fun σ₆ _ => ?_
    refine .branch (at_ 18) (fun E => test_compare .eq (a := leapDay (y - 1)) (b := 1) (by the_local) rfl) (fun _ => ?_) (fun _ => ?_)
    · exact .eval (at_ 19) (v := .bool true) (fun E => rfl) (.refl _) (.jump (at_ 20) (.jump (at_ 22) (last (by locals) (by locals) (by locals))))
    · exact .eval (at_ 21) (v := .bool false) (fun E => rfl) (.refl _) (.jump (at_ 22) (last (by locals) (by locals) (by locals)))
  · exact .eval (at_ 23) (v := .bool false) (fun E => rfl) (.refl _) (last (by locals) (by locals) (by locals))

/-- ISOWeekOfYear, for the others. -/
theorem week_within {y n w k : Int} {L : Locals M} (hs : L.size = 19) (h1 : local? L 1 = int y) (h3 : local? L 3 = int 4) (h7 : local? L 7 = int 53)
    (h8 : local? L 8 = int n) (h9 : local? L 9 = int w) (h10 : local? L 10 = int k) :
    Returns P H σ n%"ISOWeekOfYear" 27 L fun v _ => ∃ s, v = .record s := by
  have at_ := has.fetch (a := n%"ISOWeekOfYear") (by decide)
  refine .branch (at_ 27) (fun E => test_compare .eq (a := k) (b := 53) (by the_local) (by the_local)) (fun _ => ?_) (fun _ => ?_)
  · refine .value (at_ 28) (vs := [int y]) (fun E => evalArgs_one (by the_local) rfl) (days_in_year has y σ) fun σ₃ _ => ?_
    refine .eval (at_ 29) (fun E => eval_sub (a := yearDays y) (b := n) (by the_local) (by the_local)) (.refl _) ?_
    refine .eval (at_ 30) (fun E => eval_sub (a := 4) (b := w) (by the_local) (by the_local)) (.refl _) ?_
    refine .branch (at_ 31) (fun E => test_compare .lt (a := yearDays y - n) (b := 4 - w) (by the_local) (by the_local)) (fun _ => ?_) (fun _ => ?_)
    · exact .ret (at_ 32) (fun E => eval_record rfl (evalAll_two rfl (eval_add (a := y) (by the_local) rfl))) (Keeps.alloc _ _ _) ⟨_, rfl⟩
    · exact .ret (at_ 33) (fun E => eval_record rfl (evalAll_two (v := int k) (w := int y) (by the_local) (by the_local))) (Keeps.alloc _ _ _) ⟨_, rfl⟩
  · exact .ret (at_ 33) (fun E => eval_record rfl (evalAll_two (v := int k) (w := int y) (by the_local) (by the_local))) (Keeps.alloc _ _ _) ⟨_, rfl⟩

/-- `sec-temporal-isoweekofyear`: whatever week it is, the steps come to their end. Nobody asks for it here. -/
theorem week_of_year {r : Ref} {d : IsoDate} (hr : HasDate σ r d) (h : 1 ≤ d.month ∧ d.month ≤ 12) :
    Gives P H σ n%"ISOWeekOfYear" [.record r] fun v _ => ∃ s, v = .record s := by
  refine ⟨_, has n%"ISOWeekOfYear" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"ISOWeekOfYear") (by decide)
  refine .eval (at_ 0) (fun E => hr.eval_year rfl) (.refl _) (.eval (at_ 1) (fun E => rfl) (.refl _) (.eval (at_ 2) (fun E => rfl) (.refl _)
    (.eval (at_ 3) (fun E => rfl) (.refl _) (.eval (at_ 4) (fun E => rfl) (.refl _) (.eval (at_ 5) (fun E => rfl) (.refl _) (.eval (at_ 6) (fun E => rfl) (.refl _) ?_))))))
  refine .gives (at_ 7) (vs := [.record r]) (fun E => rfl) (day_of_year has hr h) fun _ σ₁ hk₁ ⟨n, hn⟩ => ?_
  subst hn
  refine .gives (at_ 8) (vs := [.record r]) (fun E => rfl) (day_of_week has (hr.keeps hk₁) h) fun _ σ₂ hk₂ ⟨w, hw⟩ => ?_
  subst hw
  refine .eval (at_ 9) (fun E => eval_floor (b := 7) (by decide) (eval_add (b := 3) (eval_sub (b := w) (eval_add (a := n) (b := 7) rfl rfl) rfl) rfl) rfl) (.refl _) ?_
  exact .branch (at_ 10) (fun E => test_compare .lt (b := 1) rfl rfl) (fun _ => week_before has (y := d.year) rfl rfl rfl rfl rfl)
    (fun _ => week_within has (y := d.year) (n := n) (w := w) rfl rfl rfl rfl rfl rfl rfl)

/-- `sec-temporal-balanceisoyearmonth` -/
theorem balances (y m : Int) (σ : M.Store) : Gives P H σ n%"BalanceISOYearMonth" [int y, int m] fun v σ' =>
    ∃ r, v = .record r ∧ M.field σ' r n%"Year" = int (y + (m - 1) / 12) ∧ M.field σ' r n%"Month" = int ((m - 1) % 12 + 1) := by
  refine ⟨_, has n%"BalanceISOYearMonth" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"BalanceISOYearMonth") (by decide)
  refine .eval (at_ 0) (fun E => eval_add rfl (eval_floor (by decide) (eval_sub rfl rfl) rfl)) (.refl _) ?_
  refine .eval (at_ 1) (fun E => eval_add (eval_modulo (by decide) (eval_sub rfl rfl) rfl) rfl) (.refl _) ?_
  exact .ret (at_ 2) (fun E => eval_record rfl (evalAll_two rfl rfl)) (Keeps.alloc _ _ _) ⟨_, rfl, field_new (by decide) (Nat.le_refl _) _, field_new (by decide) (Nat.le_refl _) _⟩

/-- `sec-temporal-regulateisodate`, for ~constrain~ -/
theorem constrains (d : IsoDate) (h : 1 ≤ d.month ∧ d.month ≤ 12) (hd : 1 ≤ d.day) (σ : M.Store) :
    Gives P H σ n%"RegulateISODate" [int d.year, int d.month, int d.day, .enum n%"constrain"] fun v σ' => ∃ r, v = .normal (.record r) ∧ HasDate σ' r d.constrain := by
  refine ⟨_, has n%"RegulateISODate" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"RegulateISODate") (by decide)
  refine .yes (at_ 0) (fun E => rfl) ?_
  refine .eval (at_ 1) (v := int d.month) (fun E => (eval_clamp (a := d.month) (lo := 1) (hi := 12) rfl rfl rfl).trans (by rw [show min (max (d.month : Int) 1) 12 = d.month by omega])) (.refl _) ?_
  refine .value (at_ 2) (vs := [int d.year, int d.month]) (fun E => rfl) (days_in_month has has_day d.year h σ) fun σ₁ _ => ?_
  have long := IsoDate.daysInMonth_ge d.year h
  refine .eval (at_ 3) (v := int d.constrain.day) (fun E => (eval_clamp (a := d.day) (lo := 1) rfl rfl rfl).trans ?_) (.refl _) ?_
  · have : ((Nat.min d.day (IsoDate.daysInMonth d.year d.month).toNat : Nat) : Int) = min (max (d.day : Int) 1) (IsoDate.daysInMonth d.year d.month) := by
      show ((min d.day _ : Nat) : Int) = _; omega
    rw [← this]; rfl
  refine .jump (at_ 4) ?_
  refine .gives (at_ 9) (vs := [int d.constrain.year, int d.constrain.month, int d.constrain.day]) (fun E => rfl) (creates_date has d.constrain (IsoDate.constrain_real d h hd) σ₁)
    fun _ σ₂ _ ⟨r, hr, hdate⟩ => ?_
  subst hr
  exact .ret (at_ 10) (fun E => rfl) (.refl _) ⟨r, rfl, hdate⟩

/-- `sec-temporal-adddaystoisodate` -/
theorem adds_days {r : Ref} {d : IsoDate} (hr : HasDate σ r d) (h : 1 ≤ d.month ∧ d.month ≤ 12) (n : Int) :
    Gives P H σ n%"AddDaysToISODate" [.record r, int n] fun v σ' => ∃ s, v = .record s ∧ HasDate σ' s (IsoDate.ofDay (d.toDay + n)) := by
  refine ⟨_, has n%"AddDaysToISODate" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"AddDaysToISODate") (by decide)
  refine .value (at_ 0) (fun E => evalArgs_one (hr.eval_year rfl) (evalArgs_one (eval_sub (hr.eval_month rfl) rfl) (evalArgs_one (hr.eval_day rfl) rfl))) (days_of_date has d h σ) fun σ₁ _ => ?_
  refine .eval (at_ 1) (fun E => eval_add rfl rfl) (.refl _) ?_
  generalize d.toDay + n = day
  refine .value (at_ 2) (vs := [int day, int 0]) (fun E => rfl) (days_to_ms has has_day _ σ₁) fun σ₂ _ => ?_
  have same : 86400000 * day / 86400000 = day := Int.mul_ediv_cancel_left _ (by decide)
  refine .value (at_ 3) (vs := [int _]) (fun E => rfl) (time_to_year has has_day _ σ₂) fun σ₃ _ => ?_
  refine .value (at_ 4) (vs := [int _]) (fun E => rfl) (month_in_year has has_day rfl σ₃) fun σ₄ _ => ?_
  refine .eval (at_ 5) (fun E => eval_add rfl rfl) (.refl _) ?_
  refine .value (at_ 6) (vs := [int _]) (fun E => rfl) (date_in_month has has_day rfl σ₄) fun σ₅ _ => ?_
  rw [same]
  refine .gives (at_ 7) (vs := [int (IsoDate.ofDay day).year, int (IsoDate.ofDay day).month, int (IsoDate.ofDay day).day]) (fun E => rfl) (creates_date has _ (IsoDate.ofDay_real day).1 σ₅)
    fun _ σ₆ _ ⟨s, hs, hd⟩ => ?_
  subst hs
  exact .ret (at_ 8) (fun E => rfl) (.refl _) ⟨s, rfl, hd⟩

/-! ## Codes of months -/

omit has in
/-- The code units of the code of a month: "M" and two digits. -/
def codeUnits (m : Nat) : List Nat := [77, 48 + m / 10, 48 + m % 10]

omit has in
/-- A String that is the code of a month. -/
def IsCode (m : Nat) (v : Value M) : Prop := ∃ s, v = .str s ∧ M.strUnits s = codeUnits m

omit has in
theorem strLit_units (u : Utf16) : M.strUnits (M.strLit u) = u.units := M.laws.strUnits_lit u

/-- `sec-tozeropaddeddecimalstring`, of the number of a month in two digits -/
theorem two_digits {m : Nat} (h : 1 ≤ m ∧ m ≤ 12) (hl : 3 ≤ M.limits.stringLength) (σ : M.Store) :
    Gives P H σ n%"ToZeroPaddedDecimalString" [int m, int 2] fun v _ => ∃ s, v = .str s ∧ M.strUnits s = [48 + m / 10, 48 + m % 10] := by
  refine ⟨_, has n%"ToZeroPaddedDecimalString" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"ToZeroPaddedDecimalString") (by decide)
  have pad := has.fetch (a := n%"StringPad") (by decide)
  have digits : Prim.digitUnits 10 m = if m < 10 then [48 + m] else [48 + m / 10, 48 + m % 10] := by
    have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have length : (Prim.digitUnits 10 m).length ≤ M.limits.stringLength := by rw [digits]; split <;> simp <;> omega
  have units : M.strUnits (M.strOfUnits (Prim.digitUnits 10 m)) = Prim.digitUnits 10 m :=
    M.laws.strUnits_of _ (by rw [digits]; intro u hu; split at hu <;> simp at hu <;> omega)
  refine .eval (at_ 0) (v := .str (M.strOfUnits (Prim.digitUnits 10 m))) (fun E => ?_) (.refl _) ?_
  · show Prim.newString (Prim.digitUnits 10 m) σ = _
    unfold Prim.newString Prim.stringOf
    rw [StringCorrect.tooLong_none length]
  generalize M.strOfUnits (Prim.digitUnits 10 m) = s at units ⊢
  have padded : Gives P H σ n%"StringPad" [.str s, int 2, .str (M.strLit u%"0"), .enum n%"start"] fun v _ => ∃ s, v = .str s ∧ M.strUnits s = [48 + m / 10, 48 + m % 10] := by
    refine ⟨_, has n%"StringPad" (by decide), rfl, rfl, ?_⟩
    refine .eval (pad 0) (v := int (M.strLength s)) (fun E => rfl) (.refl _) ?_
    refine .branch (pad 1) (fun E => test_compare .le (a := 2) (b := M.strLength s) rfl rfl) (fun hb => .ret (pad 2) (fun E => rfl) (.refl _) ⟨s, rfl, ?_⟩) (fun hb => ?_)
    · rw [decide_eq_true_eq, M.laws.strLength_eq, units, digits] at hb
      rw [units, digits]; split
      · next h10 => rw [ite_eq_left h10] at hb; simp at hb
      · rfl
    rw [decide_eq_false_iff_not, M.laws.strLength_eq, units, digits] at hb
    have h10 : m < 10 := by
      refine Nat.lt_of_not_le fun h => hb ?_
      rw [ite_eq_right (by omega)]; simp
    rw [ite_eq_left h10] at digits
    refine .no (pad 3) (fun E => (test_is (v := .str (M.strLit u%"0")) (w := .str (M.strLit u%"")) rfl rfl).trans ?_) ?_
    · congr 1
      show M.strIs _ _ = false
      rw [← Bool.not_eq_true, M.laws.strIs_iff, strLit_units, strLit_units]
      decide
    have one : (2 : Int) - (M.strLength s : Int) = ((1 : Nat) : Int) := by rw [M.laws.strLength_eq, units, digits]; rfl
    refine .eval (pad 5) (v := int ((1 : Nat) : Int)) (fun E => ?_) (.refl _) ?_
    · rw [← one]; exact eval_sub rfl rfl
    obtain ⟨t, ht, hu⟩ := (StringCorrect.repeats_within ⟨P, [], [], 0⟩ σ (M.strLit u%"0") 1 2 (.inl (by rw [strLit_units]; decide)) (by decide)).1 (by omega)
    refine .eval (pad 6) (v := .str t) (fun E => ?_) (.refl _) ?_
    · obtain ⟨t', ht', hu'⟩ := (StringCorrect.repeats_within E σ (M.strLit u%"0") 1 2 (.inl (by rw [strLit_units]; decide)) (by decide)).1 (by omega)
      have same : t' = t := by
        have h1 : Prim.run .cycle E [.str (M.strLit u%"0"), Prim.nat 1, Prim.nat 2] σ = Prim.run .cycle ⟨P, [], [], 0⟩ [.str (M.strLit u%"0"), Prim.nat 1, Prim.nat 2] σ := rfl
        rw [ht, ht'] at h1; cases h1; rfl
      rw [← same]; exact ht'
    refine .yes (pad 7) (fun E => rfl) ?_
    have parts : StringCorrect.Parts σ [.str t, .str s] (M.strUnits t ++ (M.strUnits s ++ [])) := .cons (.string t) (.cons (.string s) .nil)
    refine .ret' (pad 8) fun E => ?_
    obtain ⟨u, hu₁, hu₂⟩ := (StringCorrect.concatenates σ _ _ parts E).1 (by rw [hu, units, digits, strLit_units]; simp [StringCorrect.cycled]; omega)
    refine ⟨.str u, σ, hu₁, .refl _, u, rfl, ?_⟩
    rw [hu₂, hu, units, digits, strLit_units, show m / 10 = 0 by omega, show m % 10 = m by omega]
    rfl
  refine .gives (at_ 1) (vs := [.str s, int 2, .str (M.strLit u%"0"), .enum n%"start"]) (fun E => rfl) padded fun _ σ₁ _ ⟨t, ht, hu⟩ => ?_
  subst ht
  exact .ret (at_ 2) (fun E => rfl) (.refl _) ⟨t, rfl, hu⟩

/-- `sec-temporal-createmonthcode`, for a month that is not a leap month -/
theorem month_code {m : Nat} (h : 1 ≤ m ∧ m ≤ 12) (hl : 3 ≤ M.limits.stringLength) (σ : M.Store) :
    Gives P H σ n%"CreateMonthCode" [int m, .bool false] fun v _ => IsCode m v := by
  refine ⟨_, has n%"CreateMonthCode" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"CreateMonthCode") (by decide)
  refine .assert (at_ 0) (fun E => (test_or (test_not (test_bool (b := false) (c := false) rfl)) (test_compare .gt (a := m) (b := 0) rfl rfl)).trans ?_) ?_
  · congr 1; show decide _ = true; rw [decide_eq_true_eq]; omega
  refine .gives (at_ 1) (vs := [int m, int 2]) (fun E => rfl) (two_digits has h hl σ) fun _ σ₁ _ ⟨s, hs, hu⟩ => ?_
  subst hs
  refine .no (at_ 2) (fun E => rfl) (.ret' (at_ 4) fun E => ?_)
  have parts : StringCorrect.Parts σ₁ [int 77, .str s] ([77] ++ (M.strUnits s ++ [])) := .cons (.unit (u := 77) (by decide)) (.cons (.string s) .nil)
  obtain ⟨u, hu₁, hu₂⟩ := (StringCorrect.concatenates σ₁ _ _ parts E).1 (by rw [hu]; exact hl)
  exact ⟨.str u, σ₁, hu₁, .refl _, u, rfl, by rw [hu₂, hu]; rfl⟩

omit has in
theorem codes_same {m k : Nat} (_ : m ≤ 12) (_ : k ≤ 12) {v w : Value M} (hv : IsCode m v) (hw : IsCode k w) : isSame v w = decide (m = k) := by
  obtain ⟨s, rfl, hs⟩ := hv
  obtain ⟨t, rfl, ht⟩ := hw
  show M.strIs s t = _
  rw [Bool.eq_iff_iff, M.laws.strIs_iff, hs, ht, decide_eq_true_eq]
  unfold codeUnits
  constructor
  · intro h; simp only [List.cons.injEq, and_true] at h; omega
  · rintro rfl; rfl

omit has in
/-- "is lexicographically less than" (§7.2.12), of two codes: the first of the two in order is the other one. -/
theorem codes_order {m k : Nat} (_ : m ≤ 12) (_ : k ≤ 12) (ne : m ≠ k) {x y : Exp} {v w : Value M} (hv : IsCode m v) (hw : IsCode k w) {L : Locals M}
    (hx : ∀ (E : Env M), Machine.eval E L x σ = .ok v σ) (hy : ∀ (E : Env M), Machine.eval E L y σ = .ok w σ)
    (hy' : ∀ (E : Env M) (σ' : M.Store), Keeps σ σ' → Machine.eval E L y σ' = .ok w σ') :
    ∃ σ', Keeps σ σ' ∧ ∀ E : Env M, test E L (.is (.prim .first [.prim .sortedStrings [.list [x, y]]]) y) σ = .ok (decide (k < m)) σ' := by
  obtain ⟨s, rfl, hs⟩ := hv
  obtain ⟨t, rfl, ht⟩ := hw
  obtain ⟨r, σ₁, hn, hr⟩ := newList_makes σ [.str s, .str t]
  have order : Prim.lexLe (codeUnits m) (codeUnits k) = decide (m < k) := by
    have a : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
    have b : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
    rcases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases b with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd rfl ne
  let sorted : List (Value M) := if m < k then [.str s, .str t] else [.str t, .str s]
  have hsort : Prim.sortStrings [.str s, .str t] [] = some sorted := by
    show Prim.sortStrings [.str t] (Prim.insertByKey (M.strUnits s) (.str s) []) = _
    show Prim.sortStrings [] (Prim.insertByKey (M.strUnits t) (.str t) [(M.strUnits s, .str s)]) = _
    unfold Prim.insertByKey
    rw [hs, ht, order]
    show some _ = some (if m < k then _ else _)
    by_cases h : m < k
    · simp only [h, decide_true, ite_true]; rfl
    · simp only [h, decide_false, ite_false]; rfl
  obtain ⟨r₂, σ₂, hn₂, hr₂⟩ := newList_makes σ₁ sorted
  have k₂ : Keeps σ σ₂ := (Keeps.list hr).trans (Keeps.list hr₂)
  refine ⟨σ₂, k₂, fun E => ?_⟩
  have list : Machine.eval E L (.list [x, y]) σ = .ok (.list r) σ₁ := by
    show makeList (evalAll E L [x, y] σ) = _
    rw [evalAll_two (hx E) (hy E)]; exact hn
  have inner : Machine.eval E L (.prim .sortedStrings [.list [x, y]]) σ = .ok (.list r₂) σ₂ := by
    show runPrim .sortedStrings E (evalArgs E L [.list [x, y]] σ) = _
    rw [evalArgs_one list rfl]
    show (match Prim.sortStrings (M.elems σ₁ r) [] with | some vs => Prim.newList vs σ₁ | none => _) = _
    rw [(IsList.of hr).2, hsort]; exact hn₂
  have first : Machine.eval E L (.prim .first [.prim .sortedStrings [.list [x, y]]]) σ = .ok (if m < k then .str s else .str t) σ₂ := by
    show runPrim .first E (evalArgs E L [_] σ) = _
    rw [evalArgs_one inner rfl]
    show (match M.elem σ₂ r₂ 0 with | some v => Res.ok v σ₂ | none => _) = _
    rw [M.laws.elem_eq, (IsList.of hr₂).2]
    show (match (if m < k then _ else _ : List (Value M))[0]? with | some v => Res.ok v σ₂ | none => _) = _
    by_cases h : m < k
    · simp only [h, ite_true]; rfl
    · simp only [h, ite_false]; rfl
  show aboutAll areSame (evalAll E L [_, y] σ) = _
  have both : evalAll E L [.prim .first [.prim .sortedStrings [.list [x, y]]], y] σ = .ok [if m < k then .str s else .str t, .str t] σ₂ := by
    show andThen (evalAll E L [y]) (Machine.eval E L _ σ) = _
    rw [first]
    show prependTo _ (andThen (.ok []) (Machine.eval E L y σ₂)) = _
    rw [hy' E σ₂ k₂]; rfl
  rw [both]
  show Res.ok (isSame _ _) σ₂ = _
  congr 1
  have : ∀ z : M.Str, isSame (.str z : Value M) (.str t) = M.strIs z t := fun _ => rfl
  by_cases h : m < k
  · rw [ite_eq_left h, this, decide_eq_false (by omega), ← Bool.not_eq_true, M.laws.strIs_iff, hs, ht]
    intro e; unfold codeUnits at e; simp only [List.cons.injEq, and_true] at e; omega
  · rw [ite_eq_right h, this, decide_eq_true (by omega), M.laws.strIs_iff]

/-! ## Dates as a calendar has them -/

omit has in
/-- A Calendar Date Record of the ISO 8601 calendar for this date, as far as ISODateSurpasses reads it. -/
structure IsCalendarDate (σ : M.Store) (r : Ref) (d : IsoDate) : Prop extends HasDate σ r d where
  code : IsCode d.month (M.field σ r n%"MonthCode")

omit has in
theorem IsCode.there {m : Nat} {v : Value M} (h : IsCode m v) : v ≠ .absent := by obtain ⟨s, rfl, _⟩ := h; exact nofun

omit has in
theorem IsCalendarDate.keeps {σ' : M.Store} {r : Ref} {d : IsoDate} (h : IsCalendarDate σ r d) (hk : Keeps σ σ') : IsCalendarDate σ' r d :=
  { h.toHasDate.keeps hk with code := by rw [hk.field rfl h.code.there]; exact h.code }

omit has in
theorem IsCalendarDate.eval_code {σ' : M.Store} {r : Ref} {d : IsoDate} (h : IsCalendarDate σ r d) {E : Env M} {L : Locals M} {x : Nat} (hk : Keeps σ σ') (hx : local? L x = .record r) :
    Machine.eval E L (.field (.var x) n%"MonthCode") σ' = .ok (M.field σ r n%"MonthCode") σ' :=
  eval_field (eval_var hx nofun) (hk.field rfl h.code.there) h.code.there

/-- `sec-temporal-calendarisotodate`, for the ISO 8601 calendar -/
theorem to_calendar {r : Ref} {d : IsoDate} (hr : HasDate σ r d) (h : 1 ≤ d.month ∧ d.month ≤ 12) (hl : 3 ≤ M.limits.stringLength) :
    Gives P H σ n%"CalendarISOToDate" [.str (M.strLit u%"iso8601"), .record r] fun v σ' => ∃ s, v = .record s ∧ IsCalendarDate σ' s d := by
  refine ⟨_, has n%"CalendarISOToDate" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"CalendarISOToDate") (by decide)
  refine .yes (at_ 0) (fun E => (test_is (v := .str (M.strLit u%"iso8601")) (w := .str (M.strLit u%"iso8601")) rfl rfl).trans ?_) ?_
  · congr 1; exact (M.laws.strIs_iff _ _).2 rfl
  refine .value (at_ 1) (vs := [int d.year]) (fun E => evalArgs_one (hr.eval_year rfl) rfl) (time_for_year has has_day _ σ) fun σ₁ k₁ => ?_
  refine .value (at_ 2) (vs := [int _]) (fun E => rfl) (in_leap_year has has_day (year_of_first _) σ₁) fun σ₂ k₂ => ?_
  have hr := hr.keeps (k₁.trans k₂)
  suffices rest : ∀ (b : Bool) (L : Locals M), L.size = 12 → local? L 1 = .record r → local? L 2 = .bool b →
      Returns P H σ₂ n%"CalendarISOToDate" 7 L fun v σ' => ∃ s, v = .record s ∧ IsCalendarDate σ' s d by
    refine .branch (at_ 3) (fun E => test_compare .eq (a := leapDay d.year) (b := 1) rfl rfl) (fun _ => ?_) (fun _ => ?_)
    · exact .eval (at_ 4) (v := .bool true) (fun E => rfl) (.refl _) (.jump (at_ 5) (rest true _ rfl rfl rfl))
    · exact .eval (at_ 6) (v := .bool false) (fun E => rfl) (.refl _) (rest false _ rfl rfl rfl)
  intro b L hs h1 h2
  refine .eval (at_ 7) (fun E => hr.eval_year (by locals)) (.refl _) (.eval (at_ 8) (fun E => hr.eval_month (by locals)) (.refl _) ?_)
  refine .gives (at_ 9) (vs := [int d.month, .bool false]) (fun E => evalArgs_one (hr.eval_month (by locals)) rfl) (month_code has h hl σ₂) fun code σ₃ k₃ hcode => ?_
  refine .eval (at_ 10) (fun E => (hr.keeps k₃).eval_day (by locals)) (.refl _) ?_
  refine .gives (at_ 11) (vs := [.record r]) (fun E => evalArgs_one (by the_local) rfl) (day_of_week has (hr.keeps k₃) h) fun _ σ₄ k₄ ⟨week, e⟩ => ?_
  subst e
  refine .gives (at_ 12) (vs := [.record r]) (fun E => evalArgs_one (by the_local) rfl) (day_of_year has (hr.keeps (k₃.trans k₄)) h) fun _ σ₅ k₅ ⟨day, e⟩ => ?_
  subst e
  refine .gives (at_ 13) (vs := [.record r]) (fun E => evalArgs_one (by the_local) rfl) (week_of_year has (hr.keeps ((k₃.trans k₄).trans k₅)) h) fun _ σ₆ k₆ ⟨weeks, e⟩ => ?_
  subst e
  have hr₆ := hr.keeps (((k₃.trans k₄).trans k₅).trans k₆)
  refine .value (at_ 14) (vs := [int d.year, int d.month]) (fun E => evalArgs_two (hr₆.eval_year (by locals)) (hr₆.eval_month (by locals))) (days_in_month has has_day d.year h σ₆) fun σ₇ k₇ => ?_
  refine .value (at_ 15) (vs := [int d.year]) (fun E => evalArgs_one ((hr₆.keeps k₇).eval_year (by locals)) rfl) (days_in_year has d.year σ₇) fun σ₈ k₈ => ?_
  refine .ret (at_ 16) (fun E => eval_record (vs := [.undefined, .undefined, int d.year, int d.month, code, int d.day, int week, int day, .record weeks, int 7,
      int (IsoDate.daysInMonth d.year d.month), int (yearDays d.year), int 12, .bool b]) rfl ?_) (Keeps.alloc _ _ _) ⟨_, rfl, ⟨?_, ?_, ?_⟩, ?_⟩
  · refine evalAll_cons rfl (evalAll_cons rfl (evalAll_cons (by the_local) (evalAll_cons (by the_local) (evalAll_cons (eval_var (by locals) hcode.there)
      (evalAll_cons (by the_local) (evalAll_cons (by the_local) (evalAll_cons (by the_local) (evalAll_cons (by the_local) (evalAll_cons rfl
      (evalAll_cons (by the_local) (evalAll_cons (by the_local) (evalAll_cons rfl (evalAll_cons (by the_local) rfl)))))))))))))
  · exact field_new (by decide) (Nat.le_refl _) _
  · exact field_new (by decide) (Nat.le_refl _) _
  · exact field_new (by decide) (Nat.le_refl _) _
  · rw [field_new (by decide) (Nat.le_refl _)]; exact hcode

/-- `sec-temporal-comparesurpasses`: the month is a number or its code. -/
theorem compare_surpasses {forward : Bool} {r : Ref} {b : IsoDate} (hb : IsCalendarDate σ r b) (hbm : 1 ≤ b.month ∧ b.month ≤ 12) (y : Int) {m : Nat}
    (hm : 1 ≤ m ∧ m ≤ 12) (d : Nat) {v : Value M} (hv : v = int m ∨ IsCode m v) :
    Gives P H σ n%"CompareSurpasses" [int (signed forward 1), int y, v, int d, .record r] fun w _ => w = .bool (isPast forward ⟨y, m, d⟩ b) := by
  refine ⟨_, has n%"CompareSurpasses" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"CompareSurpasses") (by decide)
  have there : v ≠ .absent := by
    rcases hv with rfl | h
    · exact nofun
    · exact h.there
  have value (e : Bool) (h : isPast forward ⟨y, m, d⟩ b = e) : (.bool e : Value M) = .bool (isPast forward ⟨y, m, d⟩ b) := by rw [h]
  have forth (h : forward = true) : isPast forward ⟨y, m, d⟩ b = true ↔ b.year < y ∨ (b.year = y ∧ (b.month < m ∨ (b.month = m ∧ b.day < d))) := by
    subst h; exact IsoDate.isBefore_fields b ⟨y, m, d⟩
  have back (h : forward = false) : isPast forward ⟨y, m, d⟩ b = true ↔ y < b.year ∨ (y = b.year ∧ (m < b.month ∨ (m = b.month ∧ d < b.day))) := by
    subst h; exact IsoDate.isBefore_fields ⟨y, m, d⟩ b
  have sign : (forward = true ∧ signed forward 1 = 1) ∨ (forward = false ∧ signed forward 1 = -1) := by cases forward <;> simp [signed]
  have past (h : 0 < signed forward 1 * (y - b.year) ∨ (y = b.year ∧ (0 < signed forward 1 * ((m : Int) - b.month) ∨ (m = b.month ∧ 0 < signed forward 1 * ((d : Int) - b.day))))) :
      isPast forward ⟨y, m, d⟩ b = true := by
    rcases sign with ⟨f, s⟩ | ⟨f, s⟩ <;> rw [s] at h
    · rw [forth f]; omega
    · rw [back f]; omega
  have notPast (h : (y ≠ b.year ∧ ¬0 < signed forward 1 * (y - b.year)) ∨ (y = b.year ∧ m ≠ b.month ∧ ¬0 < signed forward 1 * ((m : Int) - b.month)) ∨
      (y = b.year ∧ m = b.month ∧ (d = b.day ∨ ¬0 < signed forward 1 * ((d : Int) - b.day)))) : isPast forward ⟨y, m, d⟩ b = false := by
    rw [← Bool.not_eq_true]
    rcases sign with ⟨f, s⟩ | ⟨f, s⟩ <;> rw [s] at h
    · rw [forth f]; omega
    · rw [back f]; omega
  have no {σ' : M.Store} (h : isPast forward ⟨y, m, d⟩ b = false) :
      Returns P H σ' n%"CompareSurpasses" 19 (initialLocals [int (signed forward 1), int y, v, int d, .record r] 5) fun w _ => w = .bool (isPast forward ⟨y, m, d⟩ b) :=
    .ret (at_ 19) (v := .bool false) (fun E => rfl) (.refl _) (value _ h)
  have yes {σ' : M.Store} {pc : Nat} {q : Notation.StepPath} (hf : fetch P n%"CompareSurpasses" pc = some ⟨q, .ret (.lit (.bool true))⟩) (h : isPast forward ⟨y, m, d⟩ b = true) :
      Returns P H σ' n%"CompareSurpasses" pc (initialLocals [int (signed forward 1), int y, v, int d, .record r] 5) fun w _ => w = .bool (isPast forward ⟨y, m, d⟩ b) :=
    .ret hf (v := .bool true) (fun E => rfl) (.refl _) (value _ h)
  -- the sign times a difference
  have product {L : Locals M} {E : Env M} {σ' : M.Store} {x : Nat} {n k : Int} {f : Name} (h0 : local? L 0 = int (signed forward 1)) (hx : local? L x = int n)
      (hf : Machine.eval E L (.field (.var 4) f) σ' = .ok (int k) σ') :
      test E L (.compare .gt (.prim .mul [.var 0, .prim .sub [.var x, .field (.var 4) f]]) (.lit (.math 0 1))) σ' = .ok (decide (0 < signed forward 1 * (n - k))) σ' :=
    test_compare .gt (eval_mul (eval_var h0 nofun) (eval_sub (eval_var hx nofun) hf)) rfl
  -- the day, when year and month are the same
  have days {σ' : M.Store} (k : Keeps σ σ') (hy : y = b.year) (e : m = b.month) :
      Returns P H σ' n%"CompareSurpasses" 16 (initialLocals [int (signed forward 1), int y, v, int d, .record r] 5) fun w _ => w = .bool (isPast forward ⟨y, m, d⟩ b) := by
    have hb := hb.toHasDate.keeps k
    refine .branch (at_ 16) (fun E => test_compare .ne (a := d) (b := b.day) rfl (hb.eval_day rfl)) (fun h => ?_) (fun h => ?_)
    · rw [decide_eq_true_eq] at h
      refine .branch (at_ 17) (fun E => product rfl rfl (hb.eval_day rfl)) (fun h' => yes (at_ 18) (past ?_)) (fun h' => no (notPast ?_))
      · rw [decide_eq_true_eq] at h'; exact .inr ⟨hy, .inr ⟨e, h'⟩⟩
      · rw [decide_eq_false_iff_not] at h'; exact .inr (.inr ⟨hy, e, .inr h'⟩)
    · rw [decide_eq_false_iff_not] at h
      exact no (notPast (.inr (.inr ⟨hy, e, .inl (by omega)⟩)))
  refine .branch (at_ 0) (fun E => test_compare .ne (a := y) (b := b.year) rfl (hb.eval_year rfl)) (fun hy => ?_) (fun hy => ?_)
  · rw [decide_eq_true_eq] at hy
    refine .branch (at_ 1) (fun E => product rfl rfl (hb.eval_year rfl)) (fun h => yes (at_ 2) (past ?_)) (fun h => .jump (at_ 3) (no (notPast ?_)))
    · rw [decide_eq_true_eq] at h; exact .inl h
    · rw [decide_eq_false_iff_not] at h; exact .inl ⟨hy, h⟩
  have hy : y = b.year := by rw [decide_eq_false_iff_not] at hy; omega
  rcases hv with rfl | hv
  · -- the month is a number
    refine .no (at_ 4) (fun E => rfl) ?_
    refine .branch (at_ 12) (b := decide (m ≠ b.month)) (fun E => ?_) (fun h => ?_) (fun h => days (.refl σ) hy (by rw [decide_eq_false_iff_not] at h; omega))
    · have hne : test E (initialLocals [int (signed forward 1), int y, int m, int d, .record r] 5) (.compare .ne (.var 2) (.field (.var 4) n%"Month")) σ =
          .ok (decide ((m : Int) ≠ b.month)) σ := test_compare .ne rfl (hb.eval_month rfl)
      refine (test_and (b := true) rfl (fun _ => hne) (fun h => nomatch h)).trans ?_
      congr 1; rw [Bool.true_and, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; omega
    · rw [decide_eq_true_eq] at h
      refine .branch (at_ 13) (fun E => product rfl rfl (hb.eval_month rfl)) (fun h' => yes (at_ 14) (past ?_)) (fun h' => .jump (at_ 15) (no (notPast ?_)))
      · rw [decide_eq_true_eq] at h'; exact .inr ⟨hy, .inl h'⟩
      · rw [decide_eq_false_iff_not] at h'; exact .inr (.inl ⟨hy, h, h'⟩)
  · -- the month is a code
    have hcode := hb.code
    have here {L : Locals M} {E : Env M} {σ' : M.Store} (hx : local? L 2 = v) : Machine.eval E L (.var 2) σ' = .ok v σ' := eval_var hx there
    have isString : ∀ E : Env M, test E (initialLocals [int (signed forward 1), int y, v, int d, .record r] 5) (.isA (.var 2) .string) σ = .ok true σ := by
      obtain ⟨s, rfl, _⟩ := hv; exact fun E => rfl
    refine .branch (at_ 4) (b := decide (m ≠ b.month)) (fun E => ?_) (fun h => ?_) (fun h => ?_)
    · refine (test_and (isString E) (fun _ => test_not (test_is (here rfl) (hb.eval_code (.refl σ) rfl))) (fun h => nomatch h)).trans ?_
      congr 1; rw [codes_same hm.2 hbm.2 hv hcode, Bool.true_and, Bool.eq_iff_iff]; simp
    · rw [decide_eq_true_eq] at h
      rcases sign with ⟨f, s⟩ | ⟨f, s⟩
      · refine .yes (at_ 5) (fun E => (test_compare .gt (a := signed forward 1) (b := 0) rfl rfl).trans (by rw [s]; rfl)) ?_
        obtain ⟨σ₁, k₁, first⟩ := codes_order (σ := σ) (x := .var 2) (y := .field (.var 4) n%"MonthCode") (L := initialLocals [int (signed forward 1), int y, v, int d, .record r] 5)
          hm.2 hbm.2 h hv hcode (fun E => here rfl) (fun E => hb.eval_code (.refl σ) rfl) (fun E σ' k => hb.eval_code k rfl)
        have asked : ∀ E : Env M, test E (initialLocals [int (signed forward 1), int y, v, int d, .record r] 5) (.and [.not (.is (.var 2) (.field (.var 4) n%"MonthCode")),
            .is (.prim .first [.prim .sortedStrings [.list [.var 2, .field (.var 4) n%"MonthCode"]]]) (.field (.var 4) n%"MonthCode")]) σ = .ok (decide (b.month < m)) σ₁ := fun E => by
          have ne : (!isSame v (M.field σ r n%"MonthCode")) = true := by rw [codes_same hm.2 hbm.2 hv hcode, decide_eq_false h]; rfl
          refine (test_and (b := true) ((test_not (test_is (here rfl) (hb.eval_code (.refl σ) rfl))).trans (by rw [ne])) (fun _ => first E) (fun h => nomatch h)).trans ?_
          rw [Bool.true_and]
        by_cases hlt : b.month < m
        · exact .yes' (at_ 6) (fun E => (asked E).trans (by rw [decide_eq_true hlt])) k₁ (yes (at_ 7) (past (.inr ⟨hy, .inl (by rw [s]; omega)⟩)))
        · exact .no' (at_ 6) (fun E => (asked E).trans (by rw [decide_eq_false hlt])) k₁ (.jump (at_ 8) (.jump (at_ 11) (no (notPast (.inr (.inl ⟨hy, h, by rw [s]; omega⟩))))))
      · refine .no (at_ 5) (fun E => (test_compare .gt (a := signed forward 1) (b := 0) rfl rfl).trans (by rw [s]; rfl)) ?_
        obtain ⟨σ₁, k₁, first⟩ := codes_order (σ := σ) (x := .field (.var 4) n%"MonthCode") (y := .var 2) (L := initialLocals [int (signed forward 1), int y, v, int d, .record r] 5)
          hbm.2 hm.2 (Ne.symm h) hcode hv (fun E => hb.eval_code (.refl σ) rfl) (fun E => here rfl) (fun E σ' k => here rfl)
        have asked : ∀ E : Env M, test E (initialLocals [int (signed forward 1), int y, v, int d, .record r] 5) (.and [.not (.is (.field (.var 4) n%"MonthCode") (.var 2)),
            .is (.prim .first [.prim .sortedStrings [.list [.field (.var 4) n%"MonthCode", .var 2]]]) (.var 2)]) σ = .ok (decide (m < b.month)) σ₁ := fun E => by
          have ne : (!isSame (M.field σ r n%"MonthCode") v) = true := by rw [codes_same hbm.2 hm.2 hcode hv, decide_eq_false (Ne.symm h)]; rfl
          refine (test_and (b := true) ((test_not (test_is (hb.eval_code (.refl σ) rfl) (here rfl))).trans (by rw [ne])) (fun _ => first E) (fun h => nomatch h)).trans ?_
          rw [Bool.true_and]
        by_cases hlt : m < b.month
        · exact .yes' (at_ 9) (fun E => (asked E).trans (by rw [decide_eq_true hlt])) k₁ (yes (at_ 10) (past (.inr ⟨hy, .inl (by rw [s]; omega)⟩)))
        · exact .no' (at_ 9) (fun E => (asked E).trans (by rw [decide_eq_false hlt])) k₁ (.jump (at_ 11) (no (notPast (.inr (.inl ⟨hy, h, by rw [s]; omega⟩)))))
    · have e : m = b.month := by rw [decide_eq_false_iff_not] at h; omega
      -- a code is not an integer, so the third step asks nothing
      refine .no (at_ 12) (fun E => ?_) (days (.refl σ) hy e)
      obtain ⟨s, rfl, _⟩ := hv; rfl

/-- The end of ISODateSurpasses: the weeks and days, from the month that it came to (`u`, of the date `c`). -/
theorem surpasses_by_days {forward : Bool} {u p q : Ref} {a b c : IsoDate} {weeks days : Int} {L : Locals M} (hs : L.size = 16)
    (h0 : local? L 0 = int (signed forward 1)) (h5 : local? L 5 = int weeks) (h6 : local? L 6 = int days) (h7 : local? L 7 = .record p) (h8 : local? L 8 = .record q)
    (h11 : local? L 11 = .record u) (pa : IsCalendarDate σ p a) (qb : IsCalendarDate σ q b) (bm : 1 ≤ b.month ∧ b.month ≤ 12) (cd : c.day = a.day)
    (uy : M.field σ u n%"Year" = int c.year) (um : M.field σ u n%"Month" = int c.month) (cm : 1 ≤ c.month ∧ c.month ≤ 12) (hd : 1 ≤ a.day) :
    Returns P H σ n%"ISODateSurpasses" 15 L fun v _ => v = .bool (isPast forward (IsoDate.ofDay (c.constrain.toDay + (7 * weeks + days))) b) := by
  have at_ := has.fetch (a := n%"ISODateSurpasses") (by decide)
  refine .gives (at_ 15) (vs := [int c.year, int c.month, int c.day, .enum n%"constrain"]) (fun E => ?_) (constrains has c cm (by omega) σ) fun _ σ₆ k₆ ⟨w, hw, wd⟩ => ?_
  · exact evalArgs_one (eval_field (by the_local) uy nofun) (evalArgs_one (eval_field (by the_local) um nofun) (evalArgs_one (by rw [cd]; exact pa.eval_day h7) rfl))
  subst hw
  have qb := qb.keeps k₆
  have real := IsoDate.constrain_real c cm (by omega)
  refine .must (at_ 16) (v := .record w) (by locals) (.eval (at_ 17) (v := int 7) (fun E => rfl) (.refl _) ?_)
  refine .gives (at_ 18) (vs := [.record w, int (7 * weeks + days)]) (fun E => ?_) (adds_days has wd ⟨real.1, real.2.1⟩ _) fun _ σ₇ k₇ ⟨x, hx, xd⟩ => ?_
  · exact evalArgs_one (by the_local) (evalArgs_one (eval_add (a := 7 * weeks) (b := days) (eval_mul (a := 7) (b := weeks) (by the_local) (by the_local)) (by the_local)) rfl)
  subst hx
  have qb := qb.keeps k₇
  have there := (IsoDate.ofDay_real (c.constrain.toDay + (7 * weeks + days))).1
  generalize IsoDate.ofDay (c.constrain.toDay + (7 * weeks + days)) = g at xd there ⊢
  refine .value (at_ 19) (vs := [int (signed forward 1), int g.year, int g.month, int g.day, .record q]) (fun E => ?_)
    (compare_surpasses has qb bm g.year ⟨there.1, there.2.1⟩ g.day (.inl rfl)) fun σ₈ k₈ => ?_
  · exact evalArgs_one (by the_local) (evalArgs_one (xd.eval_year (by locals)) (evalArgs_one (xd.eval_month (by locals)) (evalArgs_one (xd.eval_day (by locals))
      (evalArgs_one (by the_local) rfl))))
  exact .ret (at_ 20) (fun E => by the_local) (.refl _) rfl

/-- `sec-temporal-isodatesurpasses` -/
theorem surpasses_is {forward : Bool} {r s : Ref} {a b : IsoDate} (hr : HasDate σ r a) (hs : HasDate σ s b) (ha : a.IsReal) (hb : b.IsReal)
    (hl : 3 ≤ M.limits.stringLength) (years months weeks days : Int) :
    Gives P H σ n%"ISODateSurpasses" [int (signed forward 1), .record r, .record s, int years, int months, int weeks, int days] fun v _ =>
      v = .bool (IsoDate.surpasses forward a b years months weeks days) := by
  refine ⟨_, has n%"ISODateSurpasses" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"ISODateSurpasses") (by decide)
  have am : 1 ≤ a.month ∧ a.month ≤ 12 := ⟨ha.1, ha.2.1⟩
  have bm : 1 ≤ b.month ∧ b.month ≤ 12 := ⟨hb.1, hb.2.1⟩
  refine .gives (at_ 0) (vs := [.str (M.strLit u%"iso8601"), .record r]) (fun E => rfl) (to_calendar has hr am hl) fun _ σ₁ k₁ ⟨p, hp, pa⟩ => ?_
  subst hp
  refine .gives (at_ 1) (vs := [.str (M.strLit u%"iso8601"), .record s]) (fun E => rfl) (to_calendar has (hs.keeps k₁) bm hl) fun _ σ₂ k₂ ⟨q, hq, qb⟩ => ?_
  subst hq
  have pa := pa.keeps k₂
  refine .eval (at_ 2) (v := int (a.year + years)) (fun E => eval_add (pa.eval_year rfl) rfl) (.refl _) ?_
  refine .value (at_ 3) (vs := [int (signed forward 1), int (a.year + years), M.field σ₂ p n%"MonthCode", int a.day, .record q]) (fun E => ?_)
    (compare_surpasses has qb bm (a.year + years) am a.day (.inr pa.code)) fun σ₃ k₃ => ?_
  · exact evalArgs_one rfl (evalArgs_one rfl (evalArgs_one (pa.eval_code (.refl _) rfl) (evalArgs_one (pa.eval_day rfl) (evalArgs_one rfl rfl))))
  have pa := pa.keeps k₃
  have qb := qb.keeps k₃
  unfold IsoDate.surpasses
  refine .branch (at_ 4) (fun E => test_bool rfl) (fun h => ?_) (fun h => ?_)
  · have h : isPast forward { a with year := a.year + years } b = true := by simpa using h
    rw [ite_eq_left h]
    exact .ret (at_ 5) (v := .bool true) (fun E => rfl) (.refl _) rfl
  have h : isPast forward { a with year := a.year + years } b = false := by simpa using h
  rw [ite_eq_right (by rw [h]; exact Bool.false_ne_true)]
  refine .branch (at_ 6) (fun E => test_and₃ (test_compare .eq (a := months) (b := 0) rfl rfl) (test_compare .eq (a := weeks) (b := 0) rfl rfl) (test_compare .eq (a := days) (b := 0) rfl rfl))
    (fun h => ?_) (fun h => ?_)
  · rw [ite_eq_left (by simpa [and_assoc] using h)]
    exact .ret (at_ 7) (v := .bool false) (fun E => rfl) (.refl _) rfl
  rw [ite_eq_right (by intro e; rw [e.1, e.2.1, e.2.2] at h; exact absurd h (by decide))]
  refine .eval (at_ 8) (v := int (a.month + months)) (fun E => eval_add (pa.eval_month rfl) rfl) (.refl _) ?_
  refine .gives (at_ 9) (vs := [int (a.year + years), int (a.month + months)]) (fun E => rfl) (balances has _ _ σ₃) fun _ σ₄ k₄ ⟨u, hu, uy, um⟩ => ?_
  subst hu
  have pa := pa.keeps k₄
  have qb := qb.keeps k₄
  -- the month that is so many months later
  let c : IsoDate := IsoDate.addMonths { a with year := a.year + years } months
  have cm : 1 ≤ c.month ∧ c.month ≤ 12 := IsoDate.addMonths_month _ _
  have cy : a.year + years + (a.month + months - 1) / 12 = c.year := by
    show _ = (12 * (a.year + years) + ((a.month - 1 : Nat) : Int) + months) / 12; omega
  have cm' : (a.month + months - 1) % 12 + 1 = c.month := by
    have e : c.month = ((12 * (a.year + years) + ((a.month - 1 : Nat) : Int) + months) % 12).toNat + 1 := rfl
    rw [e]; omega
  rw [cy] at uy
  rw [cm'] at um
  refine .value (at_ 10) (vs := [int (signed forward 1), int c.year, int c.month, int a.day, .record q]) (fun E => ?_) (compare_surpasses has qb bm c.year cm a.day (.inl rfl)) fun σ₅ k₅ => ?_
  · exact evalArgs_one rfl (evalArgs_one (eval_field rfl uy nofun) (evalArgs_one (eval_field rfl um nofun) (evalArgs_one (pa.eval_day rfl) (evalArgs_one rfl rfl))))
  have pa := pa.keeps k₅
  have qb := qb.keeps k₅
  have uy := k₅.field uy nofun
  have um := k₅.field um nofun
  refine .branch (at_ 11) (fun E => test_bool rfl) (fun h => ?_) (fun h => ?_)
  · have h : isPast forward c b = true := (beq_iff_eq (a := isPast forward c b) (b := true)).1 h
    rw [ite_eq_left h]
    exact .ret (at_ 12) (v := .bool true) (fun E => rfl) (.refl _) rfl
  have h : isPast forward c b = false := by
    have h : (isPast forward c b == true) = false := h
    simpa using h
  rw [ite_eq_right (show ¬isPast forward c b = true by rw [h]; exact Bool.false_ne_true)]
  refine .branch (at_ 13) (b := decide (weeks = 0 ∧ days = 0)) (fun E => ?_) (fun h => ?_) (fun h => ?_)
  · refine (test_and (test_compare .eq (a := weeks) (b := 0) rfl rfl) (fun _ => test_compare .eq (a := days) (b := 0) rfl rfl) (fun _ => rfl)).trans ?_
    rw [Bool.decide_and]
  · rw [ite_eq_left (of_decide_eq_true h)]
    exact .ret (at_ 14) (v := .bool false) (fun E => rfl) (.refl _) rfl
  rw [ite_eq_right (of_decide_eq_false h)]
  exact surpasses_by_days has rfl rfl rfl rfl rfl rfl rfl pa qb bm rfl uy um cm ha.2.2.1

/-! ## Durations -/

omit has in
/-- Numbers with one sign, that a duration can have: none of the years, months and weeks has 2^32, and the days are fewer than 2^53 seconds. -/
structure IsDuration (forward : Bool) (years months weeks days : Int) : Prop where
  years : ∃ n : Nat, years = signed forward n ∧ n < 2 ^ 32
  months : ∃ n : Nat, months = signed forward n ∧ n < 2 ^ 32
  weeks : ∃ n : Nat, weeks = signed forward n ∧ n < 2 ^ 32
  days : ∃ n : Nat, days = signed forward n ∧ n < 2 ^ 32

omit has in
theorem of_sign {forward : Bool} {x : Int} (h : ∃ n : Nat, x = signed forward n ∧ n < 2 ^ 32) :
    x.natAbs < 2 ^ 32 ∧ (forward = true → 0 ≤ x) ∧ (forward = false → x ≤ 0) := by
  obtain ⟨n, rfl, hn⟩ := h
  cases forward <;> simp only [signed] <;> refine ⟨by omega, fun _ => ?_, fun _ => ?_⟩ <;> first | omega | contradiction

/-- `sec-temporal-isvalidduration`, for such numbers -/
theorem is_valid_duration {forward : Bool} {y m w d : Int} (h : IsDuration forward y m w d) (hb : 64 ≤ M.limits.bigIntBits) (σ : M.Store) :
    Gives P H σ n%"IsValidDuration" [int y, int m, int w, int d, int 0, int 0, int 0, int 0, int 0, int 0] fun v _ => v = .bool true := by
  refine ⟨_, has n%"IsValidDuration" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"IsValidDuration") (by decide)
  have ⟨hy, y1, y2⟩ := of_sign h.years
  have ⟨hm, m1, m2⟩ := of_sign h.months
  have ⟨hw, w1, w2⟩ := of_sign h.weeks
  have ⟨hd, d1, d2⟩ := of_sign h.days
  -- behind the loop: the three largest, and the seconds of all others
  have rest : ∀ (L : Locals M) (σ : M.Store), L.size = 14 → local? L 0 = int y → local? L 1 = int m → local? L 2 = int w → local? L 3 = int d → local? L 4 = int 0 →
      local? L 5 = int 0 → local? L 6 = int 0 → local? L 7 = int 0 → local? L 8 = int 0 → local? L 9 = int 0 → Returns P H σ n%"IsValidDuration" 14 L fun v _ => v = .bool true := by
    intro L σ hs h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    have most {x : Nat} {n : Int} (hx : local? L x = int n) (hn : n.natAbs < 2 ^ 32) (E : Env M) :
        test E L (.compare .ge (.prim .abs [.var x]) (.prim .pow [.lit (.math 2 1), .lit (.math 32 1)])) σ = .ok false σ := by
      refine (test_compare .ge (a := n.natAbs) (b := 2 ^ 32) (eval_abs (eval_var hx nofun)) (eval_pow (a := 2) (n := 32) (by decide) hb rfl rfl)).trans ?_
      congr 1; rw [decide_eq_false_iff_not]; omega
    refine .no (at_ 14) (fun E => most h0 hy E) (.no (at_ 16) (fun E => most h1 hm E) (.no (at_ 18) (fun E => most h2 hw E) ?_))
    have ten (E : Env M) (L : Locals M) (n : Nat) (hn : (log2 10 + 1) * n ≤ 128) : Machine.eval E L (.prim .pow [.lit (.math 10 1), .lit (.math n 1)]) σ = .ok (int (10 ^ n)) σ :=
      eval_pow (a := 10) (n := n) hn hb rfl rfl
    have zero {x : Nat} (hx : local? L x = int 0) (E : Env M) : Machine.eval E L (.prim .toMath [.prim .toNumber [.var x]]) σ = .ok (int 0) σ :=
      eval_number (math_int (by decide)) (eval_var hx nofun)
    refine .eval (at_ 20) (v := int (d * 86400 * 10 ^ 9)) (fun E => ?_) (.refl _) ?_
    · refine (eval_add (eval_add (eval_add (eval_add (eval_add (eval_add (eval_mul (eval_mul (a := d) (b := 86400) (eval_var h3 nofun) rfl) (ten E L 9 (by decide)))
        (eval_mul (eval_mul (a := 0) (b := 3600) (eval_var h4 nofun) rfl) (ten E L 9 (by decide)))) (eval_mul (eval_mul (a := 0) (b := 60) (eval_var h5 nofun) rfl) (ten E L 9 (by decide))))
        (eval_mul (a := 0) (eval_var h6 nofun) (ten E L 9 (by decide)))) (eval_mul (zero h7 E) (ten E L 6 (by decide)))) (eval_mul (zero h8 E) (ten E L 3 (by decide)))) (zero h9 E)).trans ?_
      congr 2; omega
    refine .no (at_ 21) (fun E => ?_) (.ret (at_ 23) (v := .bool true) (fun E => rfl) (.refl _) rfl)
    refine (test_compare .ge (a := (d * 86400 * 10 ^ 9).natAbs) (b := 10 ^ 9 * 2 ^ 53) (eval_abs (eval_var (by locals) nofun)) (eval_mul (ten E _ 9 (by decide))
      (eval_pow (a := 2) (n := 53) (by decide) hb rfl rfl))).trans ?_
    congr 1; rw [decide_eq_false_iff_not]; omega
  -- the loop: the sign that it has seen is that of the direction, or none
  have loop : ∀ (vs : List (Value M)) (L : Locals M) (z : Int) (σ : M.Store), (∀ v ∈ vs, ∃ n : Int, v = int n ∧ n.natAbs < 2 ^ 32 ∧ (forward = true → 0 ≤ n) ∧ (forward = false → n ≤ 0)) →
      (z = 0 ∨ z = signed forward 1) → L.size = 14 → local? L 0 = int y → local? L 1 = int m → local? L 2 = int w → local? L 3 = int d → local? L 4 = int 0 → local? L 5 = int 0 →
      local? L 6 = int 0 → local? L 7 = int 0 → local? L 8 = int 0 → local? L 9 = int 0 → local? L 10 = int z → local? L 13 = .rest vs →
      Returns P H σ n%"IsValidDuration" 2 L fun v _ => v = .bool true := by
    intro vs
    induction vs with
    | nil =>
      intro L z σ _ _ hs h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 _ h13
      exact .past (at_ 2) (by rw [h13]; rfl) (rest L σ hs h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
    | cons v vs ih =>
      intro L z σ hv hz hs h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h13
      obtain ⟨n, rfl, small, up, down⟩ := hv v (List.mem_cons_self ..)
      have hv := fun w hw => hv w (List.mem_cons_of_mem _ hw)
      refine .next (at_ 2) (v := int n) (w := .rest vs) (by rw [h13]; rfl) (.assert (at_ 3) (fun E => ?_) ?_)
      · have hn : Machine.eval E (setLocal (setLocal L 13 (.rest vs)) 11 (int n)) (.prim .toNumber [.var 11]) σ = .ok (.num (M.numOf (.int n))) σ := by
          rw [eval_prim (evalArgs_one (v := int n) (by the_local) rfl)]; rfl
        show aboutAll _ (andThen (.ok []) (Machine.eval E _ (.prim .toNumber [.var 11]) σ)) = _
        rw [hn]
        show Res.ofExcept σ (match M.numView (M.numOf (.int n)) with | .real _ | .negZero => .ok true | _ => .ok false) = _
        rw [view_int (by omega)]; rfl
      refine .branch (at_ 4) (fun E => test_compare .lt (a := n) (b := 0) (by the_local) rfl) (fun hneg => ?_) (fun hneg => ?_)
      · rw [decide_eq_true_eq] at hneg
        have back : forward = false := by cases hf : forward with | false => rfl | true => have := up hf; omega
        have z0 : ¬0 < z := by rcases hz with rfl | rfl; exact Int.lt_irrefl 0; rw [back]; decide
        refine .no (at_ 5) (fun E => (test_compare .gt (a := z) (b := 0) (by the_local) rfl).trans (by rw [decide_eq_false z0])) ?_
        refine .eval (at_ 7) (v := int (-1)) (fun E => eval_neg rfl) (.refl _) (.jump (at_ 8) (.loop (at_ 13) ?_))
        exact ih _ (-1) σ hv (.inr (by rw [back]; rfl)) (by simp only [size_setLocal]; omega) (by locals) (by locals) (by locals) (by locals) (by locals) (by locals) (by locals) (by locals)
          (by locals) (by locals) (by locals) (by locals)
      rw [decide_eq_false_iff_not] at hneg
      refine .branch (at_ 9) (fun E => test_compare .gt (a := n) (b := 0) (by the_local) rfl) (fun hpos => ?_) (fun hpos => ?_)
      · rw [decide_eq_true_eq] at hpos
        have forth : forward = true := by cases hf : forward with | true => rfl | false => have := down hf; omega
        have z0 : ¬z < 0 := by rcases hz with rfl | rfl; exact Int.lt_irrefl 0; rw [forth]; decide
        refine .no (at_ 10) (fun E => (test_compare .lt (a := z) (b := 0) (by the_local) rfl).trans (by rw [decide_eq_false z0])) ?_
        refine .eval (at_ 12) (v := int 1) (fun E => rfl) (.refl _) (.loop (at_ 13) ?_)
        exact ih _ 1 σ hv (.inr (by rw [forth]; rfl)) (by simp only [size_setLocal]; omega) (by locals) (by locals) (by locals) (by locals) (by locals) (by locals) (by locals) (by locals)
          (by locals) (by locals) (by locals) (by locals)
      · refine .loop (at_ 13) (ih _ z σ hv hz (by simp only [size_setLocal]; omega) (by locals) (by locals) (by locals) (by locals) (by locals) (by locals) (by locals) (by locals)
          (by locals) (by locals) (by locals) (by locals))
  let all : List (Value M) := [int y, int m, int w, int d, int 0, int 0, int 0, int 0, int 0, int 0]
  obtain ⟨r, σ₁, hn, hr⟩ := newList_makes σ all
  refine .eval (at_ 0) (v := int 0) (fun E => rfl) (.refl _) (.eval (at_ 1) (v := .rest all) (σ' := σ₁) (fun E => ?_) (Keeps.list hr) ?_)
  · show elementsOf (Prim.newList all σ) = _
    rw [hn]
    show Res.ok (Val.rest (M.elems σ₁ r)) σ₁ = _
    rw [(IsList.of hr).2]
  refine loop all _ 0 σ₁ (fun v hv => ?_) (.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have none : ∃ n : Int, (int 0 : Value M) = int n ∧ n.natAbs < 2 ^ 32 ∧ (forward = true → 0 ≤ n) ∧ (forward = false → n ≤ 0) :=
    ⟨0, rfl, by decide, fun _ => Int.le_refl 0, fun _ => Int.le_refl 0⟩
  simp only [all, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨y, rfl, hy, y1, y2⟩
  · exact ⟨m, rfl, hm, m1, m2⟩
  · exact ⟨w, rfl, hw, w1, w2⟩
  · exact ⟨d, rfl, hd, d1, d2⟩
  all_goals exact none

omit has in
/-- The fields of a Date Duration Record. -/
def durationFields (y m w d : Int) : List (Name × Value M) := [(n%"Years", int y), (n%"Months", int m), (n%"Weeks", int w), (n%"Days", int d)]

omit has in
/-- A Record that is new since `σ`, with these four numbers and nothing else. -/
def IsNewDuration (σ σ' : M.Store) (r : Ref) (y m w d : Int) : Prop :=
  M.contents σ r = .none M.toSorts ∧ M.contents σ' r = { Contents.none M.toSorts with kind := some n%"Date Duration Record", fields := durationFields y m w d }

omit has in
/-- What is new in a later store was not in an earlier one. -/
theorem _root_.EcmaEngine.ShortcutCorrect.Keeps.new {σ₁ : M.Store} (h : Keeps σ σ₁) {r : Ref} (hr : M.contents σ₁ r = .none M.toSorts) : M.contents σ r = .none M.toSorts := by
  by_cases e : M.contents σ r = .none M.toSorts
  · exact e
  · exact absurd ((h r e).symm.trans hr) e

/-- `sec-temporal-createdatedurationrecord` -/
theorem creates_duration {forward : Bool} {y m w d : Int} (h : IsDuration forward y m w d) (hb : 64 ≤ M.limits.bigIntBits) (σ : M.Store) :
    Gives P H σ n%"CreateDateDurationRecord" [int y, int m, int w, int d] fun v σ' => ∃ r, v = .normal (.record r) ∧ IsNewDuration σ σ' r y m w d := by
  refine ⟨_, has n%"CreateDateDurationRecord" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"CreateDateDurationRecord") (by decide)
  refine .value (at_ 0) (vs := [int y, int m, int w, int d, int 0, int 0, int 0, int 0, int 0, int 0]) (fun E => rfl) (is_valid_duration has h hb σ) fun σ₁ k₁ => ?_
  refine .no (at_ 1) (fun E => rfl) ?_
  have number {n : Int} (hn : ∃ k : Nat, n = signed forward k ∧ k < 2 ^ 32) : M.numMath (M.numOf (.int n)) = some (.int n) :=
    math_int (by have := (of_sign hn).1; omega)
  refine .ret (at_ 3) (v := .normal (.record (M.alloc σ₁ n%"Date Duration Record" (durationFields y m w d)).1)) (σ' := (M.alloc σ₁ n%"Date Duration Record" (durationFields y m w d)).2)
    (fun E => ?_) (Keeps.alloc _ _ _) ⟨_, rfl, k₁.new (M.laws.alloc_new ..), ?_⟩
  · refine (congrArg toCompletion (eval_record (vs := [int y, int m, int w, int d]) rfl ?_)).trans rfl
    exact evalAll_cons (eval_number (number h.years) rfl) (evalAll_cons (eval_number (number h.months) rfl) (evalAll_cons (eval_number (number h.weeks) rfl)
      (evalAll_cons (eval_number (number h.days) rfl) rfl)))
  · have := M.laws.alloc_contents σ₁ n%"Date Duration Record" (durationFields y m w d) (M.alloc σ₁ n%"Date Duration Record" (durationFields y m w d)).1
    rw [ite_eq_left rfl] at this
    exact this

/-! ## The four loops -/

omit has in
/-- The instructions of "Repeat, while ISODateSurpasses(…) is *false*, set `x` to `next` and `next` to `next` + `sign`", from `pc` on. -/
structure IsLoop (P : Machine.Program) (pc x next : Nat) (args : List Exp) : Prop where
  ask : ∃ p, fetch P n%"CalendarDateUntil" pc = some ⟨p, .call 13 (.alg n%"ISODateSurpasses") args⟩
  isFalse : ∃ p, fetch P n%"CalendarDateUntil" (pc + 1) = some ⟨p, .branch (.is (.var 13) (.lit (.bool false))) 3⟩
  take : ∃ p, fetch P n%"CalendarDateUntil" (pc + 2) = some ⟨p, .eval x (.var next)⟩
  step : ∃ p, fetch P n%"CalendarDateUntil" (pc + 3) = some ⟨p, .eval next (.prim .add [.var next, .var 4])⟩
  back : ∃ p, fetch P n%"CalendarDateUntil" (pc + 4) = some ⟨p, .loop 4⟩

omit has in
/-- What the locals of CalendarDateUntil have during its loops: the two dates, the unit, the sign, and what was counted. -/
structure AtLoop (forward : Bool) (r s : Ref) (unit : Name) (years months weeks days : Value M) (L : Locals M) : Prop where
  size : L.size = 14
  one : local? L 1 = .record r
  two : local? L 2 = .record s
  unit : local? L 3 = .enum unit
  sign : local? L 4 = int (signed forward 1)
  years : local? L 5 = years
  months : local? L 7 = months
  weeks : local? L 9 = weeks
  days : local? L 11 = days

omit has in
theorem signed_succ (forward : Bool) (k : Nat) : signed forward (k + 1) = signed forward k + signed forward 1 := by
  cases forward <;> simp only [signed] <;> omega

/-- One of the loops: it counts how often a step can be taken. `x` is what it counts, `next` one more, and nothing else changes. -/
theorem counts {forward : Bool} {r s : Ref} {a b : IsoDate} (hr : HasDate σ r a) (hs : HasDate σ s b) (ha : a.IsReal) (hb : b.IsReal) (hl : 3 ≤ M.limits.stringLength)
    {pc x next : Nat} {args : List Exp} (il : IsLoop P pc x next args) (hx : x < 14) (hn : next < 14) (ne : x ≠ next) (nx : x ≠ 13) (nn : next ≠ 13) (n4 : next ≠ 4) (x4 : x ≠ 4)
    {past : Nat → Bool} {n : Nat} (hc : Counts past n) (L₀ : Locals M) (h4 : local? L₀ 4 = int (signed forward 1))
    (ask : ∀ (k : Nat) (L : Locals M), L.size = 14 → (∀ i, i ≠ 13 → i ≠ x → i ≠ next → local? L i = local? L₀ i) → local? L next = int (signed forward (k + 1)) →
      local? L x = int (signed forward k) → k ≤ n →
      ∃ years months weeks days, (∀ (E : Env M) (σ : M.Store), evalArgs E L args σ = .ok [int (signed forward 1), .record r, .record s, int years, int months, int weeks, int days] σ) ∧
        IsoDate.surpasses forward a b years months weeks days = past (k + 1))
    {Q : Value M → M.Store → Prop}
    (after : ∀ (L : Locals M) (σ' : M.Store), Keeps σ σ' → L.size = 14 → (∀ i, i ≠ 13 → i ≠ x → i ≠ next → local? L i = local? L₀ i) → local? L x = int (signed forward n) →
      Returns P H σ' n%"CalendarDateUntil" (pc + 5) L Q) :
    ∀ (j k : Nat) (L : Locals M) (σ' : M.Store), k + j = n → Keeps σ σ' → L.size = 14 → (∀ i, i ≠ 13 → i ≠ x → i ≠ next → local? L i = local? L₀ i) →
      local? L next = int (signed forward (k + 1)) → local? L x = int (signed forward k) → Returns P H σ' n%"CalendarDateUntil" pc L Q := by
  intro j
  obtain ⟨p₀, f₀⟩ := il.ask
  obtain ⟨p₁, f₁⟩ := il.isFalse
  obtain ⟨p₂, f₂⟩ := il.take
  obtain ⟨p₃, f₃⟩ := il.step
  obtain ⟨p₄, f₄⟩ := il.back
  induction j with
  | zero =>
    intro k L σ' hk keeps size same hnext hthis
    obtain rfl : k = n := by omega
    obtain ⟨y, m, w, d, hargs, hsays⟩ := ask k L size same hnext hthis (Nat.le_refl _)
    refine .value f₀ (fun E => hargs E σ') (surpasses_is has (hr.keeps keeps) (hs.keeps keeps) ha hb hl y m w d) fun σ₁ k₁ => ?_
    rw [hsays, hc.after]
    refine .no f₁ (fun E => (test_bool (b := true) (c := false) (local?_same _ (by omega))).trans rfl) ?_
    exact after _ σ₁ (keeps.trans k₁) (by rw [size_setLocal, size]) (fun i i13 ix inext => (local?_apart _ (Ne.symm i13)).trans (same i i13 ix inext))
      ((local?_apart _ (Ne.symm nx)).trans hthis)
  | succ j ih =>
    intro k L σ' hk keeps size same hnext hthis
    obtain ⟨y, m, w, d, hargs, hsays⟩ := ask k L size same hnext hthis (by omega)
    refine .value f₀ (fun E => hargs E σ') (surpasses_is has (hr.keeps keeps) (hs.keeps keeps) ha hb hl y m w d) fun σ₁ k₁ => ?_
    rw [hsays, hc.before (k + 1) (by omega) (by omega)]
    refine .yes f₁ (fun E => (test_bool (b := false) (c := false) (local?_same _ (by omega))).trans rfl) ?_
    refine .eval f₂ (v := int (signed forward (k + 1))) (fun E => eval_var ((local?_apart _ (Ne.symm nn)).trans hnext) nofun) (.refl _) ?_
    have sign : local? (setLocal (setLocal L 13 (.bool false)) x (int (signed forward (k + 1)))) 4 = int (signed forward 1) :=
      ((local?_apart _ x4).trans (local?_apart _ (by decide))).trans ((same 4 (by decide) (Ne.symm x4) (Ne.symm n4)).trans h4)
    have there : local? (setLocal (setLocal L 13 (.bool false)) x (int (signed forward (k + 1)))) next = int (signed forward (k + 1)) :=
      ((local?_apart _ ne).trans (local?_apart _ (Ne.symm nn))).trans hnext
    refine .eval f₃ (v := int (signed forward (k + 1 + 1))) (fun E => ?_) (.refl _) (.loop f₄ ?_)
    · rw [signed_succ forward (k + 1)]; exact eval_add (eval_var there nofun) (eval_var sign nofun)
    refine ih (k + 1) _ σ₁ (by omega) (keeps.trans k₁) (by simp only [size_setLocal]; exact size) (fun i i13 ix inext => ?_) (local?_same _ (by simp only [size_setLocal]; omega)) ?_
    · exact (local?_apart _ (Ne.symm inext)).trans ((local?_apart _ (Ne.symm ix)).trans ((local?_apart _ (Ne.symm i13)).trans (same i i13 ix inext)))
    · exact (local?_apart _ (Ne.symm ne)).trans (local?_same _ (by rw [size_setLocal]; omega))

/-! ## CalendarDateUntil -/

omit has in
theorem signed_zero (forward : Bool) : signed forward 0 = 0 := by cases forward <;> rfl

omit has in
theorem signed_ne (forward : Bool) (k : Nat) : signed forward (k + 1) ≠ 0 := by cases forward <;> simp only [signed] <;> omega

omit has in
theorem signed_one (forward : Bool) : signed forward 1 = signed forward (0 + 1) := rfl

omit has in
theorem isDuration_part (forward : Bool) {n : Nat} (h : n < 2 ^ 32) : ∃ k : Nat, signed forward n = signed forward k ∧ k < 2 ^ 32 := ⟨n, rfl, h⟩

omit has in
theorem isDuration_zero (forward : Bool) : ∃ k : Nat, (0 : Int) = signed forward k ∧ k < 2 ^ 32 := ⟨0, (signed_zero forward).symm, by decide⟩

/-- The end of CalendarDateUntil: the days, and the Record. -/
theorem until_days {forward : Bool} {r s : Ref} {a b : IsoDate} (hr : HasDate σ r a) (hs : HasDate σ s b) (ha : a.IsReal) (hb : b.IsReal) (hl : 3 ≤ M.limits.stringLength)
    (hbits : 64 ≤ M.limits.bigIntBits) {unit : Name} {ny nm nw nd : Nat} (dy : ny < 2 ^ 32) (dm : nm < 2 ^ 32) (dw : nw < 2 ^ 32) (dd : nd < 2 ^ 32)
    (hc : Counts (fun k => k ≠ 0 && IsoDate.surpasses forward a b (signed forward ny) (signed forward nm) (signed forward nw) (signed forward k)) nd)
    {L : Locals M} {x : Value M} (h : AtLoop forward r s unit (int (signed forward ny)) (int (signed forward nm)) (int (signed forward nw)) x L) :
    Returns P H σ n%"CalendarDateUntil" 30 L fun v σ' => ∃ t, v = .record t ∧ IsNewDuration σ σ' t (signed forward ny) (signed forward nm) (signed forward nw) (signed forward nd) := by
  have at_ := has.fetch (a := n%"CalendarDateUntil") (by decide)
  have il : IsLoop P 32 11 12 [.var 4, .var 1, .var 2, .var 5, .var 7, .var 9, .var 12] := ⟨⟨_, at_ 32⟩, ⟨_, at_ 33⟩, ⟨_, at_ 34⟩, ⟨_, at_ 35⟩, ⟨_, at_ 36⟩⟩
  have size := h.size
  refine .eval (at_ 30) (v := int 0) (fun E => rfl) (.refl _) (.eval (at_ 31) (v := int (signed forward 1)) (fun E => ?_) (.refl _) ?_)
  · exact eval_var ((local?_apart _ (by decide)).trans h.sign) nofun
  let L₀ := setLocal (setLocal L 11 (int 0)) 12 (int (signed forward 1))
  have keep (i : Nat) (h11 : i ≠ 11) (h12 : i ≠ 12) : local? L₀ i = local? L i := (local?_apart _ (Ne.symm h12)).trans (local?_apart _ (Ne.symm h11))
  refine counts has hr hs ha hb hl il (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hc L₀ ((keep 4 (by decide) (by decide)).trans h.sign)
    (fun k L' _ same hn _ _ => ⟨signed forward ny, signed forward nm, signed forward nw, signed forward (k + 1), fun E σ => ?_, by simp⟩) (fun L' σ' keeps size' same hx => ?_)
    nd 0 L₀ σ (Nat.zero_add _) (.refl σ) (by simp only [L₀, size_setLocal]; exact size) (fun i _ _ _ => rfl) (local?_same _ (by simp only [size_setLocal]; omega))
    ((local?_apart _ (by decide)).trans ((local?_same _ (by omega)).trans (congrArg int (signed_zero forward).symm)))
  · have get (i : Nat) (h13 : i ≠ 13) (h11 : i ≠ 11) (h12 : i ≠ 12) {v : Value M} (hv : local? L i = v) (there : v ≠ .absent) : Machine.eval E L' (.var i) σ = .ok v σ :=
      eval_var (((same i h13 h11 h12).trans (keep i h11 h12)).trans hv) there
    exact evalArgs_one (get 4 (by decide) (by decide) (by decide) h.sign nofun) (evalArgs_one (get 1 (by decide) (by decide) (by decide) h.one nofun)
      (evalArgs_one (get 2 (by decide) (by decide) (by decide) h.two nofun) (evalArgs_one (get 5 (by decide) (by decide) (by decide) h.years nofun)
      (evalArgs_one (get 7 (by decide) (by decide) (by decide) h.months nofun) (evalArgs_one (get 9 (by decide) (by decide) (by decide) h.weeks nofun)
      (evalArgs_one (eval_var hn nofun) rfl))))))
  · have get (E : Env M) (i : Nat) (h13 : i ≠ 13) (h11 : i ≠ 11) (h12 : i ≠ 12) {v : Value M} (hv : local? L i = v) (there : v ≠ .absent) : Machine.eval E L' (.var i) σ' = .ok v σ' :=
      eval_var (((same i h13 h11 h12).trans (keep i h11 h12)).trans hv) there
    refine .gives (at_ 37) (vs := [int (signed forward ny), int (signed forward nm), int (signed forward nw), int (signed forward nd)]) (fun E => ?_)
      (creates_duration has (forward := forward) ⟨isDuration_part _ dy, isDuration_part _ dm, isDuration_part _ dw, isDuration_part _ dd⟩ hbits σ') fun _ σ₁ k₁ ⟨t, ht, hnew⟩ => ?_
    · exact evalArgs_one (get E 5 (by decide) (by decide) (by decide) h.years nofun) (evalArgs_one (get E 7 (by decide) (by decide) (by decide) h.months nofun)
        (evalArgs_one (get E 9 (by decide) (by decide) (by decide) h.weeks nofun) (evalArgs_one (eval_var hx nofun) rfl)))
    subst ht
    refine .must (at_ 38) (v := .record t) (local?_same _ (by rw [size']; decide)) (.ret (at_ 39) (v := .record t) (fun E => ?_) (.refl _) ⟨t, rfl, keeps.new hnew.1, hnew.2⟩)
    exact eval_var (local?_same _ (by simp only [size_setLocal]; omega)) nofun

omit has in
/-- "`_largestUnit_` is ~year~ or ~month~" -/
theorem test_unit₂ {E : Env M} {L : Locals M} {x : Nat} {unit u v : Name} (hx : Machine.eval E L (.var x) σ = .ok (.enum unit) σ) :
    test E L (.isOneOf (.var x) [.lit (.enum u), .lit (.enum v)]) σ = .ok (Nat.beq unit u || Nat.beq unit v) σ := by
  show aboutAll firstIsAmong (evalAll E L [.var x, .lit (.enum u), .lit (.enum v)] σ) = _
  rw [evalAll_cons hx (vs := [.enum u, .enum v]) rfl]
  show Res.ok (isAmong (.enum unit) [.enum u, .enum v]) σ = _
  congr 1
  have same (w : Name) : isSame (.enum unit : Value M) (.enum w) = Nat.beq unit w := rfl
  simp only [isAmong, same]
  cases Nat.beq unit u <;> cases Nat.beq unit v <;> rfl

/-- The years of CalendarDateUntil. -/
theorem until_years {forward : Bool} {r s : Ref} {a b : IsoDate} (hr : HasDate σ r a) (hs : HasDate σ s b) (ha : a.IsReal) (hb : b.IsReal) (hl : 3 ≤ M.limits.stringLength)
    {unit : Name} {years months weeks days : Value M} {n : Nat} {asked : Bool} (hu : Nat.beq unit n%"year" = asked) (hn : asked = false → n = 0)
    (hc : asked = true → Counts (fun k => k ≠ 0 && IsoDate.surpasses forward a b (signed forward k) 0 0 0) n)
    {L : Locals M} (h : AtLoop forward r s unit years months weeks days L) {Q : Value M → M.Store → Prop}
    (next : ∀ (L : Locals M) (σ' : M.Store), Keeps σ σ' → AtLoop forward r s unit (int (signed forward n)) months weeks days L → Returns P H σ' n%"CalendarDateUntil" 14 L Q) :
    Returns P H σ n%"CalendarDateUntil" 6 L Q := by
  have at_ := has.fetch (a := n%"CalendarDateUntil") (by decide)
  have il : IsLoop P 9 5 6 [.var 4, .var 1, .var 2, .var 6, .lit (.math 0 1), .lit (.math 0 1), .lit (.math 0 1)] := ⟨⟨_, at_ 9⟩, ⟨_, at_ 10⟩, ⟨_, at_ 11⟩, ⟨_, at_ 12⟩, ⟨_, at_ 13⟩⟩
  have size := h.size
  refine .eval (at_ 6) (v := int 0) (fun E => rfl) (.refl _) ?_
  have keep₁ (i : Nat) (hx : i ≠ 5) : local? (setLocal L 5 (int 0)) i = local? L i := local?_apart _ (Ne.symm hx)
  have zero : local? (setLocal L 5 (int 0)) 5 = int 0 := local?_same _ (by omega)
  refine .branch (at_ 7) (b := asked) (fun E => ?_) (fun hy => ?_) (fun hy => ?_)
  · rw [← hu]
    exact test_is (v := .enum unit) (w := .enum n%"year") (eval_var ((keep₁ 3 (by decide)).trans h.unit) nofun) rfl
  · refine .eval (at_ 8) (v := int (signed forward 1)) (fun E => eval_var ((keep₁ 4 (by decide)).trans h.sign) nofun) (.refl _) ?_
    let L₀ := setLocal (setLocal L 5 (int 0)) 6 (int (signed forward 1))
    have keep (i : Nat) (h1 : i ≠ 5) (h2 : i ≠ 6) : local? L₀ i = local? L i := (local?_apart _ (Ne.symm h2)).trans (keep₁ i h1)
    refine counts has hr hs ha hb hl il (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hc hy) L₀ ((keep 4 (by decide) (by decide)).trans h.sign)
      (fun k L' _ same hn _ _ => ⟨signed forward (k + 1), 0, 0, 0, fun E σ => ?_, by simp⟩) (fun L' σ' keeps size' same hx => ?_)
      n 0 L₀ σ (Nat.zero_add _) (.refl σ) (by simp only [L₀, size_setLocal]; exact size) (fun i _ _ _ => rfl) (local?_same _ (by simp only [size_setLocal]; omega))
      ((local?_apart _ (by decide)).trans (zero.trans (congrArg int (signed_zero forward).symm)))
    · have get (i : Nat) (h13 : i ≠ 13) (h1 : i ≠ 5) (h2 : i ≠ 6) {v : Value M} (hv : local? L i = v) (there : v ≠ .absent) : Machine.eval E L' (.var i) σ = .ok v σ :=
        eval_var (((same i h13 h1 h2).trans (keep i h1 h2)).trans hv) there
      exact evalArgs_one (get 4 (by decide) (by decide) (by decide) h.sign nofun) (evalArgs_one (get 1 (by decide) (by decide) (by decide) h.one nofun)
        (evalArgs_one (get 2 (by decide) (by decide) (by decide) h.two nofun) (evalArgs_one (eval_var hn nofun) (evalArgs_one rfl (evalArgs_one rfl (evalArgs_one rfl rfl))))))
    · have get (i : Nat) (h13 : i ≠ 13) (h1 : i ≠ 5) (h2 : i ≠ 6) : local? L' i = local? L i := (same i h13 h1 h2).trans (keep i h1 h2)
      exact next L' σ' keeps ⟨size', (get 1 (by decide) (by decide) (by decide)).trans h.one, (get 2 (by decide) (by decide) (by decide)).trans h.two, (get 3 (by decide) (by decide) (by decide)).trans h.unit, (get 4 (by decide) (by decide) (by decide)).trans h.sign, hx, (get 7 (by decide) (by decide) (by decide)).trans h.months, (get 9 (by decide) (by decide) (by decide)).trans h.weeks, (get 11 (by decide) (by decide) (by decide)).trans h.days⟩
  · obtain rfl := hn hy
    exact next _ σ (.refl σ) ⟨by rw [size_setLocal]; exact size, (keep₁ 1 (by decide)).trans h.one, (keep₁ 2 (by decide)).trans h.two, (keep₁ 3 (by decide)).trans h.unit, (keep₁ 4 (by decide)).trans h.sign, zero.trans (congrArg int (signed_zero forward).symm), (keep₁ 7 (by decide)).trans h.months, (keep₁ 9 (by decide)).trans h.weeks, (keep₁ 11 (by decide)).trans h.days⟩

/-- The months of CalendarDateUntil. -/
theorem until_months {forward : Bool} {r s : Ref} {a b : IsoDate} (hr : HasDate σ r a) (hs : HasDate σ s b) (ha : a.IsReal) (hb : b.IsReal) (hl : 3 ≤ M.limits.stringLength)
    {unit : Name} {years : Int} {months weeks days : Value M} {n : Nat} {asked : Bool} (hu : (Nat.beq unit n%"year" || Nat.beq unit n%"month") = asked) (hn : asked = false → n = 0)
    (hc : asked = true → Counts (fun k => k ≠ 0 && IsoDate.surpasses forward a b years (signed forward k) 0 0) n)
    {L : Locals M} (h : AtLoop forward r s unit (int years) months weeks days L) {Q : Value M → M.Store → Prop}
    (next : ∀ (L : Locals M) (σ' : M.Store), Keeps σ σ' → AtLoop forward r s unit (int years) (int (signed forward n)) weeks days L → Returns P H σ' n%"CalendarDateUntil" 22 L Q) :
    Returns P H σ n%"CalendarDateUntil" 14 L Q := by
  have at_ := has.fetch (a := n%"CalendarDateUntil") (by decide)
  have il : IsLoop P 17 7 8 [.var 4, .var 1, .var 2, .var 5, .var 8, .lit (.math 0 1), .lit (.math 0 1)] := ⟨⟨_, at_ 17⟩, ⟨_, at_ 18⟩, ⟨_, at_ 19⟩, ⟨_, at_ 20⟩, ⟨_, at_ 21⟩⟩
  have size := h.size
  refine .eval (at_ 14) (v := int 0) (fun E => rfl) (.refl _) ?_
  have keep₁ (i : Nat) (hx : i ≠ 7) : local? (setLocal L 7 (int 0)) i = local? L i := local?_apart _ (Ne.symm hx)
  have zero : local? (setLocal L 7 (int 0)) 7 = int 0 := local?_same _ (by omega)
  refine .branch (at_ 15) (b := asked) (fun E => ?_) (fun hy => ?_) (fun hy => ?_)
  · rw [← hu]
    exact test_unit₂ (eval_var ((keep₁ 3 (by decide)).trans h.unit) nofun)
  · refine .eval (at_ 16) (v := int (signed forward 1)) (fun E => eval_var ((keep₁ 4 (by decide)).trans h.sign) nofun) (.refl _) ?_
    let L₀ := setLocal (setLocal L 7 (int 0)) 8 (int (signed forward 1))
    have keep (i : Nat) (h1 : i ≠ 7) (h2 : i ≠ 8) : local? L₀ i = local? L i := (local?_apart _ (Ne.symm h2)).trans (keep₁ i h1)
    refine counts has hr hs ha hb hl il (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hc hy) L₀ ((keep 4 (by decide) (by decide)).trans h.sign)
      (fun k L' _ same hn _ _ => ⟨years, signed forward (k + 1), 0, 0, fun E σ => ?_, by simp⟩) (fun L' σ' keeps size' same hx => ?_)
      n 0 L₀ σ (Nat.zero_add _) (.refl σ) (by simp only [L₀, size_setLocal]; exact size) (fun i _ _ _ => rfl) (local?_same _ (by simp only [size_setLocal]; omega))
      ((local?_apart _ (by decide)).trans (zero.trans (congrArg int (signed_zero forward).symm)))
    · have get (i : Nat) (h13 : i ≠ 13) (h1 : i ≠ 7) (h2 : i ≠ 8) {v : Value M} (hv : local? L i = v) (there : v ≠ .absent) : Machine.eval E L' (.var i) σ = .ok v σ :=
        eval_var (((same i h13 h1 h2).trans (keep i h1 h2)).trans hv) there
      exact evalArgs_one (get 4 (by decide) (by decide) (by decide) h.sign nofun) (evalArgs_one (get 1 (by decide) (by decide) (by decide) h.one nofun)
        (evalArgs_one (get 2 (by decide) (by decide) (by decide) h.two nofun) (evalArgs_one (get 5 (by decide) (by decide) (by decide) h.years nofun) (evalArgs_one (eval_var hn nofun) (evalArgs_one rfl (evalArgs_one rfl rfl))))))
    · have get (i : Nat) (h13 : i ≠ 13) (h1 : i ≠ 7) (h2 : i ≠ 8) : local? L' i = local? L i := (same i h13 h1 h2).trans (keep i h1 h2)
      exact next L' σ' keeps ⟨size', (get 1 (by decide) (by decide) (by decide)).trans h.one, (get 2 (by decide) (by decide) (by decide)).trans h.two, (get 3 (by decide) (by decide) (by decide)).trans h.unit, (get 4 (by decide) (by decide) (by decide)).trans h.sign, (get 5 (by decide) (by decide) (by decide)).trans h.years, hx, (get 9 (by decide) (by decide) (by decide)).trans h.weeks, (get 11 (by decide) (by decide) (by decide)).trans h.days⟩
  · obtain rfl := hn hy
    exact next _ σ (.refl σ) ⟨by rw [size_setLocal]; exact size, (keep₁ 1 (by decide)).trans h.one, (keep₁ 2 (by decide)).trans h.two, (keep₁ 3 (by decide)).trans h.unit, (keep₁ 4 (by decide)).trans h.sign, (keep₁ 5 (by decide)).trans h.years, zero.trans (congrArg int (signed_zero forward).symm), (keep₁ 9 (by decide)).trans h.weeks, (keep₁ 11 (by decide)).trans h.days⟩

/-- The weeks of CalendarDateUntil. -/
theorem until_weeks {forward : Bool} {r s : Ref} {a b : IsoDate} (hr : HasDate σ r a) (hs : HasDate σ s b) (ha : a.IsReal) (hb : b.IsReal) (hl : 3 ≤ M.limits.stringLength)
    {unit : Name} {years months : Int} {weeks days : Value M} {n : Nat} {asked : Bool} (hu : Nat.beq unit n%"week" = asked) (hn : asked = false → n = 0)
    (hc : asked = true → Counts (fun k => k ≠ 0 && IsoDate.surpasses forward a b years months (signed forward k) 0) n)
    {L : Locals M} (h : AtLoop forward r s unit (int years) (int months) weeks days L) {Q : Value M → M.Store → Prop}
    (next : ∀ (L : Locals M) (σ' : M.Store), Keeps σ σ' → AtLoop forward r s unit (int years) (int months) (int (signed forward n)) days L → Returns P H σ' n%"CalendarDateUntil" 30 L Q) :
    Returns P H σ n%"CalendarDateUntil" 22 L Q := by
  have at_ := has.fetch (a := n%"CalendarDateUntil") (by decide)
  have il : IsLoop P 25 9 10 [.var 4, .var 1, .var 2, .var 5, .var 7, .var 10, .lit (.math 0 1)] := ⟨⟨_, at_ 25⟩, ⟨_, at_ 26⟩, ⟨_, at_ 27⟩, ⟨_, at_ 28⟩, ⟨_, at_ 29⟩⟩
  have size := h.size
  refine .eval (at_ 22) (v := int 0) (fun E => rfl) (.refl _) ?_
  have keep₁ (i : Nat) (hx : i ≠ 9) : local? (setLocal L 9 (int 0)) i = local? L i := local?_apart _ (Ne.symm hx)
  have zero : local? (setLocal L 9 (int 0)) 9 = int 0 := local?_same _ (by omega)
  refine .branch (at_ 23) (b := asked) (fun E => ?_) (fun hy => ?_) (fun hy => ?_)
  · rw [← hu]
    exact test_is (v := .enum unit) (w := .enum n%"week") (eval_var ((keep₁ 3 (by decide)).trans h.unit) nofun) rfl
  · refine .eval (at_ 24) (v := int (signed forward 1)) (fun E => eval_var ((keep₁ 4 (by decide)).trans h.sign) nofun) (.refl _) ?_
    let L₀ := setLocal (setLocal L 9 (int 0)) 10 (int (signed forward 1))
    have keep (i : Nat) (h1 : i ≠ 9) (h2 : i ≠ 10) : local? L₀ i = local? L i := (local?_apart _ (Ne.symm h2)).trans (keep₁ i h1)
    refine counts has hr hs ha hb hl il (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hc hy) L₀ ((keep 4 (by decide) (by decide)).trans h.sign)
      (fun k L' _ same hn _ _ => ⟨years, months, signed forward (k + 1), 0, fun E σ => ?_, by simp⟩) (fun L' σ' keeps size' same hx => ?_)
      n 0 L₀ σ (Nat.zero_add _) (.refl σ) (by simp only [L₀, size_setLocal]; exact size) (fun i _ _ _ => rfl) (local?_same _ (by simp only [size_setLocal]; omega))
      ((local?_apart _ (by decide)).trans (zero.trans (congrArg int (signed_zero forward).symm)))
    · have get (i : Nat) (h13 : i ≠ 13) (h1 : i ≠ 9) (h2 : i ≠ 10) {v : Value M} (hv : local? L i = v) (there : v ≠ .absent) : Machine.eval E L' (.var i) σ = .ok v σ :=
        eval_var (((same i h13 h1 h2).trans (keep i h1 h2)).trans hv) there
      exact evalArgs_one (get 4 (by decide) (by decide) (by decide) h.sign nofun) (evalArgs_one (get 1 (by decide) (by decide) (by decide) h.one nofun)
        (evalArgs_one (get 2 (by decide) (by decide) (by decide) h.two nofun) (evalArgs_one (get 5 (by decide) (by decide) (by decide) h.years nofun) (evalArgs_one (get 7 (by decide) (by decide) (by decide) h.months nofun) (evalArgs_one (eval_var hn nofun) (evalArgs_one rfl rfl))))))
    · have get (i : Nat) (h13 : i ≠ 13) (h1 : i ≠ 9) (h2 : i ≠ 10) : local? L' i = local? L i := (same i h13 h1 h2).trans (keep i h1 h2)
      exact next L' σ' keeps ⟨size', (get 1 (by decide) (by decide) (by decide)).trans h.one, (get 2 (by decide) (by decide) (by decide)).trans h.two, (get 3 (by decide) (by decide) (by decide)).trans h.unit, (get 4 (by decide) (by decide) (by decide)).trans h.sign, (get 5 (by decide) (by decide) (by decide)).trans h.years, (get 7 (by decide) (by decide) (by decide)).trans h.months, hx, (get 11 (by decide) (by decide) (by decide)).trans h.days⟩
  · obtain rfl := hn hy
    exact next _ σ (.refl σ) ⟨by rw [size_setLocal]; exact size, (keep₁ 1 (by decide)).trans h.one, (keep₁ 2 (by decide)).trans h.two, (keep₁ 3 (by decide)).trans h.unit, (keep₁ 4 (by decide)).trans h.sign, (keep₁ 5 (by decide)).trans h.years, (keep₁ 7 (by decide)).trans h.months, zero.trans (congrArg int (signed_zero forward).symm), (keep₁ 11 (by decide)).trans h.days⟩

omit has in
/-- A Record that is new since `σ`, with the numbers of a count and nothing else. -/
def IsCount (σ σ' : M.Store) (r : Ref) (c : IsoDate.Count) : Prop :=
  M.contents σ r = .none M.toSorts ∧ M.contents σ' r = { Contents.none M.toSorts with kind := some n%"Date Duration Record", fields := c.fields }

omit has in
theorem ifCounted_false {is : Bool} {n : Nat} (h : is = false) : IsoDate.ifCounted is n = 0 := by rw [h]; rfl

omit has in
theorem ifCounted_true {is : Bool} {n : Nat} (h : is = true) : IsoDate.ifCounted is n = n := by rw [h]; rfl

omit has in
theorem Counts.of {past past' : Nat → Bool} {n : Nat} (h : Counts past n) (same : ∀ k, past' (k + 1) = past (k + 1)) : Counts past' n where
  before k h1 hk := by
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [same]; exact h.before (k + 1) h1 hk
  after := by rw [same]; exact h.after

omit has in
/-- What `countTo` counts is what the four loops count, for two dates that are not the same; and none of the numbers is too large for a duration. -/
theorem countTo_counts {a b : IsoDate} (unit : Name) (ha : a.IsReal) (hb : b.IsReal) (ay : a.year.natAbs ≤ 999999) (bY : b.year.natAbs ≤ 999999)
    (ne : a.isBefore b = true ∨ b.isBefore a = true) {c : IsoDate.Count} (hc : a.countTo unit b = c) :
    c.forward = a.isBefore b ∧ (Nat.beq unit n%"year" = false → c.years = 0) ∧ (Nat.beq unit n%"year" = true → Counts (fun k => k ≠ 0 && IsoDate.surpasses c.forward a b (signed c.forward k) 0 0 0) c.years) ∧
    ((Nat.beq unit n%"year" || Nat.beq unit n%"month") = false → c.months = 0) ∧
    ((Nat.beq unit n%"year" || Nat.beq unit n%"month") = true → Counts (fun k => k ≠ 0 && IsoDate.surpasses c.forward a b (signed c.forward c.years) (signed c.forward k) 0 0) c.months) ∧
    (Nat.beq unit n%"week" = false → c.weeks = 0) ∧
    (Nat.beq unit n%"week" = true → Counts (fun k => k ≠ 0 && IsoDate.surpasses c.forward a b (signed c.forward c.years) (signed c.forward c.months) (signed c.forward k) 0) c.weeks) ∧
    Counts (fun k => k ≠ 0 && IsoDate.surpasses c.forward a b (signed c.forward c.years) (signed c.forward c.months) (signed c.forward c.weeks) (signed c.forward k)) c.days ∧
    c.years < 2 ^ 32 ∧ c.months < 2 ^ 32 ∧ c.weeks < 2 ^ 32 ∧ c.days < 2 ^ 32 := by
  have am : 1 ≤ a.month ∧ a.month ≤ 12 := ⟨ha.1, ha.2.1⟩
  have bm : 1 ≤ b.month ∧ b.month ≤ 12 := ⟨hb.1, hb.2.1⟩
  subst hc
  generalize hf : a.isBefore b = f at ne
  have start : isPast f a b = false := by rw [← hf]; exact IsoDate.notPast_start am bm
  -- the years
  let ny := IsoDate.ifCounted (Nat.beq unit n%"year") (IsoDate.yearsTo f a b)
  let nm := IsoDate.ifCounted (Nat.beq unit n%"year" || Nat.beq unit n%"month") (IsoDate.monthsTo f { a with year := a.year + signed f ny } b)
  let far := ((a.moved f ny nm).toDay - b.toDay).natAbs
  let nw := IsoDate.ifCounted (Nat.beq unit n%"week") (Nat.div far 7)
  have shape : a.countTo unit b = ⟨f, ny, nm, nw, Nat.sub far (Nat.mul 7 nw)⟩ := by unfold IsoDate.countTo; rw [hf]
  rw [shape]
  have cy : Nat.beq unit n%"year" = true → Counts (fun k => isPast f { a with year := a.year + signed f k } b) ny := fun h => by
    have := IsoDate.years_count am bm (by rw [hf]; exact ne)
    rw [hf] at this
    show Counts _ (IsoDate.ifCounted _ _)
    rw [ifCounted_true h]; exact this
  have zero (x : IsoDate) : ({ x with year := x.year + signed f 0 } : IsoDate) = x := by rw [signed_zero, Int.add_zero]
  have py : isPast f { a with year := a.year + signed f ny } b = false := by
    cases h : Nat.beq unit n%"year" with
    | false => rw [show ny = 0 from ifCounted_false h, zero]; exact start
    | true => exact (cy h).last (by rw [zero]; exact start)
  have cm : (Nat.beq unit n%"year" || Nat.beq unit n%"month") = true →
      Counts (fun k => isPast f (IsoDate.addMonths { a with year := a.year + signed f ny } (signed f k)) b) nm := fun h => by
    show Counts _ (IsoDate.ifCounted _ _)
    rw [ifCounted_true h]; exact IsoDate.months_count f am bm py
  have pm : isPast f (IsoDate.addMonths { a with year := a.year + signed f ny } (signed f nm)) b = false := by
    have none : IsoDate.addMonths { a with year := a.year + signed f ny } (signed f 0) = { a with year := a.year + signed f ny } := by
      rw [signed_zero]; exact IsoDate.addMonths_zero am
    cases h : (Nat.beq unit n%"year" || Nat.beq unit n%"month") with
    | false => rw [show nm = 0 from ifCounted_false h, none]; exact py
    | true => exact (cm h).last (by rw [none]; exact py)
  -- the day of the month that it came to
  have mm := IsoDate.addMonths_month { a with year := a.year + signed f ny } (signed f nm)
  have real : (a.moved f ny nm).IsReal := IsoDate.constrain_real _ mm ha.2.2.1
  have pc : isPast f (a.moved f ny nm) b = false := IsoDate.constrain_isPast mm hb pm
  have up : f = true → (a.moved f ny nm).toDay ≤ b.toDay := fun e => by
    have : ¬b.toDay < (a.moved f ny nm).toDay := fun h => by
      rw [← IsoDate.isBefore_day hb real] at h
      rw [e] at h pc; exact absurd (h.symm.trans pc) (by decide)
    exact Int.not_lt.1 this
  have down : f = false → b.toDay ≤ (a.moved f ny nm).toDay := fun e => by
    have : ¬(a.moved f ny nm).toDay < b.toDay := fun h => by
      rw [← IsoDate.isBefore_day real hb] at h
      rw [e] at h pc; exact absurd (h.symm.trans pc) (by decide)
    exact Int.not_lt.1 this
  have hw : Nat.div far 7 = far / 7 := rfl
  have nw7 : Nat.mul 7 nw = 7 * nw := rfl
  have hsub : Nat.sub far (Nat.mul 7 nw) = far - 7 * nw := rfl
  have nw_le : 7 * nw ≤ far := by
    show 7 * IsoDate.ifCounted _ _ ≤ far
    cases h : Nat.beq unit n%"week" with
    | false => rw [ifCounted_false rfl]; exact Nat.zero_le _
    | true => rw [ifCounted_true rfl, hw]; exact Nat.mul_div_le far 7
  -- the weeks
  have cw : Nat.beq unit n%"week" = true → Counts (fun k => k ≠ 0 && IsoDate.surpasses f a b (signed f ny) (signed f nm) (signed f k) 0) nw := fun h => by
    have := IsoDate.days_count hb 7 (by decide) up down
    show Counts _ (IsoDate.ifCounted _ _)
    rw [ifCounted_true h]
    refine Counts.of this fun k => ?_
    rw [IsoDate.surpasses_days py pm _ _ (fun e => signed_ne f k e.1), Int.add_zero]
    simp only [ne_eq, Nat.add_one_ne_zero, not_false_eq_true, decide_true, Bool.true_and]
    rfl
  -- the days behind them
  have weeks_are : signed f nw = if f = true then (nw : Int) else -(nw : Int) := by unfold signed; cases f <;> rfl
  have up' : f = true → (a.moved f ny nm).toDay + 7 * signed f nw ≤ b.toDay := fun e => by
    have := up e; rw [weeks_are, ite_eq_left e]; omega
  have down' : f = false → b.toDay ≤ (a.moved f ny nm).toDay + 7 * signed f nw := fun e => by
    have := down e; rw [weeks_are, ite_eq_right (by rw [e]; decide)]; omega
  have rest : ((a.moved f ny nm).toDay + 7 * signed f nw - b.toDay).natAbs = far - 7 * nw := by
    rw [weeks_are]
    by_cases e : f = true
    · have := up e; rw [ite_eq_left e]; omega
    · have := down (by simpa using e); rw [ite_eq_right e]; omega
  have cd : Counts (fun k => k ≠ 0 && IsoDate.surpasses f a b (signed f ny) (signed f nm) (signed f nw) (signed f k)) (Nat.sub far (Nat.mul 7 nw)) := by
    have := IsoDate.days_count hb 1 (by decide) up' down'
    rw [rest, show Nat.div (far - 7 * nw) 1 = far - 7 * nw from Nat.div_one _] at this
    rw [hsub]
    refine Counts.of this fun k => ?_
    rw [IsoDate.surpasses_days py pm _ _ (fun e => signed_ne f k e.2)]
    simp only [ne_eq, Nat.add_one_ne_zero, not_false_eq_true, decide_true, Bool.true_and]
    show _ = isPast f (IsoDate.ofDay ((a.moved f ny nm).toDay + 7 * signed f nw + (1 : Nat) * signed f (k + 1))) b
    rw [show ((1 : Nat) : Int) * signed f (k + 1) = signed f (k + 1) by simp, Int.add_assoc]
    rfl
  -- none of them is large
  have by_ : ny ≤ 1999998 := by
    show IsoDate.ifCounted _ _ ≤ _
    have : IsoDate.yearsTo f a b ≤ (a.year - b.year).natAbs := by unfold IsoDate.yearsTo IsoDate.stepsTo; split <;> omega
    unfold IsoDate.ifCounted; split <;> omega
  have year_small : (a.year + signed f ny).natAbs ≤ 2999997 := by cases f <;> simp only [signed] <;> omega
  have bm_ : nm ≤ 48000000 := by
    show IsoDate.ifCounted _ _ ≤ _
    have : IsoDate.monthsTo f { a with year := a.year + signed f ny } b ≤ (12 * (a.year + signed f ny - b.year) + a.month - b.month).natAbs := by
      unfold IsoDate.monthsTo IsoDate.stepsTo; split <;> simp only <;> omega
    unfold IsoDate.ifCounted; split <;> omega
  have far_small : far ≤ 3000000000 := by
    have moved_year : (a.moved f ny nm).year.natAbs ≤ 7000000 := by
      show ((12 * (a.year + signed f ny) + ((a.month - 1 : Nat) : Int) + signed f nm) / 12).natAbs ≤ _
      cases f <;> simp only [signed] at year_small ⊢ <;> omega
    have h1 := IsoDate.toDay_small real moved_year
    have h2 := IsoDate.toDay_small hb bY
    show ((a.moved f ny nm).toDay - b.toDay).natAbs ≤ _
    omega
  refine ⟨rfl, ifCounted_false, fun h => ?_, ifCounted_false, fun h => ?_, ifCounted_false, cw, cd, ?_, ?_, ?_, ?_⟩
  · refine Counts.of (cy h) fun k => ?_
    rw [IsoDate.surpasses_years]
    simp only [ne_eq, Nat.add_one_ne_zero, not_false_eq_true, decide_true, Bool.true_and]
  · refine Counts.of (cm h) fun k => ?_
    rw [IsoDate.surpasses_months py _ (signed_ne f k)]
    simp only [ne_eq, Nat.add_one_ne_zero, not_false_eq_true, decide_true, Bool.true_and]
  · show ny < _; omega
  · show nm < _; omega
  · show nw < _; omega
  · show Nat.sub far _ < _; rw [hsub]; omega

/-- `sec-temporal-calendardateuntil`, for two dates of the ISO 8601 calendar that are not the same: the counts of `IsoDate.countTo`, in a Record that is new. -/
theorem until_is {calendar : M.Str} (iso : M.strIs calendar (M.strLit u%"iso8601") = true) {r s : Ref} {a b : IsoDate} (hr : HasDate σ r a) (hs : HasDate σ s b) (ha : a.isValid = true) (hb : b.isValid = true) (hl : 3 ≤ M.limits.stringLength)
    (hbits : 64 ≤ M.limits.bigIntBits) (unit : Name) :
    Gives P H σ n%"CalendarDateUntil" [.str calendar, .record r, .record s, .enum unit] fun v σ' => ∃ t, v = .record t ∧ IsCount σ σ' t (a.countTo unit b) := by
  obtain ⟨ha, ay⟩ := (IsoDate.isValid_iff a).1 ha
  obtain ⟨hb, bY⟩ := (IsoDate.isValid_iff b).1 hb
  have am : 1 ≤ a.month ∧ a.month ≤ 12 := ⟨ha.1, ha.2.1⟩
  have bm : 1 ≤ b.month ∧ b.month ≤ 12 := ⟨hb.1, hb.2.1⟩
  refine ⟨_, has n%"CalendarDateUntil" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"CalendarDateUntil") (by decide)
  refine .value (at_ 0) (vs := [.record r, .record s]) (fun E => rfl) (compares has hr hs) fun σ₁ k₁ => ?_
  have hr₁ := hr.keeps k₁
  have hs₁ := hs.keeps k₁
  have fields (c : IsoDate.Count) : (c.fields : List (Name × Value M)) = durationFields (signed c.forward c.years) (signed c.forward c.months) (signed c.forward c.weeks) (signed c.forward c.days) := rfl
  by_cases ne : a.isBefore b = true ∨ b.isBefore a = true
  · -- they are not the same
    generalize hc : a.countTo unit b = c
    obtain ⟨hf, y0, yc, m0, mc, w0, wc, dc, y1, m1, w1, d1⟩ := countTo_counts unit ha hb ay bY ne hc
    have sign : -compared a b = signed c.forward 1 := by
      rw [hf]; unfold compared
      rcases ne with h | h
      · have h' : ¬b.isBefore a = true := by
          rw [IsoDate.isBefore_iff am bm] at h; rw [IsoDate.isBefore_iff bm am]; omega
        rw [ite_eq_right h', ite_eq_left h, h]; rfl
      · have h' : ¬a.isBefore b = true := by
          rw [IsoDate.isBefore_iff bm am] at h; rw [IsoDate.isBefore_iff am bm]; omega
        rw [ite_eq_left h, (Bool.not_eq_true _).mp h']; rfl
    have nonzero : compared a b ≠ 0 := by
      intro e; rw [e] at sign; revert sign; cases c.forward <;> simp [signed]
    refine .no (at_ 1) (fun E => (test_compare .eq (a := compared a b) (b := 0) rfl rfl).trans (by rw [decide_eq_false nonzero])) ?_
    refine .yes (at_ 4) (fun E => (test_is (v := .str calendar) (w := .str (M.strLit u%"iso8601")) rfl rfl).trans (congrArg (Res.ok · σ₁) iso)) ?_
    refine .eval (at_ 5) (v := int (signed c.forward 1)) (fun E => ?_) (.refl _) ?_
    · rw [← sign]; exact eval_neg rfl
    refine until_years has hr₁ hs₁ ha hb hl (n := c.years) rfl y0 yc (h := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) fun L₁ σ₂ k₂ h₁ => ?_
    refine until_months has (hr₁.keeps k₂) (hs₁.keeps k₂) ha hb hl (n := c.months) rfl m0 mc h₁ fun L₂ σ₃ k₃ h₂ => ?_
    refine until_weeks has (hr₁.keeps (k₂.trans k₃)) (hs₁.keeps (k₂.trans k₃)) ha hb hl (n := c.weeks) rfl w0 wc h₂ fun L₃ σ₄ k₄ h₃ => ?_
    refine (until_days has (hr₁.keeps ((k₂.trans k₃).trans k₄)) (hs₁.keeps ((k₂.trans k₃).trans k₄)) ha hb hl hbits y1 m1 w1 d1 dc h₃).imp fun v σ₅ ⟨t, e, h⟩ => ?_
    exact ⟨t, e, (k₁.trans ((k₂.trans k₃).trans k₄)).new h.1, by rw [fields]; exact h.2⟩
  · -- the same date twice
    have h1 : ¬a.isBefore b = true := fun h => ne (.inl h)
    have h2 : ¬b.isBefore a = true := fun h => ne (.inr h)
    have e : compared a b = 0 := by unfold compared; rw [ite_eq_right h2, ite_eq_right h1]
    have same : a = b := by
      rw [IsoDate.isBefore_fields] at h1 h2
      obtain ⟨y, m, d⟩ := a
      obtain ⟨y', m', d'⟩ := b
      simp only at h1 h2
      have : y = y' ∧ m = m' ∧ d = d' := by omega
      obtain ⟨rfl, rfl, rfl⟩ := this
      rfl
    subst same
    have none : (a.countTo unit a).fields = (durationFields 0 0 0 0 : List (Name × Value M)) := by
      have y0 : IsoDate.yearsTo false a a = 0 := by
        unfold IsoDate.yearsTo IsoDate.stepsTo
        rw [Int.sub_self]; split <;> rfl
      have m0 : IsoDate.monthsTo false a a = 0 := by
        unfold IsoDate.monthsTo IsoDate.stepsTo
        rw [show 12 * (a.year - a.year) + (a.month : Int) - a.month = 0 by omega]; split <;> rfl
      have counted (is : Bool) : IsoDate.ifCounted is 0 = 0 := by cases is <;> rfl
      have moved : a.moved false 0 0 = a := by
        unfold IsoDate.moved
        rw [signed_zero, Int.add_zero, IsoDate.addMonths_zero am]
        have := ha.2.2.2
        obtain ⟨y, m, d⟩ := a
        unfold IsoDate.constrain
        simp only at this ⊢
        congr 1
        show min d _ = d
        omega
      have hf : a.isBefore a = false := (Bool.not_eq_true _).mp h1
      have start : ({ a with year := a.year + signed false 0 } : IsoDate) = a := by rw [signed_zero, Int.add_zero]
      have count : a.countTo unit a = ⟨false, 0, 0, 0, 0⟩ := by
        unfold IsoDate.countTo
        simp only [hf, y0, counted, start, m0, moved, Int.sub_self]
        rw [show Nat.div (Int.natAbs 0) 7 = 0 from rfl, counted]; rfl
      rw [count]; rfl
    refine .yes (at_ 1) (fun E => (test_compare .eq (a := compared a a) (b := 0) rfl rfl).trans (by rw [e]; rfl)) ?_
    have zero : Gives P H σ₁ n%"ZeroDateDuration" [] fun v σ' => ∃ t, v = .record t ∧ IsNewDuration σ₁ σ' t 0 0 0 0 := by
      refine ⟨_, has n%"ZeroDateDuration" (by decide), rfl, rfl, ?_⟩
      have at_ := has.fetch (a := n%"ZeroDateDuration") (by decide)
      refine .gives (at_ 0) (vs := [int 0, int 0, int 0, int 0]) (fun E => rfl)
        (creates_duration has (forward := true) ⟨isDuration_zero _, isDuration_zero _, isDuration_zero _, isDuration_zero _⟩ hbits σ₁) fun _ σ₂ k₂ ⟨t, ht, hnew⟩ => ?_
      subst ht
      exact .must (at_ 1) (v := .record t) rfl (.ret (at_ 2) (v := .record t) (fun E => rfl) (.refl _) ⟨t, rfl, hnew⟩)
    refine .gives (at_ 2) (vs := []) (fun E => rfl) zero fun _ σ₂ k₂ ⟨t, ht, hnew⟩ => ?_
    subst ht
    exact .ret (at_ 3) (v := .record t) (fun E => rfl) (.refl _) ⟨t, rfl, k₁.new hnew.1, by rw [none]; exact hnew.2⟩

omit has in
/-- A Record that `dateIn` reads is this date. -/
theorem dateIn_is {r : Ref} {d : IsoDate} (h : dateIn σ r = some d) : HasDate σ r d ∧ d.isValid = true := by
  unfold dateIn at h
  split at h
  · next y m n hy hm hn =>
    split at h
    · next valid => cases h; exact ⟨⟨hy, hm, hn⟩, valid⟩
    · cases h
  · cases h

/-- spec 011 FR4: what the function for CalendarDateUntil answers is what the steps return: a new Date Duration Record with the same four numbers. -/
theorem dates_are_the_steps {P' : Machine.Program} {cx : List Ref} {ag : Ref} {vs : List (Value M)} {σ' : M.Store} {v : Value M} (ha : Shortcut.dateUntil.answer P' cx ag vs σ = (some v, σ')) :
    StepsGive P H cx ag σ n%"CalendarDateUntil" vs v σ' := by
  unfold Shortcut.answer at ha
  simp only at ha
  split at ha
  · next calendar r s unit =>
    split at ha
    · next a b hl hr hs =>
      cases ha
      simp only [Bool.and_eq_true, Nat.ble_eq] at hl
      obtain ⟨hr, av⟩ := dateIn_is hr
      obtain ⟨hs, bv⟩ := dateIn_is hs
      obtain ⟨q, hd, _, hq, steps⟩ := until_is (H := H) has hl.1.1 hr hs av bv hl.2 hl.1.2 unit
      refine ⟨q, hd, hq, .imp (steps.ends _ _ _) fun w σ₁ ⟨k, t, e, new, fields⟩ => ?_⟩
      subst e
      have there := M.laws.alloc_contents σ n%"Date Duration Record" (a.countTo unit b).fields
      refine .record (M.laws.alloc_new ..) new ((there _).trans (ite_eq_left rfl)) fields (fun p hp s hs => ?_) (fun s hs => (there s).trans (ite_eq_right hs)) k
      have hp : p ∈ (a.countTo unit b).fields := hp
      unfold IsoDate.Count.fields at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact absurd hs (List.not_mem_nil (a := s))
    · cases ha
  · cases ha

end
end EcmaEngine.ShortcutCorrect.Dates
