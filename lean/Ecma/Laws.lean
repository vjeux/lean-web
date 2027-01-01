import Ecma.Ops

/-!
# What a model must satisfy

The laws of spec 011 FR3: for every operation of `Ecma.Ops`, what the specification says it does. A
law speaks about what a value is (`numView`, `strUnits`, `bigInt`, what the store returns), not about
how the model represents it. Every law quotes the sentence it states.

The laws determine every result: two models that satisfy them agree on what every operation returns.
-/

namespace Ecma

/-! ## Numbers -/

/-- The value of _s_ × _m_ × 2^_e_, where _s_ is -1 if `neg` and 1 otherwise. -/
def scaled (neg : Bool) (m : Nat) (e : Int) : Rat :=
  if neg then -((m : Rat) * (2 : Rat) ^ e) else (m : Rat) * (2 : Rat) ^ e

/-- `q` is a finite non-zero value with the significand `m`: "normalized, having the form
_s_ × _m_ × 2^_e_ where _s_ is 1 or -1, _m_ is an integer in the interval from 2^52 (inclusive) to 2^53
(exclusive), and _e_ is an integer in the inclusive interval from -1074 to 971", or "denormalized,
having the form _s_ × _m_ × 2^_e_ where _s_ is 1 or -1, _m_ is an integer in the interval from 0
(exclusive) to 2^52 (exclusive), and _e_ is -1074" (§6.1.6.1). -/
def HasSignificand (q : Rat) (m : Nat) : Prop :=
  ∃ (neg : Bool) (e : Int), q = scaled neg m e ∧
    ((2 ^ 52 ≤ m ∧ m < 2 ^ 53 ∧ -1074 ≤ e ∧ e ≤ 971) ∨ (0 < m ∧ m < 2 ^ 52 ∧ e = -1074))

/-- `q` is the value of a finite Number: zero or one of the finite non-zero values (§6.1.6.1). -/
def IsFinite (q : Rat) : Prop := q = 0 ∨ ∃ m, HasSignificand q m

/-- "A finite number has an odd significand if it is non-zero and the integer _m_ used to express it
(in one of the two forms shown above) is odd. Otherwise, it has an even significand." (§6.1.6.1) -/
def OddSignificand (q : Rat) : Prop := ∃ m, HasSignificand q m ∧ m % 2 = 1

/-- "the set of all finite values of the Number type, with *-0*𝔽 removed and with two additional values
added to it that are not representable in the Number type, namely 2^1024 (which is +1 × 2^53 × 2^971)
and -2^1024 (which is -1 × 2^53 × 2^971)" (§6.1.6.1). -/
def Candidate (q : Rat) : Prop := IsFinite q ∨ q = 2 ^ 1024 ∨ q = -2 ^ 1024

/-- "Choose the member of this set that is closest in value to _x_. If two values of the set are
equally close, then the one with an even significand is chosen; for this purpose, the two extra values
2^1024 and -2^1024 are considered to have even significands." (§6.1.6.1) -/
structure Chosen (x q : Rat) : Prop where
  candidate : Candidate q
  closest : ∀ r, Candidate r → (x - q).abs ≤ (x - r).abs
  even : ∀ r, Candidate r → r ≠ q → (x - r).abs = (x - q).abs → ¬ OddSignificand q

/-- "The Number value for _x_" is `v`: "Finally, if 2^1024 was chosen, replace it with *+∞*𝔽; if
-2^1024 was chosen, replace it with *-∞*𝔽; if *+0*𝔽 was chosen, replace it with *-0*𝔽 if and only if
_x_ < 0; any other chosen value is used unchanged." (§6.1.6.1) -/
def NumberValueFor (x : Rat) (v : NumberView) : Prop :=
  ∃ q, Chosen x q ∧
    v = if q = 2 ^ 1024 then .posInf else if q = -2 ^ 1024 then .negInf
        else if q = 0 ∧ x < 0 then .negZero else .real q

/-- An "exact real mathematical quantity (which might even be an irrational number such as π)" (§6.1.6.1), by what it says of the rational numbers: which are less than it, and
which are greater. -/
structure Quantity where
  isAbove : Rat → Prop
  isBelow : Rat → Prop

/-- A rational number, and the square root of one that is not negative. -/
def Quantity.ofRat (x : Rat) : Quantity := ⟨fun q => q < x, fun q => x < q⟩
def Quantity.sqrt (x : Rat) : Quantity := ⟨fun q => q < 0 ∨ q * q < x, fun q => 0 ≤ q ∧ x < q * q⟩

/-- `q` is "the member of this set that is closest in value to _x_" (§6.1.6.1), said without the distance, which has no number of its own here: `r` is closer when _x_ is on its side
of the middle between the two, and as close when _x_ is that middle. -/
structure Quantity.Chosen (x : Quantity) (q : Rat) : Prop where
  candidate : Candidate q
  closest : ∀ r, Candidate r → (q < r → ¬x.isAbove ((q + r) / 2)) ∧ (r < q → ¬x.isBelow ((q + r) / 2))
  even : ∀ r, Candidate r → r ≠ q → ¬x.isAbove ((q + r) / 2) → ¬x.isBelow ((q + r) / 2) → ¬OddSignificand q

/-- "The Number value for _x_" is `v`, for any real _x_. -/
def Quantity.HasNumberValue (x : Quantity) (v : NumberView) : Prop :=
  ∃ q, x.Chosen q ∧ ((q = 2 ^ 1024 ∧ v = .posInf) ∨ (q = -2 ^ 1024 ∧ v = .negInf) ∨ (q = 0 ∧ x.isBelow 0 ∧ v = .negZero) ∨
    (q ≠ 2 ^ 1024 ∧ q ≠ -2 ^ 1024 ∧ ¬(q = 0 ∧ x.isBelow 0) ∧ v = .real q))

theorem abs_sub_le_iff (x q r : Rat) : (x - q).abs ≤ (x - r).abs ↔ (q < r → ¬(q + r) / 2 < x) ∧ (r < q → ¬x < (q + r) / 2) := by
  have hq : q ≤ x ∨ x ≤ q := Rat.le_total
  have hr : r ≤ x ∨ x ≤ r := Rat.le_total
  rcases hq with hq | hq <;> rcases hr with hr | hr
  · rw [Rat.abs_of_nonneg (by grind), Rat.abs_of_nonneg (by grind)]; grind
  · rw [Rat.abs_of_nonneg (by grind), Rat.abs_of_nonpos (by grind)]; grind
  · rw [Rat.abs_of_nonpos (by grind), Rat.abs_of_nonneg (by grind)]; grind
  · rw [Rat.abs_of_nonpos (by grind), Rat.abs_of_nonpos (by grind)]; grind

theorem abs_sub_eq_iff (x q r : Rat) (h : r ≠ q) : (x - r).abs = (x - q).abs ↔ ¬(q + r) / 2 < x ∧ ¬x < (q + r) / 2 := by
  have hq : q ≤ x ∨ x ≤ q := Rat.le_total
  have hr : r ≤ x ∨ x ≤ r := Rat.le_total
  rcases hq with hq | hq <;> rcases hr with hr | hr
  · rw [Rat.abs_of_nonneg (by grind), Rat.abs_of_nonneg (by grind)]; grind
  · rw [Rat.abs_of_nonpos (by grind), Rat.abs_of_nonneg (by grind)]; grind
  · rw [Rat.abs_of_nonneg (by grind), Rat.abs_of_nonpos (by grind)]; grind
  · rw [Rat.abs_of_nonpos (by grind), Rat.abs_of_nonpos (by grind)]; grind

theorem Quantity.chosen_ofRat (x q : Rat) : (Quantity.ofRat x).Chosen q ↔ Ecma.Chosen x q := by
  constructor
  · intro h
    refine ⟨h.candidate, fun r hr => (abs_sub_le_iff x q r).mpr (h.closest r hr), fun r hr hne he => ?_⟩
    have := (abs_sub_eq_iff x q r hne).mp he
    exact h.even r hr hne this.1 this.2
  · intro h
    exact ⟨h.candidate, fun r hr => (abs_sub_le_iff x q r).mp (h.closest r hr),
      fun r hr hne h1 h2 => h.even r hr hne ((abs_sub_eq_iff x q r hne).mpr ⟨h1, h2⟩)⟩

/-- §6.1.6.1: for a rational number this is `NumberValueFor`, by which the laws below say what the operations on Numbers give. -/
theorem Quantity.hasNumberValue_ofRat (x : Rat) (v : NumberView) : (Quantity.ofRat x).HasNumberValue v ↔ NumberValueFor x v := by
  have h2 : (2 ^ 1024 : Rat) ≠ (-2 ^ 1024 : Rat) := by decide +kernel
  have h0' : (0 : Rat) ≠ (-2 ^ 1024 : Rat) := by decide +kernel
  have h0 : (0 : Rat) ≠ (2 ^ 1024 : Rat) := by decide +kernel
  unfold Quantity.HasNumberValue NumberValueFor
  refine exists_congr fun q => ?_
  rw [chosen_ofRat]
  refine and_congr_right fun _ => ?_
  show _ ∨ _ ∨ (q = 0 ∧ x < 0 ∧ _) ∨ (_ ∧ _ ∧ ¬(q = 0 ∧ x < 0) ∧ _) ↔ _
  by_cases h : q = 2 ^ 1024
  · have hn : q ≠ 0 := fun h' => h0 (h'.symm.trans h)
    have hm : q ≠ -2 ^ 1024 := fun h' => h2 (h.symm.trans h')
    simp only [h, ite_true, true_and, ne_eq, not_true_eq_false, false_and, or_false]
    exact ⟨fun hv => hv.elim id fun hv => hv.elim (fun hv => absurd (h ▸ hv.1) hm) fun hv => absurd (h ▸ hv.1) hn, .inl⟩
  · by_cases h' : q = -2 ^ 1024
    · have hn : q ≠ 0 := fun h'' => h0' (h''.symm.trans h')
      rw [ite_eq_right h, ite_eq_left h']
      exact ⟨fun hv => hv.elim (fun hv => absurd hv.1 h) fun hv => hv.elim (·.2) fun hv => hv.elim (fun hv => absurd hv.1 hn) fun hv => absurd h' hv.2.1,
        fun hv => .inr (.inl ⟨h', hv⟩)⟩
    · rw [ite_eq_right h, ite_eq_right h']
      by_cases hz : q = 0 ∧ x < 0
      · rw [ite_eq_left hz]
        exact ⟨fun hv => hv.elim (fun hv => absurd hv.1 h) fun hv => hv.elim (fun hv => absurd hv.1 h') fun hv => hv.elim (·.2.2) fun hv => absurd hz hv.2.2.1,
          fun hv => .inr (.inr (.inl ⟨hz.1, hz.2, hv⟩))⟩
      · rw [ite_eq_right hz]
        exact ⟨fun hv => hv.elim (fun hv => absurd hv.1 h) fun hv => hv.elim (fun hv => absurd hv.1 h') fun hv =>
          hv.elim (fun hv => absurd ⟨hv.1, hv.2.1⟩ hz) (·.2.2.2), fun hv => .inr (.inr (.inr ⟨h, h', hz, hv⟩))⟩

namespace NumberView

/-- ℝ(_x_) for a finite Number, and 0 for the others, where it "is not defined" (§5.2.6). -/
def value : NumberView → Rat
  | real q => q
  | _ => 0

/-- "the negation of _x_; that is, compute a Number with the same magnitude but opposite sign"
(Number::unaryMinus, §6.1.6.1.1). -/
def neg : NumberView → NumberView
  | nan => nan
  | posInf => negInf
  | negInf => posInf
  | negZero => real 0
  | real q => if q = 0 then negZero else real (-q)

/-- _x_ < _y_, as Number::lessThan (§6.1.6.1.12) returns *true*. -/
def Lt : NumberView → NumberView → Prop
  | nan, _ => False
  | _, nan => False
  | posInf, _ => False
  | negInf, y => y ≠ negInf
  | _, posInf => True
  | _, negInf => False
  | x, y => x.value < y.value

/-- `r` is _x_ + _y_: Number::add (§6.1.6.1.7), whose last step is "Return 𝔽(ℝ(_x_) + ℝ(_y_))". -/
def Add (x y r : NumberView) : Prop :=
  match x, y with
  | nan, _ | _, nan => r = nan
  | posInf, negInf | negInf, posInf => r = nan
  | posInf, _ | negInf, _ => r = x
  | _, posInf | _, negInf => r = y
  | negZero, negZero => r = negZero
  | x, y => NumberValueFor (x.value + y.value) r

/-- Whether a Number is negative, *-0*𝔽 included; *NaN* is not. -/
def isNeg : NumberView → Bool
  | negInf | negZero => true
  | real q => q < 0
  | _ => false

/-- An infinity or a zero with the sign of a product or quotient. -/
def signed (x y : NumberView) (pos neg : NumberView) : NumberView :=
  if x.isNeg == y.isNeg then pos else neg

/-- Whether a Number is *+0*𝔽 or *-0*𝔽. -/
def isZero : NumberView → Bool
  | negZero => true
  | real q => q = 0
  | _ => false

/-- `r` is _x_ × _y_: Number::multiply (§6.1.6.1.4), whose last step is "Return 𝔽(ℝ(_x_) × ℝ(_y_))". A
zero operand gives a zero with the product's sign, which 𝔽(0) alone would lose. -/
def Mul (x y r : NumberView) : Prop :=
  match x, y with
  | nan, _ | _, nan => r = nan
  | posInf, y | negInf, y => r = if y.isZero then nan else signed x y posInf negInf
  | x, posInf | x, negInf => r = if x.isZero then nan else signed x y posInf negInf
  | x, y => if x.isZero || y.isZero then r = signed x y (real 0) negZero
            else NumberValueFor (x.value * y.value) r

/-- `r` is _x_ / _y_: Number::divide (§6.1.6.1.5), whose last step is "Return 𝔽(ℝ(_x_) / ℝ(_y_))". -/
def Div (x y r : NumberView) : Prop :=
  match x, y with
  | nan, _ | _, nan => r = nan
  | posInf, posInf | posInf, negInf | negInf, posInf | negInf, negInf => r = nan
  | posInf, y | negInf, y => r = signed x y posInf negInf
  | x, posInf | x, negInf => r = signed x y (real 0) negZero
  | x, y =>
    if y.isZero then r = if x.isZero then nan else signed x y posInf negInf
    else if x.isZero then r = signed x y (real 0) negZero
    else NumberValueFor (x.value / y.value) r

end NumberView

/-- _n_, _k_ and _s_ describe a Number with digits of a radix: "_k_ ≥ 1, _radix_^(_k_ - 1) ≤ _s_ <
_radix_^_k_, 𝔽(_s_ × _radix_^(_n_ - _k_)) is _x_" (§6.1.6.1.20, step 5). -/
def Digits (x : NumberView) (radix : Nat) (n : Int) (k s : Nat) : Prop :=
  1 ≤ k ∧ radix ^ (k - 1) ≤ s ∧ s < radix ^ k ∧
    NumberValueFor ((s : Rat) * (radix : Rat) ^ (n - k)) x

/-- `d` is the _n_, _k_ and _s_ of such digits, "and _k_ is as small as possible" (§6.1.6.1.20, step 5). -/
def ShortestDigits (x : NumberView) (radix : Nat) (d : Int × Nat × Nat) : Prop :=
  Digits x radix d.1 d.2.1 d.2.2 ∧ ∀ n k s, Digits x radix n k s → d.2.1 ≤ k

/-! ## The store -/

/-- Whether two property keys are the same value (§5.2.8). -/
def Ops.keyIs (O : Ops) : Key O.toSorts → Key O.toSorts → Bool
  | .str s, .str t => O.strIs s t
  | .sym r, .sym r' => Nat.beq r r'
  | _, _ => false

/-- Everything the store says about one value with identity. -/
structure Contents (S : Sorts) where
  kind : Option Name
  fields : List (Name × Val S)
  elems : List (Val S)
  prop : Key S → Option (Property S)
  propKeys : List (Key S)
  binding : S.Str → Option (Binding S)
  suspended : List (Frame S)

/-- What the store says about the address `r`. -/
def Ops.contents (O : Ops) (σ : O.Store) (r : Ref) : Contents O.toSorts where
  kind := O.kind σ r
  fields := O.fields σ r
  elems := O.elems σ r
  prop := O.prop σ r
  propKeys := O.propKeys σ r
  binding := O.binding σ r
  suspended := O.suspended σ r

/-- What there is where nothing was created. -/
def Contents.none (S : Sorts) : Contents S where
  kind := .none
  fields := []
  elems := []
  prop _ := .none
  propKeys := []
  binding _ := .none
  suspended := []

/-- The store `σ'` is `σ` with the contents of the address `r` changed to `c`. -/
def Ops.Changed (O : Ops) (σ σ' : O.Store) (r : Ref) (c : Contents O.toSorts) : Prop :=
  ∀ r', O.contents σ' r' = if r' = r then c else O.contents σ r'

/-- The store `σ'` has what `σ` has. -/
def Ops.Same (O : Ops) (σ σ' : O.Store) : Prop := ∀ r, O.contents σ' r = O.contents σ r

/-! ## The laws -/

/-- What the operations of a model must satisfy (spec 011 FR3). -/
structure Laws (O : Ops) : Prop where
  -- ## Numbers (§6.1.6.1)

  /-- Every Number is one of the values of §6.1.6.1. -/
  numView_finite : ∀ x q, O.numView x = .real q → IsFinite q
  /-- "Values without identity are equal to other values without identity if all of their innate
  characteristics are the same" (§5.2.8). -/
  numIs_iff : ∀ x y, O.numIs x y = true ↔ O.numView x = O.numView y
  /-- "The Number type has exactly 18,437,736,874,454,810,627 … values" (§6.1.6.1), which are those of a `NumberView` with `IsFinite`: there is one Number for each.
  That holds of *NaN*, too, "a single special *NaN* value": numbers that keep the bits of several apart, as those of WebAssembly do, are no Numbers. -/
  numView_inj : ∀ x y, O.numView x = O.numView y → x = y
  numView_nan : O.numView O.numNaN = .nan
  numView_negZero : O.numView O.numNegZero = .negZero
  /-- 𝔽(_x_) is "the Number value for _x_" (§6.1.6.1). -/
  numView_of : ∀ x q, x.rat? = some q → NumberValueFor q (O.numView (O.numOf x))
  /-- "The Number value for +∞ is *+∞*𝔽, and the Number value for -∞ is *-∞*𝔽." (§6.1.6.1) -/
  numView_of_inf : O.numView (O.numOf .posInf) = .posInf ∧ O.numView (O.numOf .negInf) = .negInf
  /-- "The mathematical value of *+0*𝔽 and *-0*𝔽 is the mathematical value 0. The mathematical value of
  non-finite values is not defined." (§5.2.6) -/
  numMath_eq : ∀ x, O.numMath x = match O.numView x with
    | .real q => some (.ofRat q)
    | .negZero => some (.int 0)
    | _ => none
  /-- "compute a Number with the same magnitude but opposite sign" (§6.1.6.1.1). -/
  numView_neg : ∀ x, O.numView (O.numNeg x) = (O.numView x).neg
  /-- "performs addition according to the rules of IEEE 754-2019 binary double-precision arithmetic"
  (§6.1.6.1.7). -/
  numView_add : ∀ x y, (O.numView x).Add (O.numView y) (O.numView (O.numAdd x y))
  /-- "performs multiplication according to the rules of IEEE 754-2019 binary double-precision
  arithmetic" (§6.1.6.1.4). -/
  numView_mul : ∀ x y, (O.numView x).Mul (O.numView y) (O.numView (O.numMul x y))
  /-- "performs division according to the rules of IEEE 754-2019 binary double-precision arithmetic"
  (§6.1.6.1.5). -/
  numView_div : ∀ x y, (O.numView x).Div (O.numView y) (O.numView (O.numDiv x y))
  /-- 𝔽(the square root of ℝ(_x_)) (§21.3.2.33): "the member of this set that is closest in value to" the root. Without
  speaking of the root: the middle between that member and any other one is on the other one's side of it, and the squares tell
  which side that is. -/
  numView_sqrt : ∀ x q, O.numView x = .real q → 0 ≤ q → ∃ r, O.numView (O.numSqrt x) = .real r ∧ 0 ≤ r ∧
    ∀ c, IsFinite c → 0 ≤ c → (r < c → 4 * q ≤ (r + c) * (r + c)) ∧ (c < r → (r + c) * (r + c) ≤ 4 * q)
  /-- "If ℝ(_x_) < ℝ(_y_), return *true*" (§6.1.6.1.12). -/
  numLt_iff : ∀ x y, O.numLt x y = true ↔ (O.numView x).Lt (O.numView y)
  /-- "Let _n_, _k_, and _s_ be integers such that _k_ ≥ 1, _radix_^(_k_ - 1) ≤ _s_ < _radix_^_k_,
  𝔽(_s_ × _radix_^(_n_ - _k_)) is _x_, and _k_ is as small as possible." (§6.1.6.1.20, step 5, after the
  steps that return for *NaN*, zeros, negative Numbers and infinities) -/
  numDigits_shortest : ∀ x q radix, O.numView x = .real q → 0 < q → 2 ≤ radix →
    ShortestDigits (O.numView x) radix (O.numDigits x radix)

  -- ## BigInts (§6.1.6.2)

  /-- "BigInts: ECMAScript language values representing arbitrary integers in a one-to-one
  correspondence." (§5.2.6) -/
  bigInt_of : ∀ n, O.bigInt (O.bigOf n) = n
  /-- "Values without identity are equal … if all of their innate characteristics are the same"
  (§5.2.8). -/
  bigIs_iff : ∀ x y, O.bigIs x y = true ↔ O.bigInt x = O.bigInt y

  -- ## Strings (§6.1.4)

  /-- "each element in the String is treated as a UTF-16 code unit value" (§6.1.4), a 16-bit
  unsigned integer. -/
  strUnits_lt : ∀ s, ∀ u ∈ O.strUnits s, u < 65536
  strUnits_of : ∀ us, (∀ u ∈ us, u < 65536) → O.strUnits (O.strOfUnits us) = us
  strUnits_lit : ∀ u : Utf16, O.strUnits (O.strLit u) = u.units
  /-- "characteristics such as … the length of a sequence" (§5.2.8): Strings are equal when their
  sequences of code units are. -/
  strIs_iff : ∀ s t, O.strIs s t = true ↔ O.strUnits s = O.strUnits t
  /-- "The String type is the set of all ordered sequences of zero or more 16-bit unsigned integer values" (§6.1.4): there is one String for each sequence. A model that
  keeps a String in several ways shows none of them (a quotient). -/
  strUnits_inj : ∀ s t, O.strUnits s = O.strUnits t → s = t
  /-- "The length of a String is the number of elements (i.e., 16-bit values) within it." (§6.1.4) -/
  strLength_eq : ∀ s, O.strLength s = (O.strUnits s).length
  strUnit_eq : ∀ s i, O.strUnit s i = (O.strUnits s)[i]?
  /-- "the String value whose sequence of code units is the concatenation of the code units (in order)
  of each of the arguments (in order)" (§6.1.4). -/
  strUnits_concat : ∀ s t, O.strUnits (O.strConcat s t) = O.strUnits s ++ O.strUnits t
  /-- "the String value consisting of the consecutive code units of _S_ beginning at index
  _inclusiveStart_ and ending immediately before index _exclusiveEnd_" (§6.1.4). -/
  strUnits_sub : ∀ s a b, O.strUnits (O.strSub s a b) = ((O.strUnits s).take b).drop a

  -- ## The store: creating values with identity (§5.2.8)

  contents_empty : ∀ r, O.contents O.empty r = .none O.toSorts
  /-- Where nothing was created there is nothing. -/
  contents_none : ∀ σ r, O.kind σ r = none → O.contents σ r = .none O.toSorts
  /-- "each value with identity is unique and therefore only equal to itself" (§5.2.8): a new value is
  none of the values there are. -/
  alloc_new : ∀ σ k fs, O.contents σ (O.alloc σ k fs).1 = .none O.toSorts
  /-- "Any fields that are not explicitly listed are considered to be absent." (§6.2.2) -/
  alloc_contents : ∀ σ k fs, O.Changed σ (O.alloc σ k fs).2 (O.alloc σ k fs).1
    { Contents.none O.toSorts with kind := some k, fields := present fs }

  -- ## The store: a read returns what was last written there, and a write changes nothing else.
  -- The laws are about addresses where something was created.

  fields_eq : ∀ σ r f, O.field σ r f = (find? f (O.fields σ r)).getD .absent
  /-- The fields are in the order they were first set, like the entries of Infra's ordered maps: "update the
  value of any existing entry if _map_ contains an entry with _key_, or if none such exists, … add a new entry
  with _key_/_value_ to the end of _map_" (Infra §5.2). -/
  setField_eq : ∀ σ r f v, O.kind σ r ≠ none → O.Changed σ (O.setField σ r f v) r
    { O.contents σ r with fields := setIn f v (O.fields σ r) }

  /-- Setting fields together is setting them one after the other. -/
  setFields_eq : ∀ σ r fs, O.setFields σ r fs = fs.foldl (fun σ p => O.setField σ r p.1 p.2) σ := by
    intros; rfl

  length_eq : ∀ σ r, O.length σ r = (O.elems σ r).length
  elem_eq : ∀ σ r i, O.elem σ r i = (O.elems σ r)[i]?
  setElems_eq : ∀ σ r vs, O.kind σ r ≠ none → O.Changed σ (O.setElems σ r vs) r
    { O.contents σ r with elems := vs }
  extend_eq : ∀ σ r other vs, O.kind σ r ≠ none → O.Changed σ (O.extend σ r other vs) r
    { O.contents σ r with elems := O.elems σ other ++ vs }
  setElem_eq : ∀ σ r i v, O.kind σ r ≠ none → O.Changed σ (O.setElem σ r i v) r
    { O.contents σ r with elems := (O.elems σ r).set i v }
  push_eq : ∀ σ r v, O.kind σ r ≠ none → O.Changed σ (O.push σ r v) r
    { O.contents σ r with elems := O.elems σ r ++ [v] }
  removeFirst_eq : ∀ σ r, O.kind σ r ≠ none → O.Changed σ (O.removeFirst σ r) r
    { O.contents σ r with elems := (O.elems σ r).tail }
  /-- Looking for an element gives the first one, and changes nothing: the store is the same one. -/
  locate_eq : ∀ σ r f k start, O.locate σ r f k start =
    (firstAt (keyIn (O.field σ) f) (sameKey O.strIs O.numIs O.bigIs · k) start ((O.elems σ r).drop start), σ) := by intros; rfl
  /-- What a List of characters is asked for is a function of its elements, and the store is the same one. -/
  characters_eq : ∀ σ r unit, O.characters σ r unit = (charactersOf unit (O.elems σ r), σ) := by intros; rfl

  /-- An object has a property for a key exactly when the key is among its keys. -/
  prop_isSome : ∀ σ r p, (O.prop σ r p).isSome = (O.propKeys σ r).any (O.keyIs p)
  /-- Every property is among them all. -/
  props_spec : ∀ σ r p a, O.prop σ r p = some a → ∃ p', (p', a) ∈ O.props σ r
  /-- A new property comes last in the "chronological order of property creation" (§10.1.11.1); a
  replaced one keeps its place. -/
  setProp_eq : ∀ σ r p a, O.kind σ r ≠ none → O.Changed σ (O.setProp σ r p a) r
    { O.contents σ r with
      prop := fun p' => if O.keyIs p' p then some a else O.prop σ r p'
      propKeys := if (O.propKeys σ r).any (O.keyIs p) then O.propKeys σ r
                  else O.propKeys σ r ++ [p] }
  /-- Setting properties together is setting them one after the other. -/
  setProps_eq : ∀ σ r ps, O.setProps σ r ps = ps.foldl (fun σ p => O.setProp σ r p.1 p.2) σ := by
    intros; rfl
  removeProp_eq : ∀ σ r p, O.kind σ r ≠ none → O.Changed σ (O.removeProp σ r p) r
    { O.contents σ r with
      prop := fun p' => if O.keyIs p' p then none else O.prop σ r p'
      propKeys := (O.propKeys σ r).filter fun p' => !O.keyIs p' p }

  setBinding_eq : ∀ σ r n b, O.kind σ r ≠ none → O.Changed σ (O.setBinding σ r n b) r
    { O.contents σ r with
      binding := fun n' => if O.strIs n' n then some b else O.binding σ r n' }
  removeBinding_eq : ∀ σ r n, O.kind σ r ≠ none → O.Changed σ (O.removeBinding σ r n) r
    { O.contents σ r with
      binding := fun n' => if O.strIs n' n then none else O.binding σ r n' }

  /-- Every binding is among them all. -/
  bindings_spec : ∀ σ r n b, O.binding σ r n = some b → ∃ n', (n', b) ∈ O.bindings σ r

  setSuspended_eq : ∀ σ r fs, O.kind σ r ≠ none → O.Changed σ (O.setSuspended σ r fs) r
    { O.contents σ r with suspended := fs }

  /-- A write to an address where nothing was created changes nothing. No step of the standard does that, but nothing in a value says that its address is one of the store. -/
  written_nowhere : ∀ σ r, O.kind σ r = none → (∀ f v, O.Same σ (O.setField σ r f v)) ∧ (∀ vs, O.Same σ (O.setElems σ r vs)) ∧
    (∀ other vs, O.Same σ (O.extend σ r other vs)) ∧ (∀ i v, O.Same σ (O.setElem σ r i v)) ∧ (∀ v, O.Same σ (O.push σ r v)) ∧ O.Same σ (O.removeFirst σ r) ∧
    (∀ p a, O.Same σ (O.setProp σ r p a)) ∧ (∀ p, O.Same σ (O.removeProp σ r p)) ∧ (∀ n b, O.Same σ (O.setBinding σ r n b)) ∧
    (∀ n, O.Same σ (O.removeBinding σ r n)) ∧ ∀ fs, O.Same σ (O.setSuspended σ r fs)

  /-- Letting go of values changes nothing: the store is the same one. -/
  forget_eq : ∀ {β : Type} (look : β → Val O.toSorts → List Ref → β × List Ref) been σ again roots, again.get = σ →
    (O.forget look been σ again roots).2 = σ := by intros; rfl

  -- ## The Unicode Character Database: its inverse mappings have every code point that a mapping takes elsewhere.

  mem_foldSources : ∀ c, O.unicode.fold c = c ∨ c ∈ O.unicode.foldSources (O.unicode.fold c)
  mem_upperSources : ∀ c d, O.unicode.upper c = [d] → d = c ∨ c ∈ O.unicode.upperSources d
  folded_iff : ∀ c, O.unicode.folded.contains c = true ↔ O.unicode.fold c ≠ c

/-! ## What follows for a single field -/

theorem find?_present {S : Sorts} (f : Name) (fs : List (Name × Val S))
    (h : (fs.map (·.1)).Nodup) : (find? f (present fs)).getD .absent = (find? f fs).getD .absent := by
  induction fs with
  | nil => rfl
  | cons p fs ih =>
    obtain ⟨g, w⟩ := p
    rw [List.map_cons, List.nodup_cons] at h
    simp only [present, find?]
    cases hw : w.isAbsent with
    | false => simp only [find?]; cases Nat.beq f g with | true => rfl | false => exact ih h.2
    | true =>
      simp only
      cases hf : Nat.beq f g with
      | false => exact ih h.2
      | true =>
        rw [Nat.beq_eq] at hf
        subst hf
        have none : ∀ (gs : List (Name × Val S)), f ∉ gs.map (·.1) → find? f gs = none := by
          intro gs hgs
          induction gs with
          | nil => rfl
          | cons q gs ih =>
            simp only [List.map_cons, List.mem_cons, not_or] at hgs
            simp only [find?]
            rw [show Nat.beq f q.1 = false by rw [← Bool.not_eq_true, Nat.beq_eq]; exact hgs.1]
            exact ih hgs.2
        rw [ih h.2, none fs h.1]
        cases w <;> first | rfl | cases hw

theorem find?_setIn {S : Sorts} (f g : Name) (v : Val S) (fs : List (Name × Val S)) :
    (find? f (setIn g v fs)).getD .absent = if f = g then v else (find? f fs).getD .absent := by
  have hfg : Nat.beq f g = decide (f = g) := by
    rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]
  unfold setIn
  cases hv : v.isAbsent with
  | true =>
    have hv : v = .absent := by cases v <;> first | rfl | cases hv
    subst hv
    simp only
    induction fs with
    | nil => simp [without, find?]
    | cons p fs ih =>
      obtain ⟨j, w⟩ := p
      simp only [without]
      cases hj : Nat.beq g j with
      | true =>
        rw [Nat.beq_eq] at hj
        subst hj
        simp only [ih, find?, hfg]
        by_cases h : f = g <;> simp [h]
      | false =>
        simp only [find?]
        cases hf : Nat.beq f j with
        | false => exact ih
        | true =>
          rw [Nat.beq_eq] at hf
          subst hf
          rw [← Bool.not_eq_true, Nat.beq_eq] at hj
          rw [ite_eq_right (fun h => hj h.symm)]
  | false =>
    simp only
    induction fs with
    | nil => simp only [withField, find?, hfg]; by_cases h : f = g <;> simp [h]
    | cons p fs ih =>
      obtain ⟨j, w⟩ := p
      simp only [withField]
      cases hj : Nat.beq g j with
      | true =>
        rw [Nat.beq_eq] at hj
        subst hj
        simp only [find?, hfg]
        by_cases h : f = g <;> simp [h]
      | false =>
        simp only [find?]
        cases hf : Nat.beq f j with
        | false => exact ih
        | true =>
          rw [Nat.beq_eq] at hf
          subst hf
          rw [← Bool.not_eq_true, Nat.beq_eq] at hj
          rw [ite_eq_right (fun h => hj h.symm)]

/-- Numbers, BigInts and Strings are all the same here: this is about names. -/
def onlyNames : Sorts := ⟨Unit, Unit, Unit⟩

/-- spec 011 FR3: setting a field again keeps its place, a new one comes last, and one that is set to no value is gone:
after « a, b, c », `b` set again and `a` taken out and set again, the order is « b, c, a ». -/
example :
    let fs : List (Name × Val onlyNames) := [(1, .null), (2, .null), (3, .null)]
    (setIn 1 .undefined (setIn 1 .absent (setIn 2 .undefined fs))).map (·.1) = [2, 3, 1] ∧
    (setIn 1 .absent fs).map (·.1) = [2, 3] ∧ (present [(1, .absent), (2, (.null : Val onlyNames))]).map (·.1) = [2] := by
  decide

namespace Laws
variable {O : Ops} (h : Laws O)
include h

/-- A new Record has the fields it was created with. -/
theorem field_alloc (σ : O.Store) (k f : Name) (fs : List (Name × Val O.toSorts))
    (hfs : (fs.map (·.1)).Nodup) :
    O.field (O.alloc σ k fs).2 (O.alloc σ k fs).1 f = (find? f fs).getD .absent := by
  rw [h.fields_eq]
  have := congrArg Contents.fields (h.alloc_contents σ k fs (O.alloc σ k fs).1)
  simp only [↓reduceIte] at this
  rw [show O.fields (O.alloc σ k fs).2 (O.alloc σ k fs).1 = present fs from this, find?_present f fs hfs]

/-- A field that was set has the value it was set to, and the others have the values they had. -/
theorem field_setField (σ : O.Store) (r : Ref) (f f' : Name) (v : Val O.toSorts)
    (hk : O.kind σ r ≠ none) : O.field (O.setField σ r f v) r f' = if f' = f then v else O.field σ r f' := by
  rw [h.fields_eq, h.fields_eq]
  have := congrArg Contents.fields (h.setField_eq σ r f v hk r)
  simp only [↓reduceIte] at this
  rw [show O.fields (O.setField σ r f v) r = setIn f v (O.fields σ r) from this, find?_setIn]

end Laws

/-- A model: carriers and operations that satisfy the laws. -/
structure Model extends Ops where
  laws : Laws toOps

/-- The values of a model. -/
abbrev Value (M : Model) := Val M.toSorts

end Ecma
