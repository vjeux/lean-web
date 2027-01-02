import Fonts.Gen.Store
import Fonts.Outline
import Fonts.Sfnt

/-!
# Regions of the variation space

A variable font has deltas: what a value changes by at one place of the space of its axes. How much of a delta an instance gets is a
scalar from 0 to 1, by where the instance is in the region of the delta (`otvaroverview#algorithm-for-interpolation-of-instance-values`).

Coordinates are normalized: the default of an axis is 0, its ends are -1 and 1. They count in 1/16384.
-/

namespace Fonts

namespace RegionAxisCoordinates

/-- The region on one axis that only its peak describes: from the default to the peak (`otvaroverview#variation-data`).
[`otvaroverview#algorithm-for-interpolation-of-instance-values/13-15`] -/
def ofPeak (peak : Int) : RegionAxisCoordinates := ⟨min peak 0, peak, max peak 0⟩

/-- What one axis gives to the scalar of a region, for an instance at a coordinate: the variable `AS` of the standard's
algorithm.
[`otvarcommonformats#variation-regions/13-16,19,21`, `otvaroverview#algorithm-for-interpolation-of-instance-values/8,9,11,12,16,18,19,25,30,32`,
`otvaroverview#variation-data/11-14,21,24,29,39,40,42-45,48-50,61,62,65-67,69,71,83-85`] -/
def scalar (r : RegionAxisCoordinates) (instanceCoord : Int) : Rat :=
  if r.startCoord > r.peakCoord ∨ r.peakCoord > r.endCoord then 1
  else if r.startCoord < 0 ∧ r.endCoord > 0 ∧ r.peakCoord ≠ 0 then 1
  else if r.peakCoord = 0 then 1
  else if instanceCoord < r.startCoord ∨ instanceCoord > r.endCoord then 0
  else if instanceCoord = r.peakCoord then 1
  else if instanceCoord < r.peakCoord then
    ((instanceCoord - r.startCoord : Int) : Rat) / (r.peakCoord - r.startCoord : Int)
  else
    ((r.endCoord - instanceCoord : Int) : Rat) / (r.endCoord - r.peakCoord : Int)

end RegionAxisCoordinates

/-- The scalar of a region: the product of what each axis gives. An axis without a coordinate is at its default.
[`otvarcommonformats#variation-regions/20,22`, `otvaroverview#algorithm-for-interpolation-of-instance-values/3,10,26,34-37`, `otvaroverview#terminology/62`,
`otvaroverview#variation-data/28,52,53,56,57,63,64`] -/
def regionScalar : List RegionAxisCoordinates → List Int → Rat
  | [], _ => 1
  | r :: region, instance_ => r.scalar (instance_.headD 0) * regionScalar region instance_.tail

/-- The scalars of the axes make one by multiplication. -/
def IsProduct (scalar : List RegionAxisCoordinates → List Int → Rat) : Prop :=
  (∀ c, scalar [] c = 1) ∧ ∀ r region c, scalar (r :: region) c = r.scalar (c.headD 0) * scalar region c.tail

/-- spec 064 FR3: the scalar of a region is the product of those of its axes. -/
theorem regionScalar_isProduct : IsProduct regionScalar := ⟨fun _ => rfl, fun _ _ _ => rfl⟩

/-- The smallest scalar of an axis in place of the product: it is between 0 and 1, too, and right at the default and at the peaks. -/
def smallestScalar : List RegionAxisCoordinates → List Int → Rat
  | [], _ => 1
  | r :: region, c => min (r.scalar (c.headD 0)) (smallestScalar region c.tail)

/-- spec 064 FR3: `regionScalar_isProduct` refuses the smallest scalar (spec 005 FR13). -/
theorem smallestScalar_is_wrong : ¬ IsProduct smallestScalar :=
  fun h => absurd (h.2 ⟨0, 2, 2⟩ [⟨0, 2, 2⟩] [1, 1]) (by decide +kernel)

/-- What the deltas of a region count at an instance. The default instance has the default values and no deltas, also where a region has
its peak at the default on every axis, and is everywhere by the algorithm alone. -/
def deltaScalar (region : List RegionAxisCoordinates) (instance_ : List Int) : Rat :=
  if instance_.all (· = 0) then 0 else regionScalar region instance_

/-- At the default the deltas of a region do not count. -/
theorem deltaScalar_default (region : List RegionAxisCoordinates) {c : List Int} (h : c.all (· = 0) = true) :
    deltaScalar region c = 0 := by
  unfold deltaScalar
  rw [h]
  rfl

/-- What each axis gives to the scalar of a region. -/
def regionFactors : List RegionAxisCoordinates → List Int → List Rat
  | [], _ => []
  | r :: region, instance_ => r.scalar (instance_.headD 0) :: regionFactors region instance_.tail

/-- What the deltas of a region count at an instance, unless that is a number that is too long: a font can have thousands of axes, and
each of them gives a factor. -/
def readScalar (region : List RegionAxisCoordinates) (instance_ : List Int) (mostBits : Nat := mostBits) : Read Rat :=
  let factors := regionFactors region instance_
  if instance_.all (· = 0) ∨ (0 : Rat) ∈ factors then .ok 0
  else if (factors.map fun x => x.num.natAbs.log2 + x.den.log2).sum ≤ mostBits then .ok (regionScalar region instance_)
  else tooLong

theorem regionScalar_of_factor {region : List RegionAxisCoordinates} {c : List Int} (h : (0 : Rat) ∈ regionFactors region c) :
    regionScalar region c = 0 := by
  induction region generalizing c with
  | nil => cases h
  | cons r region ih =>
    unfold regionScalar
    rcases List.mem_cons.mp h with h | h
    · rw [← h, Rat.zero_mul]
    · rw [ih h, Rat.mul_zero]

/-- What is computed for a region, when it is computed: what its deltas count. A limit can stop it, and nothing else. -/
def ComputesScalar (read : List RegionAxisCoordinates → List Int → Nat → Read Rat) : Prop :=
  ∀ region c most, read region c most = .ok (deltaScalar region c) ∨ read region c most = tooLong

/-- spec 064 FR3, FR10: the scalar that is computed is the one that the theorems are about, or a limit is reached. -/
theorem readScalar_computes : ComputesScalar fun region c most => readScalar region c most := by
  intro region c most
  dsimp only
  unfold readScalar deltaScalar
  dsimp only
  by_cases hc : c.all (· = 0) = true
  · rw [ite_eq_left (.inl hc), ite_eq_left hc]; exact .inl rfl
  · by_cases hz : (0 : Rat) ∈ regionFactors region c
    · rw [ite_eq_left (.inr hz), ite_eq_right hc, regionScalar_of_factor hz]; exact .inl rfl
    · rw [ite_eq_right (not_or.mpr ⟨hc, hz⟩), ite_eq_right hc]
      split
      · exact .inl rfl
      · exact .inr rfl

/-- spec 064 FR3: `readScalar_computes` refuses the algorithm for scalars alone, which has no exception for the default (spec 005
FR13): a region with its peak there counts everywhere by it. -/
theorem unguarded_scalar_is_wrong : ¬ ComputesScalar fun region c _ => .ok (regionScalar region c) := by
  intro h
  rcases h [⟨0, 0, 0⟩] [0] 0 with h | h
  · exact absurd (Except.ok.inj h) (by decide +kernel)
  · cases h

theorem readScalar_eq {region : List RegionAxisCoordinates} {c : List Int} {most : Nat} {s : Rat}
    (h : readScalar region c most = .ok s) : s = deltaScalar region c := by
  unfold readScalar at h
  dsimp only at h
  unfold deltaScalar
  split at h
  next hz =>
    cases h
    split
    next => rfl
    next hc => rw [regionScalar_of_factor (hz.resolve_left hc)]
  next hz =>
    split at h
    next =>
      cases h
      rw [ite_eq_right fun hc => hz (.inl hc)]
    next => cases h

theorem readScalar_default {region : List RegionAxisCoordinates} {c : List Int} {most : Nat} {s : Rat}
    (h : c.all (· = 0) = true) (hs : readScalar region c most = .ok s) : s = 0 := by
  rw [readScalar_eq hs, deltaScalar_default region h]

/-! ## The scalar is a part of the whole -/

/-- What the text asks of a region on an axis: its start, its peak and its end are in this order
(`otvaroverview#algorithm-for-interpolation-of-instance-values/17`), and it does not reach over 0 unless the peak is there. -/
def RegionAxisCoordinates.IsOrdered (r : RegionAxisCoordinates) : Prop :=
  r.startCoord ≤ r.peakCoord ∧ r.peakCoord ≤ r.endCoord ∧ (r.peakCoord ≠ 0 → 0 ≤ r.startCoord ∨ r.endCoord ≤ 0)

/-- A quotient of two integers, the first between 0 and the second, is between 0 and 1. -/
theorem ratio_mem {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ b) :
    0 ≤ (a : Rat) / (b : Rat) ∧ (a : Rat) / (b : Rat) ≤ 1 := by
  have hb' : (0 : Rat) < b := by exact_mod_cast hb
  have ha' : (0 : Rat) ≤ a := by exact_mod_cast ha
  have hab' : (a : Rat) ≤ b := by exact_mod_cast hab
  constructor
  · rw [Rat.div_def]
    exact Rat.mul_nonneg ha' (Rat.le_of_lt (Rat.inv_pos.mpr hb'))
  · refine Rat.le_of_mul_le_mul_right ?_ hb'
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hb'), Rat.one_mul]
    exact hab'

/-- spec 064 FR3: what an axis gives is between 0 and 1. -/
theorem RegionAxisCoordinates.scalar_mem (r : RegionAxisCoordinates) (c : Int) : 0 ≤ r.scalar c ∧ r.scalar c ≤ 1 := by
  unfold RegionAxisCoordinates.scalar
  repeat' split
  all_goals first
    | exact ratio_mem (by omega) (by omega) (by omega)
    | constructor <;> decide

/-- A part of the whole, for every region and every instance. -/
def IsPart (scalar : List RegionAxisCoordinates → List Int → Rat) : Prop :=
  ∀ region c, 0 ≤ scalar region c ∧ scalar region c ≤ 1

/-- spec 064 FR3: the scalar of a region is between 0 and 1. -/
theorem regionScalar_mem : IsPart regionScalar := by
  intro region c
  induction region generalizing c with
  | nil => simp only [regionScalar]; constructor <;> decide
  | cons r region ih =>
    simp only [regionScalar]
    have h₁ := r.scalar_mem (c.headD 0)
    have h₂ := ih c.tail
    refine ⟨Rat.mul_nonneg h₁.1 h₂.1, ?_⟩
    calc r.scalar (c.headD 0) * regionScalar region c.tail
        ≤ 1 * regionScalar region c.tail := Rat.mul_le_mul_of_nonneg_right h₁.2 h₂.1
      _ = regionScalar region c.tail := Rat.one_mul _
      _ ≤ 1 := h₂.2

/-! ## The scalar with 16 bits behind the point

FreeType and skrifa multiply by what one axis after the other gives, and have a number of 16 bits behind the point after each. What they add up with it is exact. -/

/-- The nearest number with 16 bits behind the point, of two the one that is farther from 0. -/
def nearest16 (x : Rat) : Rat := if x < 0 then -((-x * 0x10000 + 1 / 2).floor : Rat) / 0x10000 else ((x * 0x10000 + 1 / 2).floor : Rat) / 0x10000

def scalarOf16Bits (region : List RegionAxisCoordinates) (instance_ : List Int) : Rat :=
  (regionFactors region instance_).foldl (fun all factor => nearest16 (all * factor)) 1

/-- The scalar of whoever is asked for. -/
def Rounding.readScalar (r : Rounding) (region : List RegionAxisCoordinates) (instance_ : List Int) (mostBits : Nat := mostBits) : Read Rat := match r with
  | .exact => Fonts.readScalar region instance_ mostBits
  | .freeType | .skrifa => .ok (if instance_.all (· = 0) then 0 else scalarOf16Bits region instance_)

theorem Rounding.readScalar_default (r : Rounding) {region : List RegionAxisCoordinates} {c : List Int} {most : Nat} {s : Rat}
    (h : c.all (· = 0) = true) (hs : r.readScalar region c most = .ok s) : s = 0 := by
  cases r with
  | exact => exact Fonts.readScalar_default h hs
  | freeType | skrifa => simp only [Rounding.readScalar, h, ite_true, Except.ok.injEq] at hs; exact hs.symm

theorem nearest16_near (x : Rat) : x - 1 / 0x20000 ≤ nearest16 x ∧ nearest16 x ≤ x + 1 / 0x20000 := by
  have all (y : Rat) : y - 1 / 0x20000 ≤ ((y * 0x10000 + 1 / 2).floor : Rat) / 0x10000 ∧ ((y * 0x10000 + 1 / 2).floor : Rat) / 0x10000 ≤ y + 1 / 0x20000 := by
    have low := Rat.floor_le (y * 0x10000 + 1 / 2)
    have high := Rat.lt_floor (x := y * 0x10000 + 1 / 2)
    generalize ((y * 0x10000 + 1 / 2).floor : Rat) = n at low high ⊢
    grind
  have above := all x
  have below := all (-x)
  unfold nearest16
  split <;> grind

/-- spec 064 FR3: the scalar of these engines is as near to the exact one as half a step for each axis, so that a delta of 1,000 units in a region on two axes is a 65th of a unit away at most. -/
theorem scalarOf16Bits_near (region : List RegionAxisCoordinates) (instance_ : List Int) :
    regionScalar region instance_ - region.length / 0x20000 ≤ scalarOf16Bits region instance_ ∧
      scalarOf16Bits region instance_ ≤ regionScalar region instance_ + region.length / 0x20000 := by
  have all (region : List RegionAxisCoordinates) : ∀ (c : List Int) (a p e : Rat), p - e ≤ a → a ≤ p + e → 0 ≤ e →
      p * regionScalar region c - (e + region.length / 0x20000) ≤ (regionFactors region c).foldl (fun all factor => nearest16 (all * factor)) a ∧
        (regionFactors region c).foldl (fun all factor => nearest16 (all * factor)) a ≤ p * regionScalar region c + (e + region.length / 0x20000) := by
    induction region with
    | nil => intro c a p e low high _; simp only [regionFactors, regionScalar, List.foldl_nil, List.length_nil]; grind
    | cons r region own =>
      intro c a p e low high he
      have ⟨least, most⟩ := r.scalar_mem (c.headD 0)
      simp only [regionFactors, regionScalar, List.foldl_cons, List.length_cons]
      generalize r.scalar (c.headD 0) = f at least most ⊢
      have ⟨near, far⟩ := nearest16_near (a * f)
      have one := Rat.mul_le_mul_of_nonneg_right low least
      have two := Rat.mul_le_mul_of_nonneg_right high least
      have three := Rat.mul_le_mul_of_nonneg_left most he
      have rest := own c.tail (nearest16 (a * f)) (p * f) (e + 1 / 0x20000) (by grind) (by grind) (by grind)
      rw [Rat.mul_assoc] at rest
      push_cast
      grind
  have := all region instance_ 1 1 0 (by grind) (by grind) (by grind)
  unfold scalarOf16Bits
  grind

theorem RegionAxisCoordinates.ofPeak_isOrdered (p : Int) : (RegionAxisCoordinates.ofPeak p).IsOrdered := by
  unfold RegionAxisCoordinates.IsOrdered RegionAxisCoordinates.ofPeak
  dsimp only
  omega

/-- At the default, an axis gives nothing to a region that is in order and has its peak elsewhere. -/
theorem RegionAxisCoordinates.scalar_default {r : RegionAxisCoordinates} (h : r.IsOrdered) (hp : r.peakCoord ≠ 0) :
    r.scalar 0 = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have h₃ := h₃ hp
  unfold RegionAxisCoordinates.scalar
  repeat' split
  all_goals first
    | omega
    | rfl
    | (rw [show 0 - r.startCoord = 0 by omega]; simp [Rat.div_def])
    | (rw [show r.endCoord - 0 = 0 by omega]; simp [Rat.div_def])

/-- Nothing at the default, with a 0 for each axis or without coordinates, for a region that is in order and has its peak
elsewhere. -/
def IsNothingAtDefault (scalar : List RegionAxisCoordinates → List Int → Rat) : Prop :=
  ∀ region, (∀ r ∈ region, r.IsOrdered) → (∃ r ∈ region, r.peakCoord ≠ 0) → ∀ c, (∀ x ∈ c, x = 0) → scalar region c = 0

/-- spec 064 FR3: the default instance gets nothing of a region that is in order and has its peak elsewhere. -/
theorem regionScalar_default : IsNothingAtDefault regionScalar := by
  intro region ordered peak c hc
  induction region generalizing c with
  | nil => simp at peak
  | cons r region ih =>
    have head : c.headD 0 = 0 := by cases c with
      | nil => rfl
      | cons x c => exact hc x List.mem_cons_self
    have tail : ∀ x ∈ c.tail, x = 0 := fun x hx => hc x (List.mem_of_mem_tail hx)
    simp only [regionScalar, head]
    by_cases hp : r.peakCoord = 0
    · have rest : ∃ q ∈ region, q.peakCoord ≠ 0 := by
        obtain ⟨q, hq, hne⟩ := peak
        rcases List.mem_cons.mp hq with rfl | hq
        · exact absurd hp hne
        · exact ⟨q, hq, hne⟩
      rw [ih (fun q hq => ordered q (List.mem_cons_of_mem _ hq)) rest _ tail, Rat.mul_zero]
    · rw [RegionAxisCoordinates.scalar_default (ordered r List.mem_cons_self) hp, Rat.zero_mul]

/-! ## The scalar is what the text says

A scalar that is always 0 would do for the two theorems above. This is what it has to be. -/

/-- What the algorithm says of an axis: it is ignored when the region is not in order there, or when its peak is at the default. All
others give everything at the peak, nothing outside, and a straight line from each end to the peak. -/
structure IsInterpolation (scalar : RegionAxisCoordinates → Int → Rat) : Prop where
  ignored : ∀ r c, ¬ r.IsOrdered → scalar r c = 1
  everywhere : ∀ r c, r.IsOrdered → r.peakCoord = 0 → scalar r c = 1
  peak : ∀ r, r.IsOrdered → r.peakCoord ≠ 0 → scalar r r.peakCoord = 1
  outside : ∀ r c, r.IsOrdered → r.peakCoord ≠ 0 → c < r.startCoord ∨ r.endCoord < c → scalar r c = 0
  rising : ∀ r c, r.IsOrdered → r.peakCoord ≠ 0 → r.startCoord ≤ c → c < r.peakCoord →
    scalar r c = ((c - r.startCoord : Int) : Rat) / (r.peakCoord - r.startCoord : Int)
  falling : ∀ r c, r.IsOrdered → r.peakCoord ≠ 0 → r.peakCoord < c → c ≤ r.endCoord →
    scalar r c = ((r.endCoord - c : Int) : Rat) / (r.endCoord - r.peakCoord : Int)

/-- spec 064 FR3: the scalar of an axis is what the algorithm says. -/
theorem RegionAxisCoordinates.scalar_isInterpolation : IsInterpolation RegionAxisCoordinates.scalar where
  ignored r c h := by
    unfold RegionAxisCoordinates.IsOrdered at h
    unfold RegionAxisCoordinates.scalar
    repeat' split
    all_goals first | rfl | omega
  everywhere r c h hp := by
    obtain ⟨h₁, h₂, _⟩ := h
    unfold RegionAxisCoordinates.scalar
    repeat' split
    all_goals first | rfl | omega
  peak r h hp := by
    obtain ⟨h₁, h₂, h₃⟩ := h
    unfold RegionAxisCoordinates.scalar
    repeat' split
    all_goals first | rfl | omega
  outside r c h hp hc := by
    obtain ⟨h₁, h₂, h₃⟩ := h
    have h₃ := h₃ hp
    unfold RegionAxisCoordinates.scalar
    repeat' split
    all_goals first | rfl | omega
  rising r c h hp hs hc := by
    obtain ⟨h₁, h₂, h₃⟩ := h
    have h₃ := h₃ hp
    unfold RegionAxisCoordinates.scalar
    repeat' split
    all_goals first | rfl | omega
  falling r c h hp hs hc := by
    obtain ⟨h₁, h₂, h₃⟩ := h
    have h₃ := h₃ hp
    unfold RegionAxisCoordinates.scalar
    repeat' split
    all_goals first | rfl | omega

/-- spec 064 FR3: nothing else is: the algorithm leaves no choice, for any region and any coordinate. -/
theorem IsInterpolation.unique {f g : RegionAxisCoordinates → Int → Rat} (hf : IsInterpolation f) (hg : IsInterpolation g) :
    f = g := by
  funext r c
  by_cases h : r.IsOrdered
  · by_cases hp : r.peakCoord = 0
    · rw [hf.everywhere r c h hp, hg.everywhere r c h hp]
    by_cases ho : c < r.startCoord ∨ r.endCoord < c
    · rw [hf.outside r c h hp ho, hg.outside r c h hp ho]
    by_cases hc : c = r.peakCoord
    · rw [hc, hf.peak r h hp, hg.peak r h hp]
    by_cases hl : c < r.peakCoord
    · rw [hf.rising r c h hp (by omega) hl, hg.rising r c h hp (by omega) hl]
    · rw [hf.falling r c h hp (by omega) (by omega), hg.falling r c h hp (by omega) (by omega)]
  · rw [hf.ignored r c h, hg.ignored r c h]

/-- All of a region that is in order at the peaks of its axes. -/
def IsWholeAtPeaks (scalar : List RegionAxisCoordinates → List Int → Rat) : Prop :=
  ∀ region, (∀ r ∈ region, r.IsOrdered) → scalar region (region.map (·.peakCoord)) = 1

/-- spec 064 FR3: at the peaks of its axes an instance gets all of a region that is in order. -/
theorem regionScalar_peaks : IsWholeAtPeaks regionScalar := by
  intro region ordered
  induction region with
  | nil => rfl
  | cons r region ih =>
    simp only [regionScalar, List.map_cons, List.headD_cons, List.tail_cons]
    rw [ih fun q hq => ordered q (List.mem_cons_of_mem _ hq), Rat.mul_one]
    have h := ordered r List.mem_cons_self
    by_cases hp : r.peakCoord = 0
    · exact RegionAxisCoordinates.scalar_isInterpolation.everywhere r _ h hp
    · exact RegionAxisCoordinates.scalar_isInterpolation.peak r h hp

/-- The three statements about whole regions hold of the smallest scalar in place of the product, too: what is between 0 and 1, and right
at the default and at the peaks, can still be wrong between them. `regionScalar_isProduct` is what leaves no choice. -/
theorem smallestScalar_passes : IsPart smallestScalar ∧ IsNothingAtDefault smallestScalar ∧ IsWholeAtPeaks smallestScalar := by
  have part : IsPart smallestScalar := by
    intro region c
    induction region generalizing c with
    | nil => unfold smallestScalar; decide
    | cons r region ih =>
      unfold smallestScalar
      have h₁ := r.scalar_mem (c.headD 0)
      have h₂ := ih c.tail
      grind
  refine ⟨part, ?_, ?_⟩
  · intro region ordered peak c hc
    induction region generalizing c with
    | nil => simp at peak
    | cons r region ih =>
      have head : c.headD 0 = 0 := by cases c with
        | nil => rfl
        | cons x c => exact hc x List.mem_cons_self
      have tail : ∀ x ∈ c.tail, x = 0 := fun x hx => hc x (List.mem_of_mem_tail hx)
      have h₁ := r.scalar_mem 0
      have h₂ := part region c.tail
      unfold smallestScalar
      rw [head]
      by_cases hp : r.peakCoord = 0
      · obtain ⟨q, hq, hne⟩ := peak
        have hq : q ∈ region := by
          rcases List.mem_cons.mp hq with rfl | hq
          · exact absurd hp hne
          · exact hq
        have := ih (fun q hq => ordered q (List.mem_cons_of_mem _ hq)) ⟨q, hq, hne⟩ _ tail
        grind
      · have := RegionAxisCoordinates.scalar_default (ordered r List.mem_cons_self) hp
        grind
  · intro region ordered
    induction region with
    | nil => rfl
    | cons r region ih =>
      have := ih fun q hq => ordered q (List.mem_cons_of_mem _ hq)
      have h := ordered r List.mem_cons_self
      have : r.scalar r.peakCoord = 1 := by
        by_cases hp : r.peakCoord = 0
        · exact RegionAxisCoordinates.scalar_isInterpolation.everywhere r _ h hp
        · exact RegionAxisCoordinates.scalar_isInterpolation.peak r h hp
      simp only [smallestScalar, List.map_cons, List.headD_cons, List.tail_cons]
      grind

/-! ### Scalars that are wrong

Each of the statements refuses one (spec 005 FR13). -/

/-- The algorithm without the test for what is outside of a region. -/
def uncutScalar : List RegionAxisCoordinates → List Int → Rat
  | [], _ => 1
  | r :: region, instance_ =>
    let c := instance_.headD 0
    (if c ≤ r.peakCoord then ((c - r.startCoord : Int) : Rat) / (r.peakCoord - r.startCoord : Int)
      else ((r.endCoord - c : Int) : Rat) / (r.endCoord - r.peakCoord : Int)) * uncutScalar region instance_.tail

/-- spec 064 FR3: `regionScalar_mem` refuses a scalar that goes on outside of the region. -/
theorem uncutScalar_is_wrong : ¬ IsPart uncutScalar := fun h => absurd (h [⟨0, 1, 2⟩] [-1]) (by decide +kernel)

/-- spec 064 FR3: `regionScalar_default` refuses a scalar that is always 1. -/
theorem full_scalar_is_wrong : ¬ IsNothingAtDefault fun _ _ => 1 :=
  fun h => absurd (h [.ofPeak 1] (by simp [RegionAxisCoordinates.ofPeak_isOrdered]) ⟨.ofPeak 1, by simp, by decide⟩ [] nofun)
    (by decide)

/-- spec 064 FR3: `IsInterpolation` refuses a scalar that is always 0, which the two theorems before it do not. -/
theorem empty_scalar_is_wrong : ¬ IsInterpolation fun _ _ => 0 :=
  fun h => absurd (h.peak (.ofPeak 1) (RegionAxisCoordinates.ofPeak_isOrdered 1) (by decide)) (by decide)

/-- spec 064 FR3: `regionScalar_peaks` refuses one for whole regions, too. -/
theorem empty_region_scalar_is_wrong : ¬ IsWholeAtPeaks fun _ _ => 0 := fun h => absurd (h [] nofun) (by decide)

end Fonts
