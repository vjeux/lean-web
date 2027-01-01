import Pdf.Graphics.Color

/-!
# Proofs for PDF color spaces (ISO 32000-2, Clause 8.6; spec 070 FR13, FR22)

Machine-checked domain invariants over `Pdf.ColorSpace`, `Pdf.Intent`, and
`Pdf.blackPointCompensation` (`Pdf/Graphics/Color.lean`):

1. `ColorSpace.ranges`, `ColorSpace.size`, `ColorSpace.nearest`, and `ColorSpace.initial`:
   exact component counts and range lists across all constructors, range ordering,
   `nearest` length/bounds/idempotence (including rounding for `indexed` spaces),
   `nearest` identity on in-range non-indexed colors, and `initial` length/bounds.
2. `ColorSpace.entryAt`: output length equals `base.size`, every component lies in the
   corresponding `base.ranges` interval, and boundary bytes `0`/`255` (and out-of-bounds
   reads) map to the range endpoints.
3. `ColorSpace.isInvisible` and `ColorSpace.resolved`: exact invisibility
   characterizations for `separation`, `deviceN`, and basic/device spaces; exact
   resolution behavior for `separation`, basic spaces, `indexed`, `pattern`, and
   `deviceN`; and termination into either a basic space or `pattern none` (hence
   idempotence of `resolved`).
4. `ColorSpace.labCurve`: agreement of both branches at `x = 6 / 29`, exact values at
   `4 / 29`, `6 / 29`, and `1`, exact non-negativity and positivity characterizations
   (`4 / 29 ≤ x` and `4 / 29 < x`), strict monotonicity, monotonicity, and injectivity.
5. `ColorSpace.ofChromaticities` and `ColorSpace.light?`: exact white-point recovery
   (the matrix rows weighted by `(r, g, b)` sum to `⟨xw / yw, 1, (1 - xw) / yw - 1⟩`
   when the determinant and chromaticity denominators are nonzero), exact chromaticity
   preservation for each primary column, `light? = .ok none` for device and special
   spaces, exact CIE `Lab`/`CalGray`/`CalRGB` evaluations, and the end-to-end
   `calRgb` + `ofChromaticities` white-point theorem.
6. `Intent.of` and `blackPointCompensation`: exact intent parsing and black-point
   compensation rules.
-/

namespace Pdf

namespace ColorSpace

/-! ### Private `Rat` and `Range` helper lemmas (stdlib only) -/

private theorem rat_lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) : a < c := by
  rw [Rat.lt_iff_le_and_ne] at hab hbc ⊢
  refine ⟨Rat.le_trans hab.1 hbc.1, fun heq => hab.2 ?_⟩
  exact Rat.le_antisymm hab.1 (heq ▸ hbc.1)

private theorem rat_sub_nonneg {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 : b + -b ≤ a + -b := Rat.add_le_add_right.mpr h
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1

private theorem rat_sub_pos {a b : Rat} (h : b < a) : 0 < a - b := by
  have h1 : b + -b < a + -b := Rat.add_lt_add_right.mpr h
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1

private theorem rat_sub_le_sub_right {a b c : Rat} (h : a ≤ b) : a - c ≤ b - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact Rat.add_le_add_right.mpr h

private theorem rat_sub_lt_sub_right {a b c : Rat} (h : a < b) : a - c < b - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact Rat.add_lt_add_right.mpr h

private theorem rat_lt_of_le_of_lt {a b c : Rat} (hab : a ≤ b) (hbc : b < c) : a < c := by
  rw [Rat.lt_iff_le_and_ne] at hbc ⊢
  refine ⟨Rat.le_trans hab hbc.1, fun heq => hbc.2 ?_⟩
  exact Rat.le_antisymm hbc.1 (heq ▸ hab)

private theorem rat_lt_of_lt_of_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c := by
  rw [Rat.lt_iff_le_and_ne] at hab ⊢
  refine ⟨Rat.le_trans hab.1 hbc, fun heq => hab.2 ?_⟩
  exact Rat.le_antisymm hab.1 (heq ▸ hbc)

private theorem rat_div_le_div_of_pos {a b c : Rat} (hab : a ≤ b) (hc : 0 < c) :
    a / c ≤ b / c := by
  have hcinv : 0 ≤ c⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hc)
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right hab hcinv

private theorem rat_mul_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h : 0 * b < a * b := Rat.mul_lt_mul_of_pos_right ha hb
  rwa [Rat.zero_mul] at h

private theorem rat_mul_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have h : 0 * b ≤ a * b := Rat.mul_le_mul_of_nonneg_right ha hb
  rwa [Rat.zero_mul] at h

private theorem rat_mul_le_mul_of_nonneg {a b c d : Rat}
    (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) : a * c ≤ b * d := by
  have h1 : a * c ≤ b * c := Rat.mul_le_mul_of_nonneg_right hab hc
  have h2 : b * c ≤ b * d := Rat.mul_le_mul_of_nonneg_left hcd (Rat.le_trans ha hab)
  exact Rat.le_trans h1 h2

private theorem rat_mul_lt_mul_of_pos {a b c d : Rat}
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d) : a * c < b * d := by
  have h1 : a * c < b * c := Rat.mul_lt_mul_of_pos_right hab hc
  have h2 : b * c < b * d := Rat.mul_lt_mul_of_pos_left hcd (rat_lt_trans ha hab)
  exact rat_lt_trans h1 h2

private theorem clip_of_mem {r : Range} {x : Rat} (hlo : r.1 ≤ x) (hhi : x ≤ r.2) :
    Range.clip r x = x := by
  have h1 : ¬ x < r.1 := Rat.not_lt.mpr hlo
  have h2 : ¬ r.2 < x := Rat.not_lt.mpr hhi
  simp [Range.clip, h1, h2]

private theorem clip_idempotent {r : Range} (hr : r.1 ≤ r.2) (x : Rat) :
    Range.clip r (Range.clip r x) = Range.clip r x := by
  have ⟨hlo, hhi⟩ := Function.Range.clip_isInside hr x
  exact clip_of_mem hlo hhi

private theorem clip_intCast_mem (lo hi k : Int) (h : lo ≤ hi) :
    ∃ m : Int, Range.clip ((lo : Rat), (hi : Rat)) (k : Rat) = (m : Rat) ∧ lo ≤ m ∧ m ≤ hi := by
  unfold Range.clip
  split
  · exact ⟨lo, rfl, Int.le_refl lo, h⟩
  · split
    · exact ⟨hi, rfl, h, Int.le_refl hi⟩
    · rename_i h1 h2
      have hlo : lo ≤ k := by
        have : (lo : Rat) ≤ (k : Rat) := Rat.not_lt.mp h1
        exact_mod_cast this
      have hhi : k ≤ hi := by
        have : (k : Rat) ≤ (hi : Rat) := Rat.not_lt.mp h2
        exact_mod_cast this
      exact ⟨k, rfl, hlo, hhi⟩

private theorem rat_floor_int_add_half (n : Int) : ((n : Rat) + 1 / 2).floor = n := by
  have hle : (n : Rat) ≤ (n : Rat) + 1 / 2 := by
    have h0 : (0 : Rat) ≤ 1 / 2 := by decide +kernel
    have h1 : (n : Rat) + 0 ≤ (n : Rat) + 1 / 2 := Rat.add_le_add_left.mpr h0
    rwa [Rat.add_zero] at h1
  have hlt : (n : Rat) + 1 / 2 < (n : Rat) + 1 := by
    have h0 : (1 / 2 : Rat) < 1 := by decide +kernel
    exact Rat.add_lt_add_left.mpr h0
  have hfloor_ge : n ≤ ((n : Rat) + 1 / 2).floor :=
    Rat.le_floor_iff.mpr hle
  have hfloor_lt : ((n : Rat) + 1 / 2).floor < n + 1 := by
    have hfl_le : (((n : Rat) + 1 / 2).floor : Rat) ≤ (n : Rat) + 1 / 2 := Rat.floor_le _
    have hcast : (((n : Rat) + 1 / 2).floor : Rat) < ((n + 1 : Int) : Rat) := by
      push_cast
      exact rat_lt_of_le_of_lt hfl_le hlt
    exact_mod_cast hcast
  omega

private theorem interpolate_mono_aux {d r : Range} (hd : d.1 < d.2) (hr : r.1 ≤ r.2)
    {x y : Rat} (hxy : x ≤ y) : Function.interpolate x d r ≤ Function.interpolate y d r := by
  have hne : d.1 ≠ d.2 := fun h => Rat.lt_irrefl (h ▸ hd)
  have hdenom : 0 < d.2 - d.1 := rat_sub_pos hd
  have hspan : 0 ≤ r.2 - r.1 := rat_sub_nonneg hr
  have hdiff : x - d.1 ≤ y - d.1 := rat_sub_le_sub_right hxy
  have hmul : (x - d.1) * (r.2 - r.1) ≤ (y - d.1) * (r.2 - r.1) :=
    Rat.mul_le_mul_of_nonneg_right hdiff hspan
  have hdiv : (x - d.1) * (r.2 - r.1) / (d.2 - d.1) ≤ (y - d.1) * (r.2 - r.1) / (d.2 - d.1) :=
    rat_div_le_div_of_pos hmul hdenom
  unfold Function.interpolate
  rw [ite_eq_right hne, ite_eq_right hne]
  exact Rat.add_le_add_left.mpr hdiv

private theorem interpolate_left_aux (d r : Range) : Function.interpolate d.1 d r = r.1 := by
  unfold Function.interpolate
  split
  · rfl
  · simp [Rat.sub_self, Rat.zero_mul, Rat.div_def, Rat.add_zero]

private theorem interpolate_right_aux {d r : Range} (hd : d.1 ≠ d.2) :
    Function.interpolate d.2 d r = r.2 := by
  have hsub : d.2 - d.1 ≠ 0 := by
    intro heq
    apply hd
    have := congrArg (· + d.1) heq
    rw [Rat.sub_add_cancel, Rat.zero_add] at this
    exact this.symm
  unfold Function.interpolate
  rw [ite_eq_right hd]
  rw [Rat.mul_comm (d.2 - d.1) (r.2 - r.1), Rat.mul_div_cancel hsub]
  rw [Rat.add_comm r.1 (r.2 - r.1), Rat.sub_add_cancel]

private theorem interpolate_mem_range_aux {d r : Range} {x : Rat}
    (hlo : d.1 ≤ x) (hhi : x ≤ d.2) (hd : d.1 < d.2) (hr : r.1 ≤ r.2) :
    r.1 ≤ Function.interpolate x d r ∧ Function.interpolate x d r ≤ r.2 := by
  have hne : d.1 ≠ d.2 := fun h => Rat.lt_irrefl (h ▸ hd)
  have h1 := interpolate_mono_aux hd hr hlo
  have h2 := interpolate_mono_aux hd hr hhi
  rw [interpolate_left_aux] at h1
  rw [interpolate_right_aux hne] at h2
  exact ⟨h1, h2⟩

private theorem power_one_one : Function.power 1 1 = .ok 1 := by
  have h1ne0 : (1 : Rat) ≠ 0 := by decide +kernel
  have hpow : (1 : Rat) ^ (1 : Int) = 1 := rfl
  have hkept : Function.kept 1 = .ok 1 := by
    unfold Function.kept
    simp
  simp [Function.power, h1ne0, hpow, hkept]

/-! ## 1. `ranges`, `size`, `nearest`, and `initial` (ISO 32000-2 §8.6.2–8.6.6; spec 070 FR13, FR22) -/

/-- spec 070 FR13, FR22: `size` is by definition the length of `ranges`. -/
theorem size_eq_ranges_length (space : ColorSpace) : space.size = space.ranges.length := rfl

theorem ranges_gray : ColorSpace.gray.ranges = [unit] := rfl
theorem ranges_rgb : ColorSpace.rgb.ranges = [unit, unit, unit] := rfl
theorem ranges_cmyk : ColorSpace.cmyk.ranges = [unit, unit, unit, unit] := rfl
theorem ranges_calGray (w b : Xyz) (g : Rat) : (calGray w b g).ranges = [unit] := rfl
theorem ranges_calRgb (w b : Xyz) (gs : Rat × Rat × Rat) (m : Xyz × Xyz × Xyz) :
    (calRgb w b gs m).ranges = [unit, unit, unit] := rfl
theorem ranges_lab (w b : Xyz) (a bb : Range) : (lab w b a bb).ranges = [(0, 100), a, bb] := rfl
theorem ranges_icc (p : ByteArray) (alt : ColorSpace) (rs : List Range) :
    (icc p alt rs).ranges = rs := rfl
theorem ranges_indexed (base : ColorSpace) (last : Nat) (t : ByteArray) :
    (indexed base last t).ranges = [(0, (last : Rat))] := rfl
theorem ranges_separation (name : String) (alt : ColorSpace) (tint : Function) :
    (separation name alt tint).ranges = [unit] := rfl
theorem ranges_deviceN (names : List String) (alt : ColorSpace) (tint : Function) (attrs : Dictionary) :
    (deviceN names alt tint attrs).ranges = names.map (fun _ => unit) := rfl
theorem ranges_pattern_none : (pattern none).ranges = [] := rfl
theorem ranges_pattern_some (u : ColorSpace) : (pattern (some u)).ranges = u.ranges := rfl

/-- spec 070 FR13, FR22: component counts for every color space family. -/
theorem size_gray : ColorSpace.gray.size = 1 := rfl
theorem size_rgb : ColorSpace.rgb.size = 3 := rfl
theorem size_cmyk : ColorSpace.cmyk.size = 4 := rfl
theorem size_calGray (w b : Xyz) (g : Rat) : (calGray w b g).size = 1 := rfl
theorem size_calRgb (w b : Xyz) (gs : Rat × Rat × Rat) (m : Xyz × Xyz × Xyz) :
    (calRgb w b gs m).size = 3 := rfl
theorem size_lab (w b : Xyz) (a bb : Range) : (lab w b a bb).size = 3 := rfl
theorem size_icc (p : ByteArray) (alt : ColorSpace) (rs : List Range) :
    (icc p alt rs).size = rs.length := rfl
theorem size_indexed (base : ColorSpace) (last : Nat) (t : ByteArray) :
    (indexed base last t).size = 1 := rfl
theorem size_separation (name : String) (alt : ColorSpace) (tint : Function) :
    (separation name alt tint).size = 1 := rfl
theorem size_deviceN (names : List String) (alt : ColorSpace) (tint : Function) (attrs : Dictionary) :
    (deviceN names alt tint attrs).size = names.length := by
  simp [size, ranges]
theorem size_pattern_none : (pattern none).size = 0 := rfl
theorem size_pattern_some (u : ColorSpace) : (pattern (some u)).size = u.size := rfl

/-- The unit range `[0, 1]` is ordered. -/
theorem unit_ordered : unit.1 ≤ unit.2 := by decide +kernel

/-- Well-formedness predicate: every range in `space.ranges` satisfies `r.1 ≤ r.2`. -/
def RangesOrdered (space : ColorSpace) : Prop :=
  ∀ r ∈ space.ranges, r.1 ≤ r.2

theorem rangesOrdered_gray : ColorSpace.gray.RangesOrdered := by
  intro r hr; simp [ranges] at hr; subst hr; exact unit_ordered

theorem rangesOrdered_rgb : ColorSpace.rgb.RangesOrdered := by
  intro r hr; simp [ranges] at hr; subst hr; exact unit_ordered

theorem rangesOrdered_cmyk : ColorSpace.cmyk.RangesOrdered := by
  intro r hr; simp [ranges] at hr; subst hr; exact unit_ordered

theorem rangesOrdered_calGray (w b : Xyz) (g : Rat) : (calGray w b g).RangesOrdered := by
  intro r hr; simp [ranges] at hr; subst hr; exact unit_ordered

theorem rangesOrdered_calRgb (w b : Xyz) (gs : Rat × Rat × Rat) (m : Xyz × Xyz × Xyz) :
    (calRgb w b gs m).RangesOrdered := by
  intro r hr; simp [ranges] at hr; subst hr; exact unit_ordered

theorem rangesOrdered_lab (w b : Xyz) {a bb : Range} (ha : a.1 ≤ a.2) (hb : bb.1 ≤ bb.2) :
    (lab w b a bb).RangesOrdered := by
  intro r hr
  simp [ranges] at hr
  rcases hr with rfl | rfl | rfl
  · decide +kernel
  · exact ha
  · exact hb

theorem rangesOrdered_indexed (base : ColorSpace) (last : Nat) (t : ByteArray) :
    (indexed base last t).RangesOrdered := by
  intro r hr
  simp [ranges] at hr
  subst hr
  dsimp only
  exact_mod_cast Nat.zero_le last

theorem rangesOrdered_separation (name : String) (alt : ColorSpace) (tint : Function) :
    (separation name alt tint).RangesOrdered := by
  intro r hr; simp [ranges] at hr; subst hr; exact unit_ordered

theorem rangesOrdered_deviceN (names : List String) (alt : ColorSpace) (tint : Function)
    (attrs : Dictionary) : (deviceN names alt tint attrs).RangesOrdered := by
  intro r hr
  simp [ranges] at hr
  rcases hr with ⟨_, rfl⟩
  exact unit_ordered

theorem rangesOrdered_pattern_none : (pattern none).RangesOrdered := by
  intro r hr; simp [ranges] at hr

theorem rangesOrdered_pattern_some {u : ColorSpace} (hu : u.RangesOrdered) :
    (pattern (some u)).RangesOrdered := hu

/-- spec 070 FR13, FR22: `nearest` returns `min space.size color.length` components. -/
theorem nearest_length (space : ColorSpace) (color : List Rat) :
    (space.nearest color).length = min space.size color.length := by
  unfold nearest size
  cases space <;> simp [List.length_zip]

/-- spec 070 FR13, FR22: when the input color has `space.size` components, so does `nearest`. -/
theorem nearest_length_eq (space : ColorSpace) {color : List Rat} (h : color.length = space.size) :
    (space.nearest color).length = space.size := by
  rw [nearest_length, h, Nat.min_self]

/-- Helper: clipping a zipped list of ordered ranges and values stays inside every range. -/
private theorem clip_zip_mem {rs : List Range} {cs : List Rat}
    (hord : ∀ r ∈ rs, r.1 ≤ r.2) (i : Nat)
    (hi : i < ((rs.zip cs).map fun (range, x) => range.clip x).length)
    (hr : i < rs.length) :
    rs[i].1 ≤ ((rs.zip cs).map fun (range, x) => range.clip x)[i] ∧
      ((rs.zip cs).map fun (range, x) => range.clip x)[i] ≤ rs[i].2 := by
  simp only [List.getElem_map, List.getElem_zip]
  exact Function.Range.clip_isInside (hord _ (List.getElem_mem hr)) _

/-- spec 070 FR13, FR22: every component produced by `nearest` lies within its range. -/
theorem nearest_mem_ranges {space : ColorSpace} (hord : space.RangesOrdered) (color : List Rat)
    (i : Nat) (hi : i < (space.nearest color).length) (hr : i < space.ranges.length) :
    space.ranges[i].1 ≤ (space.nearest color)[i] ∧
      (space.nearest color)[i] ≤ space.ranges[i].2 := by
  unfold nearest at hi ⊢
  exact clip_zip_mem hord i hi hr

/-- spec 070 FR13, FR22: `nearest` leaves an already in-range color unchanged for all
non-`indexed` spaces. -/
theorem nearest_eq_self_of_mem {space : ColorSpace} (hnot : ∀ b l t, space ≠ indexed b l t)
    {color : List Rat} (hlen : color.length = space.size)
    (hmem : ∀ i (hi : i < color.length) (hr : i < space.ranges.length),
      space.ranges[i].1 ≤ color[i] ∧ color[i] ≤ space.ranges[i].2) :
    space.nearest color = color := by
  have hlen' : space.ranges.length = color.length := hlen.symm
  cases space with
  | indexed b l t => exact absurd rfl (hnot b l t)
  | gray | rgb | cmyk | calGray _ _ _ | calRgb _ _ _ _ | lab _ _ _ _
  | icc _ _ _ | separation _ _ _ | deviceN _ _ _ _ | pattern _ =>
    unfold nearest
    apply List.ext_getElem
    · simp [List.length_zip, hlen']
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_zip]
      have ⟨hlo, hhi⟩ := hmem i h2 (hlen' ▸ h2)
      exact clip_of_mem hlo hhi

/-- spec 070 FR13, FR22: for an `indexed` space, `nearest` always yields integer casts
in `[0, last]`. -/
theorem nearest_indexed_int (base : ColorSpace) (last : Nat) (table : ByteArray)
    (color : List Rat) :
    match (indexed base last table).nearest color with
    | [] => color = []
    | [x] => ∃ m : Int, x = (m : Rat) ∧ 0 ≤ m ∧ m ≤ last
    | _ :: _ :: _ => False := by
  cases color with
  | nil => simp [nearest, ranges]
  | cons a rest =>
    simp only [nearest, ranges, List.map_cons, List.zip_cons_cons, List.zip_nil_left,
      List.map_nil]
    have ⟨m, hm, hlo, hhi⟩ :=
      clip_intCast_mem 0 (last : Int) ((a + 1 / 2).floor) (by omega)
    have hm' : Range.clip ((0 : Rat), (last : Rat)) ((a + 1 / 2).floor : Rat) = (m : Rat) := by
      simpa only [Rat.intCast_zero, Rat.intCast_natCast] using hm
    exact ⟨m, hm', hlo, hhi⟩

private theorem clip_zip_idempotent {rs : List Range} (hord : ∀ r ∈ rs, r.1 ≤ r.2) (cs : List Rat) :
    (rs.zip ((rs.zip cs).map fun (range, x) => Range.clip range x)).map (fun (range, x) => Range.clip range x) =
      (rs.zip cs).map fun (range, x) => Range.clip range x := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_zip]
    exact (Nat.min_assoc _ _ _).symm.trans (by rw [Nat.min_self])
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_zip]
    have hr : i < rs.length := by
      simp only [List.length_map, List.length_zip] at h2
      omega
    exact clip_idempotent (hord _ (List.getElem_mem hr)) _

/-- spec 070 FR13, FR22: `nearest` is idempotent for every color space whose ranges are
ordered (including `indexed`, where clipping to `[0, last]` preserves integrality so
re-rounding is the identity). -/
theorem nearest_idempotent {space : ColorSpace} (hord : space.RangesOrdered) (color : List Rat) :
    space.nearest (space.nearest color) = space.nearest color := by
  cases space with
  | indexed base last table =>
    cases color with
    | nil => simp [nearest, ranges]
    | cons a rest =>
      simp only [nearest, ranges, List.map_cons, List.zip_cons_cons, List.zip_nil_left,
        List.map_nil]
      have ⟨m, hm, hlo, hhi⟩ :=
        clip_intCast_mem 0 (last : Int) ((a + 1 / 2).floor) (by omega)
      have hm' : Range.clip ((0 : Rat), (last : Rat)) ((a + 1 / 2).floor : Rat) = (m : Rat) := by
        simpa only [Rat.intCast_zero, Rat.intCast_natCast] using hm
      rw [hm']
      rw [rat_floor_int_add_half m]
      have hlo' : (0 : Rat) ≤ (m : Rat) := by exact_mod_cast hlo
      have hhi' : (m : Rat) ≤ (last : Rat) := by exact_mod_cast hhi
      exact congrArg (fun x => [x]) (clip_of_mem (r := (0, (last : Rat))) hlo' hhi')
  | gray | rgb | cmyk | calGray _ _ _ | calRgb _ _ _ _ | lab _ _ _ _
  | icc _ _ _ | separation _ _ _ | deviceN _ _ _ _ | pattern _ =>
    exact clip_zip_idempotent hord color

theorem initial_gray : ColorSpace.gray.initial = [0] := by decide +kernel
theorem initial_rgb : ColorSpace.rgb.initial = [0, 0, 0] := by decide +kernel
theorem initial_cmyk : ColorSpace.cmyk.initial = [0, 0, 0, 1] := rfl
theorem initial_pattern (u : Option ColorSpace) : (pattern u).initial = [] := rfl
theorem initial_separation (name : String) (alt : ColorSpace) (tint : Function) :
    (separation name alt tint).initial = [1] := rfl
theorem initial_deviceN (names : List String) (alt : ColorSpace) (tint : Function)
    (attrs : Dictionary) :
    (deviceN names alt tint attrs).initial = names.map (fun _ => (1 : Rat)) := by
  simp [initial, ranges]

/-- spec 070 FR13, FR22: every non-`pattern (some _)` color space initializes with
exactly `space.size` components. -/
theorem initial_length {space : ColorSpace} (hnot : ∀ u, space ≠ pattern (some u)) :
    space.initial.length = space.size := by
  cases space with
  | pattern u =>
    cases u with
    | none => rfl
    | some s => exact absurd rfl (hnot s)
  | cmyk => rfl
  | separation _ _ _ => rfl
  | deviceN _ _ _ _ => simp [initial, size, ranges]
  | gray | rgb | calGray _ _ _ | calRgb _ _ _ _ | lab _ _ _ _
  | icc _ _ _ | indexed _ _ _ =>
    simp [initial, nearest_length, size]

/-- spec 070 FR13, FR22: every component of `space.initial` lies within its range when
the space's ranges are ordered. -/
theorem initial_mem_ranges {space : ColorSpace} (hord : space.RangesOrdered)
    (i : Nat) (hi : i < space.initial.length) (hr : i < space.ranges.length) :
    space.ranges[i].1 ≤ space.initial[i] ∧ space.initial[i] ≤ space.ranges[i].2 := by
  cases space with
  | cmyk =>
    simp only [initial, ranges] at hi hr ⊢
    match i with
    | 0 | 1 | 2 => exact ⟨Rat.le_refl, unit_ordered⟩
    | 3 => exact ⟨unit_ordered, Rat.le_refl⟩
    | n + 4 =>
      have : n + 4 < 4 := hi
      omega
  | separation _ _ _ =>
    simp only [initial, ranges] at hi hr ⊢
    match i with
    | 0 => exact ⟨unit_ordered, Rat.le_refl⟩
    | n + 1 =>
      have : n + 1 < 1 := hi
      omega
  | deviceN _ _ _ _ =>
    simp only [initial, ranges, List.getElem_map] at hi hr ⊢
    exact ⟨by decide +kernel, Rat.le_refl⟩
  | pattern _ =>
    simp [initial] at hi
  | gray | rgb | calGray _ _ _ | calRgb _ _ _ _ | lab _ _ _ _
  | icc _ _ _ | indexed _ _ _ =>
    exact nearest_mem_ranges hord _ i hi hr

/-! ## 2. `entryAt` (ISO 32000-2 §8.6.6.3; spec 070 FR13, FR22) -/

/-- spec 070 FR13, FR22: a palette lookup produces `base.size` components. -/
theorem entryAt_length (base : ColorSpace) (table : ByteArray) (index : Nat) :
    (base.entryAt table index).length = base.size := by
  simp [entryAt, size]

/-- Exact component formula for `entryAt`. -/
theorem entryAt_getElem (base : ColorSpace) (table : ByteArray) (index i : Nat)
    (hi : i < (base.entryAt table index).length) (hr : i < base.ranges.length) :
    (base.entryAt table index)[i] =
      Function.interpolate (((table[index * base.size + i]?).getD 0).toNat : Rat) (0, 255)
        base.ranges[i] := by
  simp [entryAt, List.getElem_mapIdx]

/-- spec 070 FR13, FR22: every component read from an indexed color table lies within
the corresponding range of `base`. -/
theorem entryAt_mem_ranges {base : ColorSpace} (hord : base.RangesOrdered)
    (table : ByteArray) (index i : Nat)
    (hi : i < (base.entryAt table index).length) (hr : i < base.ranges.length) :
    base.ranges[i].1 ≤ (base.entryAt table index)[i] ∧
      (base.entryAt table index)[i] ≤ base.ranges[i].2 := by
  rw [entryAt_getElem base table index i hi hr]
  let b : UInt8 := (table[index * base.size + i]?).getD 0
  have hlo : (0 : Rat) ≤ (b.toNat : Rat) := by exact_mod_cast Nat.zero_le b.toNat
  have hhi : (b.toNat : Rat) ≤ 255 := by
    have : b.toNat ≤ 255 := Nat.le_of_lt_succ b.toNat_lt
    exact_mod_cast this
  have h01 : (0 : Rat) < 255 := by decide +kernel
  exact interpolate_mem_range_aux hlo hhi h01 (hord _ (List.getElem_mem hr))

/-- Byte value `0` (including out-of-bounds reads) maps to the lower bound of component `i`. -/
theorem entryAt_zero_byte (base : ColorSpace) (table : ByteArray) (index i : Nat)
    (hi : i < (base.entryAt table index).length) (hr : i < base.ranges.length)
    (hbyte : (table[index * base.size + i]?).getD 0 = 0) :
    (base.entryAt table index)[i] = base.ranges[i].1 := by
  rw [entryAt_getElem base table index i hi hr, hbyte]
  change Function.interpolate (0 : Rat) (0, 255) base.ranges[i] = base.ranges[i].1
  exact interpolate_left_aux (0, 255) base.ranges[i]

/-- Byte value `255` maps to the upper bound of component `i`. -/
theorem entryAt_255_byte (base : ColorSpace) (table : ByteArray) (index i : Nat)
    (hi : i < (base.entryAt table index).length) (hr : i < base.ranges.length)
    (hbyte : (table[index * base.size + i]?).getD 0 = 255) :
    (base.entryAt table index)[i] = base.ranges[i].2 := by
  rw [entryAt_getElem base table index i hi hr, hbyte]
  change Function.interpolate (255 : Rat) (0, 255) base.ranges[i] = base.ranges[i].2
  exact interpolate_right_aux (by decide +kernel)

/-- An empty color table maps every component to the lower bound of its range. -/
theorem entryAt_empty_table (base : ColorSpace) (index : Nat) :
    base.entryAt ByteArray.empty index = base.ranges.map (·.1) := by
  apply List.ext_getElem
  · simp [entryAt]
  · intro i h1 h2
    have hr : i < base.ranges.length := by simpa using h2
    rw [entryAt_zero_byte base ByteArray.empty index i h1 hr]
    · simp
    · simp

/-! ## 3. `isInvisible` and `resolved` (ISO 32000-2 §8.6.6.4–8.6.6.5; spec 070 FR13, FR22) -/

/-- spec 070 FR13, FR22: a `Separation` space is invisible iff its ink name is `"None"`. -/
theorem isInvisible_separation_iff (name : String) (alt : ColorSpace) (tint : Function) :
    (separation name alt tint).isInvisible = true ↔ name = "None" := by
  simp [isInvisible]

theorem isInvisible_separation_none (alt : ColorSpace) (tint : Function) :
    (separation "None" alt tint).isInvisible = true := rfl

/-- spec 070 FR13, FR22: a `DeviceN` space is invisible iff every ink name is `"None"`. -/
theorem isInvisible_deviceN_iff (names : List String) (alt : ColorSpace) (tint : Function)
    (attrs : Dictionary) :
    (deviceN names alt tint attrs).isInvisible = true ↔ ∀ n ∈ names, n = "None" := by
  simp [isInvisible, List.all_eq_true]

theorem isInvisible_deviceN_empty (alt : ColorSpace) (tint : Function) (attrs : Dictionary) :
    (deviceN [] alt tint attrs).isInvisible = true := rfl

/-- spec 070 FR13, FR22: device spaces are never invisible. -/
theorem isInvisible_gray : ColorSpace.gray.isInvisible = false := rfl
theorem isInvisible_rgb : ColorSpace.rgb.isInvisible = false := rfl
theorem isInvisible_cmyk : ColorSpace.cmyk.isInvisible = false := rfl

theorem isInvisible_calGray (w b : Xyz) (g : Rat) : (calGray w b g).isInvisible = false := rfl
theorem isInvisible_calRgb (w b : Xyz) (gs : Rat × Rat × Rat) (m : Xyz × Xyz × Xyz) :
    (calRgb w b gs m).isInvisible = false := rfl
theorem isInvisible_lab (w b : Xyz) (a bb : Range) : (lab w b a bb).isInvisible = false := rfl
theorem isInvisible_icc (p : ByteArray) (alt : ColorSpace) (rs : List Range) :
    (icc p alt rs).isInvisible = false := rfl
theorem isInvisible_indexed (base : ColorSpace) (last : Nat) (t : ByteArray) :
    (indexed base last t).isInvisible = false := rfl
theorem isInvisible_pattern (u : Option ColorSpace) : (pattern u).isInvisible = false := rfl

/-- spec 070 FR13, FR22: no basic (device or CIE/ICC) space is invisible. -/
theorem isInvisible_of_isBasic {space : ColorSpace} (h : space.isBasic = true) :
    space.isInvisible = false := by
  cases space <;> simp_all [isBasic, isInvisible]

/-- spec 070 FR13, FR22: whatever its ink is, a tint of a `Separation` space is a color of its other space by its tint transformation. -/
theorem resolved_separation (name : String) (alt : ColorSpace) (tint : Function) (color : List Rat) :
    (separation name alt tint).resolved color = (tint.values color).bind fun own => alt.resolved (alt.nearest own) := rfl

/-- Basic spaces are already resolved. -/
theorem resolved_of_isBasic {space : ColorSpace} (h : space.isBasic = true) (color : List Rat) :
    space.resolved color = .ok (space, color) := by
  cases space <;> simp_all [isBasic, resolved]

theorem resolved_pattern_none (color : List Rat) :
    (pattern none).resolved color = .ok (.pattern none, color) := rfl

theorem resolved_pattern_some (u : ColorSpace) (color : List Rat) :
    (pattern (some u)).resolved color = u.resolved color := rfl

/-- spec 070 FR13: a color of an `Indexed` space is the entry of the table at the nearest place that there is. -/
theorem resolved_indexed (base : ColorSpace) (last : Nat) (table : ByteArray) (color : List Rat) :
    (indexed base last table).resolved color =
      base.resolved (base.entryAt table (((indexed base last table).nearest color).headD 0).floor.toNat) := by
  rw [resolved]

/-- Resolving an `Indexed` space over a basic base returns the interpolated table entry. -/
theorem resolved_indexed_basic {base : ColorSpace} (h : base.isBasic = true)
    (last : Nat) (table : ByteArray) (color : List Rat) :
    (indexed base last table).resolved color =
      .ok (base, base.entryAt table (((indexed base last table).nearest color).headD 0).floor.toNat) := by
  rw [resolved_indexed, resolved_of_isBasic h]

/-- spec 070 FR13, FR22: any successful resolution terminates in either a basic space
or an uncolored `pattern none` space. -/
theorem resolved_isBasic_or_pattern_none {space outSpace : ColorSpace}
    {color outColor : List Rat}
    (h : space.resolved color = .ok (outSpace, outColor)) :
    outSpace.isBasic = true ∨ outSpace = .pattern none := by
  cases space with
  | indexed base last table =>
    exact resolved_isBasic_or_pattern_none (by simpa [resolved] using h)
  | separation name alt tint =>
    simp only [resolved] at h
    cases hv : tint.values color with
    | error e => simp [hv, bind, Except.bind] at h
    | ok vals =>
      simp [hv, bind, Except.bind] at h
      exact resolved_isBasic_or_pattern_none h
  | deviceN names alt tint attrs =>
    simp only [resolved] at h
    cases hv : tint.values color with
    | error e => simp [hv, bind, Except.bind] at h
    | ok vals =>
      simp [hv, bind, Except.bind] at h
      exact resolved_isBasic_or_pattern_none h
  | pattern u =>
    cases u with
    | none =>
      simp [resolved] at h
      right; exact h.1.symm
    | some underlying =>
      exact resolved_isBasic_or_pattern_none (by simpa [resolved] using h)
  | gray | rgb | cmyk | calGray _ _ _ | calRgb _ _ _ _ | lab _ _ _ _ | icc _ _ _ =>
    simp [resolved] at h
    left
    rcases h with ⟨rfl, _⟩
    rfl
termination_by sizeOf space

/-- spec 070 FR13, FR22: `resolved` is idempotent on successful outputs. -/
theorem resolved_idempotent {space outSpace : ColorSpace} {color outColor : List Rat}
    (h : space.resolved color = .ok (outSpace, outColor)) :
    outSpace.resolved outColor = .ok (outSpace, outColor) := by
  rcases resolved_isBasic_or_pattern_none h with hbasic | rfl
  · exact resolved_of_isBasic hbasic outColor
  · rfl

/-! ## 4. `labCurve` (ISO 32000-2 §8.6.5.4; spec 070 FR13, FR22) -/

/-- spec 070 FR13, FR22: the cubic and linear branches of `labCurve` agree exactly at
the threshold `x = 6 / 29`. -/
theorem labCurve_continuous_at_threshold :
    (6 / 29 : Rat) * (6 / 29) * (6 / 29) = 108 / 841 * (6 / 29 - 4 / 29) := by
  decide +kernel

theorem labCurve_at_threshold : labCurve (6 / 29) = 216 / 24389 := by
  decide +kernel

theorem labCurve_four_twenty_ninths : labCurve (4 / 29) = 0 := by
  decide +kernel

theorem labCurve_zero : labCurve 0 = -432 / 24389 := by
  decide +kernel

/-- spec 070 FR13, FR22: `labCurve 1 = 1` (so `L* = 100, a* = 0, b* = 0` maps to white). -/
theorem labCurve_one : labCurve 1 = 1 := by
  decide +kernel

/-- spec 070 FR13, FR22: `labCurve x` is non-negative if and only if `x ≥ 4 / 29`. -/
theorem labCurve_nonneg_iff (x : Rat) : 0 ≤ labCurve x ↔ 4 / 29 ≤ x := by
  unfold labCurve
  by_cases hx : (6 / 29 : Rat) ≤ x
  · simp only [hx, ↓reduceIte]
    have h46 : (4 / 29 : Rat) ≤ 6 / 29 := by decide +kernel
    have h0x : (0 : Rat) ≤ x := Rat.le_trans (by decide +kernel) hx
    constructor
    · intro _; exact Rat.le_trans h46 hx
    · intro _; exact rat_mul_nonneg (rat_mul_nonneg h0x h0x) h0x
  · simp only [hx, ↓reduceIte]
    have hpos : (0 : Rat) < 108 / 841 := by decide +kernel
    constructor
    · intro h
      have hsub : 0 ≤ x - 4 / 29 := by
        apply Classical.byContradiction
        intro hlt
        have hlt' : x - 4 / 29 < 0 := Rat.not_le.mp hlt
        have hneg : 108 / 841 * (x - 4 / 29) < 0 := by
          have := Rat.mul_lt_mul_of_pos_left hlt' hpos
          rwa [Rat.mul_zero] at this
        exact Rat.not_lt.mpr h hneg
      have h1 : 0 + 4 / 29 ≤ x - 4 / 29 + 4 / 29 := Rat.add_le_add_right.mpr hsub
      rwa [Rat.zero_add, Rat.sub_add_cancel] at h1
    · intro h
      exact rat_mul_nonneg (Rat.le_of_lt hpos) (rat_sub_nonneg h)

/-- spec 070 FR13, FR22: non-negativity for `x ≥ 4 / 29`. -/
theorem labCurve_nonneg {x : Rat} (h : 4 / 29 ≤ x) : 0 ≤ labCurve x :=
  (labCurve_nonneg_iff x).mpr h

/-- spec 070 FR13, FR22: `labCurve x` is strictly positive if and only if `x > 4 / 29`. -/
theorem labCurve_pos_iff (x : Rat) : 0 < labCurve x ↔ 4 / 29 < x := by
  unfold labCurve
  by_cases hx : (6 / 29 : Rat) ≤ x
  · simp only [hx, ↓reduceIte]
    have h46 : (4 / 29 : Rat) < 6 / 29 := by decide +kernel
    have h0x : (0 : Rat) < x := rat_lt_of_lt_of_le (by decide +kernel) hx
    constructor
    · intro _; exact rat_lt_of_lt_of_le h46 hx
    · intro _; exact rat_mul_pos (rat_mul_pos h0x h0x) h0x
  · simp only [hx, ↓reduceIte]
    have hpos : (0 : Rat) < 108 / 841 := by decide +kernel
    constructor
    · intro h
      have hsub : 0 < x - 4 / 29 := by
        apply Classical.byContradiction
        intro hle
        have hle' : x - 4 / 29 ≤ 0 := Rat.not_lt.mp hle
        have hnonpos : 108 / 841 * (x - 4 / 29) ≤ 0 := by
          have := Rat.mul_le_mul_of_nonneg_left hle' (Rat.le_of_lt hpos)
          rwa [Rat.mul_zero] at this
        exact Rat.not_le.mpr h hnonpos
      have h1 : 0 + 4 / 29 < x - 4 / 29 + 4 / 29 := Rat.add_lt_add_right.mpr hsub
      rwa [Rat.zero_add, Rat.sub_add_cancel] at h1
    · intro h
      exact rat_mul_pos hpos (rat_sub_pos h)

/-- spec 070 FR13, FR22: `labCurve` is strictly increasing on all of `ℚ`. -/
theorem labCurve_strictMono {x y : Rat} (hxy : x < y) : labCurve x < labCurve y := by
  unfold labCurve
  by_cases hx : (6 / 29 : Rat) ≤ x
  · have hy : (6 / 29 : Rat) ≤ y := Rat.le_trans hx (Rat.le_of_lt hxy)
    simp only [hx, hy, ↓reduceIte]
    have h0x : (0 : Rat) < x := rat_lt_of_lt_of_le (by decide +kernel) hx
    have hsq : x * x < y * y := rat_mul_lt_mul_of_pos h0x hxy h0x hxy
    exact rat_mul_lt_mul_of_pos (rat_mul_pos h0x h0x) hsq h0x hxy
  · have hxlt : x < (6 / 29 : Rat) := Rat.not_le.mp hx
    have hslope : (0 : Rat) < 108 / 841 := by decide +kernel
    by_cases hy : (6 / 29 : Rat) ≤ y
    · simp only [hx, hy, ↓reduceIte]
      have hlin : 108 / 841 * (x - 4 / 29) < 108 / 841 * (6 / 29 - 4 / 29) :=
        Rat.mul_lt_mul_of_pos_left (rat_sub_lt_sub_right hxlt) hslope
      have hcont : 108 / 841 * (6 / 29 - 4 / 29) = (6 / 29 : Rat) * (6 / 29) * (6 / 29) :=
        labCurve_continuous_at_threshold.symm
      have h06 : (0 : Rat) ≤ 6 / 29 := by decide +kernel
      have hcube : (6 / 29 : Rat) * (6 / 29) * (6 / 29) ≤ y * y * y :=
        rat_mul_le_mul_of_nonneg (rat_mul_nonneg h06 h06)
          (rat_mul_le_mul_of_nonneg h06 hy h06 hy) h06 hy
      exact rat_lt_of_lt_of_le (hcont ▸ hlin) hcube
    · simp only [hx, hy, ↓reduceIte]
      exact Rat.mul_lt_mul_of_pos_left (rat_sub_lt_sub_right hxy) hslope

/-- spec 070 FR13, FR22: `labCurve` is monotone on all of `ℚ`. -/
theorem labCurve_mono {x y : Rat} (hxy : x ≤ y) : labCurve x ≤ labCurve y := by
  by_cases h : x = y
  · rw [h]; exact Rat.le_refl
  · exact Rat.le_of_lt (labCurve_strictMono (Rat.lt_of_le_of_ne hxy h))

/-- spec 070 FR13, FR22: `labCurve` is injective on all of `ℚ`. -/
theorem labCurve_injective {x y : Rat} (h : labCurve x = labCurve y) : x = y := by
  by_cases hlt : x < y
  · exact absurd h (Rat.ne_of_lt (labCurve_strictMono hlt))
  · by_cases hgt : y < x
    · exact absurd h.symm (Rat.ne_of_lt (labCurve_strictMono hgt))
    · exact Rat.le_antisymm (Rat.not_lt.mp hgt) (Rat.not_lt.mp hlt)

/-! ## 5. `ofChromaticities` and `light?` (ISO 32000-2 §8.6.5.2–8.6.5.4; spec 070 FR13, FR22) -/

/-- spec 070 FR13, FR22: the RGB-to-XYZ matrix produced by `ofChromaticities` recovers
the exact CIE XYZ white point `⟨xw / yw, 1, (1 - xw) / yw - 1⟩` when its columns are
weighted by `(r, g, b)` (assuming nonzero determinant and denominators). This directly
verifies the corrected second-primary formula (`docs/spec-issues/pdf-second-light.md`). -/
theorem ofChromaticities_white (red green blue white : Rat × Rat) (r g b : Rat)
    (hdet : (green.1 - blue.1) * red.2 - (red.1 - blue.1) * green.2 +
      (red.1 - green.1) * blue.2 ≠ 0)
    (hyw : white.2 ≠ 0) (hyr : red.2 ≠ 0) (hyg : green.2 ≠ 0) (hyb : blue.2 ≠ 0)
    (hr : r ≠ 0) (hg : g ≠ 0) (hb : b ≠ 0) :
    (ofChromaticities red green blue white r g b).1 =
      ⟨white.1 / white.2, 1, (1 - white.1) / white.2 - 1⟩ := by
  rcases red with ⟨xr, yr⟩
  rcases green with ⟨xg, yg⟩
  rcases blue with ⟨xb, yb⟩
  rcases white with ⟨xw, yw⟩
  simp only at hdet hyw hyr hyg hyb
  unfold ofChromaticities
  dsimp only
  simp only [Xyz.mk.injEq]
  have hz : yw * ((xg - xb) * yr - (xr - xb) * yg + (xr - xg) * yb) ≠ 0 := by
    intro h
    rcases Rat.mul_eq_zero.mp h with h1 | h2
    · exact hyw h1
    · exact hdet h2
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- spec 070 FR13, FR22: for the default weights `(1, 1, 1)`, the rows of the
`ofChromaticities` matrix sum to the white point `⟨xw / yw, 1, (1 - xw) / yw - 1⟩`. -/
theorem ofChromaticities_row_sums (red green blue white : Rat × Rat)
    (hdet : (green.1 - blue.1) * red.2 - (red.1 - blue.1) * green.2 +
      (red.1 - green.1) * blue.2 ≠ 0)
    (hyw : white.2 ≠ 0) (hyr : red.2 ≠ 0) (hyg : green.2 ≠ 0) (hyb : blue.2 ≠ 0) :
    let (w, m1, m2, m3) := ofChromaticities red green blue white
    w = ⟨white.1 / white.2, 1, (1 - white.1) / white.2 - 1⟩ ∧
      m1.x + m2.x + m3.x = w.x ∧
      m1.y + m2.y + m3.y = w.y ∧
      m1.z + m2.z + m3.z = w.z := by
  have hw := ofChromaticities_white red green blue white 1 1 1 hdet hyw hyr hyg hyb
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  dsimp only
  refine ⟨hw, ?_, ?_, ?_⟩ <;> simp [ofChromaticities, Rat.mul_one]

/-- spec 070 FR13, FR22: each primary column `(x, y, z)` returned by `ofChromaticities`
preserves its input chromaticity `(xp, yp)` (written division-free as
`c.x * yp = c.y * xp` and `c.z * yp = c.y * (1 - xp - yp)`). -/
theorem ofChromaticities_primary_chromaticities (red green blue white : Rat × Rat) (r g b : Rat)
    (hyr : red.2 ≠ 0) (hyg : green.2 ≠ 0) (hyb : blue.2 ≠ 0) :
    let (_, m1, m2, m3) := ofChromaticities red green blue white r g b
    (m1.x * red.2 = m1.y * red.1 ∧ m1.z * red.2 = m1.y * (1 - red.1 - red.2)) ∧
      (m2.x * green.2 = m2.y * green.1 ∧ m2.z * green.2 = m2.y * (1 - green.1 - green.2)) ∧
      (m3.x * blue.2 = m3.y * blue.1 ∧ m3.z * blue.2 = m3.y * (1 - blue.1 - blue.2)) := by
  rcases red with ⟨xr, yr⟩
  rcases green with ⟨xg, yg⟩
  rcases blue with ⟨xb, yb⟩
  rcases white with ⟨xw, yw⟩
  simp only at hyr hyg hyb
  unfold ofChromaticities
  dsimp only
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

/-- spec 070 FR13, FR22: `light?` returns `none` for all device spaces. -/
theorem light?_gray (color : List Rat) : ColorSpace.gray.light? color = .ok none := rfl
theorem light?_rgb (color : List Rat) : ColorSpace.rgb.light? color = .ok none := rfl
theorem light?_cmyk (color : List Rat) : ColorSpace.cmyk.light? color = .ok none := rfl

/-- `light?` returns `none` for ICC, indexed, separation, DeviceN, and pattern spaces. -/
theorem light?_icc (p : ByteArray) (alt : ColorSpace) (rs : List Range) (color : List Rat) :
    (icc p alt rs).light? color = .ok none := rfl
theorem light?_indexed (base : ColorSpace) (last : Nat) (t : ByteArray) (color : List Rat) :
    (indexed base last t).light? color = .ok none := rfl
theorem light?_separation (name : String) (alt : ColorSpace) (tint : Function) (color : List Rat) :
    (separation name alt tint).light? color = .ok none := rfl
theorem light?_deviceN (names : List String) (alt : ColorSpace) (tint : Function)
    (attrs : Dictionary) (color : List Rat) :
    (deviceN names alt tint attrs).light? color = .ok none := rfl
theorem light?_pattern (u : Option ColorSpace) (color : List Rat) :
    (pattern u).light? color = .ok none := rfl

/-- spec 070 FR13, FR22: in CIE `Lab`, `[100, 0, 0]` maps directly to the white point
whenever `0` lies in both the `a*` and `b*` ranges. -/
theorem light?_lab_white (white black : Xyz) (a bb : Range)
    (ha : a.1 ≤ 0 ∧ 0 ≤ a.2) (hb : bb.1 ≤ 0 ∧ 0 ≤ bb.2) :
    (lab white black a bb).light? [100, 0, 0] = .ok (some white) := by
  have hl : Range.clip ((0 : Rat), (100 : Rat)) 100 = 100 := by decide +kernel
  have hca : Range.clip a 0 = 0 := clip_of_mem ha.1 ha.2
  have hcb : Range.clip bb 0 = 0 := clip_of_mem hb.1 hb.2
  have hm : ((100 : Rat) + 16) / 116 = 1 := by decide +kernel
  have h0_500 : (0 : Rat) / 500 = 0 := by decide +kernel
  have h0_200 : (0 : Rat) / 200 = 0 := by decide +kernel
  cases white with
  | mk wx wy wz =>
    have hlab : (lab { x := wx, y := wy, z := wz } black a bb).nearest [100, 0, 0] = [100, 0, 0] := by
      simp [nearest, ranges, hl, hca, hcb]
    simp only [light?, hlab, hm, h0_500, h0_200, Rat.add_zero, Rat.sub_eq_add_neg, Rat.neg_zero,
      labCurve_one, Rat.mul_one]

/-- spec 070 FR13, FR22: in `CalGray`, `0` with positive `gamma` maps to `(0, 0, 0)`. -/
theorem light?_calGray_black (white black : Xyz) {gamma : Rat} (hg : 0 < gamma) :
    (calGray white black gamma).light? [0] = .ok (some ⟨0, 0, 0⟩) := by
  have hne : gamma ≠ 0 := Rat.ne_of_gt hg
  have hnlt : ¬ gamma < 0 := Rat.not_lt.mpr (Rat.le_of_lt hg)
  have hpow : Function.power 0 gamma = .ok 0 := by
    simp [Function.power, hne, hnlt]
  have hclip : Range.clip unit 0 = 0 := by decide +kernel
  have hnear : (calGray white black gamma).nearest [0] = [0] := by
    simp [nearest, ranges, hclip]
  simp only [light?, hnear, hpow, bind, Except.bind, pure, Except.pure, Rat.mul_zero]

/-- spec 070 FR13, FR22: in `CalGray`, `1` with `gamma = 1` maps to the white point. -/
theorem light?_calGray_white (white black : Xyz) :
    (calGray white black 1).light? [1] = .ok (some white) := by
  have hclip : Range.clip unit 1 = 1 := by decide +kernel
  have hnear : (calGray white black 1).nearest [1] = [1] := by
    simp [nearest, ranges, hclip]
  cases white with
  | mk wx wy wz =>
    simp only [light?, hnear, power_one_one, bind, Except.bind, pure, Except.pure, Rat.mul_one]

/-- spec 070 FR13, FR22: in `CalRGB` with matrix derived from `ofChromaticities`,
`[1, 1, 1]` with unit gammas evaluates to the exact white point. -/
theorem light?_calRgb_ofChromaticities_white (red green blue white : Rat × Rat) (black : Xyz)
    (hdet : (green.1 - blue.1) * red.2 - (red.1 - blue.1) * green.2 +
      (red.1 - green.1) * blue.2 ≠ 0)
    (hyw : white.2 ≠ 0) (hyr : red.2 ≠ 0) (hyg : green.2 ≠ 0) (hyb : blue.2 ≠ 0) :
    let (w, m) := ofChromaticities red green blue white
    (calRgb w black (1, 1, 1) m).light? [1, 1, 1] =
      .ok (some ⟨white.1 / white.2, 1, (1 - white.1) / white.2 - 1⟩) := by
  have ⟨hw, hx, hy, hz⟩ := ofChromaticities_row_sums red green blue white hdet hyw hyr hyg hyb
  have hclip : Range.clip unit 1 = 1 := by decide +kernel
  dsimp only
  have hnear : ∀ (w : Xyz) (m : Xyz × Xyz × Xyz),
      (calRgb w black (1, 1, 1) m).nearest [1, 1, 1] = [1, 1, 1] := by
    intro w m; simp [nearest, ranges, hclip]
  simp only [light?, hnear, power_one_one, bind, Except.bind, pure, Except.pure, Rat.mul_one]
  refine congrArg (fun x => Except.ok (some x)) ?_
  calc
    (⟨(ofChromaticities red green blue white).2.1.x +
        (ofChromaticities red green blue white).2.2.1.x +
        (ofChromaticities red green blue white).2.2.2.x,
      (ofChromaticities red green blue white).2.1.y +
        (ofChromaticities red green blue white).2.2.1.y +
        (ofChromaticities red green blue white).2.2.2.y,
      (ofChromaticities red green blue white).2.1.z +
        (ofChromaticities red green blue white).2.2.1.z +
        (ofChromaticities red green blue white).2.2.2.z⟩ : Xyz)
        = (ofChromaticities red green blue white).1 := by
            simp [ofChromaticities, Rat.mul_one]
    _ = ⟨white.1 / white.2, 1, (1 - white.1) / white.2 - 1⟩ := hw

/-! ## 6. Rendering intents and black-point compensation (ISO 32000-2 §8.6.5.8–8.6.5.9) -/

theorem intent_of_absolute : Intent.of "AbsoluteColorimetric" = .absolute := rfl
theorem intent_of_saturation : Intent.of "Saturation" = .saturation := rfl
theorem intent_of_perceptual : Intent.of "Perceptual" = .perceptual := rfl
theorem intent_of_relative : Intent.of "RelativeColorimetric" = .relative := rfl

theorem intent_of_default (s : String)
    (h1 : s ≠ "AbsoluteColorimetric") (h2 : s ≠ "Saturation") (h3 : s ≠ "Perceptual") :
    Intent.of s = .relative := by
  unfold Intent.of
  split <;> simp_all

theorem blackPointCompensation_absolute (value : String) :
    blackPointCompensation value .absolute = some false := by
  simp [blackPointCompensation]

theorem blackPointCompensation_on {intent : Intent} (h : intent ≠ .absolute) :
    blackPointCompensation "ON" intent = some true := by
  cases intent <;> simp_all [blackPointCompensation]

theorem blackPointCompensation_off (intent : Intent) :
    blackPointCompensation "OFF" intent = some false := by
  cases intent <;> simp [blackPointCompensation]

theorem blackPointCompensation_other (value : String) (intent : Intent)
    (h1 : value ≠ "ON") (h2 : value ≠ "OFF") (h3 : intent ≠ .absolute) :
    blackPointCompensation value intent = none := by
  cases intent <;> unfold blackPointCompensation <;> simp_all

end ColorSpace

end Pdf
