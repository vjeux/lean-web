import Pdf.Jpeg2000.Write

/-!
# Reversibility proofs for JPEG 2000 (ITU-T T.800, annexes B, D, E, F, G, H; spec 070 FR7, FR22)

Machine-checked reversibility proofs directly over the running `Pdf.Jpeg2000` and
`Pdf.Jpeg2000.Encode` functions:

1. **Level shift and coefficient reconstruction (E.1.2, G.1.2, H.1)**:
   - `whole_inverse`: `whole` exactly reconstructs every signed integer from `(n.natAbs, 0, n < 0)`.
   - `lowered_exact`: `lowered` exactly removes a Maxshift ROI shift with zero unknown bits.
   - `finished_whole_shift_inverse`: `finished` exactly inverts DC level shifting for in-range samples.
2. **Reversible Color Transform — RCT (G.2)**:
   - `rct_pointwise`, `unmixWhole_mixWhole`, and `unmixed_mixWhole`: `unmixWhole` / `unmixed`
     exactly invert `Encode.mixWhole` for all integer planes of equal size.
3. **5/3 Reversible Wavelet Transform (F.3, F.4)**:
   - Infinite mirror-symmetric lifting algebra (`symLiftOdd`/`symLiftEven` and
     `symUnliftEven`/`symUnliftOdd`) with even-symmetry preservation around both endpoints.
   - `throughLine_53_inverse`: `throughLine inverse53` inverts `throughLine forward53` for all
     start offsets `i0`, lengths `count`, buffer offsets `first`, strides `step ≥ 1`, and scratch
     buffers of size `≥ count + 4`.
   - `throughRows_53_inverse` and `throughColumns_53_inverse`: full row/column inversions.
   - `interleaved_extract_eq`: `interleaved` restores the exact sub-band entries extracted by
     `Encode.decomposed`.
   - `reconstructed_decomposed_53` and `reconstructed_decomposed_53_levelsOf`: full multi-level 2D
     reversible wavelet inversion directly over `reconstructed inverse53` and
     `Encode.decomposed forward53`.
4. **Raw/bypass and packet-header bit-packing (D.6, B.10.1)**:
   - `readHeaderBits_from_loaded`: `Jpeg2000.bit` recovers every bit of a packed header byte.
   - `read_rawBit_packed_byte`: `Scan.rawBit` recovers every bit of a packed byte from `Encode.packed`.
5. **The samples of a tile**:
   - `jpx_reversible_tile`: `Encode.prepared` and `Encode.coefficients`, and then `whole`, `reconstructed inverse53`, `unmixed` and
     `finished`, give the samples back, for any number of components and one tile. What codes the coefficients as bits is not in it.
-/

namespace Pdf.Jpeg2000

/-! ## Private helpers for `Nat.fold`, `Array`, and `overUp` -/

private theorem fold_inv {β : Type} (n : Nat) (init : β)
    (f : (i : Nat) → i < n → β → β) (P : β → Prop)
    (h0 : P init) (hstep : ∀ i (hi : i < n) acc, P acc → P (f i hi acc)) :
    P (n.fold f init) := by
  induction n with
  | zero => simpa [Nat.fold_zero] using h0
  | succ n ih =>
    rw [Nat.fold_succ]
    exact hstep n (Nat.lt_succ_self n) _
      (ih (fun i hi acc => f i (Nat.lt_succ_of_lt hi) acc)
        (fun i hi acc ha => hstep i (Nat.lt_succ_of_lt hi) acc ha))

private theorem fold_size_array {α : Type} (n : Nat) (init : Array α)
    (f : (i : Nat) → i < n → Array α → Array α)
    (hf : ∀ i (hi : i < n) a, (f i hi a).size = a.size) :
    (n.fold f init).size = init.size :=
  fold_inv n init f (fun a => a.size = init.size) rfl (fun i hi a ha => by rw [hf i hi a, ha])

private theorem getD_set_self (a : Array Int) (i : Nat) (v : Int) (hi : i < a.size) :
    (a.setIfInBounds i v)[i]?.getD 0 = v := by
  rw [Array.getElem?_setIfInBounds_self, ite_eq_left hi]; rfl

private theorem getD_set_ne (a : Array Int) (i j : Nat) (v : Int) (hne : i ≠ j) :
    (a.setIfInBounds i v)[j]?.getD 0 = a[j]?.getD 0 := by
  rw [Array.getElem?_setIfInBounds_ne hne]

private theorem getD_set (a : Array Int) (i j : Nat) (v : Int) (hi : i < a.size) :
    (a.setIfInBounds i v)[j]?.getD 0 = if i = j then v else a[j]?.getD 0 := by
  by_cases h : i = j
  · subst h; rw [ite_eq_left rfl, getD_set_self a i v hi]
  · rw [ite_eq_right h, getD_set_ne a i j v h]

private theorem array_ext_getD {α : Type} [Inhabited α] {a b : Array α}
    (hs : a.size = b.size) (hg : ∀ i, i < a.size → a[i]?.getD default = b[i]?.getD default) :
    a = b := by
  apply Array.ext hs
  intro i hia hib
  have h := hg i hia
  simp only [Array.getElem?_eq_getElem hia, Array.getElem?_eq_getElem hib, Option.getD_some] at h
  exact h

private theorem array_int_ext {a b : Array Int}
    (hs : a.size = b.size) (hg : ∀ i, i < a.size → a[i]?.getD 0 = b[i]?.getD 0) :
    a = b :=
  array_ext_getD hs hg

private theorem store_get_int (a : Array Int) (i : Nat) : Store.get a i = a[i]?.getD 0 := rfl
private theorem store_set_int (a : Array Int) (i : Nat) (v : Int) :
    Store.set a i v = a.setIfInBounds i v := rfl
private theorem store_new_int (n : Nat) : (Store.new n : Array Int) = Array.replicate n 0 := rfl

private theorem overUp_overUp (x a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    overUp (overUp x a) b = overUp x (a * b) := by
  unfold overUp
  have h1 : (x + a - 1) / a + b - 1 = (x + a - 1 + (b - 1) * a) / a := by
    rw [Nat.add_mul_div_right _ _ ha]
    cases b with
    | zero => omega
    | succ b => simp
  rw [h1, Nat.div_div_eq_div_mul]
  congr 1
  cases b with
  | zero => omega
  | succ b =>
    have hmul : a * (b + 1) = b * a + a := by
      rw [Nat.mul_comm a (b + 1), Nat.succ_mul]
    rw [hmul, Nat.add_sub_cancel]
    omega

private theorem overUp_area_over_pow (area : Area) (d n : Nat) (hd : 0 < d) :
    (area.over d d).over (2 ^ n) (2 ^ n) = area.over (d * 2 ^ n) (d * 2 ^ n) := by
  unfold Area.over
  rw [overUp_overUp area.x0 d (2 ^ n) hd (Nat.two_pow_pos n),
      overUp_overUp area.y0 d (2 ^ n) hd (Nat.two_pow_pos n),
      overUp_overUp area.x1 d (2 ^ n) hd (Nat.two_pow_pos n),
      overUp_overUp area.y1 d (2 ^ n) hd (Nat.two_pow_pos n)]

/-! ## 1. DC level shift, `whole`, and `lowered` (E.1.2, G.1.2, H.1) -/

/-- spec 070 FR7, FR22: `whole` exactly reconstructs every signed integer from its magnitude and sign. -/
theorem whole_inverse (n : Int) : whole n.natAbs 0 (decide (n < 0)) = n := by
  unfold whole
  by_cases h0 : n = 0
  · subst h0; simp
  · have hnat : n.natAbs ≠ 0 := by omega
    simp only [hnat, ↓reduceIte, decide_eq_true_eq]
    by_cases hneg : n < 0 <;> simp [hneg] <;> omega

/-- spec 070 FR7, FR22: `lowered` exactly recovers a coefficient under Maxshift ROI coding when
there are zero unknown bits. -/
theorem lowered_exact (planes shift value : Nat) (inROI : Bool)
    (hval : value < 2 ^ planes) (hroi : inROI = true ∨ planes ≤ shift) :
    lowered planes shift (if inROI then value * 2 ^ shift else value) 0 = (value, 0) := by
  unfold lowered
  have hnotlt : ¬ shift < 0 := Nat.not_lt_zero shift
  simp only [hnotlt, ↓reduceIte, Nat.min_zero]
  cases inROI with
  | true =>
    simp only [↓reduceIte]
    have hshift : (value * 2 ^ shift) >>> shift = value := by
      rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos shift)]
    rw [hshift]
    by_cases hv : value = 0
    · subst hv; simp
    · simp [hv]
  | false =>
    have hle : planes ≤ shift := hroi.resolve_left (by decide)
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : value < 2 ^ shift := Nat.lt_of_lt_of_le hval (Nat.pow_le_pow_right (by decide) hle)
    have hshift : value >>> shift = 0 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
    simp [hshift, Nat.mod_eq_of_lt hval]

/-- spec 070 FR7, FR22: `finished` on whole samples exactly inverts the DC level shift of `G-1`
whenever all original samples lie within the component's bit-depth range. -/
theorem finished_whole_shift_inverse (component : Component) (values : Array Int)
    (hrange : ∀ i, i < values.size →
      let half : Int := 2 ^ (component.bits - 1)
      let v := values[i]?.getD 0
      if component.isSigned then -half ≤ v ∧ v ≤ half - 1 else 0 ≤ v ∧ v ≤ 2 * half - 1) :
    let shift : Int := if component.isSigned then 0 else 2 ^ (component.bits - 1)
    finished component (.whole (values.map (· - shift))) = values := by
  intro shift
  unfold finished
  apply array_int_ext
  · simp
  · intro i hi
    have hi' : i < values.size := by simpa using hi
    have hr := hrange i hi'
    simp only [Array.getElem?_eq_getElem hi', Array.getElem?_map, Option.map_some, Option.getD_some]
    simp only [Array.getElem?_eq_getElem hi', Option.getD_some] at hr
    cases hs : component.isSigned <;> simp only [hs, shift, Bool.false_eq_true, ↓reduceIte] at hr ⊢ <;> omega

/-! ## 2. Reversible Color Transform — RCT (Annex G.2) -/

/-- Exact pointwise RCT identity over Lean's floor division (`Int.ediv`). -/
theorem rct_pointwise (r g b : Int) :
    let y0 := (r + 2 * g + b) / 4
    let y1 := b - g
    let y2 := r - g
    let g' := y0 - (y1 + y2) / 4
    (y2 + g', g', y1 + g') = (r, g, b) := by
  dsimp only
  have h1 : (r + 2 * g + b) / 4 - (b - g + (r - g)) / 4 = g := by omega
  have h2 : r - g + g = r := by omega
  have h3 : b - g + g = b := by omega
  refine Prod.ext ?_ (Prod.ext h1 ?_)
  · rw [h1, h2]
  · rw [h1, h3]

private abbrev unmixStep (i : Nat) (st : Array Int × Array Int × Array Int) :
    Array Int × Array Int × Array Int :=
  let (a, b, c) := st
  let (own, first, second) := (a[i]?.getD 0, b[i]?.getD 0, c[i]?.getD 0)
  let middle := own - (first + second) / 4
  (a.setIfInBounds i (second + middle), b.setIfInBounds i middle, c.setIfInBounds i (first + middle))

private theorem unmixWhole_step_eq (n : Nat) (y0 y1 y2 : Array Int)
    (hy0 : n ≤ y0.size) (hy1 : y1.size = y0.size) (hy2 : y2.size = y0.size) :
    (n.fold (fun i _ st => unmixStep i st) (y0, y1, y2)).1.size = y0.size ∧
    (n.fold (fun i _ st => unmixStep i st) (y0, y1, y2)).2.1.size = y0.size ∧
    (n.fold (fun i _ st => unmixStep i st) (y0, y1, y2)).2.2.size = y0.size ∧
    (∀ j, j < y0.size →
      let m := y0[j]?.getD 0 - (y1[j]?.getD 0 + y2[j]?.getD 0) / 4
      (n.fold (fun i _ st => unmixStep i st) (y0, y1, y2)).1[j]?.getD 0 =
        (if j < n then y2[j]?.getD 0 + m else y0[j]?.getD 0) ∧
      (n.fold (fun i _ st => unmixStep i st) (y0, y1, y2)).2.1[j]?.getD 0 =
        (if j < n then m else y1[j]?.getD 0) ∧
      (n.fold (fun i _ st => unmixStep i st) (y0, y1, y2)).2.2[j]?.getD 0 =
        (if j < n then y1[j]?.getD 0 + m else y2[j]?.getD 0)) := by
  induction n with
  | zero =>
    simp [Nat.fold_zero, hy1, hy2]
  | succ n ih =>
    have ih' := ih (Nat.le_of_succ_le hy0)
    have ha := ih'.1
    have hb := ih'.2.1
    have hc := ih'.2.2.1
    have hget := ih'.2.2.2
    have hnlt : n < y0.size := Nat.lt_of_succ_le hy0
    have hns := hget n hnlt
    simp only [Nat.lt_irrefl, ↓reduceIte] at hns
    rw [Nat.fold_succ]
    change (unmixStep n _).1.size = _ ∧ (unmixStep n _).2.1.size = _ ∧
      (unmixStep n _).2.2.size = _ ∧ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [unmixStep]; rw [Array.size_setIfInBounds, ha]
    · dsimp only [unmixStep]; rw [Array.size_setIfInBounds, hb]
    · dsimp only [unmixStep]; rw [Array.size_setIfInBounds, hc]
    · intro j hj
      have hj' := hget j hj
      dsimp only [unmixStep]
      rw [hns.1, hns.2.1, hns.2.2]
      refine ⟨?_, ?_, ?_⟩
      · rw [getD_set _ n j _ (by rw [ha]; exact hnlt)]
        by_cases hnj : n = j
        · subst hnj; simp
        · have hiff : j < n + 1 ↔ j < n := by omega
          rw [ite_eq_right hnj, hj'.1]
          simp [hiff]
      · rw [getD_set _ n j _ (by rw [hb]; exact hnlt)]
        by_cases hnj : n = j
        · subst hnj; simp
        · have hiff : j < n + 1 ↔ j < n := by omega
          rw [ite_eq_right hnj, hj'.2.1]
          simp [hiff]
      · rw [getD_set _ n j _ (by rw [hc]; exact hnlt)]
        by_cases hnj : n = j
        · subst hnj; simp
        · have hiff : j < n + 1 ↔ j < n := by omega
          rw [ite_eq_right hnj, hj'.2.2]
          simp [hiff]

/-- spec 070 FR7, FR22: the inverse reversible color transform `unmixWhole` exactly inverts
`Encode.mixWhole` for all three integer planes of equal size. -/
theorem unmixWhole_mixWhole (a b c : Array Int) (hb : b.size = a.size) (hc : c.size = a.size) :
    let (y0, y1, y2) := Encode.mixWhole a b c
    unmixWhole y0 y1 y2 = (a, b, c) := by
  dsimp only [Encode.mixWhole, unmixWhole]
  let y0 := (Array.range a.size).map fun i => (a[i]?.getD 0 + 2 * b[i]?.getD 0 + c[i]?.getD 0) / 4
  let y1 := (Array.range a.size).map fun i => c[i]?.getD 0 - b[i]?.getD 0
  let y2 := (Array.range a.size).map fun i => a[i]?.getD 0 - b[i]?.getD 0
  have hs0 : y0.size = a.size := by simp [y0]
  have hs1 : y1.size = a.size := by simp [y1]
  have hs2 : y2.size = a.size := by simp [y2]
  have hspec := unmixWhole_step_eq a.size y0 y1 y2 (by rw [hs0]; exact Nat.le_refl _) (by rw [hs0, hs1]) (by rw [hs0, hs2])
  rw [hs0] at hspec
  have hconv : (y0.size.fold (fun i _ (st : Array Int × Array Int × Array Int) =>
      let (a, b, c) := st
      let (own, first, second) := (a[i]?.getD 0, b[i]?.getD 0, c[i]?.getD 0)
      let middle := own - (first + second) / 4
      (a.setIfInBounds i (second + middle), b.setIfInBounds i middle, c.setIfInBounds i (first + middle)))
      (y0, y1, y2)) = (a.size.fold (fun i _ st => unmixStep i st) (y0, y1, y2)) := by
    rw [hs0]
  change (y0.size.fold _ (y0, y1, y2)) = (a, b, c)
  rw [hconv]
  have hpoint : ∀ j, j < a.size →
      y0[j]?.getD 0 - (y1[j]?.getD 0 + y2[j]?.getD 0) / 4 = b[j]?.getD 0 ∧
      y2[j]?.getD 0 + b[j]?.getD 0 = a[j]?.getD 0 ∧
      y1[j]?.getD 0 + b[j]?.getD 0 = c[j]?.getD 0 := by
    intro j hj
    have hy0j : y0[j]?.getD 0 = (a[j]?.getD 0 + 2 * b[j]?.getD 0 + c[j]?.getD 0) / 4 := by
      simp [y0, Array.getElem?_map, Array.getElem?_range, ite_eq_left hj]
    have hy1j : y1[j]?.getD 0 = c[j]?.getD 0 - b[j]?.getD 0 := by
      simp [y1, Array.getElem?_map, Array.getElem?_range, ite_eq_left hj]
    have hy2j : y2[j]?.getD 0 = a[j]?.getD 0 - b[j]?.getD 0 := by
      simp [y2, Array.getElem?_map, Array.getElem?_range, ite_eq_left hj]
    rw [hy0j, hy1j, hy2j]
    exact ⟨by omega, by omega, by omega⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply array_int_ext hspec.1
    intro j hj
    rw [hspec.1] at hj
    have h := (hspec.2.2.2 j hj).1
    rw [ite_eq_left hj] at h
    rw [h, (hpoint j hj).1, (hpoint j hj).2.1]
  · apply array_int_ext (by rw [hspec.2.1, hb])
    intro j hj
    rw [hspec.2.1] at hj
    have h := (hspec.2.2.2 j hj).2.1
    rw [ite_eq_left hj] at h
    rw [h, (hpoint j hj).1]
  · apply array_int_ext (by rw [hspec.2.2.1, hc])
    intro j hj
    rw [hspec.2.2.1] at hj
    have h := (hspec.2.2.2 j hj).2.2
    rw [ite_eq_left hj] at h
    rw [h, (hpoint j hj).1, (hpoint j hj).2.2]

/-- spec 070 FR7, FR22: `unmixed` on three transformable whole components exactly inverts
`Encode.mixWhole`. -/
theorem unmixed_mixWhole (own : Array TileComponent) (a b c : Array Int) (rest : Array Samples)
    (htrans : areTransformable own = true)
    (hb : b.size = a.size) (hc : c.size = a.size) :
    let (y0, y1, y2) := Encode.mixWhole a b c
    unmixed own (#[.whole y0, .whole y1, .whole y2] ++ rest) =
      .ok (#[.whole a, .whole b, .whole c] ++ rest) := by
  dsimp only
  unfold unmixed
  simp only [htrans, Array.toList_append]
  have htake : (([Samples.whole (Encode.mixWhole a b c).1, Samples.whole (Encode.mixWhole a b c).2.1,
      Samples.whole (Encode.mixWhole a b c).2.2] : List Samples) ++ rest.toList).take 3 =
      [Samples.whole (Encode.mixWhole a b c).1, Samples.whole (Encode.mixWhole a b c).2.1,
       Samples.whole (Encode.mixWhole a b c).2.2] := rfl
  rw [htake]
  have hu := unmixWhole_mixWhole a b c hb hc
  dsimp only at hu ⊢
  rw [hu]
  congr 1
  have h0_lt : 0 < (#[Samples.whole (Encode.mixWhole a b c).1, Samples.whole (Encode.mixWhole a b c).2.1,
      Samples.whole (Encode.mixWhole a b c).2.2] ++ rest).size := by simp; omega
  have h1_lt : 1 < (#[Samples.whole (Encode.mixWhole a b c).1, Samples.whole (Encode.mixWhole a b c).2.1,
      Samples.whole (Encode.mixWhole a b c).2.2] ++ rest).size := by simp; omega
  have h2_lt : 2 < (#[Samples.whole (Encode.mixWhole a b c).1, Samples.whole (Encode.mixWhole a b c).2.1,
      Samples.whole (Encode.mixWhole a b c).2.2] ++ rest).size := by simp; omega
  apply Array.ext (by simp)
  intro i hi1 hi2
  have hget : (((((#[Samples.whole (Encode.mixWhole a b c).1, Samples.whole (Encode.mixWhole a b c).2.1,
      Samples.whole (Encode.mixWhole a b c).2.2] ++ rest).setIfInBounds 0 (.whole a)).setIfInBounds 1 (.whole b)).setIfInBounds 2 (.whole c))[i]?) =
      (#[Samples.whole a, Samples.whole b, Samples.whole c] ++ rest)[i]? := by
    match i with
    | 0 =>
      rw [Array.getElem?_setIfInBounds_ne (by decide), Array.getElem?_setIfInBounds_ne (by decide),
          Array.getElem?_setIfInBounds_self, ite_eq_left h0_lt]
      rw [Array.getElem?_append_left (by simp)]; rfl
    | 1 =>
      rw [Array.getElem?_setIfInBounds_ne (by decide), Array.getElem?_setIfInBounds_self,
          ite_eq_left (by rw [Array.size_setIfInBounds]; exact h1_lt)]
      rw [Array.getElem?_append_left (by simp)]; rfl
    | 2 =>
      rw [Array.getElem?_setIfInBounds_self,
          ite_eq_left (by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact h2_lt)]
      rw [Array.getElem?_append_left (by simp)]; rfl
    | n + 3 =>
      rw [Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_ne (by omega),
          Array.getElem?_setIfInBounds_ne (by omega),
          Array.getElem?_append_right (by simp), Array.getElem?_append_right (by simp)]
      simp
  simp only [Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hi2, Option.some.injEq] at hget
  exact hget

/-! ## 3. Reversible 5/3 Wavelet Transform (Annex F) -/

/-! ### 3a. Infinite mirror-symmetric lifting algebra -/

private def symLiftOdd (f : Int → Int) (j : Int) : Int :=
  if j % 2 = 1 then f j - (f (j - 1) + f (j + 1)) / 2 else f j

private def symLiftEven (f : Int → Int) (j : Int) : Int :=
  if j % 2 = 0 then f j + (f (j - 1) + f (j + 1) + 2) / 4 else f j

private def symUnliftEven (f : Int → Int) (j : Int) : Int :=
  if j % 2 = 0 then f j - (f (j - 1) + f (j + 1) + 2) / 4 else f j

private def symUnliftOdd (f : Int → Int) (j : Int) : Int :=
  if j % 2 = 1 then f j + (f (j - 1) + f (j + 1)) / 2 else f j

private theorem symUnliftEven_symLiftEven (f : Int → Int) (j : Int) :
    symUnliftEven (symLiftEven f) j = f j := by
  unfold symUnliftEven symLiftEven
  by_cases h : j % 2 = 0
  · have hm : (j - 1) % 2 ≠ 0 := by omega
    have hp : (j + 1) % 2 ≠ 0 := by omega
    simp [h, hm, hp]
  · simp [h]

private theorem symUnliftOdd_symLiftOdd (f : Int → Int) (j : Int) :
    symUnliftOdd (symLiftOdd f) j = f j := by
  unfold symUnliftOdd symLiftOdd
  by_cases h : j % 2 = 1
  · have hm : (j - 1) % 2 ≠ 1 := by omega
    have hp : (j + 1) % 2 ≠ 1 := by omega
    simp [h, hm, hp]
  · simp [h]

private theorem symUnlift_symLift (f : Int → Int) (j : Int) :
    symUnliftOdd (symUnliftEven (symLiftEven (symLiftOdd f))) j = f j := by
  have heq : symUnliftEven (symLiftEven (symLiftOdd f)) = symLiftOdd f := by
    funext k; exact symUnliftEven_symLiftEven (symLiftOdd f) k
  rw [heq]
  exact symUnliftOdd_symLiftOdd f j

private theorem symLiftOdd_even_sym (f : Int → Int) (c : Int)
    (hsym : ∀ j, f (2 * c - j) = f j) (j : Int) :
    symLiftOdd f (2 * c - j) = symLiftOdd f j := by
  unfold symLiftOdd
  have hmod : (2 * c - j) % 2 = j % 2 := by omega
  have h1 : 2 * c - j - 1 = 2 * c - (j + 1) := by omega
  have h2 : 2 * c - j + 1 = 2 * c - (j - 1) := by omega
  rw [hmod, hsym j, h1, h2, hsym (j + 1), hsym (j - 1)]
  by_cases h : j % 2 = 1
  · simp only [h, ↓reduceIte]; congr 2; omega
  · simp only [h, ↓reduceIte]

private theorem symLiftEven_even_sym (f : Int → Int) (c : Int)
    (hsym : ∀ j, f (2 * c - j) = f j) (j : Int) :
    symLiftEven f (2 * c - j) = symLiftEven f j := by
  unfold symLiftEven
  have hmod : (2 * c - j) % 2 = j % 2 := by omega
  have h1 : 2 * c - j - 1 = 2 * c - (j + 1) := by omega
  have h2 : 2 * c - j + 1 = 2 * c - (j - 1) := by omega
  rw [hmod, hsym j, h1, h2, hsym (j + 1), hsym (j - 1)]
  by_cases h : j % 2 = 0
  · simp only [h, ↓reduceIte]; congr 2; omega
  · simp only [h, ↓reduceIte]

/-! ### 3b. Mirror extension (`PSE_O`, F-4) -/

private theorem mirrored_eq_min (count : Nat) (i : Int) (hcount : 2 ≤ count) :
    mirrored count i = (min (i % (2 * (count - 1 : Nat) : Int)) ((2 * (count - 1 : Nat) : Int) - i % (2 * (count - 1 : Nat) : Int))).toNat := by
  unfold mirrored
  dsimp only
  have hp : (2 * ((count : Int) - 1)) = (2 * (count - 1 : Nat) : Int) := by omega
  rw [hp]

private theorem mirrored_eq_self (count k : Nat) (hcount : 2 ≤ count) (hk : k < count) :
    mirrored count k = k := by
  rw [mirrored_eq_min count k hcount]
  have hmod : (k : Int) % (2 * (count - 1 : Nat) : Int) = k :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]
  omega

private theorem mirrored_neg (count : Nat) (i : Int) (hcount : 2 ≤ count) :
    mirrored count (-i) = mirrored count i := by
  rw [mirrored_eq_min count (-i) hcount, mirrored_eq_min count i hcount]
  let p : Int := 2 * (count - 1 : Nat)
  have hp : 0 < p := by omega
  have hlo : 0 ≤ i % p := Int.emod_nonneg i (by omega)
  have hhi : i % p < p := Int.emod_lt_of_pos i hp
  have hn : (-i) % p = if i % p = 0 then 0 else p - i % p := by
    by_cases h0 : i % p = 0
    · rw [ite_eq_left h0]
      have hd : i = p * (i / p) := by
        have h := Int.emod_add_mul_ediv i p; omega
      have hneg : -i = p * (-(i / p)) := by rw [Int.mul_neg]; omega
      rw [hneg, Int.mul_emod_right]
    · rw [ite_eq_right h0]
      have hd : i = i % p + p * (i / p) := (Int.emod_add_mul_ediv i p).symm
      have : -i = (p - i % p) + p * (-(i / p) - 1) := by
        rw [Int.mul_sub, Int.mul_one, Int.mul_neg]; omega
      rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  change (min ((-i) % p) (p - (-i) % p)).toNat = (min (i % p) (p - i % p)).toNat
  rw [hn]
  by_cases h0 : i % p = 0
  · rw [ite_eq_left h0, h0]
  · rw [ite_eq_right h0]; omega

private theorem mirrored_right (count : Nat) (i : Int) (hcount : 2 ≤ count) :
    mirrored count (2 * ((count : Int) - 1) - i) = mirrored count i := by
  have hn := mirrored_neg count i hcount
  rw [mirrored_eq_min count _ hcount, mirrored_eq_min count i hcount]
  rw [mirrored_eq_min count (-i) hcount, mirrored_eq_min count i hcount] at hn
  have hper : (2 * ((count : Int) - 1) - i) % (2 * (count - 1 : Nat) : Int) =
      (-i) % (2 * (count - 1 : Nat) : Int) := by
    have hsum : 2 * ((count : Int) - 1) - i = (-i) + (2 * (count - 1 : Nat) : Int) * 1 := by omega
    rw [hsum, Int.add_mul_emod_self_left]
  rw [hper]
  exact hn

private theorem mirrored_lt (count : Nat) (i : Int) (hcount : 2 ≤ count) :
    mirrored count i < count := by
  rw [mirrored_eq_min count i hcount]
  have hp : (0 : Int) < 2 * (count - 1 : Nat) := by omega
  have hlo : 0 ≤ i % (2 * (count - 1 : Nat) : Int) := Int.emod_nonneg i (by omega)
  have hhi : i % (2 * (count - 1 : Nat) : Int) < (2 * (count - 1 : Nat) : Int) :=
    Int.emod_lt_of_pos i hp
  omega

private def extSignal (count : Nat) (get : Nat → Int) (i0 : Nat) (j : Int) : Int :=
  get (mirrored count (j - i0))

private theorem extSignal_eq_self (count : Nat) (get : Nat → Int) (i0 k : Nat)
    (hcount : 2 ≤ count) (hk : k < count) :
    extSignal count get i0 (i0 + k) = get k := by
  unfold extSignal
  have hsub : ((i0 : Int) + k - i0) = k := by omega
  rw [hsub, mirrored_eq_self count k hcount hk]

private theorem extSignal_sym_left (count : Nat) (get : Nat → Int) (i0 : Nat) (hcount : 2 ≤ count) :
    ∀ j, extSignal count get i0 (2 * (i0 : Int) - j) = extSignal count get i0 j := by
  intro j
  unfold extSignal
  have hsub : 2 * (i0 : Int) - j - i0 = -(j - i0) := by omega
  rw [hsub, mirrored_neg count (j - i0) hcount]

private theorem extSignal_sym_right (count : Nat) (get : Nat → Int) (i0 : Nat) (hcount : 2 ≤ count) :
    ∀ j, extSignal count get i0 (2 * ((i0 : Int) + (count - 1)) - j) = extSignal count get i0 j := by
  intro j
  unfold extSignal
  have hsub : 2 * ((i0 : Int) + (count - 1)) - j - i0 = 2 * ((count : Int) - 1) - (j - i0) := by omega
  rw [hsub, mirrored_right count (j - i0) hcount]

private theorem sym_unique_ext (count : Nat) (f : Int → Int) (i0 : Nat) (hcount : 2 ≤ count)
    (hleft : ∀ j, f (2 * (i0 : Int) - j) = f j)
    (hright : ∀ j, f (2 * ((i0 : Int) + (count - 1)) - j) = f j) :
    ∀ j, f j = extSignal count (fun k => f (i0 + k)) i0 j := by
  intro j
  unfold extSignal
  rw [mirrored_eq_min count (j - i0) hcount]
  dsimp only
  let p : Int := 2 * (count - 1 : Nat)
  have hp : 0 < p := by omega
  have hper : ∀ x, f (x + p) = f x := by
    intro x
    calc f (x + p)
        = f (2 * ((i0 : Int) + (count - 1)) - (2 * (i0 : Int) - x)) := by congr 1; omega
      _ = f (2 * (i0 : Int) - x) := hright _
      _ = f x := hleft _
  have hper_nat : ∀ x (k : Nat), f (x + (k : Int) * p) = f x := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih =>
      have hx : x + ((k + 1 : Nat) : Int) * p = (x + (k : Int) * p) + p := by
        rw [Int.natCast_succ, Int.add_mul, Int.one_mul]; omega
      rw [hx, hper, ih]
  have hper_int : ∀ x (q : Int), f (x + q * p) = f x := by
    intro x q
    cases q with
    | ofNat k => exact hper_nat x k
    | negSucc k =>
      have h := hper_nat (x + Int.negSucc k * p) (k + 1)
      have h0 : x + Int.negSucc k * p + ((k + 1 : Nat) : Int) * p = x := by
        rw [Int.add_assoc, ← Int.add_mul]
        have hz : Int.negSucc k + ((k + 1 : Nat) : Int) = 0 := by omega
        rw [hz, Int.zero_mul, Int.add_zero]
      rw [h0] at h
      exact h.symm
  let r := (j - i0) % p
  have hlo : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hhi : r < p := Int.emod_lt_of_pos _ hp
  have hj_eq : j = ((i0 : Int) + r) + ((j - i0) / p) * p := by
    have hdiv := Int.emod_add_mul_ediv (j - i0) p
    rw [Int.mul_comm p] at hdiv
    omega
  have hlhs : f j = f ((i0 : Int) + r) := by
    have h1 : f j = f (((i0 : Int) + r) + ((j - i0) / p) * p) := congrArg f hj_eq
    rw [h1, hper_int]
  rw [hlhs]
  have hmin_eq : f ((i0 : Int) + r) = f ((i0 : Int) + ↑(min r (p - r)).toNat) := by
    by_cases hle : r ≤ p - r
    · have hcast : (↑(min r (p - r)).toNat : Int) = r := by omega
      rw [hcast]
    · have hcast : (↑(min r (p - r)).toNat : Int) = p - r := by omega
      rw [hcast]
      have h1 : (i0 : Int) + r = 2 * ((i0 : Int) + (count - 1)) - ((i0 : Int) + (p - r)) := by omega
      rw [h1, hright]
  exact hmin_eq

/-! ### 3c. `lift` specification on `Array Int` -/

private theorem lift_size (line : Array Int) (first count : Nat)
    (of : Int → Int → Int → Int) :
    (lift line first count of).size = line.size :=
  fold_size_array count line _ fun _ _ a => by simp [store_set_int]

private theorem lift_get_spec (line : Array Int) (first count : Nat)
    (of : Int → Int → Int → Int)
    (hbound : first + 2 * (count - 1) < line.size ∨ count = 0) :
    ∀ j, j < line.size →
      (lift line first count of)[j]?.getD 0 =
        if first ≤ j ∧ j < first + 2 * count ∧ (j - first) % 2 = 0
        then of (line[j]?.getD 0) (line[j - 1]?.getD 0) (line[j + 1]?.getD 0)
        else line[j]?.getD 0 := by
  induction count with
  | zero =>
    intro j _
    unfold lift; rw [Nat.fold_zero]
    have hfalse : ¬ (first ≤ j ∧ j < first + 2 * 0 ∧ (j - first) % 2 = 0) := by omega
    rw [ite_eq_right hfalse]
  | succ count ih =>
    have hlast : first + 2 * count < line.size := by
      rcases hbound with h | h <;> omega
    have ih' := ih (Or.inl (by omega))
    intro j hj
    have hstep : lift line first (count + 1) of =
        (lift line first count of).setIfInBounds (first + 2 * count)
          (of ((lift line first count of)[first + 2 * count]?.getD 0)
              ((lift line first count of)[first + 2 * count - 1]?.getD 0)
              ((lift line first count of)[first + 2 * count + 1]?.getD 0)) := by
      unfold lift; rw [Nat.fold_succ]; rfl
    rw [hstep]
    have hprev_size : (lift line first count of).size = line.size := lift_size line first count of
    have hp_lt : first + 2 * count < (lift line first count of).size := by rw [hprev_size]; exact hlast
    rw [getD_set _ _ _ _ hp_lt]
    by_cases heq : first + 2 * count = j
    · subst heq
      have hself : (lift line first count of)[first + 2 * count]?.getD 0 =
          line[first + 2 * count]?.getD 0 := by
        rw [ih' (first + 2 * count) hlast]
        have hlt : ¬ (first + 2 * count < first + 2 * count) := Nat.lt_irrefl _
        simp [hlt]
      have hprev : (lift line first count of)[first + 2 * count - 1]?.getD 0 =
          line[first + 2 * count - 1]?.getD 0 := by
        by_cases h0 : first + 2 * count = 0
        · have hf0 : first = 0 := by omega
          have hc0 : count = 0 := by omega
          subst hf0; subst hc0
          simp [lift, Nat.fold_zero]
        · rw [ih' (first + 2 * count - 1) (by omega)]
          have hcond : ¬ (first ≤ first + 2 * count - 1 ∧ first + 2 * count - 1 < first + 2 * count ∧
              (first + 2 * count - 1 - first) % 2 = 0) := by omega
          simp [hcond]
      have hnext : (lift line first count of)[first + 2 * count + 1]?.getD 0 =
          line[first + 2 * count + 1]?.getD 0 := by
        by_cases hn : first + 2 * count + 1 < line.size
        · rw [ih' (first + 2 * count + 1) hn]
          have hcond : ¬ (first + 2 * count + 1 < first + 2 * count) := by omega
          simp [hcond]
        · have hn' : ¬ (first + 2 * count + 1 < (lift line first count of).size) := by
            rw [hprev_size]; exact hn
          rw [Array.getElem?_eq_none (Nat.le_of_not_lt hn'),
              Array.getElem?_eq_none (Nat.le_of_not_lt hn)]
      have hcond : first ≤ first + 2 * count ∧ first + 2 * count < first + 2 * (count + 1) ∧
          (first + 2 * count - first) % 2 = 0 := by omega
      rw [ite_eq_left rfl, ite_eq_left hcond, hself, hprev, hnext]
    · rw [ite_eq_right heq, ih' j hj]
      have hiff : (first ≤ j ∧ j < first + 2 * count ∧ (j - first) % 2 = 0) ↔
          (first ≤ j ∧ j < first + 2 * (count + 1) ∧ (j - first) % 2 = 0) := by omega
      simp only [hiff]

/-! ### 3d. Extension buffer characterization -/

private theorem fill_line_spec (plane line : Array Int) (i0 count first step left right : Nat)
    (hcount : 2 ≤ count) (hroom : left + count + right ≤ line.size) :
    let line1 := count.fold (init := line) fun k _ line =>
      Store.set line (left + k) (Store.get plane (first + k * step))
    let line2 := left.fold (init := line1) fun k _ line =>
      Store.set line k (Store.get line (left + mirrored count ((k : Int) - left)))
    let line3 := right.fold (init := line2) fun k _ line =>
      Store.set line (left + count + k) (Store.get line (left + mirrored count (count + k)))
    line3.size = line.size ∧
    ∀ p, p < left + count + right →
      line3[p]?.getD 0 = extSignal count (fun j => plane[first + j * step]?.getD 0) i0 (i0 + p - left) := by
  have hfill1 : ∀ (n : Nat), n ≤ count →
      (n.fold (init := line) fun k _ l => Store.set l (left + k) (Store.get plane (first + k * step))).size = line.size ∧
      ∀ p, left ≤ p → p < left + n →
        (n.fold (init := line) fun k _ l => Store.set l (left + k) (Store.get plane (first + k * step)))[p]?.getD 0 =
          plane[first + (p - left) * step]?.getD 0 := by
    intro n hn
    induction n with
    | zero => exact ⟨rfl, fun _ h1 h2 => by omega⟩
    | succ n ih =>
      have ih' := ih (Nat.le_of_succ_le hn)
      rw [Nat.fold_succ]
      refine ⟨by rw [store_set_int, Array.size_setIfInBounds, ih'.1], ?_⟩
      intro p h1 h2
      rw [store_set_int, getD_set _ _ _ _ (by rw [ih'.1]; omega)]
      by_cases hp : left + n = p
      · subst hp; simp [store_get_int]
      · rw [ite_eq_right hp]; exact ih'.2 p h1 (by omega)
  have h1 := hfill1 count (Nat.le_refl _)
  let line1 := count.fold (init := line) fun k _ l => Store.set l (left + k) (Store.get plane (first + k * step))
  have hfill2 : ∀ (n : Nat), n ≤ left →
      (n.fold (init := line1) fun k _ l => Store.set l k (Store.get l (left + mirrored count ((k : Int) - left)))).size = line.size ∧
      (∀ p, left ≤ p → p < left + count →
        (n.fold (init := line1) fun k _ l => Store.set l k (Store.get l (left + mirrored count ((k : Int) - left))))[p]?.getD 0 =
          plane[first + (p - left) * step]?.getD 0) ∧
      (∀ p, p < n →
        (n.fold (init := line1) fun k _ l => Store.set l k (Store.get l (left + mirrored count ((k : Int) - left))))[p]?.getD 0 =
          extSignal count (fun j => plane[first + j * step]?.getD 0) i0 (i0 + p - left)) := by
    intro n hn
    induction n with
    | zero => exact ⟨h1.1, h1.2, fun _ h => by omega⟩
    | succ n ih =>
      have ih' := ih (Nat.le_of_succ_le hn)
      rw [Nat.fold_succ]
      refine ⟨by rw [store_set_int, Array.size_setIfInBounds, ih'.1], ?_, ?_⟩
      · intro p hp1 hp2
        rw [store_set_int, getD_set_ne _ _ _ _ (by omega)]
        exact ih'.2.1 p hp1 hp2
      · intro p hp
        rw [store_set_int, getD_set _ _ _ _ (by rw [ih'.1]; omega)]
        by_cases hnp : n = p
        · subst hnp
          rw [ite_eq_left rfl, store_get_int]
          have hm : mirrored count ((n : Int) - left) < count := mirrored_lt count _ hcount
          rw [ih'.2.1 (left + mirrored count ((n : Int) - left)) (by omega) (by omega)]
          unfold extSignal
          have hsub : ((i0 : Int) + ↑n - ↑left) - ↑i0 = (n : Int) - ↑left := by omega
          rw [hsub]
          have hsub2 : left + mirrored count ((n : Int) - left) - left = mirrored count ((n : Int) - left) := by omega
          rw [hsub2]
        · rw [ite_eq_right hnp]; exact ih'.2.2 p (by omega)
  have h2 := hfill2 left (Nat.le_refl _)
  let line2 := left.fold (init := line1) fun k _ l => Store.set l k (Store.get l (left + mirrored count ((k : Int) - left)))
  have hfill3 : ∀ (n : Nat), n ≤ right →
      (n.fold (init := line2) fun k _ l => Store.set l (left + count + k) (Store.get l (left + mirrored count (count + k)))).size = line.size ∧
      (∀ p, p < left + count + n →
        (n.fold (init := line2) fun k _ l => Store.set l (left + count + k) (Store.get l (left + mirrored count (count + k))))[p]?.getD 0 =
          extSignal count (fun j => plane[first + j * step]?.getD 0) i0 (i0 + p - left)) := by
    intro n hn
    induction n with
    | zero =>
      rw [Nat.fold_zero]
      refine ⟨h2.1, ?_⟩
      intro p hp
      by_cases hpl : p < left
      · exact h2.2.2 p hpl
      · rw [h2.2.1 p (by omega) (by omega)]
        symm
        have he := extSignal_eq_self count (fun j => plane[first + j * step]?.getD 0) i0 (p - left) hcount (by omega)
        have hidx : (i0 : Int) + ↑(p - left) = (i0 : Int) + ↑p - ↑left := by omega
        rw [hidx] at he
        exact he
    | succ n ih =>
      have ih' := ih (Nat.le_of_succ_le hn)
      rw [Nat.fold_succ]
      refine ⟨by rw [store_set_int, Array.size_setIfInBounds, ih'.1], ?_⟩
      intro p hp
      rw [store_set_int, getD_set _ _ _ _ (by rw [ih'.1]; omega)]
      by_cases hnp : left + count + n = p
      · subst hnp
        rw [ite_eq_left rfl, store_get_int]
        have hm : mirrored count ((count : Int) + n) < count := mirrored_lt count _ hcount
        rw [ih'.2 (left + mirrored count ((count : Int) + n)) (by omega)]
        unfold extSignal
        have hsub : ((i0 : Int) + ↑(left + count + n) - ↑left) - ↑i0 = (count : Int) + ↑n := by omega
        have hsub2 : ((i0 : Int) + ↑(left + mirrored count ((count : Int) + n)) - ↑left) - ↑i0 = ↑(mirrored count ((count : Int) + n)) := by omega
        rw [hsub, hsub2, mirrored_eq_self count _ hcount hm]
      · rw [ite_eq_right hnp]; exact ih'.2 p (by omega)
  exact hfill3 right (Nat.le_refl _)

/-! ### 3e. `throughLine` specs for `forward53` and `inverse53` -/

private theorem throughLine_size_snd (filter : Filter (Array Int) Int) (i0 count first step : Nat)
    (plane line : Array Int) (happly : ∀ a b l, (filter.apply a b l).size = l.size) :
    (throughLine filter i0 count first step (plane, line)).2.size = line.size := by
  unfold throughLine
  dsimp only
  split
  · split <;> rfl
  · dsimp only
    rw [happly]
    have h1 := fold_size_array count line
      (fun k _ l => Store.set l ((filter.extension i0 (i0 + count)).1 + k) (Store.get plane (first + k * step)))
      (fun _ _ a => by rw [store_set_int, Array.size_setIfInBounds])
    have h2 := fold_size_array (filter.extension i0 (i0 + count)).1
      (count.fold (init := line) fun k _ l => Store.set l ((filter.extension i0 (i0 + count)).1 + k) (Store.get plane (first + k * step)))
      (fun k _ l => Store.set l k (Store.get l ((filter.extension i0 (i0 + count)).1 + mirrored count ((k : Int) - (filter.extension i0 (i0 + count)).1))))
      (fun _ _ a => by rw [store_set_int, Array.size_setIfInBounds])
    have h3 := fold_size_array (filter.extension i0 (i0 + count)).2
      ((filter.extension i0 (i0 + count)).1.fold (init := count.fold (init := line) fun k _ l => Store.set l ((filter.extension i0 (i0 + count)).1 + k) (Store.get plane (first + k * step))) fun k _ l => Store.set l k (Store.get l ((filter.extension i0 (i0 + count)).1 + mirrored count ((k : Int) - (filter.extension i0 (i0 + count)).1))))
      (fun k _ l => Store.set l ((filter.extension i0 (i0 + count)).1 + count + k) (Store.get l ((filter.extension i0 (i0 + count)).1 + mirrored count (count + k))))
      (fun _ _ a => by rw [store_set_int, Array.size_setIfInBounds])
    rw [h3, h2, h1]

private theorem throughLine_size_fst (filter : Filter (Array Int) Int) (i0 count first step : Nat)
    (plane line : Array Int) :
    (throughLine filter i0 count first step (plane, line)).1.size = plane.size := by
  unfold throughLine
  dsimp only
  split
  · split
    · rfl
    · rw [store_set_int, Array.size_setIfInBounds]
  · dsimp only
    exact fold_size_array count plane _ (fun _ _ a => by rw [store_set_int, Array.size_setIfInBounds])

private theorem filter53_size (pairs : Nat) (line : Array Int) :
    (filter53 pairs line).size = line.size := by
  unfold filter53; simp [lift_size]

private theorem unfilter53_size (pairs : Nat) (line : Array Int) :
    (unfilter53 pairs line).size = line.size := by
  unfold unfilter53; simp [lift_size]

private theorem forward53_ext_eq (i0 count : Nat) :
    forward53.extension i0 (i0 + count) =
      (if i0 % 2 = 0 then 2 else 1, if (i0 + count) % 2 = 0 then 1 else 2) := by
  unfold forward53 extensionOf Gen.forwardExtension
  simp only [↓reduceIte]
  split <;> split <;> rfl

private theorem inverse53_ext_eq (i0 count : Nat) :
    inverse53.extension i0 (i0 + count) =
      (if i0 % 2 = 0 then 1 else 2, if (i0 + count) % 2 = 0 then 2 else 1) := by
  unfold inverse53 extensionOf Gen.inverseExtension
  simp only [↓reduceIte]
  split <;> split <;> rfl

private theorem forward53_ext_bounds (i0 count : Nat) (hcount : 2 ≤ count) :
    let left := (forward53.extension i0 (i0 + count)).1
    let right := (forward53.extension i0 (i0 + count)).2
    let pairs := overUp (i0 + count) 2 - overUp i0 2
    left + count + right ≤ count + 4 ∧
    ((i0 : Int) + 1 - left) % 2 = 1 ∧
    ((i0 : Int) + 2 - left) % 2 = 0 ∧
    2 + 2 * pairs < left + count + right ∧
    2 + 2 * (pairs - 1) < left + count + right ∧
    left + count ≤ 2 + 2 * pairs ∧
    left + count + right = 2 * pairs + 3 ∧
    1 ≤ left := by
  rw [forward53_ext_eq]
  dsimp only [overUp]
  by_cases h0 : i0 % 2 = 0 <;> by_cases h1 : (i0 + count) % 2 = 0 <;> simp [h0, h1] <;> omega

private theorem inverse53_ext_bounds (i0 count : Nat) (hcount : 2 ≤ count) :
    let left := (inverse53.extension i0 (i0 + count)).1
    let right := (inverse53.extension i0 (i0 + count)).2
    let pairs := (i0 + count) / 2 - i0 / 2
    left + count + right ≤ count + 4 ∧
    ((i0 : Int) + 1 - left) % 2 = 0 ∧
    ((i0 : Int) + 2 - left) % 2 = 1 ∧
    2 + 2 * pairs < left + count + right ∧
    2 + 2 * (pairs - 1) < left + count + right ∧
    left + count ≤ 2 + 2 * pairs ∧
    left + count + right = 2 * pairs + 3 ∧
    1 ≤ left := by
  rw [inverse53_ext_eq]
  by_cases h0 : i0 % 2 = 0 <;> by_cases h1 : (i0 + count) % 2 = 0 <;> simp [h0, h1] <;> omega

private theorem write_back_spec (plane line : Array Int) (count first step left : Nat)
    (hstep : 1 ≤ step) :
    let out := count.fold (init := plane) fun k _ plane =>
      Store.set plane (first + k * step) (Store.get line (left + k))
    out.size = plane.size ∧
    (∀ k, k < count → first + k * step < plane.size →
      out[first + k * step]?.getD 0 = line[left + k]?.getD 0) ∧
    (∀ p, (∀ k, k < count → first + k * step ≠ p) → out[p]?.getD 0 = plane[p]?.getD 0) := by
  induction count with
  | zero => simp [Nat.fold_zero]
  | succ count ih =>
    rw [Nat.fold_succ]
    refine ⟨by rw [store_set_int, Array.size_setIfInBounds, ih.1], ?_, ?_⟩
    · intro k hk hp
      by_cases hkc : k = count
      · subst hkc
        rw [store_set_int, getD_set_self _ _ _ (by rw [ih.1]; exact hp)]
        rfl
      · have hne : first + count * step ≠ first + k * step := by
          intro heq
          have hm : count * step = k * step := by omega
          exact hkc (Nat.eq_of_mul_eq_mul_right (by omega : 0 < step) hm).symm
        rw [store_set_int, getD_set_ne _ _ _ _ hne]
        exact ih.2.1 k (by omega) hp
    · intro p hp
      rw [store_set_int, getD_set_ne _ _ _ _ (hp count (Nat.lt_succ_self _))]
      exact ih.2.2 p fun k hk => hp k (Nat.lt_succ_of_lt hk)

private theorem throughLine_forward53_spec (i0 count first step : Nat) (plane line : Array Int)
    (hcount : 2 ≤ count) (hstep : 1 ≤ step) (hline : count + 4 ≤ line.size) :
    let out := (throughLine forward53 i0 count first step (plane, line)).1
    let f := extSignal count (fun j => plane[first + j * step]?.getD 0) i0
    out.size = plane.size ∧
    (∀ k, k < count → first + k * step < plane.size →
      out[first + k * step]?.getD 0 = symLiftEven (symLiftOdd f) (i0 + k)) ∧
    (∀ p, (∀ k, k < count → first + k * step ≠ p) → out[p]?.getD 0 = plane[p]?.getD 0) := by
  have hb := forward53_ext_bounds i0 count hcount
  dsimp only at hb
  have hsum := hb.1
  have hpar1 := hb.2.1
  have hpar2 := hb.2.2.1
  have hb1 := hb.2.2.2.1
  have hb2 := hb.2.2.2.2.1
  have hb_hi := hb.2.2.2.2.2.1
  have hb1_hi := hb.2.2.2.2.2.2.1
  have hl1 := hb.2.2.2.2.2.2.2
  let left := (forward53.extension i0 (i0 + count)).1
  let right := (forward53.extension i0 (i0 + count)).2
  let pairs := overUp (i0 + count) 2 - overUp i0 2
  have hleft_eq : left = (forward53.extension i0 (i0 + count)).1 := rfl
  have hright_eq : right = (forward53.extension i0 (i0 + count)).2 := rfl
  have hpairs_eq : pairs = overUp (i0 + count) 2 - overUp i0 2 := rfl
  let f := extSignal count (fun j => plane[first + j * step]?.getD 0) i0
  have hnc1 : count ≠ 1 := by omega
  have hfspec := fill_line_spec plane line i0 count first step left right hcount (by omega)
  let l3 := right.fold (init := left.fold (init := count.fold (init := line) fun k _ l =>
    Store.set l (left + k) (Store.get plane (first + k * step))) fun k _ l =>
    Store.set l k (Store.get l (left + mirrored count ((k : Int) - left)))) fun k _ l =>
    Store.set l (left + count + k) (Store.get l (left + mirrored count (count + k)))
  have hl3_sz : l3.size = line.size := hfspec.1
  have hl3_get : ∀ p, p < left + count + right → l3[p]?.getD 0 = f (i0 + p - left) := hfspec.2
  have hstep1_get : ∀ p, p < left + count + right →
      (lift l3 1 (pairs + 1) fun own before behind => own - (before + behind) / 2)[p]?.getD 0 =
        symLiftOdd f (i0 + p - left) := by
    intro p hp
    rw [lift_get_spec l3 1 (pairs + 1) _ (Or.inl (by omega)) p (by omega)]
    by_cases hcond : 1 ≤ p ∧ p < 1 + 2 * (pairs + 1) ∧ (p - 1) % 2 = 0
    · rw [ite_eq_left hcond, hl3_get p hp, hl3_get (p - 1) (by omega), hl3_get (p + 1) (by omega)]
      have hodd : ((i0 : Int) + p - left) % 2 = 1 := by omega
      have hjm : ((i0 : Int) + ↑(p - 1) - left) = (i0 : Int) + p - left - 1 := by omega
      have hjp : ((i0 : Int) + ↑(p + 1) - left) = (i0 : Int) + p - left + 1 := by omega
      rw [hjm, hjp]; unfold symLiftOdd; rw [ite_eq_left hodd]
    · rw [ite_eq_right hcond, hl3_get p hp]
      have heven : ((i0 : Int) + p - left) % 2 ≠ 1 := by omega
      unfold symLiftOdd; rw [ite_eq_right heven]
  let l4 := lift l3 1 (pairs + 1) fun own before behind => own - (before + behind) / 2
  have hl4_sz : l4.size = line.size := by rw [lift_size, hl3_sz]
  have hstep2_get : ∀ p, left ≤ p → p < left + count →
      (lift l4 2 pairs fun own before behind => own + (before + behind + 2) / 4)[p]?.getD 0 =
        symLiftEven (symLiftOdd f) (i0 + p - left) := by
    intro p hpl hph
    have hb_p : 2 + 2 * (pairs - 1) < l4.size ∨ pairs = 0 := by
      by_cases hp0 : pairs = 0
      · exact Or.inr hp0
      · exact Or.inl (by omega)
    rw [lift_get_spec l4 2 pairs _ hb_p p (by omega)]
    by_cases hcond : 2 ≤ p ∧ p < 2 + 2 * pairs ∧ (p - 2) % 2 = 0
    · rw [ite_eq_left hcond, hstep1_get p (by omega), hstep1_get (p - 1) (by omega), hstep1_get (p + 1) (by omega)]
      have heven : ((i0 : Int) + p - left) % 2 = 0 := by omega
      have hjm : ((i0 : Int) + ↑(p - 1) - left) = (i0 : Int) + p - left - 1 := by omega
      have hjp : ((i0 : Int) + ↑(p + 1) - left) = (i0 : Int) + p - left + 1 := by omega
      rw [hjm, hjp]; unfold symLiftEven; rw [ite_eq_left heven]
    · rw [ite_eq_right hcond, hstep1_get p (by omega)]
      have hodd : ((i0 : Int) + p - left) % 2 ≠ 0 := by omega
      unfold symLiftEven; rw [ite_eq_right hodd]
  have hwb := write_back_spec plane (filter53 pairs l3) count first step left hstep
  have hunf : (throughLine forward53 i0 count first step (plane, line)).1 =
      count.fold (init := plane) fun k _ plane =>
        Store.set plane (first + k * step) (Store.get (filter53 pairs l3) (left + k)) := by
    unfold throughLine; dsimp only; rw [ite_eq_right hnc1]; rfl
  rw [hunf]
  refine ⟨hwb.1, ?_, hwb.2.2⟩
  intro k hk hp
  rw [hwb.2.1 k hk hp]
  have hs := hstep2_get (left + k) (by omega) (by omega)
  have hidx : (i0 : Int) + ↑(left + k) - left = (i0 : Int) + k := by omega
  rw [hidx] at hs
  exact hs

private theorem throughLine_inverse53_spec (i0 count first step : Nat) (plane line : Array Int)
    (hcount : 2 ≤ count) (hstep : 1 ≤ step) (hline : count + 4 ≤ line.size) :
    let out := (throughLine inverse53 i0 count first step (plane, line)).1
    let g := extSignal count (fun j => plane[first + j * step]?.getD 0) i0
    out.size = plane.size ∧
    (∀ k, k < count → first + k * step < plane.size →
      out[first + k * step]?.getD 0 = symUnliftOdd (symUnliftEven g) (i0 + k)) ∧
    (∀ p, (∀ k, k < count → first + k * step ≠ p) → out[p]?.getD 0 = plane[p]?.getD 0) := by
  have hb := inverse53_ext_bounds i0 count hcount
  dsimp only at hb
  have hsum := hb.1
  have hpar1 := hb.2.1
  have hpar2 := hb.2.2.1
  have hb1 := hb.2.2.2.1
  have hb2 := hb.2.2.2.2.1
  have hb_hi := hb.2.2.2.2.2.1
  have hb1_hi := hb.2.2.2.2.2.2.1
  have hl1 := hb.2.2.2.2.2.2.2
  let left := (inverse53.extension i0 (i0 + count)).1
  let right := (inverse53.extension i0 (i0 + count)).2
  let pairs := (i0 + count) / 2 - i0 / 2
  have hleft_eq : left = (inverse53.extension i0 (i0 + count)).1 := rfl
  have hright_eq : right = (inverse53.extension i0 (i0 + count)).2 := rfl
  have hpairs_eq : pairs = (i0 + count) / 2 - i0 / 2 := rfl
  let g := extSignal count (fun j => plane[first + j * step]?.getD 0) i0
  have hnc1 : count ≠ 1 := by omega
  have hfspec := fill_line_spec plane line i0 count first step left right hcount (by omega)
  let l3 := right.fold (init := left.fold (init := count.fold (init := line) fun k _ l =>
    Store.set l (left + k) (Store.get plane (first + k * step))) fun k _ l =>
    Store.set l k (Store.get l (left + mirrored count ((k : Int) - left)))) fun k _ l =>
    Store.set l (left + count + k) (Store.get l (left + mirrored count (count + k)))
  have hl3_sz : l3.size = line.size := hfspec.1
  have hl3_get : ∀ p, p < left + count + right → l3[p]?.getD 0 = g (i0 + p - left) := hfspec.2
  have hstep1_get : ∀ p, p < left + count + right →
      (lift l3 1 (pairs + 1) fun own before behind => own - (before + behind + 2) / 4)[p]?.getD 0 =
        symUnliftEven g (i0 + p - left) := by
    intro p hp
    rw [lift_get_spec l3 1 (pairs + 1) _ (Or.inl (by omega)) p (by omega)]
    by_cases hcond : 1 ≤ p ∧ p < 1 + 2 * (pairs + 1) ∧ (p - 1) % 2 = 0
    · rw [ite_eq_left hcond, hl3_get p hp, hl3_get (p - 1) (by omega), hl3_get (p + 1) (by omega)]
      have heven : ((i0 : Int) + p - left) % 2 = 0 := by omega
      have hjm : ((i0 : Int) + ↑(p - 1) - left) = (i0 : Int) + p - left - 1 := by omega
      have hjp : ((i0 : Int) + ↑(p + 1) - left) = (i0 : Int) + p - left + 1 := by omega
      rw [hjm, hjp]; unfold symUnliftEven; rw [ite_eq_left heven]
    · rw [ite_eq_right hcond, hl3_get p hp]
      have hodd : ((i0 : Int) + p - left) % 2 ≠ 0 := by omega
      unfold symUnliftEven; rw [ite_eq_right hodd]
  let l4 := lift l3 1 (pairs + 1) fun own before behind => own - (before + behind + 2) / 4
  have hl4_sz : l4.size = line.size := by rw [lift_size, hl3_sz]
  have hstep2_get : ∀ p, left ≤ p → p < left + count →
      (lift l4 2 pairs fun own before behind => own + (before + behind) / 2)[p]?.getD 0 =
        symUnliftOdd (symUnliftEven g) (i0 + p - left) := by
    intro p hpl hph
    have hb_p : 2 + 2 * (pairs - 1) < l4.size ∨ pairs = 0 := by
      by_cases hp0 : pairs = 0
      · exact Or.inr hp0
      · exact Or.inl (by omega)
    rw [lift_get_spec l4 2 pairs _ hb_p p (by omega)]
    by_cases hcond : 2 ≤ p ∧ p < 2 + 2 * pairs ∧ (p - 2) % 2 = 0
    · rw [ite_eq_left hcond, hstep1_get p (by omega), hstep1_get (p - 1) (by omega), hstep1_get (p + 1) (by omega)]
      have hodd : ((i0 : Int) + p - left) % 2 = 1 := by omega
      have hjm : ((i0 : Int) + ↑(p - 1) - left) = (i0 : Int) + p - left - 1 := by omega
      have hjp : ((i0 : Int) + ↑(p + 1) - left) = (i0 : Int) + p - left + 1 := by omega
      rw [hjm, hjp]; unfold symUnliftOdd; rw [ite_eq_left hodd]
    · rw [ite_eq_right hcond, hstep1_get p (by omega)]
      have heven : ((i0 : Int) + p - left) % 2 ≠ 1 := by omega
      unfold symUnliftOdd; rw [ite_eq_right heven]
  have hwb := write_back_spec plane (unfilter53 pairs l3) count first step left hstep
  have hunf : (throughLine inverse53 i0 count first step (plane, line)).1 =
      count.fold (init := plane) fun k _ plane =>
        Store.set plane (first + k * step) (Store.get (unfilter53 pairs l3) (left + k)) := by
    unfold throughLine; dsimp only; rw [ite_eq_right hnc1]; rfl
  rw [hunf]
  refine ⟨hwb.1, ?_, hwb.2.2⟩
  intro k hk hp
  rw [hwb.2.1 k hk hp]
  have hs := hstep2_get (left + k) (by omega) (by omega)
  have hidx : (i0 : Int) + ↑(left + k) - left = (i0 : Int) + k := by omega
  rw [hidx] at hs
  exact hs

private theorem throughLine_forward53_congr_on (i0 count first step : Nat)
    (p1 p2 l1 l2 : Array Int)
    (hstep : 1 ≤ step) (hl1 : count + 4 ≤ l1.size) (hl2 : count + 4 ≤ l2.size)
    (heq : ∀ k, k < count → p1[first + k * step]?.getD 0 = p2[first + k * step]?.getD 0)
    (hsz : p1.size = p2.size) :
    ∀ k, k < count →
      (throughLine forward53 i0 count first step (p1, l1)).1[first + k * step]?.getD 0 =
      (throughLine forward53 i0 count first step (p2, l2)).1[first + k * step]?.getD 0 := by
  intro k hk
  by_cases h0 : count = 0
  · omega
  · by_cases h1 : count = 1
    · subst h1
      have hk0 : k = 0 := by omega
      subst hk0
      unfold throughLine
      simp only [↓reduceIte, Nat.zero_mul, Nat.add_zero]
      by_cases he : i0 % 2 = 0
      · simp only [he, ↓reduceIte]; simpa using heq 0 (by decide)
      · simp only [he, ↓reduceIte, store_set_int, store_get_int]
        by_cases hf : first < p1.size
        · rw [getD_set_self _ _ _ hf, getD_set_self _ _ _ (by rw [← hsz]; exact hf)]
          have h := heq 0 (by decide); simp at h; rw [h]
        · rw [Array.setIfInBounds, dite_eq_right hf,
              Array.setIfInBounds, dite_eq_right (by rw [← hsz]; exact hf)]
          simpa using heq 0 (by decide)
    · have hge2 : 2 ≤ count := by omega
      have hs1 := throughLine_forward53_spec i0 count first step p1 l1 hge2 hstep hl1
      have hs2 := throughLine_forward53_spec i0 count first step p2 l2 hge2 hstep hl2
      by_cases hb : first + k * step < p1.size
      · rw [hs1.2.1 k hk hb, hs2.2.1 k hk (by rw [← hsz]; exact hb)]
        have hfeq : extSignal count (fun j => p1[first + j * step]?.getD 0) i0 =
            extSignal count (fun j => p2[first + j * step]?.getD 0) i0 := by
          funext j; unfold extSignal; exact heq _ (mirrored_lt count _ hge2)
        rw [hfeq]
      · have h1n : (throughLine forward53 i0 count first step (p1, l1)).1[first + k * step]? = none :=
          Array.getElem?_eq_none (by rw [hs1.1]; omega)
        have h2n : (throughLine forward53 i0 count first step (p2, l2)).1[first + k * step]? = none :=
          Array.getElem?_eq_none (by rw [hs2.1, ← hsz]; omega)
        rw [h1n, h2n]

private theorem throughLine_inverse53_congr_on (i0 count first step : Nat)
    (p1 p2 l1 l2 : Array Int)
    (hstep : 1 ≤ step) (hl1 : count + 4 ≤ l1.size) (hl2 : count + 4 ≤ l2.size)
    (heq : ∀ k, k < count → p1[first + k * step]?.getD 0 = p2[first + k * step]?.getD 0)
    (hsz : p1.size = p2.size) :
    ∀ k, k < count →
      (throughLine inverse53 i0 count first step (p1, l1)).1[first + k * step]?.getD 0 =
      (throughLine inverse53 i0 count first step (p2, l2)).1[first + k * step]?.getD 0 := by
  intro k hk
  by_cases h0 : count = 0
  · omega
  · by_cases h1 : count = 1
    · subst h1
      have hk0 : k = 0 := by omega
      subst hk0
      unfold throughLine
      simp only [↓reduceIte, Nat.zero_mul, Nat.add_zero]
      by_cases he : i0 % 2 = 0
      · simp only [he, ↓reduceIte]; simpa using heq 0 (by decide)
      · simp only [he, ↓reduceIte, store_set_int, store_get_int]
        by_cases hf : first < p1.size
        · rw [getD_set_self _ _ _ hf, getD_set_self _ _ _ (by rw [← hsz]; exact hf)]
          have h := heq 0 (by decide); simp at h; rw [h]
        · rw [Array.setIfInBounds, dite_eq_right hf,
              Array.setIfInBounds, dite_eq_right (by rw [← hsz]; exact hf)]
          simpa using heq 0 (by decide)
    · have hge2 : 2 ≤ count := by omega
      have hs1 := throughLine_inverse53_spec i0 count first step p1 l1 hge2 hstep hl1
      have hs2 := throughLine_inverse53_spec i0 count first step p2 l2 hge2 hstep hl2
      by_cases hb : first + k * step < p1.size
      · rw [hs1.2.1 k hk hb, hs2.2.1 k hk (by rw [← hsz]; exact hb)]
        have hfeq : extSignal count (fun j => p1[first + j * step]?.getD 0) i0 =
            extSignal count (fun j => p2[first + j * step]?.getD 0) i0 := by
          funext j; unfold extSignal; exact heq _ (mirrored_lt count _ hge2)
        rw [hfeq]
      · have h1n : (throughLine inverse53 i0 count first step (p1, l1)).1[first + k * step]? = none :=
          Array.getElem?_eq_none (by rw [hs1.1]; omega)
        have h2n : (throughLine inverse53 i0 count first step (p2, l2)).1[first + k * step]? = none :=
          Array.getElem?_eq_none (by rw [hs2.1, ← hsz]; omega)
        rw [h1n, h2n]

private theorem throughLine_unchanged_off (filter : Filter (Array Int) Int)
    (i0 count first step : Nat) (plane line : Array Int) (q : Nat)
    (hoff : ∀ k, k < count → first + k * step ≠ q) :
    (throughLine filter i0 count first step (plane, line)).1[q]?.getD 0 = plane[q]?.getD 0 := by
  by_cases hc1 : count = 1
  · subst hc1
    unfold throughLine
    simp only [↓reduceIte]
    split
    · rfl
    · rw [store_set_int, getD_set_ne]
      have h := hoff 0 (by decide); simpa using h
  · have hunf : (throughLine filter i0 count first step (plane, line)).1 =
        count.fold (init := plane) fun k _ p =>
          Store.set p (first + k * step)
            (Store.get (filter.apply i0 (i0 + count)
              ((filter.extension i0 (i0 + count)).2.fold
                (init := (filter.extension i0 (i0 + count)).1.fold
                  (init := count.fold (init := line) fun k _ l =>
                    Store.set l ((filter.extension i0 (i0 + count)).1 + k) (Store.get plane (first + k * step)))
                  fun k _ l =>
                    Store.set l k (Store.get l ((filter.extension i0 (i0 + count)).1 + mirrored count ((k : Int) - (filter.extension i0 (i0 + count)).1))))
                fun k _ l =>
                  Store.set l ((filter.extension i0 (i0 + count)).1 + count + k)
                    (Store.get l ((filter.extension i0 (i0 + count)).1 + mirrored count (count + k)))))
              ((filter.extension i0 (i0 + count)).1 + k)) := by
      unfold throughLine; dsimp only; rw [ite_eq_right hc1]
    rw [hunf]
    exact fold_inv count plane _ (fun p => p[q]?.getD 0 = plane[q]?.getD 0) rfl
      fun k hk p hp => by rw [store_set_int, getD_set_ne _ _ _ _ (hoff k hk), hp]

/-- spec 070 FR7, FR22: the 1D inverse 5/3 lifting transform (`throughLine inverse53`) exactly
inverts the forward 5/3 transform (`throughLine forward53`) for every grid offset `i0`, length
`count`, buffer start `first`, positive stride `step`, and scratch line buffer with room `≥ count + 4`. -/
theorem throughLine_53_inverse (i0 count first step : Nat) (plane lineF lineI : Array Int)
    (hstep : 1 ≤ step) (hbound : count = 0 ∨ first + (count - 1) * step < plane.size)
    (hlineF : count + 4 ≤ lineF.size) (hlineI : count + 4 ≤ lineI.size) :
    (throughLine inverse53 i0 count first step
      ((throughLine forward53 i0 count first step (plane, lineF)).1, lineI)).1 = plane := by
  by_cases h0 : count = 0
  · subst h0; simp [throughLine, Nat.fold_zero]
  · by_cases h1 : count = 1
    · subst h1
      have hf : first < plane.size := by rcases hbound with h | h <;> omega
      unfold throughLine
      simp only [↓reduceIte]
      by_cases he : i0 % 2 = 0
      · simp [he]
      · simp only [he, ↓reduceIte, store_set_int, store_get_int]
        apply array_int_ext (by simp)
        intro j hj
        simp only [Array.size_setIfInBounds] at hj
        rw [getD_set _ _ _ _ (by simp [hf])]
        by_cases hfj : first = j
        · subst hfj
          rw [ite_eq_left rfl, getD_set_self _ _ _ hf]
          dsimp only [forward53, inverse53]; omega
        · rw [ite_eq_right hfj, getD_set_ne _ _ _ _ hfj]
    · have hge2 : 2 ≤ count := by omega
      have hF := throughLine_forward53_spec i0 count first step plane lineF hge2 hstep hlineF
      let mid := (throughLine forward53 i0 count first step (plane, lineF)).1
      have hI := throughLine_inverse53_spec i0 count first step mid lineI hge2 hstep hlineI
      let f := extSignal count (fun j => plane[first + j * step]?.getD 0) i0
      let hf := symLiftEven (symLiftOdd f)
      let g := extSignal count (fun j => mid[first + j * step]?.getD 0) i0
      have hhf_eq_g : g = hf := by
        have hsymL : ∀ j, hf (2 * (i0 : Int) - j) = hf j :=
          symLiftEven_even_sym _ _ (symLiftOdd_even_sym _ _ (extSignal_sym_left _ _ _ hge2))
        have hsymR : ∀ j, hf (2 * ((i0 : Int) + (count - 1)) - j) = hf j :=
          symLiftEven_even_sym _ _ (symLiftOdd_even_sym _ _ (extSignal_sym_right _ _ _ hge2))
        have huniq := sym_unique_ext count hf i0 hge2 hsymL hsymR
        funext j
        symm
        rw [huniq j]
        show extSignal count (fun k => hf (i0 + k)) i0 j =
          extSignal count (fun k => mid[first + k * step]?.getD 0) i0 j
        unfold extSignal
        have hm := mirrored_lt count (j - i0) hge2
        have hlt_j : first + mirrored count (j - i0) * step < plane.size := by
          rcases hbound with h | hle
          · omega
          · exact Nat.lt_of_le_of_lt
              (Nat.add_le_add_left (Nat.mul_le_mul_right step (Nat.le_pred_of_lt hm)) first) hle
        exact (hF.2.1 _ hm hlt_j).symm
      apply array_int_ext (by rw [hI.1, hF.1])
      intro p hp
      rw [hI.1, hF.1] at hp
      by_cases hex : ∃ k, k < count ∧ first + k * step = p
      · have hk := hex.choose_spec.1
        have hkp := hex.choose_spec.2
        rw [← hkp, hI.2.1 _ hk (by rw [hF.1, hkp]; exact hp)]
        change symUnliftOdd (symUnliftEven g) _ = _
        rw [hhf_eq_g, symUnlift_symLift]
        exact extSignal_eq_self count (fun j => plane[first + j * step]?.getD 0) i0 _ hge2 hk
      · have hoff : ∀ k, k < count → first + k * step ≠ p := fun k hk h => hex ⟨k, hk, h⟩
        rw [hI.2.2 p hoff, hF.2.2 p hoff]

/-! ### 3f. Row, column, interleave, and multi-level 2D wavelet inversions -/

private theorem throughRows_size_fst (filter : Filter (Array Int) Int) (area : Area)
    (plane line : Array Int) :
    (throughRows filter area (plane, line)).1.size = plane.size :=
  fold_inv area.height (plane, line) _ (fun s => s.1.size = plane.size) rfl fun _ _ s hs => by
    rw [throughLine_size_fst, hs]

private theorem throughRows_size_snd (filter : Filter (Array Int) Int) (area : Area)
    (plane line : Array Int) (happly : ∀ a b l, (filter.apply a b l).size = l.size) :
    (throughRows filter area (plane, line)).2.size = line.size :=
  fold_inv area.height (plane, line) _ (fun s => s.2.size = line.size) rfl fun _ _ s hs => by
    rw [throughLine_size_snd filter _ _ _ _ _ _ happly, hs]

private theorem throughColumns_size_fst (filter : Filter (Array Int) Int) (area : Area)
    (plane line : Array Int) :
    (throughColumns filter area (plane, line)).1.size = plane.size :=
  fold_inv area.width (plane, line) _ (fun s => s.1.size = plane.size) rfl fun _ _ s hs => by
    rw [throughLine_size_fst, hs]

private theorem throughColumns_size_snd (filter : Filter (Array Int) Int) (area : Area)
    (plane line : Array Int) (happly : ∀ a b l, (filter.apply a b l).size = l.size) :
    (throughColumns filter area (plane, line)).2.size = line.size :=
  fold_inv area.width (plane, line) _ (fun s => s.2.size = line.size) rfl fun _ _ s hs => by
    rw [throughLine_size_snd filter _ _ _ _ _ _ happly, hs]

private def rowFold (filter : Filter (Array Int) Int) (area : Area)
    (plane line : Array Int) (n : Nat) : Array Int × Array Int :=
  n.fold (init := (plane, line)) fun y _ s =>
    throughLine filter area.x0 area.width (y * area.width) 1 s

private theorem rowFold_succ (filter : Filter (Array Int) Int) (area : Area)
    (plane line : Array Int) (n : Nat) :
    rowFold filter area plane line (n + 1) =
      throughLine filter area.x0 area.width (n * area.width) 1 (rowFold filter area plane line n) := by
  unfold rowFold; rw [Nat.fold_succ]

private theorem throughRows_spec (filter : Filter (Array Int) Int) (area : Area)
    (plane line : Array Int)
    (happly : ∀ a b l, (filter.apply a b l).size = l.size)
    (hcongr : ∀ first p1 p2 l1 l2,
      area.width + 4 ≤ l1.size → area.width + 4 ≤ l2.size → p1.size = p2.size →
      (∀ x, x < area.width → p1[first + x * 1]?.getD 0 = p2[first + x * 1]?.getD 0) →
      ∀ x, x < area.width →
        (throughLine filter area.x0 area.width first 1 (p1, l1)).1[first + x * 1]?.getD 0 =
        (throughLine filter area.x0 area.width first 1 (p2, l2)).1[first + x * 1]?.getD 0)
    (hline : area.width + 4 ≤ line.size) :
    ∀ n, n ≤ area.height →
      (rowFold filter area plane line n).1.size = plane.size ∧
      (rowFold filter area plane line n).2.size = line.size ∧
      (∀ y x, y < n → x < area.width →
        (rowFold filter area plane line n).1[y * area.width + x]?.getD 0 =
          (throughLine filter area.x0 area.width (y * area.width) 1 (plane, line)).1[y * area.width + x]?.getD 0) ∧
      (∀ y x, n ≤ y → x < area.width →
        (rowFold filter area plane line n).1[y * area.width + x]?.getD 0 = plane[y * area.width + x]?.getD 0) := by
  intro n hn
  induction n with
  | zero => simp [rowFold, Nat.fold_zero]
  | succ n ih =>
    have ih' := ih (Nat.le_of_succ_le hn)
    rw [rowFold_succ]
    refine ⟨by rw [throughLine_size_fst, ih'.1],
            by rw [throughLine_size_snd filter _ _ _ _ _ _ happly, ih'.2.1], ?_, ?_⟩
    · intro y x hy hx
      by_cases hyn : y = n
      · subst hyn
        have hc := hcongr (y * area.width)
          (rowFold filter area plane line y).1 plane
          (rowFold filter area plane line y).2 line
          (by rw [ih'.2.1]; exact hline) hline ih'.1
          (fun x' hx' => by simpa using ih'.2.2.2 y x' (Nat.le_refl _) hx') x hx
        simpa using hc
      · have hoff : ∀ k, k < area.width → n * area.width + k * 1 ≠ y * area.width + x := by
          intro k hk heq
          by_cases hlt : n < y
          · have hmul : (n + 1) * area.width ≤ y * area.width := Nat.mul_le_mul_right _ hlt
            rw [Nat.succ_mul] at hmul; omega
          · have hmul : (y + 1) * area.width ≤ n * area.width := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.succ_mul] at hmul; omega
        rw [throughLine_unchanged_off _ _ _ _ _ _ _ _ hoff]
        exact ih'.2.2.1 y x (by omega) hx
    · intro y x hy hx
      have hoff : ∀ k, k < area.width → n * area.width + k * 1 ≠ y * area.width + x := by
        intro k hk heq
        have hmul : (n + 1) * area.width ≤ y * area.width := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at hmul; omega
      rw [throughLine_unchanged_off _ _ _ _ _ _ _ _ hoff]
      exact ih'.2.2.2 y x (by omega) hx

/-- spec 070 FR7, FR22: `throughRows inverse53` exactly inverts `throughRows forward53`. -/
theorem throughRows_53_inverse (area : Area) (plane lineF lineI : Array Int)
    (hsize : plane.size = area.width * area.height)
    (hlineF : area.width + 4 ≤ lineF.size) (hlineI : area.width + 4 ≤ lineI.size) :
    (throughRows inverse53 area ((throughRows forward53 area (plane, lineF)).1, lineI)).1 = plane := by
  have hF := throughRows_spec forward53 area plane lineF
    (fun _ _ _ => by dsimp [forward53]; exact filter53_size _ _)
    (fun first p1 p2 l1 l2 hl1 hl2 hsz heq x hx =>
      throughLine_forward53_congr_on area.x0 area.width first 1 p1 p2 l1 l2 (by decide) hl1 hl2 heq hsz x hx)
    hlineF area.height (Nat.le_refl _)
  have hI := throughRows_spec inverse53 area (rowFold forward53 area plane lineF area.height).1 lineI
    (fun _ _ _ => by dsimp [inverse53]; exact unfilter53_size _ _)
    (fun first p1 p2 l1 l2 hl1 hl2 hsz heq x hx =>
      throughLine_inverse53_congr_on area.x0 area.width first 1 p1 p2 l1 l2 (by decide) hl1 hl2 heq hsz x hx)
    hlineI area.height (Nat.le_refl _)
  change (rowFold inverse53 area (rowFold forward53 area plane lineF area.height).1 lineI area.height).1 = plane
  apply array_int_ext (by rw [hI.1, hF.1])
  intro p hp
  rw [hI.1, hF.1, hsize] at hp
  have hw : 0 < area.width := by
    cases hw' : area.width with
    | zero => rw [hw'] at hp; simp at hp
    | succ w => omega
  let y := p / area.width
  let x := p % area.width
  have hy : y < area.height := Nat.div_lt_of_lt_mul hp
  have hx : x < area.width := Nat.mod_lt p hw
  have hpeq : y * area.width + x = p := by
    have hdm := Nat.div_add_mod p area.width
    rw [Nat.mul_comm] at hdm; exact hdm
  rw [← hpeq, hI.2.2.1 y x hy hx]
  have hcongr := throughLine_inverse53_congr_on area.x0 area.width (y * area.width) 1
    (rowFold forward53 area plane lineF area.height).1
    (throughLine forward53 area.x0 area.width (y * area.width) 1 (plane, lineF)).1
    lineI lineI (by decide) hlineI hlineI
    (fun k hk => by rw [Nat.mul_one]; exact hF.2.2.1 y k hy hk)
    (by rw [hF.1, throughLine_size_fst]) x hx
  rw [Nat.mul_one] at hcongr
  rw [hcongr]
  have hbound : area.width = 0 ∨ y * area.width + (area.width - 1) * 1 < plane.size := by
    right
    rw [hsize]
    have hmul : (y + 1) * area.width ≤ area.height * area.width := Nat.mul_le_mul_right _ hy
    rw [Nat.succ_mul, Nat.mul_comm area.height area.width] at hmul
    omega
  rw [throughLine_53_inverse area.x0 area.width (y * area.width) 1 plane lineF lineI (by decide) hbound hlineF hlineI]

private def colFold (filter : Filter (Array Int) Int) (area : Area)
    (plane line : Array Int) (n : Nat) : Array Int × Array Int :=
  n.fold (init := (plane, line)) fun x _ s =>
    throughLine filter area.y0 area.height x area.width s

private theorem colFold_succ (filter : Filter (Array Int) Int) (area : Area)
    (plane line : Array Int) (n : Nat) :
    colFold filter area plane line (n + 1) =
      throughLine filter area.y0 area.height n area.width (colFold filter area plane line n) := by
  unfold colFold; rw [Nat.fold_succ]

private theorem throughColumns_spec (filter : Filter (Array Int) Int) (area : Area)
    (plane line : Array Int)
    (happly : ∀ a b l, (filter.apply a b l).size = l.size)
    (hcongr : ∀ first p1 p2 l1 l2,
      area.height + 4 ≤ l1.size → area.height + 4 ≤ l2.size → p1.size = p2.size →
      (∀ y, y < area.height → p1[first + y * area.width]?.getD 0 = p2[first + y * area.width]?.getD 0) →
      ∀ y, y < area.height →
        (throughLine filter area.y0 area.height first area.width (p1, l1)).1[first + y * area.width]?.getD 0 =
        (throughLine filter area.y0 area.height first area.width (p2, l2)).1[first + y * area.width]?.getD 0)
    (hline : area.height + 4 ≤ line.size) :
    ∀ n, n ≤ area.width →
      (colFold filter area plane line n).1.size = plane.size ∧
      (colFold filter area plane line n).2.size = line.size ∧
      (∀ x y, x < n → y < area.height →
        (colFold filter area plane line n).1[x + y * area.width]?.getD 0 =
          (throughLine filter area.y0 area.height x area.width (plane, line)).1[x + y * area.width]?.getD 0) ∧
      (∀ x y, n ≤ x → x < area.width → y < area.height →
        (colFold filter area plane line n).1[x + y * area.width]?.getD 0 = plane[x + y * area.width]?.getD 0) := by
  intro n hn
  induction n with
  | zero => simp [colFold, Nat.fold_zero]
  | succ n ih =>
    have ih' := ih (Nat.le_of_succ_le hn)
    rw [colFold_succ]
    refine ⟨by rw [throughLine_size_fst, ih'.1],
            by rw [throughLine_size_snd filter _ _ _ _ _ _ happly, ih'.2.1], ?_, ?_⟩
    · intro x y hx hy
      by_cases hxn : x = n
      · subst hxn
        exact hcongr x
          (colFold filter area plane line x).1 plane
          (colFold filter area plane line x).2 line
          (by rw [ih'.2.1]; exact hline) hline ih'.1
          (fun y' hy' => ih'.2.2.2 x y' (Nat.le_refl _) (by omega) hy') y hy
      · have hoff : ∀ k, k < area.height → n + k * area.width ≠ x + y * area.width := by
          intro k _ heq
          have h1 := congrArg (· % area.width) heq
          rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt (by omega : n < area.width),
              Nat.mod_eq_of_lt (by omega : x < area.width)] at h1
          exact hxn h1.symm
        rw [throughLine_unchanged_off _ _ _ _ _ _ _ _ hoff]
        exact ih'.2.2.1 x y (by omega) hy
    · intro x y hx hxlt hy
      have hoff : ∀ k, k < area.height → n + k * area.width ≠ x + y * area.width := by
        intro k _ heq
        have h1 := congrArg (· % area.width) heq
        rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega : n < area.width),
            Nat.mod_eq_of_lt hxlt] at h1
        omega
      rw [throughLine_unchanged_off _ _ _ _ _ _ _ _ hoff]
      exact ih'.2.2.2 x y (by omega) hxlt hy

/-- spec 070 FR7, FR22: `throughColumns inverse53` exactly inverts `throughColumns forward53`. -/
theorem throughColumns_53_inverse (area : Area) (plane lineF lineI : Array Int)
    (hsize : plane.size = area.width * area.height)
    (hlineF : area.height + 4 ≤ lineF.size) (hlineI : area.height + 4 ≤ lineI.size) :
    (throughColumns inverse53 area ((throughColumns forward53 area (plane, lineF)).1, lineI)).1 = plane := by
  by_cases hw0 : area.width = 0
  · unfold throughColumns; rw [hw0]; simp [Nat.fold_zero]
  · have hw : 1 ≤ area.width := by omega
    have hF := throughColumns_spec forward53 area plane lineF
      (fun _ _ _ => by dsimp [forward53]; exact filter53_size _ _)
      (fun first p1 p2 l1 l2 hl1 hl2 hsz heq y hy =>
        throughLine_forward53_congr_on area.y0 area.height first area.width p1 p2 l1 l2 hw hl1 hl2 heq hsz y hy)
      hlineF area.width (Nat.le_refl _)
    have hI := throughColumns_spec inverse53 area (colFold forward53 area plane lineF area.width).1 lineI
      (fun _ _ _ => by dsimp [inverse53]; exact unfilter53_size _ _)
      (fun first p1 p2 l1 l2 hl1 hl2 hsz heq y hy =>
        throughLine_inverse53_congr_on area.y0 area.height first area.width p1 p2 l1 l2 hw hl1 hl2 heq hsz y hy)
      hlineI area.width (Nat.le_refl _)
    change (colFold inverse53 area (colFold forward53 area plane lineF area.width).1 lineI area.width).1 = plane
    apply array_int_ext (by rw [hI.1, hF.1])
    intro p hp
    rw [hI.1, hF.1, hsize] at hp
    let y := p / area.width
    let x := p % area.width
    have hy : y < area.height := Nat.div_lt_of_lt_mul hp
    have hx : x < area.width := Nat.mod_lt p (by omega)
    have hpeq : x + y * area.width = p := by
      have hdm := Nat.div_add_mod p area.width
      rw [Nat.mul_comm] at hdm
      rw [Nat.add_comm]; exact hdm
    rw [← hpeq, hI.2.2.1 x y hx hy]
    have hcongr := throughLine_inverse53_congr_on area.y0 area.height x area.width
      (colFold forward53 area plane lineF area.width).1
      (throughLine forward53 area.y0 area.height x area.width (plane, lineF)).1
      lineI lineI hw hlineI hlineI
      (fun k hk => hF.2.2.1 x k hx hk)
      (by rw [hF.1, throughLine_size_fst]) y hy
    rw [hcongr]
    have hbound : area.height = 0 ∨ x + (area.height - 1) * area.width < plane.size := by
      by_cases hh0 : area.height = 0
      · exact Or.inl hh0
      · right
        rw [hsize]
        have hmul : (area.height - 1 + 1) * area.width = area.height * area.width := by
          congr 1; omega
        rw [Nat.succ_mul] at hmul
        rw [Nat.mul_comm area.height area.width] at hmul
        omega
    rw [throughLine_53_inverse area.y0 area.height x area.width plane lineF lineI hw hbound hlineF hlineI]

private theorem extract_smaller_spec (area smaller : Area) (plane : Array Int) :
    let img := smaller.height.fold (init := (Store.new (smaller.width * smaller.height) : Array Int))
      fun y _ img => smaller.width.fold (init := img) fun x _ img =>
        Store.set img (y * smaller.width + x) (Store.get plane (placeOf area (0, 0) (smaller.x0 + x) (smaller.y0 + y)))
    img.size = smaller.width * smaller.height ∧
    ∀ y x, y < smaller.height → x < smaller.width →
      img[y * smaller.width + x]?.getD 0 =
        plane[placeOf area (0, 0) (smaller.x0 + x) (smaller.y0 + y)]?.getD 0 := by
  have hrow : ∀ (img : Array Int) (y m : Nat),
      img.size = smaller.width * smaller.height → y < smaller.height → m ≤ smaller.width →
      (m.fold (init := img) fun x _ img =>
        Store.set img (y * smaller.width + x) (Store.get plane (placeOf area (0, 0) (smaller.x0 + x) (smaller.y0 + y)))).size = smaller.width * smaller.height ∧
      (∀ x, x < m →
        (m.fold (init := img) fun x _ img =>
          Store.set img (y * smaller.width + x) (Store.get plane (placeOf area (0, 0) (smaller.x0 + x) (smaller.y0 + y))))[y * smaller.width + x]?.getD 0 =
        plane[placeOf area (0, 0) (smaller.x0 + x) (smaller.y0 + y)]?.getD 0) ∧
      (∀ q, (∀ x, x < m → y * smaller.width + x ≠ q) →
        (m.fold (init := img) fun x _ img =>
          Store.set img (y * smaller.width + x) (Store.get plane (placeOf area (0, 0) (smaller.x0 + x) (smaller.y0 + y))))[q]?.getD 0 = img[q]?.getD 0) := by
    intro img y m hisz hy hm
    induction m with
    | zero => exact ⟨hisz, fun _ h => by omega, fun _ _ => rfl⟩
    | succ m ih =>
      have ih' := ih (Nat.le_of_succ_le hm)
      rw [Nat.fold_succ]
      have hidx_lt : y * smaller.width + m < smaller.width * smaller.height := by
        have hmul : (y + 1) * smaller.width ≤ smaller.height * smaller.width := Nat.mul_le_mul_right _ hy
        rw [Nat.succ_mul, Nat.mul_comm smaller.height smaller.width] at hmul
        omega
      refine ⟨by rw [store_set_int, Array.size_setIfInBounds, ih'.1], ?_, ?_⟩
      · intro x hx
        rw [store_set_int, getD_set _ _ _ _ (by rw [ih'.1]; exact hidx_lt)]
        by_cases hxm : m = x
        · subst hxm; rw [ite_eq_left rfl]; rfl
        · have hne : y * smaller.width + m ≠ y * smaller.width + x := by omega
          rw [ite_eq_right hne]; exact ih'.2.1 x (by omega)
      · intro q hq
        rw [store_set_int, getD_set_ne _ _ _ _ (hq m (Nat.lt_succ_self m))]
        exact ih'.2.2 q fun x hx => hq x (Nat.lt_succ_of_lt hx)
  have houter : ∀ n, n ≤ smaller.height →
      (n.fold (init := (Store.new (smaller.width * smaller.height) : Array Int))
        fun y _ img => smaller.width.fold (init := img) fun x _ img =>
          Store.set img (y * smaller.width + x) (Store.get plane (placeOf area (0, 0) (smaller.x0 + x) (smaller.y0 + y)))).size = smaller.width * smaller.height ∧
      ∀ y x, y < n → x < smaller.width →
        (n.fold (init := (Store.new (smaller.width * smaller.height) : Array Int))
          fun y _ img => smaller.width.fold (init := img) fun x _ img =>
            Store.set img (y * smaller.width + x) (Store.get plane (placeOf area (0, 0) (smaller.x0 + x) (smaller.y0 + y))))[y * smaller.width + x]?.getD 0 =
          plane[placeOf area (0, 0) (smaller.x0 + x) (smaller.y0 + y)]?.getD 0 := by
    intro n hn
    induction n with
    | zero => exact ⟨by simp [store_new_int, Nat.fold_zero], fun _ _ h _ => by omega⟩
    | succ n ih =>
      have ih' := ih (Nat.le_of_succ_le hn)
      rw [Nat.fold_succ]
      have hr := hrow _ n smaller.width ih'.1 (by omega) (Nat.le_refl _)
      refine ⟨hr.1, ?_⟩
      intro y x hy hx
      by_cases hyn : y = n
      · subst hyn; exact hr.2.1 x hx
      · have hne : ∀ x', x' < smaller.width → n * smaller.width + x' ≠ y * smaller.width + x := by
          intro x' hx' heq
          have hmul : (y + 1) * smaller.width ≤ n * smaller.width := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at hmul; omega
        rw [hr.2.2 _ hne]
        exact ih'.2 y x (by omega) hx
  exact houter smaller.height (Nat.le_refl _)

/-- spec 070 FR7, FR22: `interleaved` restores the exact plane after `Encode.decomposed` extracts
the `smaller` sub-image. -/
theorem interleaved_extract_eq (area smaller : Area) (plane : Array Int) :
    let image := smaller.height.fold (init := (Store.new (smaller.width * smaller.height) : Array Int))
      fun y _ img => smaller.width.fold (init := img) fun x _ img =>
        Store.set img (y * smaller.width + x) (Store.get plane (placeOf area (0, 0) (smaller.x0 + x) (smaller.y0 + y)))
    interleaved area smaller plane image = plane := by
  intro image
  have himg := extract_smaller_spec area smaller plane
  have hrow : ∀ (y m : Nat), y < smaller.height → m ≤ smaller.width →
      m.fold (init := plane) (fun x _ p =>
        Store.set p (placeOf area (0, 0) (smaller.x0 + x) (smaller.y0 + y)) (Store.get image (y * smaller.width + x))) = plane := by
    intro y m hy hm
    induction m with
    | zero => simp [Nat.fold_zero]
    | succ m ih =>
      rw [Nat.fold_succ, ih (Nat.le_of_succ_le hm)]
      rw [store_set_int, store_get_int, himg.2 y m hy (by omega)]
      by_cases hb : placeOf area (0, 0) (smaller.x0 + m) (smaller.y0 + y) < plane.size
      · apply array_int_ext (by simp)
        intro j hj
        rw [getD_set _ _ _ _ hb]
        by_cases hjq : placeOf area (0, 0) (smaller.x0 + m) (smaller.y0 + y) = j
        · subst hjq; rw [ite_eq_left rfl]
        · rw [ite_eq_right hjq]
      · simp [Array.setIfInBounds, dite_eq_right hb]
  unfold interleaved
  have houter : ∀ n, n ≤ smaller.height →
      n.fold (init := plane) (fun y _ p => smaller.width.fold (init := p) fun x _ p =>
        Store.set p (placeOf area (0, 0) (smaller.x0 + x) (smaller.y0 + y)) (Store.get image (y * smaller.width + x))) = plane := by
    intro n hn
    induction n with
    | zero => simp [Nat.fold_zero]
    | succ n ih =>
      rw [Nat.fold_succ, ih (Nat.le_of_succ_le hn)]
      exact hrow n smaller.width (by omega) (Nat.le_refl _)
  exact houter smaller.height (Nat.le_refl _)

private theorem decomposed_ne_nil (filter : Filter (Array Int) Int) (areas : List Area) (plane : Array Int)
    (hne : areas ≠ []) :
    Encode.decomposed filter areas plane ≠ [] := by
  match areas with
  | [] => exact absurd rfl hne
  | [_] => simp [Encode.decomposed]
  | _ :: _ :: _ => simp [Encode.decomposed]

private theorem reconstructed_snoc (filter : Filter (Array Int) Int) (xs : List (Area × Array Int))
    (last : Area × Array Int) (hne : xs ≠ []) :
    reconstructed filter (xs ++ [last]) =
      let (smaller, image) := reconstructed filter xs
      let state := throughRows filter last.1 (interleaved last.1 smaller last.2 image, Store.new (roomFor last.1))
      (last.1, (throughColumns filter last.1 state).1) := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons first rest =>
    simp [reconstructed, List.foldl_append]

private theorem roomFor_ge_width (area : Area) : area.width + 4 ≤ roomFor area := by
  unfold roomFor; omega

private theorem roomFor_ge_height (area : Area) : area.height + 4 ≤ roomFor area := by
  unfold roomFor; omega

/-- Valid chain of decomposition level areas: each subsequent area is `area.over 2 2`. -/
inductive IsLevelChain : List Area → Prop where
  | single (area : Area) : IsLevelChain [area]
  | cons (area smaller : Area) (rest : List Area) :
      smaller = area.over 2 2 → IsLevelChain (smaller :: rest) → IsLevelChain (area :: smaller :: rest)

private theorem isLevelChain_over_pow (area : Area) (count : Nat) :
    IsLevelChain ((List.range (count + 1)).map fun r => area.over (2 ^ (count - r)) (2 ^ (count - r))).reverse := by
  induction count generalizing area with
  | zero =>
    simp only [Nat.zero_add, List.range_one, List.map_cons, List.map_nil, List.reverse_singleton]
    exact .single _
  | succ count ih =>
    rw [List.range_succ, List.map_append, List.reverse_append]
    simp only [List.map_cons, List.map_nil, Nat.sub_self, Nat.pow_zero, List.reverse_singleton,
      List.singleton_append]
    have hover1 : area.over 1 1 = area := by unfold Area.over overUp; simp
    rw [hover1]
    have hmap : ((List.range (count + 1)).map fun r => area.over (2 ^ (count + 1 - r)) (2 ^ (count + 1 - r))) =
        ((List.range (count + 1)).map fun r => (area.over 2 2).over (2 ^ (count - r)) (2 ^ (count - r))) := by
      apply List.map_congr_left
      intro r hr
      have hr' : r ≤ count := Nat.le_of_lt_succ (List.mem_range.mp hr)
      have hpow : count + 1 - r = (count - r) + 1 := by omega
      rw [hpow, overUp_area_over_pow area 2 (count - r) (by decide)]
      congr 1 <;> rw [Nat.pow_succ, Nat.mul_comm]
    rw [hmap]
    have hhead : ((List.range (count + 1)).map fun r => (area.over 2 2).over (2 ^ (count - r)) (2 ^ (count - r))).reverse =
        area.over 2 2 :: ((List.range count).map fun r => (area.over 2 2).over (2 ^ (count - r)) (2 ^ (count - r))).reverse := by
      rw [List.range_succ, List.map_append, List.reverse_append]
      simp only [List.map_cons, List.map_nil, Nat.sub_self, Nat.pow_zero, List.reverse_singleton,
        List.singleton_append]
      have h1 : (area.over 2 2).over 1 1 = area.over 2 2 := by unfold Area.over overUp; simp
      rw [h1]
    have hih := ih (area.over 2 2)
    rw [hhead] at hih ⊢
    exact .cons area (area.over 2 2) _ rfl hih

/-- spec 070 FR7, FR22: multi-level 2D inverse 5/3 wavelet transform (`reconstructed inverse53`)
exactly inverts `Encode.decomposed forward53` for every valid decomposition chain. -/
theorem reconstructed_decomposed_53 (area : Area) (rest : List Area) (plane : Array Int)
    (hchain : IsLevelChain (area :: rest))
    (hsize : plane.size = area.width * area.height) :
    reconstructed inverse53 (Encode.decomposed forward53 (area :: rest) plane) = (area, plane) := by
  have hgen : ∀ (areas : List Area), IsLevelChain areas → ∀ (a : Area) (tl : List Area),
      areas = a :: tl → ∀ (p : Array Int), p.size = a.width * a.height →
      reconstructed inverse53 (Encode.decomposed forward53 (a :: tl) p) = (a, p) := by
    intro areas hch
    induction hch with
    | single a0 =>
      intro a tl heq p _
      injection heq with ha htl; subst ha htl
      simp [Encode.decomposed, reconstructed]
    | cons a0 smaller0 tl0 _ _ ih =>
      intro a tl heq p hsz
      injection heq with ha htl; subst ha htl
      simp only [Encode.decomposed]
      have hne := decomposed_ne_nil forward53 (smaller0 :: tl0)
        (smaller0.height.fold (init := (Store.new (smaller0.width * smaller0.height) : Array Int))
          fun y _ img => smaller0.width.fold (init := img) fun x _ img =>
            Store.set img (y * smaller0.width + x)
              (Store.get (throughRows forward53 a0 (throughColumns forward53 a0 (p, Store.new (roomFor a0)))).1
                (placeOf a0 (0, 0) (smaller0.x0 + x) (smaller0.y0 + y))))
        (List.cons_ne_nil _ _)
      rw [reconstructed_snoc inverse53 _ _ hne]
      let mid := throughColumns forward53 a0 (p, Store.new (roomFor a0))
      let plane1 := (throughRows forward53 a0 mid).1
      let image := smaller0.height.fold (init := (Store.new (smaller0.width * smaller0.height) : Array Int))
        fun y _ img => smaller0.width.fold (init := img) fun x _ img =>
          Store.set img (y * smaller0.width + x) (Store.get plane1 (placeOf a0 (0, 0) (smaller0.x0 + x) (smaller0.y0 + y)))
      have himg_sz : image.size = smaller0.width * smaller0.height :=
        (extract_smaller_spec a0 smaller0 plane1).1
      rw [ih smaller0 tl0 rfl image himg_sz]
      dsimp only
      rw [interleaved_extract_eq a0 smaller0 plane1]
      have hcols_fst_sz : mid.1.size = a0.width * a0.height := by
        rw [throughColumns_size_fst, hsz]
      have hroom_w : a0.width + 4 ≤ (Store.new (roomFor a0) : Array Int).size := by
        simp [store_new_int, roomFor_ge_width]
      have hroom_h : a0.height + 4 ≤ (throughRows inverse53 a0 (plane1, Store.new (roomFor a0))).2.size := by
        rw [throughRows_size_snd inverse53 a0 plane1 _ (fun _ _ _ => by dsimp [inverse53]; exact unfilter53_size _ _)]
        simp [store_new_int, roomFor_ge_height]
      have hroom_hF : a0.height + 4 ≤ (Store.new (roomFor a0) : Array Int).size := by
        simp [store_new_int, roomFor_ge_height]
      have hroom_wF : a0.width + 4 ≤ mid.2.size := by
        rw [throughColumns_size_snd forward53 a0 p _ (fun _ _ _ => by dsimp [forward53]; exact filter53_size _ _)]
        simp [store_new_int, roomFor_ge_width]
      have hrows := throughRows_53_inverse a0 mid.1 mid.2 (Store.new (roomFor a0))
        hcols_fst_sz hroom_wF hroom_w
      have hcols := throughColumns_53_inverse a0 p (Store.new (roomFor a0))
        (throughRows inverse53 a0 (plane1, Store.new (roomFor a0))).2
        hsz hroom_hF hroom_h
      change (a0, (throughColumns inverse53 a0
        ((throughRows inverse53 a0 (plane1, Store.new (roomFor a0))).1,
         (throughRows inverse53 a0 (plane1, Store.new (roomFor a0))).2)).1) = (a0, p)
      rw [hrows, hcols]
  exact hgen (area :: rest) hchain area rest rfl plane hsize

/-- spec 070 FR7, FR22: multi-level 2D inverse 5/3 wavelet transform exactly inverts
`Encode.decomposed forward53` on the exact resolution level list produced by `levelsOf`. -/
theorem reconstructed_decomposed_53_levelsOf (area : Area) (coding : Coding) (plane : Array Int)
    (hsize : plane.size = area.width * area.height) :
    let areas := ((levelsOf area coding).map (·.area)).reverse
    reconstructed inverse53 (Encode.decomposed forward53 areas plane) = (area, plane) := by
  intro areas
  have hareas : areas = ((List.range (coding.levels + 1)).map
      fun r => area.over (2 ^ (coding.levels - r)) (2 ^ (coding.levels - r))).reverse := by
    simp [areas, levelsOf, List.map_map]
  rw [hareas]
  have hhead : ((List.range (coding.levels + 1)).map
      fun r => area.over (2 ^ (coding.levels - r)) (2 ^ (coding.levels - r))).reverse =
      area :: ((List.range coding.levels).map
        fun r => area.over (2 ^ (coding.levels - r)) (2 ^ (coding.levels - r))).reverse := by
    rw [List.range_succ, List.map_append, List.reverse_append]
    simp only [List.map_cons, List.map_nil, Nat.sub_self, Nat.pow_zero, List.reverse_singleton,
      List.singleton_append]
    have h1 : area.over 1 1 = area := by unfold Area.over overUp; simp
    rw [h1]
  have hchain := isLevelChain_over_pow area coding.levels
  rw [hhead] at hchain ⊢
  exact reconstructed_decomposed_53 area _ plane hchain hsize

/-! ## 4. Raw/bypass and packet-header bit-packing (D.6, B.10.1) -/

private def foldBitsByte (count : Nat) (f : Nat → Bool) : Nat :=
  count.fold (init := 0) fun k _ v => 2 * v + if f k then 1 else 0

private theorem foldBitsByte_lt (count : Nat) (f : Nat → Bool) :
    foldBitsByte count f < 2 ^ count := by
  induction count with
  | zero => simp [foldBitsByte, Nat.fold_zero]
  | succ c ih =>
    unfold foldBitsByte
    rw [Nat.fold_succ]
    change 2 * foldBitsByte c f + (if f c then 1 else 0) < 2 ^ (c + 1)
    rw [Nat.pow_succ]
    cases f c <;> simp <;> omega

private theorem list_range_succ_eq (k : Nat) :
    List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    calc List.range (k + 2)
        = List.range (k + 1) ++ [k + 1] := List.range_succ
      _ = 0 :: ((List.range k).map (· + 1) ++ [k + 1]) := by rw [ih, List.cons_append]
      _ = 0 :: (List.range k ++ [k]).map (· + 1) := by rw [List.map_append]; rfl
      _ = 0 :: (List.range (k + 1)).map (· + 1) := by rw [← List.range_succ]

private theorem foldBitsByte_testBit (count : Nat) (f : Nat → Bool) (j : Nat) (hj : j < count) :
    (foldBitsByte count f).testBit (count - 1 - j) = f j := by
  induction count with
  | zero => omega
  | succ c ih =>
    unfold foldBitsByte
    rw [Nat.fold_succ]
    change (2 * foldBitsByte c f + (if f c then 1 else 0)).testBit (c - j) = f j
    by_cases hjc : j = c
    · subst hjc
      simp only [Nat.sub_self, Nat.testBit_zero]
      cases hfc : f j <;> simp
    · have hsub : c - j = (c - 1 - j) + 1 := by omega
      rw [hsub, Nat.testBit_succ]
      have hdiv : (2 * foldBitsByte c f + (if f c then 1 else 0)) / 2 = foldBitsByte c f := by
        cases f c <;> simp <;> omega
      rw [hdiv]
      exact ih (by omega)

/-- Read `n` raw bits with `Scan.rawBit`. -/
def readRawBits (n : Nat) (s : Scan) : List Bool × Scan :=
  match n with
  | 0 => ([], s)
  | n + 1 =>
    let (b, s') := s.rawBit
    let (rest, s'') := readRawBits n s'
    (b :: rest, s'')

/-- Read `n` bits with `Jpeg2000.bit`. -/
def readHeaderBits (n : Nat) : StateM Bits (List Bool) :=
  match n with
  | 0 => return []
  | n + 1 => do
    let b ← bit
    let rest ← readHeaderBits n
    return b :: rest

private theorem pack_bits_fold_eq (count : Nat) (f : Nat → Bool) (hcount : count ≤ 8) :
    ((foldBitsByte count f).toUInt8).toNat = foldBitsByte count f := by
  have hlt : foldBitsByte count f < 2 ^ count := foldBitsByte_lt count f
  have h256 : 2 ^ count ≤ 256 := Nat.pow_le_pow_right (by decide) hcount
  simp only [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : foldBitsByte count f < 256)]

/-- spec 070 FR7, FR22: reading bits back from a packed packet-header byte with `Jpeg2000.bit`
recovers every bit exactly (T.800 B.10.1). -/
theorem readHeaderBits_from_loaded (count : Nat) (f : Nat → Bool) (s : Bits)
    (hcount : count ≤ 8)
    (hb : s.byte = (foldBitsByte count f).toUInt8) (hl : s.left = count) :
    (readHeaderBits count).run s =
      ((List.range count).map f, { s with left := 0 }) := by
  have hgen : ∀ (k : Nat), k ≤ count → ∀ (st : Bits),
      st.byte = (foldBitsByte count f).toUInt8 → st.left = k →
      (readHeaderBits k).run st =
        ((List.range k).map fun i => f (count - k + i), { st with left := 0 }) := by
    intro k hk
    induction k with
    | zero =>
      intro st _ hst
      change ([], st) = ([], { st with left := 0 })
      rw [← hst]
    | succ k ih =>
      intro st hsb hst
      have hidx : count - 1 - (count - (k + 1)) = k := by omega
      have htb := foldBitsByte_testBit count f (count - (k + 1)) (by omega)
      rw [hidx] at htb
      have hbit : bit.run st = (f (count - (k + 1)), { st with left := k }) := by
        unfold bit
        have hne : k + 1 ≠ 0 := by omega
        change (if st.left = 0 then _ else (st.byte.toNat.testBit (st.left - 1), { st with left := st.left - 1 })) = _
        rw [hst, ite_eq_right hne, Nat.add_sub_cancel, hsb, pack_bits_fold_eq count f hcount, htb]
      have hih := ih (Nat.le_of_succ_le hk) { st with left := k } hsb rfl
      show (do let b ← bit; let rest ← readHeaderBits k; return b :: rest).run st = _
      simp only [StateT.run_bind, hbit, StateT.run_pure]
      change (let r := (readHeaderBits k).run { st with left := k }; (f (count - (k + 1)) :: r.1, r.2)) = _
      rw [hih]
      refine Prod.ext ?_ rfl
      rw [list_range_succ_eq, List.map_cons, List.map_map]
      simp only [Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro i _
      dsimp only [Function.comp_def]
      congr 1; omega
  have h := hgen count (Nat.le_refl _) s hb hl
  simpa using h

/-- spec 070 FR7, FR22: reading bits back from `Encode.packed` with `Scan.rawBit` recovers every
bit of a packed byte (including zero-bit stuffing after `0xFF`, T.800 D.6). -/
theorem read_rawBit_packed_byte (count : Nat) (f : Nat → Bool) (hcount : count ≤ 8)
    (s : Scan) (hbp : s.bp < s.stop)
    (hbyte : s.data[s.bp]?.getD 0xFF = (foldBitsByte count f).toUInt8)
    (hct0 : s.ct = 0)
    (hroom : count = if s.c = 0xFF then 7 else 8) :
    (readRawBits count s).1 = (List.range count).map f ∧
    (readRawBits count s).2.bp = s.bp + 1 ∧
    (readRawBits count s).2.c = (foldBitsByte count f).toUInt32 ∧
    (readRawBits count s).2.ct = 0 := by
  have hlt : foldBitsByte count f < 2 ^ count := foldBitsByte_lt count f
  have h256 : 2 ^ count ≤ 256 := Nat.pow_le_pow_right (by decide) hcount
  have hval_lt : foldBitsByte count f < 256 := by omega
  have hba : Jbig2.byteAt s.data s.stop s.bp = (foldBitsByte count f).toUInt32 := by
    unfold Jbig2.byteAt
    rw [ite_eq_left hbp, hbyte]
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    simp only [UInt8.toUInt32, Nat.toUInt8, Nat.toUInt32, UInt8.toNat_ofNat',
      Nat.mod_eq_of_lt hval_lt]
    exact (Nat.mod_eq_of_lt (by omega : foldBitsByte count f < 2 ^ 32)).symm
  cases count with
  | zero =>
    by_cases hff : s.c = 0xFF <;> simp [hff] at hroom
  | succ k =>
    have hfirst : s.rawBit = (f 0, { s with c := (foldBitsByte (k + 1) f).toUInt32, ct := k, bp := s.bp + 1 }) := by
      unfold Scan.rawBit
      rw [ite_eq_left hct0, hba]
      have hleft : (if s.c = 0xFF then 6 else 7) = k := by
        by_cases hff : s.c = 0xFF <;> simp [hff] at hroom ⊢ <;> omega
      rw [hleft]
      have htoNat : (foldBitsByte (k + 1) f).toUInt32.toNat = foldBitsByte (k + 1) f := by
        rw [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : foldBitsByte (k + 1) f < 2 ^ 32)]
      have htb := foldBitsByte_testBit (k + 1) f 0 (by omega)
      simp only [Nat.add_sub_cancel, Nat.sub_zero] at htb
      dsimp only
      rw [htoNat, htb]
    have hrest : ∀ (m : Nat), m ≤ k → ∀ (st : Scan),
        st.c = (foldBitsByte (k + 1) f).toUInt32 → st.ct = m →
        (readRawBits m st).1 = ((List.range m).map fun i => f (k + 1 - m + i)) ∧
        (readRawBits m st).2.bp = st.bp ∧
        (readRawBits m st).2.c = st.c ∧
        (readRawBits m st).2.ct = 0 := by
      intro m hm
      induction m with
      | zero => intro st _ hst; simp [readRawBits, hst]
      | succ m ih =>
        intro st hsc hst
        have hstep : st.rawBit = (f (k + 1 - (m + 1)), { st with ct := m }) := by
          unfold Scan.rawBit
          have hne : m + 1 ≠ 0 := by omega
          rw [hst, ite_eq_right hne, Nat.add_sub_cancel, hsc]
          have htoNat : (foldBitsByte (k + 1) f).toUInt32.toNat = foldBitsByte (k + 1) f := by
            rw [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : foldBitsByte (k + 1) f < 2 ^ 32)]
          rw [htoNat]
          have htb := foldBitsByte_testBit (k + 1) f (k + 1 - (m + 1)) (by omega)
          have hidx : k + 1 - 1 - (k + 1 - (m + 1)) = m := by omega
          rw [hidx] at htb
          rw [htb]
        have hih := ih (Nat.le_of_succ_le hm) { st with ct := m } hsc rfl
        show (match st.rawBit with | (b, s') => match readRawBits m s' with | (rest, s'') => (b :: rest, s'')).1 = _ ∧
          (match st.rawBit with | (b, s') => match readRawBits m s' with | (rest, s'') => (b :: rest, s'')).2.bp = _ ∧
          (match st.rawBit with | (b, s') => match readRawBits m s' with | (rest, s'') => (b :: rest, s'')).2.c = _ ∧
          (match st.rawBit with | (b, s') => match readRawBits m s' with | (rest, s'') => (b :: rest, s'')).2.ct = 0
        rw [hstep]
        dsimp only
        refine ⟨?_, hih.2.1, hih.2.2.1, hih.2.2.2⟩
        rw [hih.1, list_range_succ_eq, List.map_cons, List.map_map]
        simp only [Nat.add_zero]
        congr 1
        apply List.map_congr_left
        intro i _; dsimp only [Function.comp_def]; congr 1; omega
    have hr := hrest k (Nat.le_refl _)
      { s with c := (foldBitsByte (k + 1) f).toUInt32, ct := k, bp := s.bp + 1 } rfl rfl
    show (match s.rawBit with | (b, s') => match readRawBits k s' with | (rest, s'') => (b :: rest, s'')).1 = _ ∧
      (match s.rawBit with | (b, s') => match readRawBits k s' with | (rest, s'') => (b :: rest, s'')).2.bp = _ ∧
      (match s.rawBit with | (b, s') => match readRawBits k s' with | (rest, s'') => (b :: rest, s'')).2.c = _ ∧
      (match s.rawBit with | (b, s') => match readRawBits k s' with | (rest, s'') => (b :: rest, s'')).2.ct = 0
    rw [hfirst]
    dsimp only
    refine ⟨?_, hr.2.1, hr.2.2.1, hr.2.2.2⟩
    rw [hr.1, list_range_succ_eq, List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _; dsimp only [Function.comp_def]; congr 1; omega

/-! ## 5. The samples of a tile (spec 070 FR7, FR22) -/

private theorem plan_tile_choices_size (size : Size) (plan : Encode.Plan) (index : Nat)
    (hsize : plan.size = size) :
    (plan.tile index).choices.size = size.components.size := by
  unfold Encode.Plan.tile
  rw [hsize]
  have hall : ∀ c ∈ List.range size.components.size,
      (choiceOf { style := some plan.style, codings := plan.codings, regions := plan.regions
                  quantization := some plan.quantization, quantizations := plan.quantizations } {} c).isSome = true := by
    intro c _
    have hcod : ∃ cd, (plan.codings.lookup c <|> some plan.style.coding) = some cd := by
      cases h : plan.codings.lookup c with
      | some cd => exact ⟨cd, rfl⟩
      | none => exact ⟨plan.style.coding, rfl⟩
    have hq : ∃ qt, (plan.quantizations.lookup c <|> some plan.quantization) = some qt := by
      cases h : plan.quantizations.lookup c with
      | some qt => exact ⟨qt, rfl⟩
      | none => exact ⟨plan.quantization, rfl⟩
    obtain ⟨cd, hcd⟩ := hcod
    obtain ⟨qt, hqt⟩ := hq
    unfold choiceOf
    have h1 : (List.lookup c ([] : List (Nat × Coding)) <|> some plan.style.coding) = some plan.style.coding := rfl
    have h2 : (List.lookup c ([] : List (Nat × Quantization)) <|> some plan.quantization) = some plan.quantization := rfl
    cases plan.codings.lookup c <;> cases plan.quantizations.lookup c <;> rfl
  rw [List.size_toArray]
  have hlen : ∀ (xs : List Nat) (f : Nat → Option Choice),
      (∀ x ∈ xs, (f x).isSome = true) → (xs.filterMap f).length = xs.length := by
    intro xs f h
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have hx := h x List.mem_cons_self
      cases hf : f x with
      | none => simp [hf] at hx
      | some v => simp [hf, ih fun y hy => h y (List.mem_cons_of_mem x hy)]
  rw [hlen _ _ hall, List.length_range]

private theorem shifted_plane_eq (component : Component) (area whole : Area) (plane : Array Int)
    (hsz : plane.size = whole.width * whole.height)
    (hx0 : area.x0 = whole.x0) (hy0 : area.y0 = whole.y0)
    (hw : area.width = whole.width) (hh : area.height = whole.height) :
    let move : Int := if component.isSigned then 0 else 2 ^ (component.bits - 1)
    ((Array.range (area.width * area.height)).map fun i =>
      let (x, y) := (area.x0 + i % area.width - whole.x0, area.y0 + i / area.width - whole.y0)
      plane[y * whole.width + x]?.getD 0 - move) = plane.map (· - move) := by
  intro move
  apply array_int_ext
  · simp [hw, hh, hsz]
  · intro i hi
    simp only [Array.size_map, Array.size_range] at hi
    have hi' : i < plane.size := by rw [hsz, ← hw, ← hh]; exact hi
    simp only [Array.getElem?_eq_getElem hi', Array.getElem?_map, Array.getElem?_range,
      ite_eq_left hi]
    simp only [Option.map, Option.getD_some]
    have hx : area.x0 + i % area.width - whole.x0 = i % area.width := by
      rw [hx0]; exact Nat.add_sub_cancel_left _ _
    have hy : area.y0 + i / area.width - whole.y0 = i / area.width := by
      rw [hy0]; exact Nat.add_sub_cancel_left _ _
    rw [hx, hy, ← hw]
    have hidx : i / area.width * area.width + i % area.width = i := by
      have hdm := Nat.div_add_mod i area.width
      rw [Nat.mul_comm] at hdm; exact hdm
    rw [hidx, Array.getElem?_eq_getElem hi', Option.getD_some]

private theorem map_whole_inverse_list (xs : List (Area × Array Int)) :
    xs.map (fun (a, arr) => (a, arr.map fun n => whole n.natAbs 0 (decide (n < 0)))) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | mk a arr =>
      rw [List.map_cons, ih]
      dsimp only
      apply congrArg (· :: xs)
      have harr : arr.map (fun n => whole n.natAbs 0 (decide (n < 0))) = arr := by
        apply array_int_ext (by simp)
        intro j hj
        simp only [Array.size_map] at hj
        simp only [Array.getElem?_eq_getElem hj, Array.getElem?_map, Option.map_some, Option.getD_some]
        exact whole_inverse _
      rw [harr]

private theorem samples_map_whole_toList (shifted : Array (Array Int)) (h3 : 3 ≤ shifted.size) :
    (shifted.map Samples.whole).toList =
      Samples.whole shifted[0] :: Samples.whole shifted[1] :: Samples.whole shifted[2] ::
        ((shifted.map Samples.whole).toList.drop 3) := by
  have hlen : 3 ≤ (shifted.map Samples.whole).toList.length := by simp; omega
  cases hL : (shifted.map Samples.whole).toList with
  | nil => rw [hL] at hlen; simp at hlen
  | cons x0 r0 =>
    cases r0 with
    | nil => rw [hL] at hlen; simp at hlen
    | cons x1 r1 =>
      cases r1 with
      | nil => rw [hL] at hlen; simp at hlen
      | cons x2 r2 =>
        have hx0 : (shifted.map Samples.whole)[0]? = some x0 := by
          rw [← Array.getElem?_toList, hL]; rfl
        have hx1 : (shifted.map Samples.whole)[1]? = some x1 := by
          rw [← Array.getElem?_toList, hL]; rfl
        have hx2 : (shifted.map Samples.whole)[2]? = some x2 := by
          rw [← Array.getElem?_toList, hL]; rfl
        simp only [Array.getElem?_map, Array.getElem?_eq_getElem (by omega : 0 < shifted.size),
          Option.map_some, Option.some.injEq] at hx0
        simp only [Array.getElem?_map, Array.getElem?_eq_getElem (by omega : 1 < shifted.size),
          Option.map_some, Option.some.injEq] at hx1
        simp only [Array.getElem?_map, Array.getElem?_eq_getElem (by omega : 2 < shifted.size),
          Option.map_some, Option.some.injEq] at hx2
        rw [← hx0, ← hx1, ← hx2]; rfl

/-- spec 070 FR7, FR22: the samples of an image of one tile come back exactly, from the coefficients that they give:
1. DC level shift (`G-1`)
2. optional RCT forward transform (`G-3` to `G-5`)
3. multi-level 2D 5/3 forward wavelet transform (`F.4`)
4. coefficient representation (`whole`)
5. multi-level 2D 5/3 inverse wavelet transform (`F.3`)
6. optional RCT inverse transform (`G-6` to `G-8`)
7. inverse DC level shift and clamping (`G.1.2`). -/
theorem jpx_reversible_tile (size : Size) (plan : Encode.Plan) (index : Nat)
    (planes : Array (Array Int))
    (hsize : plan.size = size)
    (hcomp_eq : size.components.size = planes.size)
    (hrev : ∀ i, i < size.components.size →
      ((componentsOf size (plan.tile index))[i]?.getD default).choice.coding.isReversible = true)
    (hplane_sz : ∀ i, i < size.components.size →
      let c := size.components[i]?.getD default
      let tileArea := (size.tile index).over c.dx c.dy
      let whole := size.ofComponent c
      (planes[i]?.getD #[]).size = whole.width * whole.height ∧
      tileArea.x0 = whole.x0 ∧ tileArea.y0 = whole.y0 ∧
      tileArea.width = whole.width ∧ tileArea.height = whole.height)
    (hrange : ∀ i, i < size.components.size →
      let c := size.components[i]?.getD default
      let half : Int := 2 ^ (c.bits - 1)
      let p := planes[i]?.getD #[]
      ∀ j, j < p.size →
        let v := p[j]?.getD 0
        if c.isSigned then -half ≤ v ∧ v ≤ half - 1 else 0 ≤ v ∧ v ≤ 2 * half - 1)
    (htrans_ok : plan.style.isTransformed = true →
      areTransformable (componentsOf size (plan.tile index)) = true ∧
      3 ≤ size.components.size ∧
      let a := (componentsOf size (plan.tile index))[0]?.getD default
      let b := (componentsOf size (plan.tile index))[1]?.getD default
      let c := (componentsOf size (plan.tile index))[2]?.getD default
      b.area.width * b.area.height = a.area.width * a.area.height ∧
      c.area.width * c.area.height = a.area.width * a.area.height) :
    let components := componentsOf size (plan.tile index)
    let preparedSamples := Encode.prepared plan components planes
    let coded := components.zipWith (bs := preparedSamples) Encode.coefficients
    let reconstructedSamples := components.zipWith (bs := coded) fun _ levels =>
      Samples.whole (reconstructed inverse53 (levels.map fun (a, vs) =>
        (a, vs.map fun n => whole n.natAbs 0 (decide (n < 0))))).2
    let unmixedRes := if plan.style.isTransformed then unmixed components reconstructedSamples
      else .ok reconstructedSamples
    unmixedRes.map (fun all => components.zipWith (bs := all) fun own s => finished own.component s) =
      .ok planes := by
  intro components preparedSamples coded reconstructedSamples unmixedRes
  have hchoices_sz : (plan.tile index).choices.size = size.components.size :=
    plan_tile_choices_size size plan index hsize
  have hcomp_sz : components.size = size.components.size := by
    simp [components, componentsOf, hchoices_sz]
  let shifted : Array (Array Int) := components.zipWith (bs := planes) fun own plane =>
    let whole := size.ofComponent own.component
    let move : Int := if own.component.isSigned then 0 else 2 ^ (own.component.bits - 1)
    (Array.range (own.area.width * own.area.height)).map fun i =>
      let (x, y) := (own.area.x0 + i % own.area.width - whole.x0, own.area.y0 + i / own.area.width - whole.y0)
      plane[y * whole.width + x]?.getD 0 - move
  have hshifted_sz : shifted.size = size.components.size := by
    simp [shifted, hcomp_sz, hcomp_eq]
  have hcomp_c : ∀ i (hi : i < size.components.size),
      (components[i]?.getD default).component = size.components[i]?.getD default := by
    intro i hi
    simp only [components, componentsOf, Array.getElem?_zipWith,
      Array.getElem?_eq_getElem hi,
      Array.getElem?_eq_getElem (by rw [hchoices_sz]; exact hi), Option.getD_some]
  have hcomp_area : ∀ i (hi : i < size.components.size),
      (components[i]?.getD default).area =
        (size.tile index).over (size.components[i]?.getD default).dx (size.components[i]?.getD default).dy := by
    intro i hi
    simp only [components, componentsOf, Array.getElem?_zipWith,
      Array.getElem?_eq_getElem hi,
      Array.getElem?_eq_getElem (by rw [hchoices_sz]; exact hi), Option.getD_some]
    simp [Encode.Plan.tile]
  have hshifted_eq : ∀ i, i < size.components.size →
      let c := size.components[i]?.getD default
      let move : Int := if c.isSigned then 0 else 2 ^ (c.bits - 1)
      shifted[i]?.getD #[] = (planes[i]?.getD #[]).map (· - move) := by
    intro i hi
    have hci : i < components.size := by rw [hcomp_sz]; exact hi
    have hpi : i < planes.size := by rw [← hcomp_eq]; exact hi
    have hps := hplane_sz i hi
    dsimp only [shifted]
    rw [Array.getElem?_zipWith, Array.getElem?_eq_getElem hci, Array.getElem?_eq_getElem hpi]
    simp only [Option.getD_some]
    have hci_eq : components[i] = components[i]?.getD default := by
      rw [Array.getElem?_eq_getElem hci]; rfl
    have hpi_eq : planes[i] = planes[i]?.getD #[] := by
      rw [Array.getElem?_eq_getElem hpi]; rfl
    rw [hci_eq, hpi_eq, hcomp_c i hi, hcomp_area i hi]
    exact shifted_plane_eq (size.components[i]?.getD default)
      ((size.tile index).over (size.components[i]?.getD default).dx (size.components[i]?.getD default).dy)
      (size.ofComponent (size.components[i]?.getD default))
      (planes[i]?.getD #[]) hps.1 hps.2.1 hps.2.2.1 hps.2.2.2.1 hps.2.2.2.2
  have hshifted_area_sz : ∀ i, i < size.components.size →
      (shifted[i]?.getD #[]).size =
        (components[i]?.getD default).area.width * (components[i]?.getD default).area.height := by
    intro i hi
    have hci : i < components.size := by rw [hcomp_sz]; exact hi
    have hpi : i < planes.size := by rw [← hcomp_eq]; exact hi
    dsimp only [shifted]
    rw [Array.getElem?_zipWith, Array.getElem?_eq_getElem hci, Array.getElem?_eq_getElem hpi]
    simp only [Option.getD_some, Array.size_map, Array.size_range]
  have hall_eq : shifted.mapIdx (fun i v =>
      if (components[i]?.map (·.choice.coding.isReversible)).getD true then Samples.whole v
      else Samples.real ⟨v.map Float.ofInt⟩) = shifted.map Samples.whole := by
    apply Array.ext (by simp)
    intro i hi1 hi2
    have hi : i < size.components.size := by simp [hshifted_sz] at hi1; exact hi1
    have hci : i < components.size := by rw [hcomp_sz]; exact hi
    have hsi : i < shifted.size := by rw [hshifted_sz]; exact hi
    have hri := hrev i hi
    rw [Array.getElem?_eq_getElem hci, Option.getD_some] at hri
    have hget : (shifted.mapIdx (fun i v =>
        if (components[i]?.map (·.choice.coding.isReversible)).getD true then Samples.whole v
        else Samples.real ⟨v.map Float.ofInt⟩))[i]? = (shifted.map Samples.whole)[i]? := by
      simp only [Array.getElem?_mapIdx, Array.getElem?_map, Array.getElem?_eq_getElem hsi,
        Array.getElem?_eq_getElem hci, Option.map_some, Option.getD_some, hri, ↓reduceIte]
    simp only [Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hi2, Option.some.injEq] at hget
    exact hget
  have hprep_eq : preparedSamples =
      if !plan.style.isTransformed then shifted.map Samples.whole
      else match (shifted.map Samples.whole).toList with
        | .whole a :: .whole b :: .whole c :: rest =>
          let (y0, y1, y2) := Encode.mixWhole a b c
          (.whole y0 :: .whole y1 :: .whole y2 :: rest).toArray
        | _ => shifted.map Samples.whole := by
    unfold preparedSamples Encode.prepared
    rw [hsize]
    change (let all := shifted.mapIdx (fun i v =>
        if (components[i]?.map (·.choice.coding.isReversible)).getD true then Samples.whole v
        else Samples.real ⟨v.map Float.ofInt⟩)
      if !plan.style.isTransformed then all
      else match all.toList with
        | .whole a :: .whole b :: .whole c :: rest =>
          let (a, b, c) := Encode.mixWhole a b c
          (.whole a :: .whole b :: .whole c :: rest).toArray
        | .real a :: .real b :: .real c :: rest =>
          let (a, b, c) := mixReal forwardFactors a b c
          (.real a :: .real b :: .real c :: rest).toArray
        | _ => all) = _
    dsimp only
    rw [hall_eq]
    split
    · rfl
    · cases hlst : (shifted.map Samples.whole).toList with
      | nil => rfl
      | cons s0 rest =>
        cases s0 with
        | whole a =>
          cases rest with
          | nil => rfl
          | cons s1 rest1 =>
            cases s1 with
            | whole b =>
              cases rest1 with
              | nil => rfl
              | cons s2 rest2 =>
                cases s2 with
                | whole c => rfl
                | real _ => rfl
            | real _ => rfl
        | real r =>
          have hmem : Samples.real r ∈ (shifted.map Samples.whole).toList := by
            rw [hlst]; exact List.mem_cons_self
          have hmem' := Array.mem_toList_iff.mp hmem
          obtain ⟨_, _, hv⟩ := Array.mem_map.mp hmem'
          cases hv
  have hprep_whole_sz : ∀ i, i < size.components.size →
      ∃ vs, preparedSamples[i]?.getD (.whole #[]) = .whole vs ∧
        vs.size = (components[i]?.getD default).area.width * (components[i]?.getD default).area.height := by
    intro i hi
    have hsi : i < shifted.size := by rw [hshifted_sz]; exact hi
    rw [hprep_eq]
    by_cases ht : plan.style.isTransformed = true
    · simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have htok := htrans_ok ht
      have h3 : 3 ≤ shifted.size := by rw [hshifted_sz]; exact htok.2.1
      have hs0 := hshifted_area_sz 0 (by omega)
      rw [Array.getElem?_eq_getElem (by omega : 0 < shifted.size), Option.getD_some] at hs0
      rw [samples_map_whole_toList shifted h3]
      dsimp only [Encode.mixWhole]
      cases i with
      | zero =>
        exact ⟨_, rfl, by simpa [Array.size_map, Array.size_range] using hs0⟩
      | succ i1 =>
        cases i1 with
        | zero =>
          exact ⟨_, rfl, by simp only [Array.size_map, Array.size_range]; rw [hs0, ← htok.2.2.1]⟩
        | succ i2 =>
          cases i2 with
          | zero =>
            exact ⟨_, rfl, by simp only [Array.size_map, Array.size_range]; rw [hs0, ← htok.2.2.2]⟩
          | succ k =>
            refine ⟨shifted[k + 3], ?_, ?_⟩
            · have hdrop : ((shifted.map Samples.whole).toList.drop 3)[k]? =
                  some (Samples.whole shifted[k + 3]) := by
                rw [List.getElem?_drop, Array.getElem?_toList, Array.getElem?_map,
                    Array.getElem?_eq_getElem (by omega : 3 + k < shifted.size)]
                simp [Nat.add_comm]
              rw [List.getElem?_toArray]
              show (((shifted.map Samples.whole).toList.drop 3)[k]?).getD (.whole #[]) = Samples.whole shifted[k + 3]
              rw [hdrop]; rfl
            · have h := hshifted_area_sz (k + 3) hi
              rw [Array.getElem?_eq_getElem hsi, Option.getD_some] at h
              exact h
    · have hf : plan.style.isTransformed = false := Bool.eq_false_iff.mpr ht
      simp only [hf, Bool.not_false, ↓reduceIte]
      refine ⟨shifted[i], ?_, ?_⟩
      · simp [Array.getElem?_map, Array.getElem?_eq_getElem hsi]
      · have h := hshifted_area_sz i hi
        rw [Array.getElem?_eq_getElem hsi, Option.getD_some] at h
        exact h
  have hprep_sz : preparedSamples.size = size.components.size := by
    rw [hprep_eq]
    by_cases ht : plan.style.isTransformed = true
    · simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have h3 : 3 ≤ shifted.size := by rw [hshifted_sz]; exact (htrans_ok ht).2.1
      rw [samples_map_whole_toList shifted h3]
      simp [List.size_toArray]
      omega
    · have hf : plan.style.isTransformed = false := Bool.eq_false_iff.mpr ht
      simp [hf, hshifted_sz]
  have hrec_eq_prep : reconstructedSamples = preparedSamples := by
    apply Array.ext
    · simp [reconstructedSamples, coded, hcomp_sz, hprep_sz]
    · intro i hi1 hi2
      have hi : i < size.components.size := by rw [← hprep_sz]; exact hi2
      obtain ⟨vs, hvs, hvsz⟩ := hprep_whole_sz i hi
      have hci : i < components.size := by rw [hcomp_sz]; exact hi
      have hpi : i < preparedSamples.size := by rw [hprep_sz]; exact hi
      rw [Array.getElem?_eq_getElem hpi, Option.getD_some] at hvs
      have hget : reconstructedSamples[i]? = preparedSamples[i]? := by
        simp only [reconstructedSamples, coded, Array.getElem?_zipWith,
          Array.getElem?_eq_getElem hci, Array.getElem?_eq_getElem hpi, hvs]
        have hci_eq : components[i] = components[i]?.getD default := by
          rw [Array.getElem?_eq_getElem hci, Option.getD_some]
        rw [hci_eq]
        dsimp only [Encode.coefficients]
        rw [map_whole_inverse_list]
        have hareas_eq : ((components[i]?.getD default).levels.toList.map (·.area)).reverse =
            ((levelsOf (components[i]?.getD default).area (components[i]?.getD default).choice.coding).map (·.area)).reverse := by
          have hlevels : (components[i]?.getD default).levels =
              (levelsOf (components[i]?.getD default).area (components[i]?.getD default).choice.coding).toArray := by
            simp only [components, componentsOf, Array.getElem?_zipWith,
              Array.getElem?_eq_getElem hi,
              Array.getElem?_eq_getElem (by rw [hchoices_sz]; exact hi), Option.getD_some]
          rw [hlevels]
        rw [hareas_eq]
        have hlev := reconstructed_decomposed_53_levelsOf
          (components[i]?.getD default).area
          (components[i]?.getD default).choice.coding
          vs hvsz
        exact congrArg (fun p => some (Samples.whole p.2)) hlev
      simp only [Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hi2, Option.some.injEq] at hget
      exact hget
  have hunmix_eq : unmixedRes = .ok (shifted.map Samples.whole) := by
    unfold unmixedRes
    rw [hrec_eq_prep, hprep_eq]
    by_cases ht : plan.style.isTransformed = true
    · simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have htok := htrans_ok ht
      have h3 : 3 ≤ shifted.size := by rw [hshifted_sz]; exact htok.2.1
      have hlist := samples_map_whole_toList shifted h3
      have hs0 := hshifted_area_sz 0 (by omega)
      have hs1 := hshifted_area_sz 1 (by omega)
      have hs2 := hshifted_area_sz 2 (by omega)
      rw [Array.getElem?_eq_getElem (by omega : 0 < shifted.size), Option.getD_some] at hs0
      rw [Array.getElem?_eq_getElem (by omega : 1 < shifted.size), Option.getD_some] at hs1
      rw [Array.getElem?_eq_getElem (by omega : 2 < shifted.size), Option.getD_some] at hs2
      have hb_sz : shifted[1].size = shifted[0].size := by rw [hs1, hs0, htok.2.2.1]
      have hc_sz : shifted[2].size = shifted[0].size := by rw [hs2, hs0, htok.2.2.2]
      rw [hlist]
      dsimp only
      have harr_eq : (Samples.whole (Encode.mixWhole shifted[0] shifted[1] shifted[2]).1 ::
          Samples.whole (Encode.mixWhole shifted[0] shifted[1] shifted[2]).2.1 ::
          Samples.whole (Encode.mixWhole shifted[0] shifted[1] shifted[2]).2.2 ::
          (shifted.map Samples.whole).toList.drop 3).toArray =
          #[Samples.whole (Encode.mixWhole shifted[0] shifted[1] shifted[2]).1,
            Samples.whole (Encode.mixWhole shifted[0] shifted[1] shifted[2]).2.1,
            Samples.whole (Encode.mixWhole shifted[0] shifted[1] shifted[2]).2.2] ++
            ((shifted.map Samples.whole).toList.drop 3).toArray := by
        apply Array.ext_iff.mpr
        constructor
        · simp
        · intro k hk1 hk2
          have hget : (Samples.whole (Encode.mixWhole shifted[0] shifted[1] shifted[2]).1 ::
              Samples.whole (Encode.mixWhole shifted[0] shifted[1] shifted[2]).2.1 ::
              Samples.whole (Encode.mixWhole shifted[0] shifted[1] shifted[2]).2.2 ::
              (shifted.map Samples.whole).toList.drop 3).toArray[k]? =
              (#[Samples.whole (Encode.mixWhole shifted[0] shifted[1] shifted[2]).1,
                Samples.whole (Encode.mixWhole shifted[0] shifted[1] shifted[2]).2.1,
                Samples.whole (Encode.mixWhole shifted[0] shifted[1] shifted[2]).2.2] ++
                ((shifted.map Samples.whole).toList.drop 3).toArray)[k]? := by
            match k with
            | 0 => rw [Array.getElem?_append_left (by simp)]; rfl
            | 1 => rw [Array.getElem?_append_left (by simp)]; rfl
            | 2 => rw [Array.getElem?_append_left (by simp)]; rfl
            | n + 3 =>
              rw [Array.getElem?_append_right (by simp), List.getElem?_toArray, List.getElem?_toArray]
              simp
          simp only [Array.getElem?_eq_getElem hk1, Array.getElem?_eq_getElem hk2, Option.some.injEq] at hget
          exact hget
      rw [harr_eq]
      have hum := unmixed_mixWhole components shifted[0] shifted[1] shifted[2]
        ((shifted.map Samples.whole).toList.drop 3).toArray htok.1 hb_sz hc_sz
      dsimp only at hum
      rw [hum]
      congr 1
      have hback : (#[Samples.whole shifted[0], Samples.whole shifted[1], Samples.whole shifted[2]] ++
          ((shifted.map Samples.whole).toList.drop 3).toArray).toList = (shifted.map Samples.whole).toList := by
        rw [hlist]; simp
      calc #[Samples.whole shifted[0], Samples.whole shifted[1], Samples.whole shifted[2]] ++
            ((shifted.map Samples.whole).toList.drop 3).toArray
          = (#[Samples.whole shifted[0], Samples.whole shifted[1], Samples.whole shifted[2]] ++
            ((shifted.map Samples.whole).toList.drop 3).toArray).toList.toArray := by simp
        _ = (shifted.map Samples.whole).toList.toArray := by rw [hback]
        _ = shifted.map Samples.whole := Array.toArray_toList
    · have hf : plan.style.isTransformed = false := Bool.eq_false_iff.mpr ht
      simp [hf]
  rw [hunmix_eq]
  simp only [Except.map]
  congr 1
  apply Array.ext
  · simp [hcomp_sz, hshifted_sz, hcomp_eq]
  · intro i hi1 hi2
    have hi : i < size.components.size := by rw [hcomp_eq]; exact hi2
    have hci : i < components.size := by rw [hcomp_sz]; exact hi
    have hsi : i < shifted.size := by rw [hshifted_sz]; exact hi
    have hget : (components.zipWith (bs := shifted.map Samples.whole) fun own s => finished own.component s)[i]? = planes[i]? := by
      rw [Array.getElem?_zipWith, Array.getElem?_map,
          Array.getElem?_eq_getElem hci, Array.getElem?_eq_getElem hsi]
      simp only [Option.map_some]
      have hcomp_c' : components[i].component = size.components[i]?.getD default := by
        have hc_eq : components[i] = components[i]?.getD default := by
          rw [Array.getElem?_eq_getElem hci]; rfl
        rw [hc_eq]; exact hcomp_c i hi
      have hsh := hshifted_eq i hi
      rw [Array.getElem?_eq_getElem hsi, Option.getD_some] at hsh
      rw [hcomp_c', hsh, Array.getElem?_eq_getElem hi2]
      have hpi_eq : planes[i] = planes[i]?.getD #[] := by
        rw [Array.getElem?_eq_getElem hi2]; rfl
      rw [hpi_eq]
      congr 1
      exact finished_whole_shift_inverse (size.components[i]?.getD default) (planes[i]?.getD #[]) (hrange i hi)
    simp only [Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hi2, Option.some.injEq] at hget
    exact hget

end Pdf.Jpeg2000
