import Codecs.C.Gen.Vp8.BoolDecoderH
import Codecs.Vp8.Decode

/-!
# VP8 Boundedness Proofs

Proves:
- `Codecs.C.Vp8.bool_get_ends` (spec 068 FR16, FR20): given a valid `range ∈ [128, 255]`
  and `probability ∈ [0, 255]`, `bool_get` never hits `.endless` (or any non-`.outside`
  stop) and leaves `range' ∈ [128, 255]`.
- `Codecs.Vp8.decode_used_le`: `decode` never reports consuming more bytes than its input.
-/

namespace Codecs.C.Vp8

section BoolGetEnds

/-! ## Small `EStateM` combinator -/

private def OutsideOr {α : Type} (P : α → ByteArray → Prop) :
    EStateM.Result Stop ByteArray α → Prop
  | .ok a m' => P a m'
  | .error why _ => ∃ addr, why = .outside addr

private theorem outsideOr_bind {α β : Type} {x : M α} {f : α → M β} {m : ByteArray}
    {P : α → ByteArray → Prop} {Q : β → ByteArray → Prop}
    (hx : OutsideOr P (x m))
    (hf : ∀ a m1, x m = .ok a m1 → P a m1 → OutsideOr Q (f a m1)) :
    OutsideOr Q ((x >>= f) m) := by
  dsimp only [Bind.bind, EStateM.instMonad, EStateM.bind]
  cases h : x m with
  | error e s => rw [h] at hx; exact hx
  | ok a s => rw [h] at hx; exact hf a s h hx

private theorem outsideOr_pure {α : Type} {P : α → ByteArray → Prop} {a : α} {m : ByteArray}
    (h : P a m) : OutsideOr P ((pure a : M α) m) := h

/-! ## Low-level `ByteArray` and memory primitive lemmas -/

private theorem byteArray_size_set (m : ByteArray) (i : Nat) (v : UInt8) (h : i < m.size) :
    (m.set i v h).size = m.size := by
  cases m with
  | mk d => exact Array.size_set h

private theorem byteArray_getElem_set_self (m : ByteArray) (i : Nat) (v : UInt8) (h : i < m.size) :
    (m.set i v h)[i]'(by rw [byteArray_size_set]; exact h) = v := by
  cases m with
  | mk d => exact Array.getElem_set_self h

private theorem byteArray_getElem_set_ne (m : ByteArray) (i j : Nat) (v : UInt8)
    (hi : i < m.size) (hj : j < m.size) (hne : i ≠ j) :
    (m.set i v hi)[j]'(by rw [byteArray_size_set]; exact hj) = m[j]'hj := by
  cases m with
  | mk d => exact Array.getElem_set_ne hi hj hne

private theorem u8_outside (a : UInt32) (m : ByteArray) :
    OutsideOr (fun _ m' => m' = m) (u8 a m) := by
  unfold u8
  split
  · exact rfl
  · exact ⟨a, rfl⟩

private theorem u32_outside (a : UInt32) (m : ByteArray) :
    OutsideOr (fun _ m' => m' = m) (u32 a m) := by
  unfold u32
  split
  · exact rfl
  · exact ⟨a, rfl⟩

private theorem s32_outside (a : UInt32) (m : ByteArray) :
    OutsideOr (fun _ m' => m' = m) (s32 a m) := by
  unfold s32
  exact outsideOr_bind (u32_outside a m) fun _ _ _ hm => outsideOr_pure hm

private theorem put8_ok_eq {a v : UInt32} {m m' : ByteArray}
    (h : put8 a v m = .ok () m') :
    ∃ hlt : place a < m.size, m' = m.set (place a) v.toUInt8 hlt := by
  unfold put8 at h
  split at h
  · rename_i hlt; cases h; exact ⟨hlt, rfl⟩
  · cases h

private theorem put8_outside (a v : UInt32) (m : ByteArray) :
    OutsideOr (fun _ m' => put8 a v m = .ok () m') (put8 a v m) := by
  unfold put8
  split
  · rename_i hlt; exact rfl
  · exact ⟨a, rfl⟩

/-- If `a - b` is not in `{0, 1, 2, 3}`, then `place a` is not in `{place b, ..., place b + 3}`. -/
private theorem place_ne_add {a b : UInt32} {j : Nat} (_hj : j < 4)
    (hne : a - b ≠ UInt32.ofNat j) : place a ≠ place b + j := by
  intro heq
  apply hne
  have h1 : (a - first).toNat = (b - first).toNat + j := heq
  have ha := UInt32.toNat_lt a
  have hb := UInt32.toNat_lt b
  have hfn : first.toNat = 0x10000 := rfl
  have hsub_a := UInt32.toNat_sub a first
  have hsub_b := UInt32.toNat_sub b first
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_sub]
  change (2 ^ 32 - b.toNat + a.toNat) % 2 ^ 32 = j % 2 ^ 32
  omega

private theorem put8_preserves_u32 {a b v r : UInt32} {m m' : ByteArray}
    (hne : ∀ j : Nat, j < 4 → a - b ≠ UInt32.ofNat j)
    (hput : put8 a v m = .ok () m')
    (hread : u32 b m = .ok r m) :
    u32 b m' = .ok r m' := by
  rcases put8_ok_eq hput with ⟨hlt, rfl⟩
  unfold u32 at hread ⊢
  split at hread
  · rename_i hsz
    cases hread
    have hsz' : place b + 3 < (m.set (place a) v.toUInt8 hlt).size := by
      rw [byteArray_size_set]; exact hsz
    rw [dite_eq_left hsz']
    have e0 : place a ≠ place b := by simpa using place_ne_add (j := 0) (by omega) (hne 0 (by omega))
    have e1 : place a ≠ place b + 1 := place_ne_add (j := 1) (by omega) (hne 1 (by omega))
    have e2 : place a ≠ place b + 2 := place_ne_add (j := 2) (by omega) (hne 2 (by omega))
    have e3 : place a ≠ place b + 3 := place_ne_add (j := 3) (by omega) (hne 3 (by omega))
    rw [byteArray_getElem_set_ne _ _ _ _ hlt (by omega) e0,
        byteArray_getElem_set_ne _ _ _ _ hlt (by omega) e1,
        byteArray_getElem_set_ne _ _ _ _ hlt (by omega) e2,
        byteArray_getElem_set_ne _ _ _ _ hlt (by omega) e3]
  · cases hread

private theorem put32_outside_preserves_u32 {a b v r : UInt32} {m : ByteArray}
    (hne : ∀ i j : Nat, i < 4 → j < 4 → (a + UInt32.ofNat i) - b ≠ UInt32.ofNat j)
    (hread : u32 b m = .ok r m) :
    OutsideOr (fun _ m' => u32 b m' = .ok r m') (put32 a v m) := by
  unfold put32
  apply outsideOr_bind (put8_outside (a + 3) (v >>> 24) m)
  intro _ m1 _ hp1
  have hr1 : u32 b m1 = .ok r m1 :=
    put8_preserves_u32 (fun j hj => hne 3 j (by omega) hj) hp1 hread
  apply outsideOr_bind (put8_outside (a + 2) (v >>> 16) m1)
  intro _ m2 _ hp2
  have hr2 : u32 b m2 = .ok r m2 :=
    put8_preserves_u32 (fun j hj => hne 2 j (by omega) hj) hp2 hr1
  apply outsideOr_bind (put8_outside (a + 1) (v >>> 8) m2)
  intro _ m3 _ hp3
  have hr3 : u32 b m3 = .ok r m3 :=
    put8_preserves_u32 (fun j hj => hne 1 j (by omega) hj) hp3 hr2
  have h4 := put8_outside a v m3
  cases hp4 : put8 a v m3 with
  | error e s => rw [hp4] at h4; exact h4
  | ok _ m4 => exact put8_preserves_u32 (fun j hj => by simpa using hne 0 j (by omega) hj) hp4 hr3

/-- Field offsets `{0, 4, 12, 16}` are disjoint from the `range` field at offset `8` (mod 2³²). -/
private theorem field_disjoint_range (d k : UInt32)
    (hk : k = 0 ∨ k = 4 ∨ k = 12 ∨ k = 16) :
    ∀ i j : Nat, i < 4 → j < 4 → ((d + k) + UInt32.ofNat i) - (d + 8) ≠ UInt32.ofNat j := by
  intro i j hi hj heq
  have hnat := congrArg UInt32.toNat heq
  have hd := UInt32.toNat_lt d
  simp only [UInt32.toNat_sub, UInt32.toNat_add] at hnat
  change (2 ^ 32 - (d.toNat + 8 % 2 ^ 32) % 2 ^ 32 +
          ((d.toNat + k.toNat) % 2 ^ 32 + i % 2 ^ 32) % 2 ^ 32) % 2 ^ 32 = j % 2 ^ 32 at hnat
  rcases hk with rfl | rfl | rfl | rfl
  · change (2 ^ 32 - (d.toNat + 8 % 2 ^ 32) % 2 ^ 32 +
            ((d.toNat + 0) % 2 ^ 32 + i % 2 ^ 32) % 2 ^ 32) % 2 ^ 32 = j % 2 ^ 32 at hnat
    omega
  · change (2 ^ 32 - (d.toNat + 8 % 2 ^ 32) % 2 ^ 32 +
            ((d.toNat + 4) % 2 ^ 32 + i % 2 ^ 32) % 2 ^ 32) % 2 ^ 32 = j % 2 ^ 32 at hnat
    omega
  · change (2 ^ 32 - (d.toNat + 8 % 2 ^ 32) % 2 ^ 32 +
            ((d.toNat + 12) % 2 ^ 32 + i % 2 ^ 32) % 2 ^ 32) % 2 ^ 32 = j % 2 ^ 32 at hnat
    omega
  · change (2 ^ 32 - (d.toNat + 8 % 2 ^ 32) % 2 ^ 32 +
            ((d.toNat + 16) % 2 ^ 32 + i % 2 ^ 32) % 2 ^ 32) % 2 ^ 32 = j % 2 ^ 32 at hnat
    omega

private theorem put8_preserves_zero_at {idx : Nat} {a v : UInt32} {m m' : ByteArray}
    (hidx : idx < m.size) (hz : m[idx] = 0)
    (hok : place a = idx → v.toUInt8 = 0)
    (hput : put8 a v m = .ok () m') :
    ∃ hidx' : idx < m'.size, m'[idx] = 0 := by
  rcases put8_ok_eq hput with ⟨hlt, rfl⟩
  have hidx' : idx < (m.set (place a) v.toUInt8 hlt).size := by
    rw [byteArray_size_set]; exact hidx
  refine ⟨hidx', ?_⟩
  by_cases heq : place a = idx
  · subst heq; rw [byteArray_getElem_set_self]; exact hok rfl
  · rw [byteArray_getElem_set_ne _ _ _ _ hlt hidx heq]; exact hz

private theorem u32_le_255_upper_zero {a r : UInt32} {m : ByteArray}
    (hread : u32 a m = .ok r m) (hr : r ≤ 255) :
    ∃ hsz : place a + 3 < m.size,
      m[place a + 1] = 0 ∧ m[place a + 2] = 0 ∧ m[place a + 3] = 0 := by
  unfold u32 at hread
  split at hread
  · rename_i hsz
    cases hread
    have hrn : (m[place a].toUInt32 ||| m[place a + 1].toUInt32 <<< 8 |||
                m[place a + 2].toUInt32 <<< 16 ||| m[place a + 3].toUInt32 <<< 24).toNat ≤ 255 := hr
    have hb1 : m[place a + 1].toNat < 256 := UInt8.toNat_lt _
    have hb2 : m[place a + 2].toNat < 256 := UInt8.toNat_lt _
    have hb3 : m[place a + 3].toNat < 256 := UInt8.toNat_lt _
    have hshift :
        (m[place a].toUInt32 ||| m[place a + 1].toUInt32 <<< 8 |||
         m[place a + 2].toUInt32 <<< 16 ||| m[place a + 3].toUInt32 <<< 24).toNat =
        m[place a].toNat ||| (m[place a + 1].toNat * 256) |||
        (m[place a + 2].toNat * 65536) ||| (m[place a + 3].toNat * 16777216) := by
      simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, Nat.shiftLeft_eq]
      have s8 : (8 : UInt32).toNat % 32 = 8 := rfl
      have s16 : (16 : UInt32).toNat % 32 = 16 := rfl
      have s24 : (24 : UInt32).toNat % 32 = 24 := rfl
      rw [s8, s16, s24]
      change (m[place a].toNat ||| m[place a + 1].toNat * 256 % 4294967296 |||
              m[place a + 2].toNat * 65536 % 4294967296 |||
              m[place a + 3].toNat * 16777216 % 4294967296) = _
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hshift] at hrn
    have hz1 : m[place a + 1].toNat = 0 := by
      have h1 : m[place a + 1].toNat * 256 ≤
          m[place a].toNat ||| m[place a + 1].toNat * 256 := Nat.right_le_or
      have h2 : m[place a].toNat ||| m[place a + 1].toNat * 256 ≤
          m[place a].toNat ||| m[place a + 1].toNat * 256 |||
          m[place a + 2].toNat * 65536 := Nat.left_le_or
      have h3 : m[place a].toNat ||| m[place a + 1].toNat * 256 |||
          m[place a + 2].toNat * 65536 ≤
          m[place a].toNat ||| m[place a + 1].toNat * 256 |||
          m[place a + 2].toNat * 65536 ||| m[place a + 3].toNat * 16777216 := Nat.left_le_or
      omega
    have hz2 : m[place a + 2].toNat = 0 := by
      have h1 : m[place a + 2].toNat * 65536 ≤
          m[place a].toNat ||| m[place a + 1].toNat * 256 |||
          m[place a + 2].toNat * 65536 := Nat.right_le_or
      have h2 : m[place a].toNat ||| m[place a + 1].toNat * 256 |||
          m[place a + 2].toNat * 65536 ≤
          m[place a].toNat ||| m[place a + 1].toNat * 256 |||
          m[place a + 2].toNat * 65536 ||| m[place a + 3].toNat * 16777216 := Nat.left_le_or
      omega
    have hz3 : m[place a + 3].toNat = 0 := by
      have h1 : m[place a + 3].toNat * 16777216 ≤
          m[place a].toNat ||| m[place a + 1].toNat * 256 |||
          m[place a + 2].toNat * 65536 ||| m[place a + 3].toNat * 16777216 := Nat.right_le_or
      omega
    exact ⟨hsz, UInt8.toNat_inj.mp hz1, UInt8.toNat_inj.mp hz2, UInt8.toNat_inj.mp hz3⟩
  · cases hread

private theorem shr_toUInt8_zero {v s : UInt32} (hv : v ≤ 255) (hs : 8 ≤ s.toNat ∧ s.toNat < 32) :
    (v >>> s).toUInt8 = 0 := by
  apply UInt8.toNat_inj.mp
  change ((v >>> s).toNat % 256) = 0
  rw [UInt32.toNat_shiftRight]
  have hvn : v.toNat ≤ 255 := hv
  have hs' : s.toNat % 32 = s.toNat := Nat.mod_eq_of_lt hs.2
  rw [hs', Nat.shiftRight_eq_div_pow]
  have hpow : 256 ≤ 2 ^ s.toNat := by
    calc 256 = 2 ^ 8 := by decide
      _ ≤ 2 ^ s.toNat := Nat.pow_le_pow_right (by omega) hs.1
  have : v.toNat / 2 ^ s.toNat = 0 := Nat.div_eq_of_lt (by omega)
  simp [this]

/-- Writing `v ≤ 255` via `put32 a v` makes `u32 a` read back `v`, even if `place a` is within
3 bytes of `2³²`, because `r ≤ 255` forces the upper 3 bytes to start at `0`. -/
private theorem put32_outside_u32_self {a v r : UInt32} {m : ByteArray}
    (hread : u32 a m = .ok r m) (hr : r ≤ 255) (hv : v ≤ 255) :
    OutsideOr (fun _ m' => u32 a m' = .ok v m') (put32 a v m) := by
  rcases u32_le_255_upper_zero hread hr with ⟨hsz, hz1, hz2, hz3⟩
  have hv24 : (v >>> 24).toUInt8 = 0 := shr_toUInt8_zero hv ⟨by decide, by decide⟩
  have hv16 : (v >>> 16).toUInt8 = 0 := shr_toUInt8_zero hv ⟨by decide, by decide⟩
  have hv8  : (v >>> 8).toUInt8 = 0 := shr_toUInt8_zero hv ⟨by decide, by decide⟩
  unfold put32
  apply outsideOr_bind (put8_outside (a + 3) (v >>> 24) m)
  intro _ m1 _ hp1
  rcases put8_preserves_zero_at (by omega) hz1 (fun _ => hv24) hp1 with ⟨p1_1, z1_1⟩
  rcases put8_preserves_zero_at (by omega) hz2 (fun _ => hv24) hp1 with ⟨p1_2, z1_2⟩
  rcases put8_preserves_zero_at (by omega) hz3 (fun _ => hv24) hp1 with ⟨p1_3, z1_3⟩
  apply outsideOr_bind (put8_outside (a + 2) (v >>> 16) m1)
  intro _ m2 _ hp2
  rcases put8_preserves_zero_at p1_1 z1_1 (fun _ => hv16) hp2 with ⟨p2_1, z2_1⟩
  rcases put8_preserves_zero_at p1_2 z1_2 (fun _ => hv16) hp2 with ⟨p2_2, z2_2⟩
  rcases put8_preserves_zero_at p1_3 z1_3 (fun _ => hv16) hp2 with ⟨p2_3, z2_3⟩
  apply outsideOr_bind (put8_outside (a + 1) (v >>> 8) m2)
  intro _ m3 _ hp3
  rcases put8_preserves_zero_at p2_1 z2_1 (fun _ => hv8) hp3 with ⟨p3_1, z3_1⟩
  rcases put8_preserves_zero_at p2_2 z2_2 (fun _ => hv8) hp3 with ⟨p3_2, z3_2⟩
  rcases put8_preserves_zero_at p2_3 z2_3 (fun _ => hv8) hp3 with ⟨p3_3, z3_3⟩
  have h4 := put8_outside a v m3
  cases hp4 : put8 a v m3 with
  | error e s => rw [hp4] at h4; exact h4
  | ok _ m4 =>
    have ne1 : place a ≠ place a + 1 := by omega
    have ne2 : place a ≠ place a + 2 := by omega
    have ne3 : place a ≠ place a + 3 := by omega
    rcases put8_preserves_zero_at p3_1 z3_1 (fun h => absurd h ne1) hp4 with ⟨p4_1, z4_1⟩
    rcases put8_preserves_zero_at p3_2 z3_2 (fun h => absurd h ne2) hp4 with ⟨p4_2, z4_2⟩
    rcases put8_preserves_zero_at p3_3 z3_3 (fun h => absurd h ne3) hp4 with ⟨p4_3, z4_3⟩
    rcases put8_ok_eq hp4 with ⟨hlt4, rfl⟩
    change u32 a (m3.set (place a) v.toUInt8 hlt4) = .ok v (m3.set (place a) v.toUInt8 hlt4)
    unfold u32
    rw [dite_eq_left p4_3]
    have hself : (m3.set (place a) v.toUInt8 hlt4)[place a]'(by omega) = v.toUInt8 :=
      byteArray_getElem_set_self m3 (place a) v.toUInt8 hlt4
    have hres : v.toUInt8.toUInt32 = v := by
      apply UInt32.toNat_inj.mp
      have hvn : v.toNat ≤ 255 := hv
      change v.toNat % 256 = v.toNat
      exact Nat.mod_eq_of_lt (by omega)
    simp [hself, z4_1, z4_2, z4_3, hres]

/-! ## Arithmetic lemmas for `split` and range doubling -/

private theorem split_bounds (range : UInt32) (probability : Int32)
    (low : 128 ≤ range) (high : range ≤ 255)
    (least : 0 ≤ probability) (most : probability ≤ 255) :
    let split : UInt32 := 1 + (((range - 1) * probability.toUInt32) >>> (8 : UInt32))
    1 ≤ split ∧ split < range := by
  have hrl : 128 ≤ range.toNat := low
  have hrh : range.toNat ≤ 255 := high
  have hp_nonneg : (0 : Int32).toInt ≤ probability.toInt := Int32.le_iff_toInt_le.mp least
  have hp_le : probability.toInt ≤ (255 : Int32).toInt := Int32.le_iff_toInt_le.mp most
  have h0i : (0 : Int32).toInt = 0 := rfl
  have h255i : (255 : Int32).toInt = 255 := rfl
  rw [h0i] at hp_nonneg
  rw [h255i] at hp_le
  have hpn : probability.toUInt32.toNat ≤ 255 := by
    have hbv : probability.toUInt32.toNat = probability.toBitVec.toNat := rfl
    have hi : probability.toInt = probability.toBitVec.toInt := rfl
    rw [hbv]; rw [hi] at hp_nonneg hp_le
    have := BitVec.toInt_eq_toNat_cond probability.toBitVec
    split at this <;> omega
  have hrm1 : (range - 1).toNat = range.toNat - 1 := by
    rw [UInt32.toNat_sub]; change (2 ^ 32 - 1 + range.toNat) % 2 ^ 32 = _; omega
  have hmul : ((range - 1) * probability.toUInt32).toNat =
      (range.toNat - 1) * probability.toUInt32.toNat := by
    rw [UInt32.toNat_mul, hrm1]
    have : (range.toNat - 1) * probability.toUInt32.toNat < 2 ^ 32 := by
      calc (range.toNat - 1) * probability.toUInt32.toNat
          ≤ 254 * 255 := Nat.mul_le_mul (by omega) hpn
        _ < 2 ^ 32 := by decide
    exact Nat.mod_eq_of_lt this
  have hshr : (((range - 1) * probability.toUInt32) >>> (8 : UInt32)).toNat =
      ((range.toNat - 1) * probability.toUInt32.toNat) / 256 := by
    rw [UInt32.toNat_shiftRight, hmul]
    have h8 : (8 : UInt32).toNat % 32 = 8 := rfl
    rw [h8, Nat.shiftRight_eq_div_pow]
  have hdiv_le : ((range.toNat - 1) * probability.toUInt32.toNat) / 256 ≤ range.toNat - 2 := by
    have h1 : (range.toNat - 1) * probability.toUInt32.toNat ≤ (range.toNat - 1) * 255 :=
      Nat.mul_le_mul_left _ hpn
    omega
  have hsplit_nat :
      (1 + (((range - 1) * probability.toUInt32) >>> (8 : UInt32))).toNat =
      1 + ((range.toNat - 1) * probability.toUInt32.toNat) / 256 := by
    rw [UInt32.toNat_add, hshr]
    have h1 : (1 : UInt32).toNat = 1 := rfl
    rw [h1]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by change 1 ≤ (1 + (((range - 1) * probability.toUInt32) >>> (8 : UInt32))).toNat; omega,
         by change (1 + (((range - 1) * probability.toUInt32) >>> (8 : UInt32))).toNat < range.toNat; omega⟩

private theorem shl1_of_lt_128 {r : UInt32} (hlow : 1 ≤ r) (hlt : r < 128) :
    (r <<< (1 : UInt32)).toNat = 2 * r.toNat ∧ 1 ≤ r <<< (1 : UInt32) ∧ r <<< (1 : UInt32) ≤ 255 := by
  have hl : 1 ≤ r.toNat := hlow
  have hh : r.toNat < 128 := hlt
  have heq : (r <<< (1 : UInt32)).toNat = 2 * r.toNat := by
    rw [UInt32.toNat_shiftLeft]
    have h1 : (1 : UInt32).toNat % 32 = 1 := rfl
    rw [h1, Nat.shiftLeft_eq]
    have : r.toNat * 2 ^ 1 = 2 * r.toNat := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  exact ⟨heq, by change 1 ≤ (r <<< (1 : UInt32)).toNat; omega,
              by change (r <<< (1 : UInt32)).toNat ≤ 255; omega⟩

/-! ## Normalization loop body & invariant -/

private def bool_get_step (d : UInt32) (_ : PUnit) : M (ForInStep PUnit) := do
  unless (← u32 (d + 8)) < 128 do return .done PUnit.unit
  put32 (d + 12) ((← u32 (d + 12)) <<< (1 : UInt32))
  put32 (d + 8) ((← u32 (d + 8)) <<< (1 : UInt32))
  let t1 := (← s32 (d + 16)) + 1
  put32 (d + 16) t1.toUInt32
  if t1 == 8 then
    put32 (d + 16) 0
    if (← u32 (d + 4)) != 0 then
      let t2 := d + 12
      let t3 ← u32 t2
      let t4 ← u32 (d + 0)
      put32 (d + 0) (t4 + 1)
      put32 t2 (t3 ||| (← u8 t4).toUInt32)
      put32 (d + 4) ((← u32 (d + 4)) - 1)
  return .yield PUnit.unit

private theorem step_preserves (d : UInt32) (m : ByteArray) (r : UInt32)
    (hr : u32 (d + 8) m = .ok r m) (hlow : 1 ≤ r) (hhigh : r ≤ 255) :
    OutsideOr
      (fun step m' => match step with
        | .done _ => u32 (d + 8) m' = .ok r m' ∧ 128 ≤ r ∧ r ≤ 255
        | .yield _ =>
            u32 (d + 8) m' = .ok (r <<< (1 : UInt32)) m' ∧
            (r <<< (1 : UInt32)).toNat = 2 * r.toNat ∧
            1 ≤ r <<< (1 : UInt32) ∧ r <<< (1 : UInt32) ≤ 255)
      (bool_get_step d PUnit.unit m) := by
  unfold bool_get_step
  apply outsideOr_bind (P := fun x m' => x = r ∧ m' = m)
    (by rw [hr]; exact ⟨rfl, rfl⟩)
  intro x mx _ hxm
  rw [hxm.1, hxm.2]
  by_cases hlt : r < 128
  · simp only [hlt, ↓reduceIte]
    have hshl := shl1_of_lt_128 hlow hlt
    apply outsideOr_bind (u32_outside (d + 12) m)
    intro v m1 _ hm1; rw [hm1]
    apply outsideOr_bind (put32_outside_preserves_u32 (field_disjoint_range d 12 (by decide)) hr)
    intro _ m2 _ hm2
    apply outsideOr_bind (P := fun x m' => x = r ∧ m' = m2)
      (by rw [hm2]; exact ⟨rfl, rfl⟩)
    intro y m'' _ hym
    rw [hym.1, hym.2]
    apply outsideOr_bind (put32_outside_u32_self hm2 hhigh hshl.2.2)
    intro _ m3 _ hm3
    apply outsideOr_bind (s32_outside (d + 16) m3)
    intro t0 m3' _ hm3'; rw [hm3']
    apply outsideOr_bind (put32_outside_preserves_u32 (field_disjoint_range d 16 (by decide)) hm3)
    intro _ m4 _ hm4
    by_cases h8 : (t0 + 1 == 8) = true
    · simp only [h8, ↓reduceIte]
      apply outsideOr_bind (put32_outside_preserves_u32 (field_disjoint_range d 16 (by decide)) hm4)
      intro _ m5 _ hm5
      apply outsideOr_bind (u32_outside (d + 4) m5)
      intro ilen m5' _ hm5'; rw [hm5']
      by_cases hnz : (ilen != 0) = true
      · simp only [hnz, ↓reduceIte]
        apply outsideOr_bind (u32_outside (d + 12) m5)
        intro t3 m5a _ hm5a; rw [hm5a]
        apply outsideOr_bind (u32_outside (d + 0) m5)
        intro t4 m5b _ hm5b; rw [hm5b]
        apply outsideOr_bind (put32_outside_preserves_u32 (field_disjoint_range d 0 (by decide)) hm5)
        intro _ m6 _ hm6
        apply outsideOr_bind (u8_outside t4 m6)
        intro b8 m6' _ hm6'; rw [hm6']
        apply outsideOr_bind (put32_outside_preserves_u32 (field_disjoint_range d 12 (by decide)) hm6)
        intro _ m7 _ hm7
        apply outsideOr_bind (u32_outside (d + 4) m7)
        intro ilen2 m7' _ hm7'; rw [hm7']
        apply outsideOr_bind (put32_outside_preserves_u32 (field_disjoint_range d 4 (by decide)) hm7)
        intro _ m8 _ hm8
        exact outsideOr_pure ⟨hm8, hshl⟩
      · simp only [hnz, Bool.false_eq_true, ↓reduceIte]
        exact outsideOr_pure ⟨hm5, hshl⟩
    · simp only [h8, Bool.false_eq_true, ↓reduceIte]
      exact outsideOr_pure ⟨hm4, hshl⟩
  · simp only [hlt, ↓reduceIte]
    exact outsideOr_pure ⟨hr, UInt32.not_lt.mp hlt, hhigh⟩

private theorem loop_preserves (d : UInt32) :
    ∀ (k most : Nat) (m : ByteArray) (r : UInt32),
      u32 (d + 8) m = .ok r m → 1 ≤ r → r ≤ 255 →
      128 ≤ r.toNat * 2 ^ k → k < most →
      OutsideOr (fun _ m' => ∃ r', u32 (d + 8) m' = .ok r' m' ∧ 128 ≤ r' ∧ r' ≤ 255)
        (Loop.run (bool_get_step d) most PUnit.unit m)
  | _, 0, _, _, _, _, _, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | 0, _ + 1, m, r, hr, hlow, hhigh, hfuel, _ => by
    unfold Loop.run
    apply outsideOr_bind (step_preserves d m r hr hlow hhigh)
    intro step m1 hs hstep
    cases step with
    | done _ => exact outsideOr_pure ⟨r, hstep⟩
    | yield _ =>
      have hr128 : 128 ≤ r.toNat := by simpa using hfuel
      have hnotlt : ¬ r < 128 := by change ¬ r.toNat < 128; omega
      unfold bool_get_step at hs
      simp [Bind.bind, EStateM.bind, hr, hnotlt, Pure.pure, EStateM.pure] at hs
  | k + 1, most + 1, m, r, hr, hlow, hhigh, hfuel, hlt => by
    unfold Loop.run
    apply outsideOr_bind (step_preserves d m r hr hlow hhigh)
    intro step m1 _ hstep
    cases step with
    | done _ => exact outsideOr_pure ⟨r, hstep⟩
    | yield _ =>
      rcases hstep with ⟨hr1, hdoub, hlow1, hhigh1⟩
      have hfuel1 : 128 ≤ (r <<< (1 : UInt32)).toNat * 2 ^ k := by
        rw [hdoub]
        have heq : 2 * r.toNat * 2 ^ k = r.toNat * 2 ^ (k + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm 2 r.toNat, Nat.mul_assoc, Nat.mul_comm (2 ^ k) 2]
        omega
      exact loop_preserves d k most m1 (r <<< (1 : UInt32)) hr1 hlow1 hhigh1 hfuel1 (by omega)

end BoolGetEnds

/-- spec 068 FR16, FR20: with a range as RFC 6386, 7.3 keeps it, `bool_get` never runs into the bound of a loop, and leaves such a range. -/
theorem bool_get_ends (d : UInt32) (probability : Int32) (m : ByteArray) (range : UInt32)
    (reads : u32 (d + 8) m = .ok range m) (low : 128 ≤ range) (high : range ≤ 255)
    (least : 0 ≤ probability) (most : probability ≤ 255) :
    match bool_get d probability m with
    | .ok _ m' => ∃ range', u32 (d + 8) m' = .ok range' m' ∧ 128 ≤ range' ∧ range' ≤ 255
    | .error why _ => ∃ address, why = .outside address := by
  have hmain : OutsideOr
      (fun _ m' => ∃ range', u32 (d + 8) m' = .ok range' m' ∧ 128 ≤ range' ∧ range' ≤ 255)
      (bool_get d probability m) := by
    have hsplit := split_bounds range probability low high least most
    let split : UInt32 := 1 + (((range - 1) * probability.toUInt32) >>> (8 : UInt32))
    let SPLIT : UInt32 := split <<< (8 : UInt32)
    have hsplit_le : split ≤ 255 := Nat.le_trans (Nat.le_of_lt hsplit.2) high
    have hdiff_bounds : 1 ≤ range - split ∧ range - split ≤ 255 := by
      have hrn : range.toNat ≤ 255 := high
      have hsn : split.toNat < range.toNat := hsplit.2
      have hdn : (range - split).toNat = range.toNat - split.toNat := by
        rw [UInt32.toNat_sub]; omega
      exact ⟨by change 1 ≤ (range - split).toNat; omega,
             by change (range - split).toNat ≤ 255; omega⟩
    have hrun_loop : ∀ m0 : ByteArray, ∀ r0 : UInt32,
        u32 (d + 8) m0 = .ok r0 m0 → 1 ≤ r0 → r0 ≤ 255 →
        OutsideOr (fun _ m' => ∃ range', u32 (d + 8) m' = .ok range' m' ∧ 128 ≤ range' ∧ range' ≤ 255)
          (Loop.run (bool_get_step d) (2 ^ 32) PUnit.unit m0) := by
      intro m0 r0 hr0 hl0 hh0
      have hfuel : 128 ≤ r0.toNat * 2 ^ 7 := by
        have hrn : 1 ≤ r0.toNat := hl0
        calc 128 = 1 * 2 ^ 7 := by decide
          _ ≤ r0.toNat * 2 ^ 7 := Nat.mul_le_mul_right _ hrn
      exact loop_preserves d 7 (2 ^ 32) m0 r0 hr0 hl0 hh0 hfuel (by decide)
    unfold bool_get
    apply outsideOr_bind (P := fun x m' => x = range ∧ m' = m)
      (by rw [reads]; exact ⟨rfl, rfl⟩)
    intro x mx _ hxm
    rw [hxm.1, hxm.2]
    apply outsideOr_bind (u32_outside (d + 12) m)
    intro val m1 _ hm1; rw [hm1]
    by_cases hge : val ≥ SPLIT
    · rw [ite_eq_left hge]
      apply outsideOr_bind (P := fun x m' => x = range ∧ m' = m)
        (by rw [reads]; exact ⟨rfl, rfl⟩)
      intro y my _ hym
      rw [hym.1, hym.2]
      apply outsideOr_bind (put32_outside_u32_self reads high hdiff_bounds.2)
      intro _ m2 _ hm2
      apply outsideOr_bind (u32_outside (d + 12) m2)
      intro val2 m2' _ hm2'; rw [hm2']
      apply outsideOr_bind (put32_outside_preserves_u32 (field_disjoint_range d 12 (by decide)) hm2)
      intro _ m3 _ hm3
      apply outsideOr_bind (hrun_loop m3 (range - split) hm3 hdiff_bounds.1 hdiff_bounds.2)
      intro _ m' _ hm'
      exact outsideOr_pure hm'
    · rw [ite_eq_right hge]
      apply outsideOr_bind (put32_outside_u32_self reads high hsplit_le)
      intro _ m2 _ hm2
      apply outsideOr_bind (hrun_loop m2 split hm2 hsplit.1 hsplit_le)
      intro _ m' _ hm'
      exact outsideOr_pure hm'
  cases hres : bool_get d probability m <;> rw [hres] at hmain <;> exact hmain

end Codecs.C.Vp8

namespace Codecs.Vp8

/-- `decode` never reports consuming more bytes than were passed in. -/
theorem decode_used_le (data : ByteArray) (s : State) :
    (decode data s).used ≤ data.size := by
  unfold decode
  split
  · simp
  · dsimp only
    split
    · split <;> simp
    · simp

end Codecs.Vp8
