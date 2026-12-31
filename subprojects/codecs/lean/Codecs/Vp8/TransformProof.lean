import Codecs.C.Gen.Narrative.Section143H
import Codecs.C.Gen.Narrative.Statics
import Codecs.C.Gen.Vp8.IdctAdd
import Codecs.C.Machine

/-!
# VP8 RFC 6386 §14.3, §14.4, §20.8 transform exactness

Direct proofs over generated monadic `Codecs.C.M` functions and RFC reference arithmetic.
-/

namespace Codecs.Vp8

/-- Exact RFC 6386 §14.4 / §20.8 trigonometric constants. -/
def vp8Sinpi8Sqrt2 : Int32 := 35468
def vp8Cospi8Sqrt2Minus1 : Int32 := 20091

private theorem rows_go_size (more row : Nat) (out : ByteArray) :
    (Codecs.C.rows.go more row out).size = out.size + more := by
  induction more generalizing row out with
  | zero => simp [Codecs.C.rows.go]
  | succ k ih =>
    simp only [Codecs.C.rows.go, ih, ByteArray.size_push]; omega

private theorem rows_go_getElem_old (more row : Nat) (out : ByteArray) (i : Nat) (hi : i < out.size) :
    (Codecs.C.rows.go more row out)[i]'(by rw [rows_go_size]; omega) = out[i] := by
  induction more generalizing row out with
  | zero => rfl
  | succ k ih =>
    have h1 : i < (out.push row.toUInt8).size := by rw [ByteArray.size_push]; omega
    calc (Codecs.C.rows.go k (row / 256) (out.push row.toUInt8))[i]'(by rw [rows_go_size, ByteArray.size_push]; omega)
        = (out.push row.toUInt8)[i]'h1 := ih (row / 256) (out.push row.toUInt8) h1
      _ = out[i]'hi := by
          change (out.data.push row.toUInt8)[i] = out.data[i]
          exact Array.getElem_push_lt hi

private theorem rows_go_getElem_new (more row : Nat) (out : ByteArray) (j : Nat) (hj : j < more) :
    (Codecs.C.rows.go more row out)[out.size + j]'(by rw [rows_go_size]; omega) =
      (row / 256 ^ j).toUInt8 := by
  induction more generalizing row out j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero =>
      simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one, Codecs.C.rows.go]
      have h1 : out.size < (out.push row.toUInt8).size := by rw [ByteArray.size_push]; omega
      calc (Codecs.C.rows.go k (row / 256) (out.push row.toUInt8))[out.size]'(by rw [rows_go_size, ByteArray.size_push]; omega)
          = (out.push row.toUInt8)[out.size]'h1 := rows_go_getElem_old k (row / 256) (out.push row.toUInt8) out.size h1
        _ = row.toUInt8 := by
            change (out.data.push row.toUInt8)[out.data.size] = row.toUInt8
            exact Array.getElem_push_eq
    | succ j' =>
      simp only [Codecs.C.rows.go]
      have heq : out.size + (j' + 1) = (out.push row.toUInt8).size + j' := by
        rw [ByteArray.size_push]; omega
      have hrec := ih (row / 256) (out.push row.toUInt8) j' (by omega)
      rw [show (row / 256) / 256 ^ j' = row / 256 ^ (j' + 1) by
            rw [Nat.div_div_eq_div_mul, Nat.pow_succ']] at hrec
      simpa only [heq] using hrec

private theorem rows_foldl_size (rs : List Nat) (out : ByteArray) :
    (rs.foldl (fun acc row => Codecs.C.rows.go 64 row acc) out).size = out.size + 64 * rs.length := by
  induction rs generalizing out with
  | nil => simp
  | cons r rest ih =>
    simp only [List.foldl_cons, ih, rows_go_size, List.length_cons]; omega

private theorem rows_foldl_getElem_old (rs : List Nat) (out : ByteArray) (i : Nat) (hi : i < out.size) :
    (rs.foldl (fun acc row => Codecs.C.rows.go 64 row acc) out)[i]'(by rw [rows_foldl_size]; omega) = out[i] := by
  induction rs generalizing out with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.foldl_cons]
    have h1 : i < (Codecs.C.rows.go 64 r out).size := by rw [rows_go_size]; omega
    exact (ih (Codecs.C.rows.go 64 r out) h1).trans (rows_go_getElem_old 64 r out i hi)

private theorem rows_foldl_getElem_at (rs : List Nat) (out : ByteArray) (r j : Nat)
    (hr : r < rs.length) (hj : j < 64) :
    (rs.foldl (fun acc row => Codecs.C.rows.go 64 row acc) out)[out.size + 64 * r + j]'(by rw [rows_foldl_size]; omega) =
      (rs[r] / 256 ^ j).toUInt8 := by
  induction rs generalizing out r with
  | nil => simp at hr
  | cons head rest ih =>
    cases r with
    | zero =>
      simp only [List.foldl_cons, List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero]
      have h1 : out.size + j < (Codecs.C.rows.go 64 head out).size := by rw [rows_go_size]; omega
      exact (rows_foldl_getElem_old rest (Codecs.C.rows.go 64 head out) (out.size + j) h1).trans
        (rows_go_getElem_new 64 head out j hj)
    | succ r' =>
      simp only [List.foldl_cons, List.getElem_cons_succ]
      have hrec := ih (Codecs.C.rows.go 64 head out) r' (by simp at hr; omega)
      have heq : out.size + 64 * (r' + 1) + j = (Codecs.C.rows.go 64 head out).size + 64 * r' + j := by
        rw [rows_go_size]; omega
      simpa only [heq] using hrec

private theorem rows_getElem_at (size : Nat) (rs : List Nat) (r j : Nat)
    (hr : r < rs.length) (hj : j < 64) (hsz : 64 * r + j < size) :
    (Codecs.C.rows size rs)[64 * r + j]'(by
      unfold Codecs.C.rows
      rw [ByteArray.size_extract, rows_foldl_size]; simp; omega) =
    (rs[r] / 256 ^ j).toUInt8 := by
  unfold Codecs.C.rows
  have hraw := rows_foldl_getElem_at rs .empty r j hr hj
  have h0 : ByteArray.empty.size = 0 := rfl
  simp only [h0, Nat.zero_add] at hraw
  rw [ByteArray.getElem_extract]; simpa only [Nat.zero_add] using hraw

private theorem statics_row82 :
    let full := Codecs.C.Narrative.statics
    Codecs.C.place 70820 = 64 * 82 + 36 ∧
    Codecs.C.place 70824 = 64 * 82 + 40 ∧
    Codecs.C.place 70820 + 3 < full.size ∧
    Codecs.C.place 70824 + 3 < full.size ∧
    (full[64 * 82 + 36]'(by
      unfold full Codecs.C.Narrative.statics Codecs.C.rows
      rw [ByteArray.size_extract, rows_foldl_size]; simp)).toUInt32 |||
      (full[64 * 82 + 37]'(by
        unfold full Codecs.C.Narrative.statics Codecs.C.rows
        rw [ByteArray.size_extract, rows_foldl_size]; simp)).toUInt32 <<< 8 |||
      (full[64 * 82 + 38]'(by
        unfold full Codecs.C.Narrative.statics Codecs.C.rows
        rw [ByteArray.size_extract, rows_foldl_size]; simp)).toUInt32 <<< 16 |||
      (full[64 * 82 + 39]'(by
        unfold full Codecs.C.Narrative.statics Codecs.C.rows
        rw [ByteArray.size_extract, rows_foldl_size]; simp)).toUInt32 <<< 24 =
      (20091 : UInt32) ∧
    (full[64 * 82 + 40]'(by
      unfold full Codecs.C.Narrative.statics Codecs.C.rows
      rw [ByteArray.size_extract, rows_foldl_size]; simp)).toUInt32 |||
      (full[64 * 82 + 41]'(by
        unfold full Codecs.C.Narrative.statics Codecs.C.rows
        rw [ByteArray.size_extract, rows_foldl_size]; simp)).toUInt32 <<< 8 |||
      (full[64 * 82 + 42]'(by
        unfold full Codecs.C.Narrative.statics Codecs.C.rows
        rw [ByteArray.size_extract, rows_foldl_size]; simp)).toUInt32 <<< 16 |||
      (full[64 * 82 + 43]'(by
        unfold full Codecs.C.Narrative.statics Codecs.C.rows
        rw [ByteArray.size_extract, rows_foldl_size]; simp)).toUInt32 <<< 24 =
      (35468 : UInt32) := by
  have hsz : Codecs.C.Narrative.statics.size = 6056 := by
    unfold Codecs.C.Narrative.statics Codecs.C.rows
    rw [ByteArray.size_extract, rows_foldl_size]
    simp only [show ByteArray.empty.size = 0 by rfl, Nat.zero_add, Nat.sub_zero]
    rw [Nat.min_eq_left]; decide
  have hb (j : Nat) (hj : j < 64) (hbound : 64 * 82 + j < 6056) :
      Codecs.C.Narrative.statics[64 * 82 + j]'(by rw [hsz]; exact hbound) =
        ((0x57854f5a78cc65a2258c5670fcfdfeff0604020000008a8c00004e7b0000011c00000117000001120000010d0000010800000103000000fe000000f9000000f5 : Nat) / 256 ^ j).toUInt8 :=
    rows_getElem_at 6056 _ 82 j (by decide) hj hbound
  refine ⟨by decide, by decide, by rw [hsz]; decide, by rw [hsz]; decide, ?_, ?_⟩
  · rw [hb 36 (by decide) (by decide), hb 37 (by decide) (by decide),
        hb 38 (by decide) (by decide), hb 39 (by decide) (by decide)]
    decide
  · rw [hb 40 (by decide) (by decide), hb 41 (by decide) (by decide),
        hb 42 (by decide) (by decide), hb 43 (by decide) (by decide)]
    decide

private theorem s32_eq_of_bytes (addr : UInt32) (m : ByteArray) (v : Int32)
    (hlt : Codecs.C.place addr + 3 < m.size)
    (hv : (m[Codecs.C.place addr]'(by omega)).toUInt32 |||
          (m[Codecs.C.place addr + 1]'(by omega)).toUInt32 <<< 8 |||
          (m[Codecs.C.place addr + 2]'(by omega)).toUInt32 <<< 16 |||
          (m[Codecs.C.place addr + 3]'(by omega)).toUInt32 <<< 24 = v.toUInt32) :
    (Codecs.C.s32 addr).run m = .ok v m := by
  unfold Codecs.C.s32 Codecs.C.u32
  simp only [EStateM.run, bind, EStateM.bind, pure, EStateM.pure, hlt, ↓reduceDIte, hv]
  rfl

theorem vp8_statics_trig_values :
    (Codecs.C.s32 Codecs.C.Narrative.cospi8sqrt2minus1).run Codecs.C.Narrative.statics =
      .ok vp8Cospi8Sqrt2Minus1 Codecs.C.Narrative.statics ∧
    (Codecs.C.s32 Codecs.C.Narrative.sinpi8sqrt2).run Codecs.C.Narrative.statics =
      .ok vp8Sinpi8Sqrt2 Codecs.C.Narrative.statics := by
  obtain ⟨hp1, hp2, hlt1, hlt2, hv1, hv2⟩ := statics_row82
  refine ⟨?_, ?_⟩
  · apply s32_eq_of_bytes Codecs.C.Narrative.cospi8sqrt2minus1 Codecs.C.Narrative.statics vp8Cospi8Sqrt2Minus1 hlt1
    have hp : Codecs.C.place Codecs.C.Narrative.cospi8sqrt2minus1 = 64 * 82 + 36 := hp1
    have hv : vp8Cospi8Sqrt2Minus1.toUInt32 = 20091 := by decide
    rw [hv]; simpa only [hp] using hv1
  · apply s32_eq_of_bytes Codecs.C.Narrative.sinpi8sqrt2 Codecs.C.Narrative.statics vp8Sinpi8Sqrt2 hlt2
    have hp : Codecs.C.place Codecs.C.Narrative.sinpi8sqrt2 = 64 * 82 + 40 := hp2
    have hv : vp8Sinpi8Sqrt2.toUInt32 = 35468 := by decide
    rw [hv]; simpa only [hp] using hv2

/-- Exact mathematical 1D 4-point inverse DCT butterfly of RFC 6386 §14.4 & §20.8. -/
def vp8Idct1d (x0 x1 x2 x3 : Int) : Int × Int × Int × Int :=
  let a1 := x0 + x2
  let b1 := x0 - x2
  let t1a := (x1 * 35468) >>> 16
  let t2a := x3 + ((x3 * 20091) >>> 16)
  let c1 := t1a - t2a
  let t1b := x1 + ((x1 * 20091) >>> 16)
  let t2b := (x3 * 35468) >>> 16
  let d1 := t1b + t2b
  (a1 + d1, b1 + c1, b1 - c1, a1 - d1)

/-- Exact zero-overflow guarantee: for EVERY 16-bit signed input `(x0, x1, x2, x3)`,
every intermediate and output value of `vp8Idct1d` fits strictly in `Int32`. -/
theorem vp8Idct1d_no_int32_overflow (x0 x1 x2 x3 : Int16) :
    let (y0, y1, y2, y3) := vp8Idct1d x0.toInt x1.toInt x2.toInt x3.toInt
    (-2147483648 ≤ x1.toInt * 35468 ∧ x1.toInt * 35468 ≤ 2147483647) ∧
    (-2147483648 ≤ x3.toInt * 35468 ∧ x3.toInt * 35468 ≤ 2147483647) ∧
    (-2147483648 ≤ x1.toInt * 20091 ∧ x1.toInt * 20091 ≤ 2147483647) ∧
    (-2147483648 ≤ x3.toInt * 20091 ∧ x3.toInt * 20091 ≤ 2147483647) ∧
    (-126084 ≤ y0 ∧ y0 ≤ 126082) ∧
    (-126084 ≤ y1 ∧ y1 ≤ 126082) ∧
    (-126084 ≤ y2 ∧ y2 ≤ 126082) ∧
    (-126084 ≤ y3 ∧ y3 ≤ 126082) ∧
    (-15760 ≤ (y0 + 4) >>> 3 ∧ (y0 + 4) >>> 3 ≤ 15760) ∧
    (-15760 ≤ (y1 + 4) >>> 3 ∧ (y1 + 4) >>> 3 ≤ 15760) ∧
    (-15760 ≤ (y2 + 4) >>> 3 ∧ (y2 + 4) >>> 3 ≤ 15760) ∧
    (-15760 ≤ (y3 + 4) >>> 3 ∧ (y3 + 4) >>> 3 ≤ 15760) := by
  have h0lo : -32768 ≤ x0.toInt := x0.le_toInt
  have h0hi : x0.toInt ≤ 32767 := by have := x0.toInt_lt; omega
  have h1lo : -32768 ≤ x1.toInt := x1.le_toInt
  have h1hi : x1.toInt ≤ 32767 := by have := x1.toInt_lt; omega
  have h2lo : -32768 ≤ x2.toInt := x2.le_toInt
  have h2hi : x2.toInt ≤ 32767 := by have := x2.toInt_lt; omega
  have h3lo : -32768 ≤ x3.toInt := x3.le_toInt
  have h3hi : x3.toInt ≤ 32767 := by have := x3.toInt_lt; omega
  have h35_1 : (-17734 : Int) ≤ (x1.toInt * 35468) / 65536 ∧ (x1.toInt * 35468) / 65536 ≤ 17733 := by omega
  have h35_3 : (-17734 : Int) ≤ (x3.toInt * 35468) / 65536 ∧ (x3.toInt * 35468) / 65536 ≤ 17733 := by omega
  have h20_1 : (-10046 : Int) ≤ (x1.toInt * 20091) / 65536 ∧ (x1.toInt * 20091) / 65536 ≤ 10045 := by omega
  have h20_3 : (-10046 : Int) ≤ (x3.toInt * 20091) / 65536 ∧ (x3.toInt * 20091) / 65536 ≤ 10045 := by omega
  have hmul1 : -2147483648 ≤ x1.toInt * 35468 ∧ x1.toInt * 35468 ≤ 2147483647 := by omega
  have hmul2 : -2147483648 ≤ x3.toInt * 35468 ∧ x3.toInt * 35468 ≤ 2147483647 := by omega
  have hmul3 : -2147483648 ≤ x1.toInt * 20091 ∧ x1.toInt * 20091 ≤ 2147483647 := by omega
  have hmul4 : -2147483648 ≤ x3.toInt * 20091 ∧ x3.toInt * 20091 ≤ 2147483647 := by omega
  have ha1 : -65536 ≤ x0.toInt + x2.toInt ∧ x0.toInt + x2.toInt ≤ 65534 := by omega
  have hb1 : -65535 ≤ x0.toInt - x2.toInt ∧ x0.toInt - x2.toInt ≤ 65535 := by omega
  have hc1 : -60547 ≤ (x1.toInt * 35468) / 65536 - (x3.toInt + (x3.toInt * 20091) / 65536) ∧
             (x1.toInt * 35468) / 65536 - (x3.toInt + (x3.toInt * 20091) / 65536) ≤ 60547 := by omega
  have hd1 : -60548 ≤ (x1.toInt + (x1.toInt * 20091) / 65536) + (x3.toInt * 35468) / 65536 ∧
             (x1.toInt + (x1.toInt * 20091) / 65536) + (x3.toInt * 35468) / 65536 ≤ 60545 := by omega
  unfold vp8Idct1d; dsimp only
  simp only [Int.shiftRight_eq_div_pow, show ((2 ^ 16 : Nat) : Int) = 65536 by decide,
    show ((2 ^ 3 : Nat) : Int) = 8 by decide]
  refine ⟨hmul1, hmul2, hmul3, hmul4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem int_bmod_eq_self {x : Int} {m : Nat}
    (hlo : -(m / 2 : Int) ≤ x) (hhi : x < (m + 1) / 2) (hm : 0 < m) :
    x.bmod m = x := by
  rw [Int.bmod_def]
  by_cases hx : 0 ≤ x
  · have hmod : x % (m : Int) = x := Int.emod_eq_of_lt hx (by omega)
    simp only [hmod, hhi, ↓reduceIte]
  · have hmod : x % (m : Int) = x + m := by
      have h1 : (x + m) % (m : Int) = x % (m : Int) := Int.add_emod_right x m
      rw [← h1, Int.emod_eq_of_lt (by omega) (by omega)]
    have hnot : ¬ (x + m < (m + 1) / 2) := by omega
    simp only [hmod, hnot, ↓reduceIte]
    omega

private theorem int32_toInt_of_range {x : Int} (hlo : -2147483648 ≤ x) (hhi : x ≤ 2147483647) :
    x.bmod (2 ^ 32) = x :=
  int_bmod_eq_self (by omega) (by omega) (by decide)

private theorem int16_toInt_of_range {x : Int} (hlo : -32768 ≤ x) (hhi : x ≤ 32767) :
    (Int16.ofInt x).toInt = x := by
  rw [Int16.toInt_ofInt]
  exact int_bmod_eq_self (by change -32768 ≤ x; omega) (by change x < 32768; omega) (by decide)

private theorem int32_add_exact {a b : Int32}
    (hlo : -2147483648 ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt ≤ 2147483647) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [Int32.toInt_add]; exact int32_toInt_of_range hlo hhi

private theorem int32_sub_exact {a b : Int32}
    (hlo : -2147483648 ≤ a.toInt - b.toInt) (hhi : a.toInt - b.toInt ≤ 2147483647) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [Int32.toInt_sub]; exact int32_toInt_of_range hlo hhi

private theorem int32_mul_exact {a b : Int32}
    (hlo : -2147483648 ≤ a.toInt * b.toInt) (hhi : a.toInt * b.toInt ≤ 2147483647) :
    (a * b).toInt = a.toInt * b.toInt := by
  rw [Int32.toInt_mul]; exact int32_toInt_of_range hlo hhi

private theorem int32_toInt_shiftRight16 (a : Int32) :
    (a >>> (16 : Int32)).toInt = a.toInt >>> 16 := by
  show (a.toBitVec.sshiftRight' ((16 : Int32).toBitVec.smod 32)).toInt = a.toInt >>> 16
  rw [show (16 : Int32).toBitVec.smod 32 = (16 : BitVec 32) by decide]
  change (a.toBitVec.sshiftRight 16).toInt = a.toInt >>> 16
  rw [BitVec.toInt_sshiftRight, Int32.toInt_toBitVec]

private theorem int32_toInt_shiftRight3 (a : Int32) :
    (a >>> (3 : Int32)).toInt = a.toInt >>> 3 := by
  show (a.toBitVec.sshiftRight' ((3 : Int32).toBitVec.smod 32)).toInt = a.toInt >>> 3
  rw [show (3 : Int32).toBitVec.smod 32 = (3 : BitVec 32) by decide]
  change (a.toBitVec.sshiftRight 3).toInt = a.toInt >>> 3
  rw [BitVec.toInt_sshiftRight, Int32.toInt_toBitVec]

/-- Exact RFC 6386 §14.3 1D 4-point inverse WHT butterfly with 16-bit wrap. -/
def vp8Wht1d (x0 x1 x2 x3 : Int) : Int × Int × Int × Int :=
  let a1 := x0 + x3
  let b1 := x1 + x2
  let c1 := x1 - x2
  let d1 := x0 - x3
  (a1 + b1, c1 + d1, a1 - b1, d1 - c1)

/-- Exact RFC 6386 §14.3 2D 4×4 inverse WHT specification on 16-bit integers. -/
def vp8WalshSpec (inp : Fin 16 → Int16) : Fin 16 → Int16 :=
  let col (c : Fin 4) : Int × Int × Int × Int :=
    vp8Wht1d (inp ⟨c.val, by omega⟩).toInt (inp ⟨c.val + 4, by omega⟩).toInt
      (inp ⟨c.val + 8, by omega⟩).toInt (inp ⟨c.val + 12, by omega⟩).toInt
  let tmp (r : Nat) (c : Fin 4) : Int16 :=
    let (y0, y1, y2, y3) := col c
    match r with
    | 0 => Int16.ofInt y0
    | 1 => Int16.ofInt y1
    | 2 => Int16.ofInt y2
    | _ => Int16.ofInt y3
  let row (r : Nat) : Int × Int × Int × Int :=
    vp8Wht1d (tmp r 0).toInt (tmp r 1).toInt (tmp r 2).toInt (tmp r 3).toInt
  fun idx =>
    let r := idx.val / 4
    let c := idx.val % 4
    let (z0, z1, z2, z3) := row r
    let v : Int := match c with
      | 0 => z0 | 1 => z1 | 2 => z2 | _ => z3
    Int16.ofInt ((v + 3) >>> 3)

/-- Exact RFC 6386 §14.3 DC-only WHT theorem: for EVERY 16-bit `dc`,
`vp8WalshSpec` on `(dc, 0, ..., 0)` equals `((dc + 3) >>> 3).toInt16` at every position. -/
theorem vp8WalshSpec_dc_only (dc : Int16) (idx : Fin 16) :
    vp8WalshSpec (fun i => if i.val = 0 then dc else 0) idx = Int16.ofInt ((dc.toInt + 3) >>> 3) := by
  have hself : Int16.ofInt dc.toInt = dc := by
    apply Int16.toInt_inj.mp
    exact int16_toInt_of_range dc.le_toInt (by have := dc.toInt_lt; omega)
  have hr : ∀ (k : Nat) (hk : k < 16),
      vp8WalshSpec (fun i => if i.val = 0 then dc else 0) ⟨k, hk⟩ = Int16.ofInt ((dc.toInt + 3) >>> 3) := by
    intro k hk
    have hz : (0 : Int16).toInt = 0 := rfl
    have hz0 : Int16.ofInt 0 = (0 : Int16) := rfl
    have hstep (v : Nat) (hv : v < 16) :
        vp8WalshSpec (fun i => if i.val = 0 then dc else 0) ⟨v, hv⟩ = Int16.ofInt ((dc.toInt + 3) >>> 3) := by
      unfold vp8WalshSpec vp8Wht1d
      have h0 := hself
      match v with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
        simp [h0, hz, hz0]
      | _ + 16 => omega
    exact hstep k hk
  exact hr idx.val idx.isLt

/-! ### Direct Machine-Level Proofs over `Codecs.C.Vp8` and `Codecs.C.Narrative` -/

open Codecs.C

private theorem place_add_of_le {a : UInt32} {k : Nat} (ha : first ≤ a)
    (hfit : a.toNat + k < 2 ^ 32) :
    place (a + k.toUInt32) = place a + k := by
  unfold place first at *
  have h1 : (a - 0x10000).toNat = a.toNat - 0x10000 := by
    rw [UInt32.toNat_sub_of_le _ _ ha]; rfl
  have h2 : a.toNat ≥ 0x10000 := ha
  have h3 : k.toUInt32.toNat = k := UInt32.toNat_ofNat_of_lt (by change k < 2 ^ 32; omega)
  have h4 : (a + k.toUInt32).toNat = a.toNat + k := by
    rw [UInt32.toNat_add, h3, Nat.mod_eq_of_lt hfit]
  have h5 : 0x10000 ≤ a + k.toUInt32 := by
    change (0x10000 : Nat) ≤ (a + k.toUInt32).toNat; omega
  rw [UInt32.toNat_sub_of_le _ _ h5, h4, h1]
  change (a.toNat + k) - 0x10000 = (a.toNat - 0x10000) + k
  omega

/-- Direct proof that `Codecs.C.Vp8.vp8_dixie_walsh` and
`Codecs.C.Narrative.vp8_short_inv_walsh4x4_c` are literally identical monadic programs. -/
theorem vp8_dixie_walsh_eq_narrative (input output : UInt32) :
    Codecs.C.Vp8.vp8_dixie_walsh input output =
      Codecs.C.Narrative.vp8_short_inv_walsh4x4_c input output := rfl

private theorem ba_size_set (m : ByteArray) (i : Nat) (v : UInt8) (h : i < m.size) :
    (m.set i v h).size = m.size := by
  change (m.data.set i v h).size = m.data.size
  exact Array.size_set h

private theorem ba_getElem_set_self (m : ByteArray) (i : Nat) (v : UInt8) (h : i < m.size) :
    (m.set i v h)[i]'(by rw [ba_size_set]; exact h) = v := by
  change (m.data.set i v h)[i]'(by rw [Array.size_set]; exact h) = v
  exact Array.getElem_set_self h

private theorem ba_getElem_set_ne (m : ByteArray) (i j : Nat) (v : UInt8)
    (hi : i < m.size) (hj : j < m.size) (hne : i ≠ j) :
    (m.set i v hi)[j]'(by rw [ba_size_set]; exact hj) = m[j] := by
  change (m.data.set i v hi)[j]'(by rw [Array.size_set]; exact hj) = m.data[j]
  exact Array.getElem_set_ne hi hj hne

private theorem combine_u8_u16_eq_toInt16 (v : Int32) :
    (v.toUInt32.toUInt8.toUInt16 ||| (v.toUInt32 >>> 8).toUInt8.toUInt16 <<< 8) =
      v.toInt16.toUInt16 := by
  apply UInt16.toNat_inj.mp
  have hlo : v.toUInt32.toUInt8.toUInt16.toNat = v.toUInt32.toNat % 256 := by
    simp only [UInt8.toNat_toUInt16, UInt32.toNat_toUInt8]
  have hhi : ((v.toUInt32 >>> 8).toUInt8.toUInt16 <<< 8).toNat =
      ((v.toUInt32.toNat / 256) % 256) * 256 := by
    have h1 : (v.toUInt32 >>> 8).toNat = v.toUInt32.toNat / 256 := by
      rw [UInt32.toNat_shiftRight, show (8 : UInt32).toNat = 8 by decide, Nat.shiftRight_eq_div_pow]
    have h2 : (v.toUInt32 >>> 8).toUInt8.toUInt16.toNat = (v.toUInt32.toNat / 256) % 256 := by
      rw [UInt8.toNat_toUInt16, UInt32.toNat_toUInt8, h1]
    rw [UInt16.toNat_shiftLeft, show (8 : UInt16).toNat = 8 by decide, h2, Nat.shiftLeft_eq]
    have hlt : (v.toUInt32.toNat / 256) % 256 < 256 := Nat.mod_lt _ (by decide)
    rw [show (2 ^ 8 : Nat) = 256 by decide, show (2 ^ 16 : Nat) = 65536 by decide]
    exact Nat.mod_eq_of_lt (by omega)
  have hrhs : v.toInt16.toUInt16.toNat = v.toUInt32.toNat % 65536 := by
    simp only [Int32.toInt16, BitVec.signExtend_eq_setWidth_of_le _ (show 16 ≤ 32 by decide)]
    rfl
  rw [UInt16.toNat_or, hlo, hhi, hrhs]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have hmod8 : (v.toUInt32.toNat % 256).testBit i = (decide (i < 8) && v.toUInt32.toNat.testBit i) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide]; exact Nat.testBit_mod_two_pow _ _ _
  have hmod16 : (v.toUInt32.toNat % 65536).testBit i = (decide (i < 16) && v.toUInt32.toNat.testBit i) := by
    rw [show (65536 : Nat) = 2 ^ 16 by decide]; exact Nat.testBit_mod_two_pow _ _ _
  rw [hmod8, hmod16]
  by_cases hi : i < 8
  · have h1 : (((v.toUInt32.toNat / 256) % 256) * 256).testBit i = false := by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      simp only [show ¬ 8 ≤ i by omega, decide_false, Bool.false_and]
    simp only [h1, Bool.or_false, hi, show i < 16 by omega, decide_true, Bool.true_and]
  · by_cases hi16 : i < 16
    · have h1 : (((v.toUInt32.toNat / 256) % 256) * 256).testBit i = v.toUInt32.toNat.testBit i := by
        rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft,
            Nat.testBit_mod_two_pow]
        simp only [show 8 ≤ i by omega, show i - 8 < 8 by omega, decide_true, Bool.true_and]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
            Nat.div_div_eq_div_mul, show 2 ^ 8 * 2 ^ (i - 8) = 2 ^ i by
              rw [← Nat.pow_add]; congr 1; omega]
      simp only [hi, hi16, decide_false, decide_true, Bool.false_and, Bool.true_and,
        Bool.false_or, h1]
    · have h1 : (((v.toUInt32.toNat / 256) % 256) * 256).testBit i = false :=
        Nat.testBit_lt_two_pow (by
          have : (v.toUInt32.toNat / 256) % 256 < 256 := Nat.mod_lt _ (by decide)
          have : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega)
      simp only [hi, hi16, decide_false, Bool.false_and, h1, Bool.or_false]

/-- Exact memory helper for `put16` reading back via `s16`. -/
private theorem s16_put16_same (a : UInt32) (v : Int32) (m : ByteArray)
    (ha : first ≤ a) (hfit : a.toNat + 1 < 2 ^ 32) (hb : place a + 1 < m.size) :
    ∃ m', (put16 a v.toUInt32).run m = .ok () m' ∧
      m'.size = m.size ∧
      (∀ i (hi : i < m.size), i ≠ place a → i ≠ place a + 1 →
        ∀ hi', m'[i]'hi' = m[i]) ∧
      (s16 a).run m' = .ok v.toInt16.toInt32 m' := by
  have hp1 : place (a + 1) = place a + 1 := place_add_of_le ha hfit
  have h0 : place a < m.size := by omega
  let m0 := m.set (place a + 1) (v.toUInt32 >>> 8).toUInt8 hb
  have hm0sz : m0.size = m.size := ba_size_set m _ _ hb
  have h0' : place a < m0.size := by omega
  let m' := m0.set (place a) v.toUInt32.toUInt8 h0'
  have hsz : m'.size = m.size := (ba_size_set m0 _ _ h0').trans hm0sz
  refine ⟨m', ?_, hsz, ?_, ?_⟩
  · unfold put16 put8
    have h1' : place (a + 1) < m.size := by rw [hp1]; exact hb
    simp only [EStateM.run, bind, EStateM.bind, h1', ↓reduceDIte]
    have h0'' : place a < (m.set (place (a + 1)) (v.toUInt32 >>> 8).toUInt8 h1').size := by
      rw [ba_size_set]; exact h0
    simp only [h0'', ↓reduceDIte]
    congr 1; simp only [m', m0, hp1]
  · intro i hi hne0 hne1 hi'
    have hi0 : i < m0.size := by omega
    rw [show m'[i]'hi' = m0[i]'hi0 from ba_getElem_set_ne m0 (place a) i _ h0' hi0 (Ne.symm hne0),
        show m0[i]'hi0 = m[i]'hi from ba_getElem_set_ne m (place a + 1) i _ hb hi (Ne.symm hne1)]
  · have hlo : m'[place a]'(by omega) = v.toUInt32.toUInt8 :=
      ba_getElem_set_self m0 (place a) _ h0'
    have hhi : m'[place a + 1]'(by omega) = (v.toUInt32 >>> 8).toUInt8 := by
      have h10 : place a + 1 < m0.size := by omega
      rw [show m'[place a + 1]'(by omega) = m0[place a + 1]'h10 from
            ba_getElem_set_ne m0 (place a) (place a + 1) _ h0' h10 (by omega),
          ba_getElem_set_self m (place a + 1) _ hb]
    have hbm' : place a + 1 < m'.size := by omega
    unfold s16
    simp only [EStateM.run, hbm', ↓reduceDIte, hlo, hhi, combine_u8_u16_eq_toInt16]
    rfl

/-- Helper: running `put16` preserves `s16` *values* at any disjoint address. -/
private theorem s16_val_after_put16 (a b : UInt32) (v : Int32) (m m' : ByteArray)
    (ha : first ≤ a) (hfit : a.toNat + 1 < 2 ^ 32) (hb_in : place a + 1 < m.size)
    (hm' : (put16 a v.toUInt32).run m = .ok () m')
    (hdisj : place b + 1 < place a ∨ place a + 1 < place b)
    (x : Int16) (hx : (s16 b).run m = .ok x.toInt32 m) :
    (s16 b).run m' = .ok x.toInt32 m' := by
  obtain ⟨m'', hok, hsz, hpres, _⟩ := s16_put16_same a v m ha hfit hb_in
  rw [hok] at hm'; cases hm'
  unfold s16 EStateM.run at hx ⊢
  by_cases hbb : place b + 1 < m.size
  · simp only [hbb, ↓reduceDIte, EStateM.Result.ok.injEq, and_true] at hx
    have hbb' : place b + 1 < m'.size := by omega
    have hb1 : m'[place b]'(by omega) = m[place b]'(by omega) :=
      hpres (place b) (by omega) (by omega) (by omega) (by omega)
    have hb2 : m'[place b + 1]'(by omega) = m[place b + 1]'(by omega) :=
      hpres (place b + 1) (by omega) (by omega) (by omega) (by omega)
    simp only [hbb', ↓reduceDIte, hb1, hb2, hx]
  · simp only [hbb, ↓reduceDIte, reduceCtorEq] at hx

/-- Helper: reading an `Int16` array from memory via `s16`. -/
def ReadS16Block (m : ByteArray) (base : UInt32) (f : Fin 16 → Int16) : Prop :=
  ∀ k : Fin 16, (s16 (base + (k.val * 2).toUInt32)).run m = .ok (f k).toInt32 m

private theorem loop_run_yield {β : Type} (body : β → M (ForInStep β)) (n : Nat) (b b' : β)
    (m m' : ByteArray) (h : body b m = .ok (.yield b') m') :
    Loop.run body (n + 1) b m = Loop.run body n b' m' := by
  simp only [Loop.run, bind, EStateM.bind, pure] at h ⊢
  rw [h]

private theorem loop_run_done {β : Type} (body : β → M (ForInStep β)) (n : Nat) (b b' : β)
    (m m' : ByteArray) (h : body b m = .ok (.done b') m') :
    Loop.run body (n + 1) b m = .ok b' m' := by
  simp only [Loop.run, bind, EStateM.bind, pure] at h ⊢
  rw [h]; rfl

/-- Exact memory-level correctness theorem for `Codecs.C.Narrative.vp8_short_inv_walsh4x4_1_c`
(RFC 6386 §14.3): for EVERY 16-bit DC value `dc` and EVERY valid buffer `output`,
it succeeds without error, preserves memory outside `[output, output + 32)`, and writes
`((dc.toInt + 3) >>> 3).toInt16` into all 16 `short` slots. -/
theorem vp8_short_inv_walsh4x4_1_c_exact (input output : UInt32) (dc : Int16) (m : ByteArray)
    (ho : first ≤ output) (hofit : output.toNat + 32 < 2 ^ 32)
    (hob : place output + 32 ≤ m.size)
    (hdc : (s16 input).run m = .ok dc.toInt32 m) :
    ∃ m', (Codecs.C.Narrative.vp8_short_inv_walsh4x4_1_c input output).run m = .ok () m' ∧
      m'.size = m.size ∧
      (∀ i (hi : i < m.size), i < place output ∨ place output + 32 ≤ i →
        ∀ hi', m'[i]'hi' = m[i]) ∧
      ReadS16Block m' output (fun _ => Int16.ofInt ((dc.toInt + 3) >>> 3)) := by
  let a1 : Int32 := (dc.toInt32 + 3) >>> (3 : Int32)
  have ha1_eq : a1.toInt16 = Int16.ofInt ((dc.toInt + 3) >>> 3) := by
    have hlo : -32768 ≤ dc.toInt := dc.le_toInt
    have hhi : dc.toInt ≤ 32767 := by have := dc.toInt_lt; omega
    have ht : a1.toInt = (dc.toInt + 3) >>> 3 := by
      show ((dc.toInt32 + 3) >>> (3 : Int32)).toInt = _
      rw [int32_toInt_shiftRight3, int32_add_exact (by simp; omega) (by simp; omega)]
      simp
    have hrb : -32768 ≤ (dc.toInt + 3) >>> 3 ∧ (dc.toInt + 3) >>> 3 ≤ 32767 := by
      simp only [Int.shiftRight_eq_div_pow, show ((2 ^ 3 : Nat) : Int) = 8 by decide]; omega
    apply Int16.toInt_inj.mp
    rw [int16_toInt_of_range hrb.1 hrb.2]
    rw [show a1.toInt16.toInt = a1.toInt.bmod (2 ^ 16) from by
      have hbv16 : a1.toInt16.toBitVec = BitVec.setWidth 16 a1.toBitVec := by
        simp only [Int32.toInt16, BitVec.signExtend_eq_setWidth_of_le _ (show 16 ≤ 32 by decide)]
        rfl
      rw [← Int16.toInt_toBitVec, hbv16, BitVec.toInt_setWidth]
      have : (↑a1.toBitVec.toNat : Int) % (2 ^ 16 : Int) = a1.toInt % (2 ^ 16 : Int) := by
        have hbv := Int32.toInt_toBitVec a1
        rw [BitVec.toInt_eq_toNat_cond] at hbv
        by_cases hcond : 2 * a1.toBitVec.toNat < 2 ^ 32
        · simp only [hcond, ↓reduceIte] at hbv; rw [← hbv]
        · simp only [hcond, ↓reduceIte] at hbv; omega
      rw [Int.bmod_def, Int.bmod_def, show ((2 ^ 16 : Nat) : Int) = (2 ^ 16 : Int) by decide, this]]
    rw [ht]
    exact int_bmod_eq_self (by omega) (by omega) (by decide)
  have hstep : ∀ (row : Nat) (hrow : row < 4) (s : ByteArray) (hs : s.size = m.size),
      ∃ s',
        (do
          put16 (output + (row * 8).toUInt32) a1.toUInt32
          put16 (output + (row * 8).toUInt32 + 2) a1.toUInt32
          put16 (output + (row * 8).toUInt32 + 4) a1.toUInt32
          put16 (output + (row * 8).toUInt32 + 6) a1.toUInt32).run s = .ok () s' ∧
        s'.size = s.size ∧
        (∀ i (hi : i < s.size), i < place output + row * 8 ∨ place output + row * 8 + 8 ≤ i →
          ∀ hi', s'[i]'hi' = s[i]) ∧
        (∀ c : Fin 4, (s16 (output + (row * 8 + c.val * 2).toUInt32)).run s' = .ok a1.toInt16.toInt32 s') := by
    intro row hrow s hs
    have htoU32 : ∀ n : Nat, n < 2 ^ 32 → n.toUInt32.toNat = n := fun n hn => by
      simp only [Nat.toUInt32]
      exact Nat.mod_eq_of_lt hn
    let base := output + (row * 8).toUInt32
    have hbp : place base = place output + row * 8 := place_add_of_le ho (by omega)
    have hbf : first ≤ base := by
      change (0x10000 : Nat) ≤ (output + (row * 8).toUInt32).toNat
      rw [UInt32.toNat_add, htoU32 (row * 8) (by omega), Nat.mod_eq_of_lt (by omega)]
      have : (0x10000 : Nat) ≤ output.toNat := ho; omega
    have hbn : base.toNat + 7 < 2 ^ 32 := by
      rw [UInt32.toNat_add, htoU32 (row * 8) (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hb2p : place (base + 2) = place base + 2 := place_add_of_le (k := 2) hbf (by omega)
    have hb4p : place (base + 4) = place base + 4 := place_add_of_le (k := 4) hbf (by omega)
    have hb6p : place (base + 6) = place base + 6 := place_add_of_le (k := 6) hbf (by omega)
    have hb2f : first ≤ base + 2 := by
      change (0x10000 : Nat) ≤ (base + 2).toNat
      rw [UInt32.toNat_add, show (2 : UInt32).toNat = 2 by decide, Nat.mod_eq_of_lt (by omega)]
      have : (0x10000 : Nat) ≤ base.toNat := hbf; omega
    have hb4f : first ≤ base + 4 := by
      change (0x10000 : Nat) ≤ (base + 4).toNat
      rw [UInt32.toNat_add, show (4 : UInt32).toNat = 4 by decide, Nat.mod_eq_of_lt (by omega)]
      have : (0x10000 : Nat) ≤ base.toNat := hbf; omega
    have hb6f : first ≤ base + 6 := by
      change (0x10000 : Nat) ≤ (base + 6).toNat
      rw [UInt32.toNat_add, show (6 : UInt32).toNat = 6 by decide, Nat.mod_eq_of_lt (by omega)]
      have : (0x10000 : Nat) ≤ base.toNat := hbf; omega
    have hb2n : (base + 2).toNat + 1 < 2 ^ 32 := by
      rw [UInt32.toNat_add, show (2 : UInt32).toNat = 2 by decide, Nat.mod_eq_of_lt (by omega)]; omega
    have hb4n : (base + 4).toNat + 1 < 2 ^ 32 := by
      rw [UInt32.toNat_add, show (4 : UInt32).toNat = 4 by decide, Nat.mod_eq_of_lt (by omega)]; omega
    have hb6n : (base + 6).toNat + 1 < 2 ^ 32 := by
      rw [UInt32.toNat_add, show (6 : UInt32).toNat = 6 by decide, Nat.mod_eq_of_lt (by omega)]; omega
    obtain ⟨s1, hs1, hsz1, hpr1, hrd1⟩ := s16_put16_same base a1 s hbf (by omega) (by omega)
    obtain ⟨s2, hs2, hsz2, hpr2, hrd2⟩ := s16_put16_same (base + 2) a1 s1 hb2f hb2n (by omega)
    obtain ⟨s3, hs3, hsz3, hpr3, hrd3⟩ := s16_put16_same (base + 4) a1 s2 hb4f hb4n (by omega)
    obtain ⟨s4, hs4, hsz4, hpr4, hrd4⟩ := s16_put16_same (base + 6) a1 s3 hb6f hb6n (by omega)
    refine ⟨s4, ?_, by omega, ?_, ?_⟩
    · simp only [EStateM.run, bind, EStateM.bind, base] at hs1 hs2 hs3 hs4 ⊢
      rw [hs1]; dsimp only
      rw [hs2]; dsimp only
      rw [hs3]; dsimp only
      exact hs4
    · intro i hi hdisj hi'
      rw [hpr4 i (by omega) (by omega) (by omega) hi',
          hpr3 i (by omega) (by omega) (by omega) (by omega),
          hpr2 i (by omega) (by omega) (by omega) (by omega),
          hpr1 i hi (by omega) (by omega) (by omega)]
    · intro c
      have haddr : output + (row * 8 + c.val * 2).toUInt32 = base + (c.val * 2).toUInt32 := by
        show output + (row * 8 + c.val * 2).toUInt32 = (output + (row * 8).toUInt32) + (c.val * 2).toUInt32
        rw [UInt32.add_assoc]; congr 1
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, htoU32 (row * 8 + c.val * 2) (by omega),
            htoU32 (row * 8) (by omega), htoU32 (c.val * 2) (by omega),
            Nat.mod_eq_of_lt (by omega)]
      rw [haddr]
      match c with
      | ⟨0, _⟩ =>
        have p1 := s16_val_after_put16 (base + 2) base a1 s1 s2 hb2f hb2n (by omega) hs2
          (Or.inl (by omega)) a1.toInt16 (by simpa using hrd1)
        have p2 := s16_val_after_put16 (base + 4) base a1 s2 s3 hb4f hb4n (by omega) hs3
          (Or.inl (by omega)) a1.toInt16 p1
        have p3 := s16_val_after_put16 (base + 6) base a1 s3 s4 hb6f hb6n (by omega) hs4
          (Or.inl (by omega)) a1.toInt16 p2
        simpa using p3
      | ⟨1, _⟩ =>
        have p1 := s16_val_after_put16 (base + 4) (base + 2) a1 s2 s3 hb4f hb4n (by omega) hs3
          (Or.inl (by omega)) a1.toInt16 (by simpa using hrd2)
        have p2 := s16_val_after_put16 (base + 6) (base + 2) a1 s3 s4 hb6f hb6n (by omega) hs4
          (Or.inl (by omega)) a1.toInt16 p1
        simpa using p2
      | ⟨2, _⟩ =>
        have p1 := s16_val_after_put16 (base + 6) (base + 4) a1 s3 s4 hb6f hb6n (by omega) hs4
          (Or.inl (by omega)) a1.toInt16 (by simpa using hrd3)
        simpa using p1
      | ⟨3, _⟩ =>
        simpa using hrd4
  obtain ⟨m1, hm1, hsz1, hpr1, hrd1⟩ := hstep 0 (by decide) m rfl
  obtain ⟨m2, hm2, hsz2, hpr2, hrd2⟩ := hstep 1 (by decide) m1 hsz1
  obtain ⟨m3, hm3, hsz3, hpr3, hrd3⟩ := hstep 2 (by decide) m2 (hsz2.trans hsz1)
  obtain ⟨m4, hm4, hsz4, hpr4, hrd4⟩ := hstep 3 (by decide) m3 (hsz3.trans (hsz2.trans hsz1))
  refine ⟨m4, ?_, by omega, ?_, ?_⟩
  · unfold Codecs.C.Narrative.vp8_short_inv_walsh4x4_1_c
    simp only [EStateM.run, bind, EStateM.bind, pure, EStateM.pure, forIn]
    dsimp only [EStateM.run] at hdc
    rw [hdc]
    dsimp only
    have h0' := hm1
    have h08 : (0 * 8 : Nat).toUInt32 = 0 := rfl
    rw [h08, UInt32.add_zero] at h0'
    have h1' := hm2; rw [show (1 * 8 : Nat).toUInt32 = 8 by decide] at h1'
    have h2' := hm3; rw [show (2 * 8 : Nat).toUInt32 = 16 by decide] at h2'
    have h3' := hm4; rw [show (3 * 8 : Nat).toUInt32 = 24 by decide] at h3'
    have hstep_yield : ∀ (r : Int32) (op : UInt32) (s s' : ByteArray),
        r < 4 →
        (do
          put16 op a1.toUInt32
          put16 (op + 2) a1.toUInt32
          put16 (op + 4) a1.toUInt32
          put16 (op + 6) a1.toUInt32).run s = .ok () s' →
        (if r < 4 then
            EStateM.bind (put16 op a1.toUInt32) fun _ =>
              EStateM.bind (put16 (op + 2) a1.toUInt32) fun _ =>
                EStateM.bind (put16 (op + 4) a1.toUInt32) fun _ =>
                  EStateM.bind (put16 (op + 6) a1.toUInt32) fun _ =>
                    EStateM.pure (ForInStep.yield (r + 1, op + 8))
          else EStateM.pure (ForInStep.done (r, op))) s =
          .ok (.yield (r + 1, op + 8)) s' := by
      intro r op s s' hr hp
      simp only [hr, ↓reduceIte, EStateM.bind, EStateM.pure]
      simp only [EStateM.run, bind, EStateM.bind] at hp
      cases h1 : put16 op a1.toUInt32 s with
      | error e t => simp only [h1, reduceCtorEq] at hp
      | ok _ t1 =>
        simp only [h1] at hp ⊢
        cases h2 : put16 (op + 2) a1.toUInt32 t1 with
        | error e t => simp only [h2, reduceCtorEq] at hp
        | ok _ t2 =>
          simp only [h2] at hp ⊢
          cases h3 : put16 (op + 4) a1.toUInt32 t2 with
          | error e t => simp only [h3, reduceCtorEq] at hp
          | ok _ t3 =>
            simp only [h3] at hp ⊢
            cases h4 : put16 (op + 6) a1.toUInt32 t3 with
            | error e t => simp only [h4, reduceCtorEq] at hp
            | ok _ t4 =>
              simp only [h4, EStateM.Result.ok.injEq, true_and] at hp ⊢
              exact hp
    rw [show (2 ^ 32 : Nat) = (2 ^ 32 - 1) + 1 by decide]
    rw [loop_run_yield _ (2 ^ 32 - 1) (0, output) (0 + 1, output + 8) m m1
      (hstep_yield 0 output m m1 (by decide) h0')]
    rw [show (0 + 1 : Int32) = 1 by decide]
    rw [show (2 ^ 32 - 1 : Nat) = (2 ^ 32 - 2) + 1 by decide]
    rw [loop_run_yield _ (2 ^ 32 - 2) (1, output + 8) (1 + 1, output + 8 + 8) m1 m2
      (hstep_yield 1 (output + 8) m1 m2 (by decide) h1')]
    rw [show (1 + 1 : Int32) = 2 by decide, UInt32.add_assoc, show (8 + 8 : UInt32) = 16 by decide]
    rw [show (2 ^ 32 - 2 : Nat) = (2 ^ 32 - 3) + 1 by decide]
    rw [loop_run_yield _ (2 ^ 32 - 3) (2, output + 16) (2 + 1, output + 16 + 8) m2 m3
      (hstep_yield 2 (output + 16) m2 m3 (by decide) h2')]
    rw [show (2 + 1 : Int32) = 3 by decide, UInt32.add_assoc, show (16 + 8 : UInt32) = 24 by decide]
    rw [show (2 ^ 32 - 3 : Nat) = (2 ^ 32 - 4) + 1 by decide]
    rw [loop_run_yield _ (2 ^ 32 - 4) (3, output + 24) (3 + 1, output + 24 + 8) m3 m4
      (hstep_yield 3 (output + 24) m3 m4 (by decide) h3')]
    rw [show (3 + 1 : Int32) = 4 by decide, UInt32.add_assoc, show (24 + 8 : UInt32) = 32 by decide]
    rw [show (2 ^ 32 - 4 : Nat) = (2 ^ 32 - 5) + 1 by decide]
    rw [loop_run_done _ (2 ^ 32 - 5) (4, output + 32) (4, output + 32) m4 m4 (by
      simp only [show ¬ ((4 : Int32) < 4) by decide, ↓reduceIte, EStateM.pure])]
  · intro i hi hdisj hi'
    rw [hpr4 i (by omega) (by omega) hi', hpr3 i (by omega) (by omega) (by omega),
        hpr2 i (by omega) (by omega) (by omega), hpr1 i hi (by omega) (by omega)]
  · intro k
    rw [← ha1_eq]
    have hpres_row : ∀ (r : Nat) (hr : r < 4) (s s' : ByteArray) (c : Fin 4),
        (∀ i (hi : i < s.size), i < place output + r * 8 ∨ place output + r * 8 + 8 ≤ i →
          ∀ hi', s'[i]'hi' = s[i]) →
        s'.size = s.size →
        ∀ (r0 : Nat), r0 < r →
        (s16 (output + (r0 * 8 + c.val * 2).toUInt32)).run s = .ok a1.toInt16.toInt32 s →
        (s16 (output + (r0 * 8 + c.val * 2).toUInt32)).run s' = .ok a1.toInt16.toInt32 s' := by
      intro r hr s s' c hpr hsz r0 hr0 hok
      have hap : place (output + (r0 * 8 + c.val * 2).toUInt32) = place output + (r0 * 8 + c.val * 2) :=
        place_add_of_le ho (by omega)
      unfold s16 EStateM.run at hok ⊢
      have hin : place (output + (r0 * 8 + c.val * 2).toUInt32) + 1 < s.size :=
        Decidable.byContradiction fun h => by
          simp only [h, ↓reduceDIte, reduceCtorEq] at hok
      simp only [hin, ↓reduceDIte, EStateM.Result.ok.injEq, and_true] at hok
      have e1 := hpr (place (output + (r0 * 8 + c.val * 2).toUInt32)) (by omega) (by omega)
      have e2 := hpr (place (output + (r0 * 8 + c.val * 2).toUInt32) + 1) (by omega) (by omega)
      simp only [hsz, hin, ↓reduceDIte, e1, e2, hok]
    have h0' : ∀ c : Fin 4, (s16 (output + (0 * 8 + c.val * 2).toUInt32)).run m4 = .ok a1.toInt16.toInt32 m4 := fun c =>
      hpres_row 3 (by decide) m3 m4 c hpr4 hsz4 0 (by decide) <|
      hpres_row 2 (by decide) m2 m3 c hpr3 hsz3 0 (by decide) <|
      hpres_row 1 (by decide) m1 m2 c hpr2 hsz2 0 (by decide) (hrd1 c)
    have h1' : ∀ c : Fin 4, (s16 (output + (1 * 8 + c.val * 2).toUInt32)).run m4 = .ok a1.toInt16.toInt32 m4 := fun c =>
      hpres_row 3 (by decide) m3 m4 c hpr4 hsz4 1 (by decide) <|
      hpres_row 2 (by decide) m2 m3 c hpr3 hsz3 1 (by decide) (hrd2 c)
    have h2' : ∀ c : Fin 4, (s16 (output + (2 * 8 + c.val * 2).toUInt32)).run m4 = .ok a1.toInt16.toInt32 m4 := fun c =>
      hpres_row 3 (by decide) m3 m4 c hpr4 hsz4 2 (by decide) (hrd3 c)
    match k with
    | ⟨0, _⟩ => exact h0' 0
    | ⟨1, _⟩ => exact h0' 1
    | ⟨2, _⟩ => exact h0' 2
    | ⟨3, _⟩ => exact h0' 3
    | ⟨4, _⟩ => exact h1' 0
    | ⟨5, _⟩ => exact h1' 1
    | ⟨6, _⟩ => exact h1' 2
    | ⟨7, _⟩ => exact h1' 3
    | ⟨8, _⟩ => exact h2' 0
    | ⟨9, _⟩ => exact h2' 1
    | ⟨10, _⟩ => exact h2' 2
    | ⟨11, _⟩ => exact h2' 3
    | ⟨12, _⟩ => exact hrd4 0
    | ⟨13, _⟩ => exact hrd4 1
    | ⟨14, _⟩ => exact hrd4 2
    | ⟨15, _⟩ => exact hrd4 3
    | ⟨_ + 16, hk⟩ => omega
end Codecs.Vp8
