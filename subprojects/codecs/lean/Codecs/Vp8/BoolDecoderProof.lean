import Codecs.C.Gen.Vp8.BoolDecoderH

/-!
# VP8 Boolean Decoder Inverse and Refinement Proof (RFC 6386 §7.3, §20.2)

Proves:
1. `Codecs.Vp8.vp8_bool_decoder_inverse`: the byte-level `uint32` carry-propagating VP8
   encoder (`init_bool_encoder`, `write_bool`, `add_one_to_output`, `flush_bool_encoder`)
   encodes any boolean sequence under any adaptive probability function `probFn : List Bool → Nat`
   with values in `[0, 255]`, never overflows carry propagation, and produces bytes whose exact
   big-endian integer equals `low * 2 ^ bitCount`, which `vp8Decode` recovers exactly.
2. `Codecs.Vp8.init_bool_decoder_eq` and `Codecs.Vp8.bool_get_eq`: direct refinement links
   showing that the generated C-in-Lean functions `Codecs.C.Vp8.init_bool_decoder` and
   `Codecs.C.Vp8.bool_get` execute `vp8DecInit` and `vp8DecStep` verbatim on a 20-byte
   `struct bool_decoder` in `ByteArray` memory, reading from a disjoint input buffer and
   preserving every byte outside `[d, d + 20)`.
3. `Codecs.Vp8.vp8_bool_decode_mem_encode`: end-to-end round-trip corollary running
   `Codecs.C.Vp8.init_bool_decoder` followed by iterated `Codecs.C.Vp8.bool_get` calls directly
   on the encoded byte stream in memory.
-/

namespace Codecs.Vp8

/-! ## Part 1: Bit and Byte Utilities -/

/-- Big-endian unsigned integer value of a byte list (each byte in `[0, 256)`). -/
def outVal : List Nat → Nat
  | [] => 0
  | b :: bs => b * 256 ^ bs.length + outVal bs

/-- Little-endian (reversed) helper for `outVal`. -/
def outValRev : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * outValRev bs

theorem outVal_append (xs ys : List Nat) :
    outVal (xs ++ ys) = outVal xs * 256 ^ ys.length + outVal ys := by
  induction xs with
  | nil => simp [outVal]
  | cons x xs ih =>
    simp only [List.cons_append, outVal, List.length_append, ih, Nat.pow_add,
      Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem outVal_snoc (xs : List Nat) (b : Nat) :
    outVal (xs ++ [b]) = outVal xs * 256 + b := by
  rw [outVal_append]; simp [outVal]

theorem outVal_lt {bytes : List Nat} (h : bytes.all (· < 256) = true) :
    outVal bytes < 256 ^ bytes.length := by
  induction bytes with
  | nil => simp [outVal]
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih' := ih h.2
    simp only [outVal, List.length_cons, Nat.pow_succ]
    have h1 : b * 256 ^ bs.length + outVal bs < b * 256 ^ bs.length + 256 ^ bs.length :=
      Nat.add_lt_add_left ih' _
    have h2 : b * 256 ^ bs.length + 256 ^ bs.length = (b + 1) * 256 ^ bs.length := by
      rw [Nat.add_mul, Nat.one_mul]
    have h3 : (b + 1) * 256 ^ bs.length ≤ 256 * 256 ^ bs.length :=
      Nat.mul_le_mul_right _ h.1
    rw [Nat.mul_comm (256 ^ bs.length) 256]
    exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3

theorem outValRev_eq_outVal_reverse (bs : List Nat) :
    outValRev bs.reverse = outVal bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hsnoc : ∀ (xs : List Nat) (x : Nat),
        outValRev (xs ++ [x]) = outValRev xs + x * 256 ^ xs.length := by
      intro xs x
      induction xs with
      | nil => simp [outValRev]
      | cons y ys ihy =>
        simp only [List.cons_append, outValRev, List.length_cons, ihy, Nat.pow_succ, Nat.mul_add]
        have heq : 256 * (x * 256 ^ ys.length) = x * (256 ^ ys.length * 256) := by
          rw [Nat.mul_left_comm, Nat.mul_comm 256]
        rw [Nat.add_assoc, heq]
    simp only [List.reverse_cons, hsnoc, ih, outVal, List.length_reverse, Nat.add_comm]

/-- Increment a reversed (LSB-first) byte list, modeling `add_one_to_output`. -/
def addOneRev : List Nat → List Nat
  | [] => []
  | b :: bs => if b == 255 then 0 :: addOneRev bs else (b + 1) :: bs

/-- Increment a big-endian byte list by 1, modeling RFC 6386 §7.3 `add_one_to_output`. -/
def addOne (bytes : List Nat) : List Nat := (addOneRev bytes.reverse).reverse

private theorem addOneRev_spec :
    ∀ (rs : List Nat), rs.all (· < 256) = true → outValRev rs + 1 < 256 ^ rs.length →
      (addOneRev rs).length = rs.length ∧
      (addOneRev rs).all (· < 256) = true ∧
      outValRev (addOneRev rs) = outValRev rs + 1
  | [], _, hlt => by simp [outValRev] at hlt
  | b :: bs, hall, hlt => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [outValRev, List.length_cons, Nat.pow_succ] at hlt
    simp only [addOneRev]
    by_cases h255 : b = 255
    · subst h255
      simp only [beq_self_eq_true, ↓reduceIte]
      have hsub : outValRev bs + 1 < 256 ^ bs.length := by
        have hmul : (outValRev bs + 1) * 256 < 256 ^ bs.length * 256 := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (outValRev bs) 256]; omega
        exact Nat.lt_of_mul_lt_mul_right hmul
      obtain ⟨hlen, hok, hval⟩ := addOneRev_spec bs hall.2 hsub
      refine ⟨by simp [hlen], by simp [hok], ?_⟩
      simp only [outValRev, hval, Nat.mul_add, Nat.zero_add]; omega
    · have hne : (b == 255) = false := by simp [h255]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      refine ⟨rfl, ?_, by simp only [outValRev]; omega⟩
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, hall.2⟩

theorem addOne_spec {bytes : List Nat} (hall : bytes.all (· < 256) = true)
    (hlt : outVal bytes + 1 < 256 ^ bytes.length) :
    (addOne bytes).length = bytes.length ∧
    (addOne bytes).all (· < 256) = true ∧
    outVal (addOne bytes) = outVal bytes + 1 := by
  have hallR : bytes.reverse.all (· < 256) = true := by simpa [List.all_reverse] using hall
  have hltR : outValRev bytes.reverse + 1 < 256 ^ bytes.reverse.length := by
    rw [outValRev_eq_outVal_reverse, List.length_reverse]; exact hlt
  obtain ⟨hlen, hok, hval⟩ := addOneRev_spec bytes.reverse hallR hltR
  refine ⟨by simp [addOne, hlen], by simpa [addOne, List.all_reverse] using hok, ?_⟩
  rw [← outValRev_eq_outVal_reverse, addOne, List.reverse_reverse, hval,
      outValRev_eq_outVal_reverse]

/-- Big-endian `n`-byte encoding of a natural number `x`. -/
def toBytesBE : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => toBytesBE n (x / 256) ++ [x % 256]

theorem toBytesBE_length (n x : Nat) : (toBytesBE n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => simp [toBytesBE, ih]

theorem toBytesBE_all_lt (n x : Nat) : (toBytesBE n x).all (· < 256) = true := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => simp [toBytesBE, List.all_append, ih, show x % 256 < 256 by omega]

theorem outVal_toBytesBE (n x : Nat) (hx : x < 256 ^ n) :
    outVal (toBytesBE n x) = x := by
  induction n generalizing x with
  | zero => simp at hx; simp [toBytesBE, outVal, hx]
  | succ k ih =>
    have hdiv : x / 256 < 256 ^ k := by
      rw [Nat.pow_succ] at hx; omega
    simp only [toBytesBE, outVal_snoc, ih (x / 256) hdiv]
    omega

/-- Read byte `i` from a byte list, returning `0` past the end. -/
def byteAt (bytes : List Nat) (i : Nat) : Nat := bytes.getD i 0

/-- Read bit `i` (MSB-first within each byte), returning `0` past the end. -/
def bitAt (bytes : List Nat) (i : Nat) : Nat :=
  (byteAt bytes (i / 8) / 2 ^ (7 - i % 8)) % 2

theorem bitAt_lt_two (bytes : List Nat) (i : Nat) : bitAt bytes i < 2 := by
  unfold bitAt; omega

theorem bitAt_past_end (bytes : List Nat) (i : Nat) (hi : 8 * bytes.length ≤ i) :
    bitAt bytes i = 0 := by
  unfold bitAt byteAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  simp

theorem byteAt_lt_256 {bytes : List Nat} (hall : bytes.all (· < 256) = true) (i : Nat) :
    byteAt bytes i < 256 := by
  unfold byteAt
  by_cases hi : i < bytes.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact of_decide_eq_true (List.all_eq_true.mp hall bytes[i] (List.getElem_mem hi))
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp

theorem byteAt_past_end (bytes : List Nat) (i : Nat) (hi : bytes.length ≤ i) :
    byteAt bytes i = 0 := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
  rfl

/-- Read `n` consecutive bits starting at bit offset `pos`, MSB-first. -/
def readBits (bytes : List Nat) (pos : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => readBits bytes pos n * 2 + bitAt bytes (pos + n)

theorem readBits_lt (bytes : List Nat) (pos n : Nat) : readBits bytes pos n < 2 ^ n := by
  induction n with
  | zero => simp [readBits]
  | succ k ih =>
    simp only [readBits, Nat.pow_succ]
    have hb := bitAt_lt_two bytes (pos + k)
    omega

theorem readBits_add (bytes : List Nat) (pos a b : Nat) :
    readBits bytes pos (a + b) = readBits bytes pos a * 2 ^ b + readBits bytes (pos + a) b := by
  induction b with
  | zero => simp [readBits]
  | succ k ih =>
    change readBits bytes pos ((a + k) + 1) =
      readBits bytes pos a * 2 ^ (k + 1) + readBits bytes (pos + a) (k + 1)
    simp only [readBits, ih, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem readBits_past_end (bytes : List Nat) (pos n : Nat) (h : 8 * bytes.length ≤ pos) :
    readBits bytes pos n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [readBits, ih, bitAt_past_end bytes (pos + k) (by omega)]

private theorem readBits_byte (b : Nat) (hb : b < 256) (bytes : List Nat) (idx : Nat)
    (hget : byteAt bytes idx = b) :
    readBits bytes (8 * idx) 8 = b := by
  have hbit : ∀ j, j < 8 → bitAt bytes (8 * idx + j) = (b / 2 ^ (7 - j)) % 2 := by
    intro j hj
    unfold bitAt
    rw [show (8 * idx + j) / 8 = idx by omega, show (8 * idx + j) % 8 = j by omega, hget]
  have hgo : ∀ n, n ≤ 8 → readBits bytes (8 * idx) n = b / 2 ^ (8 - n) := by
    intro n hn
    induction n with
    | zero =>
      rw [readBits, show (2 ^ (8 - 0) : Nat) = 256 by decide, Nat.div_eq_of_lt hb]
    | succ k ih =>
      rw [readBits, ih (by omega), hbit k (by omega), show 7 - k = 8 - (k + 1) by omega]
      have hdiv : b / 2 ^ (8 - k) = (b / 2 ^ (8 - (k + 1))) / 2 := by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ, show (8 - (k + 1)).succ = 8 - k by omega]
      rw [hdiv, Nat.mul_comm]
      exact Nat.div_add_mod (b / 2 ^ (8 - (k + 1))) 2
  have h8 := hgo 8 (Nat.le_refl 8)
  rwa [Nat.sub_self, Nat.pow_zero, Nat.div_one] at h8

theorem readBits_bytes (bytes : List Nat) (hall : bytes.all (· < 256) = true) (k : Nat) :
    readBits bytes 0 (8 * k) = outVal ((List.range k).map (byteAt bytes)) := by
  induction k with
  | zero => simp [readBits, outVal]
  | succ k ih =>
    rw [show 8 * (k + 1) = 8 * k + 8 by omega, readBits_add, ih, Nat.zero_add,
        readBits_byte (byteAt bytes k) (byteAt_lt_256 hall k) bytes k rfl,
        List.range_succ, List.map_append, List.map_singleton, outVal_snoc]

private theorem div_prefix_eq {bytes : List Nat} {a b : Nat} (hab : a ≤ b) :
    readBits bytes 0 b / 2 ^ (b - a) = readBits bytes 0 a := by
  have hsplit : b = a + (b - a) := by omega
  have heq := readBits_add bytes 0 a (b - a)
  rw [← hsplit, Nat.zero_add] at heq
  have hrem := readBits_lt bytes a (b - a)
  rw [heq, Nat.mul_comm (readBits bytes 0 a) _, Nat.mul_add_div (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hrem, Nat.add_zero]

private theorem mul_pow_succ_2 (a f : Nat) :
    a * 2 ^ (f + 1) = (a * 2) * 2 ^ f := by
  rw [Nat.pow_succ', Nat.mul_assoc]

/-! ## Part 2: VP8 Boolean Encoder Model (RFC 6386 §7.3) -/

/-- Exact split calculation of RFC 6386 §7.3 (`read_bool`, `write_bool`) and §20.2 (`bool_get`). -/
def vp8Split (range prob : Nat) : Nat :=
  1 + (((range - 1) * prob) / 256)

theorem vp8Split_bounds {range prob : Nat} (hr_lo : 128 ≤ range) (hr_hi : range ≤ 255)
    (hp : prob ≤ 255) :
    1 ≤ vp8Split range prob ∧ vp8Split range prob < range := by
  unfold vp8Split
  have hmul : (range - 1) * prob ≤ (range - 1) * 255 := Nat.mul_le_mul_left _ hp
  have hdiv : (range - 1) * prob / 256 ≤ range - 2 := by
    have : (range - 1) * 255 < (range - 1) * 256 := by omega
    omega
  omega

/-- Number of doublings needed to bring `range ∈ [1, 255]` into `[128, 255]`. -/
def vp8RenormCount : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, range => if range < 128 then 1 + vp8RenormCount fuel (range * 2) else 0

theorem vp8Renorm_bounds (fuel range : Nat) (h1 : 1 ≤ range) (h2 : range ≤ 255)
    (hf : 128 ≤ range * 2 ^ fuel) :
    vp8RenormCount fuel range ≤ fuel ∧
    128 ≤ range * 2 ^ vp8RenormCount fuel range ∧
    range * 2 ^ vp8RenormCount fuel range ≤ 255 := by
  induction fuel generalizing range with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one] at hf
    simp [vp8RenormCount]; omega
  | succ f ih =>
    simp only [vp8RenormCount]
    by_cases hlt : range < 128
    · simp only [hlt, ↓reduceIte]
      have hf' : 128 ≤ range * 2 * 2 ^ f := by rwa [← mul_pow_succ_2]
      obtain ⟨hk, hlo, hhi⟩ := ih (range * 2) (by omega) (by omega) hf'
      refine ⟨by omega, ?_, ?_⟩
      · rw [Nat.add_comm 1, mul_pow_succ_2 range (vp8RenormCount f (range * 2))]; exact hlo
      · rw [Nat.add_comm 1, mul_pow_succ_2 range (vp8RenormCount f (range * 2))]; exact hhi
    · simp only [hlt, ↓reduceIte, Nat.pow_zero, Nat.mul_one]
      exact ⟨Nat.zero_le _, by omega, h2⟩

theorem vp8Renorm_fuel7 {range : Nat} (h1 : 1 ≤ range) (h2 : range ≤ 255) :
    vp8RenormCount 7 range ≤ 7 ∧
    128 ≤ range * 2 ^ vp8RenormCount 7 range ∧
    range * 2 ^ vp8RenormCount 7 range ≤ 255 :=
  vp8Renorm_bounds 7 range h1 h2 (by rw [show (2 ^ 7 : Nat) = 128 by decide]; omega)

/-- Mathematical interval state of the VP8 range encoder:
interval `[low / 2^(shifts+8), (low+range) / 2^(shifts+8))`. -/
structure Vp8Enc where
  low : Nat := 0
  range : Nat := 255
  shifts : Nat := 0
deriving Repr, DecidableEq

def vp8EncStep (e : Vp8Enc) (prob : Nat) (b : Bool) : Vp8Enc :=
  let split := vp8Split e.range prob
  let (low1, range1) := if b then (e.low + split, e.range - split) else (e.low, split)
  let k := vp8RenormCount 7 range1
  { low := low1 * 2 ^ k, range := range1 * 2 ^ k, shifts := e.shifts + k }

def vp8EncAux (probFn : List Bool → Nat) (hist : List Bool) (e : Vp8Enc) : List Bool → Vp8Enc
  | [] => e
  | b :: bs => vp8EncAux probFn (hist ++ [b]) (vp8EncStep e (probFn hist) b) bs

def vp8Enc (probFn : List Bool → Nat) (bs : List Bool) : Vp8Enc :=
  vp8EncAux probFn [] {} bs

/-- Validity invariant for `Vp8Enc` with initial upper bound `top` (`255` for VP8). -/
def Vp8EncInv (top : Nat) (e : Vp8Enc) : Prop :=
  128 ≤ e.range ∧ e.range ≤ 255 ∧ e.low + e.range ≤ top * 2 ^ e.shifts

theorem vp8EncStep_inv {top : Nat} {e : Vp8Enc} {prob : Nat} {b : Bool}
    (hinv : Vp8EncInv top e) (hp : prob ≤ 255) :
    let e' := vp8EncStep e prob b
    Vp8EncInv top e' ∧
    e.shifts ≤ e'.shifts ∧
    e.low * 2 ^ (e'.shifts - e.shifts) ≤ e'.low ∧
    e'.low + e'.range ≤ (e.low + e.range) * 2 ^ (e'.shifts - e.shifts) := by
  obtain ⟨hrlo, hrhi, htop⟩ := hinv
  obtain ⟨hslo, hshi⟩ := vp8Split_bounds hrlo hrhi hp
  let split := vp8Split e.range prob
  let low1 := if b then e.low + split else e.low
  let range1 := if b then e.range - split else split
  have h1 : 1 ≤ range1 ∧ range1 ≤ 255 := by
    cases b <;> simp only [range1, Bool.false_eq_true, ↓reduceIte] <;> omega
  obtain ⟨_, hnrlo, hnrhi⟩ := vp8Renorm_fuel7 h1.1 h1.2
  let k := vp8RenormCount 7 range1
  have hlow_ge : e.low ≤ low1 := by
    cases b <;> simp only [low1, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hhi_le : low1 + range1 ≤ e.low + e.range := by
    cases b <;> simp only [low1, range1, Bool.false_eq_true, ↓reduceIte] <;> omega
  have heq : vp8EncStep e prob b =
      { low := low1 * 2 ^ k, range := range1 * 2 ^ k, shifts := e.shifts + k } := by
    cases b <;> rfl
  simp only [heq, Nat.add_sub_cancel_left]
  refine ⟨⟨hnrlo, hnrhi, ?_⟩, Nat.le_add_right _ _, Nat.mul_le_mul_right _ hlow_ge, ?_⟩
  · have hmul := Nat.mul_le_mul_right (2 ^ k) (Nat.le_trans hhi_le htop)
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add] at hmul
    exact hmul
  · rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hhi_le

theorem vp8EncAux_inv {top : Nat} (probFn : List Bool → Nat) (hp : ∀ h, probFn h ≤ 255)
    (hist : List Bool) (e : Vp8Enc) (bs : List Bool) (hinv : Vp8EncInv top e) :
    let ef := vp8EncAux probFn hist e bs
    Vp8EncInv top ef ∧
    e.shifts ≤ ef.shifts ∧
    e.low * 2 ^ (ef.shifts - e.shifts) ≤ ef.low ∧
    ef.low + ef.range ≤ (e.low + e.range) * 2 ^ (ef.shifts - e.shifts) := by
  induction bs generalizing hist e with
  | nil =>
    exact ⟨hinv, Nat.le_refl _,
      by change e.low * 2 ^ (e.shifts - e.shifts) ≤ e.low; rw [Nat.sub_self, Nat.pow_zero, Nat.mul_one]; exact Nat.le_refl _,
      by change e.low + e.range ≤ (e.low + e.range) * 2 ^ (e.shifts - e.shifts); rw [Nat.sub_self, Nat.pow_zero, Nat.mul_one]; exact Nat.le_refl _⟩
  | cons b bs ih =>
    have hs := vp8EncStep_inv hinv (hp hist) (b := b)
    have hrec := ih (hist ++ [b]) (vp8EncStep e (probFn hist) b) hs.1
    let e1 := vp8EncStep e (probFn hist) b
    let ef := vp8EncAux probFn (hist ++ [b]) e1 bs
    have h1_sh : e.shifts ≤ e1.shifts := hs.2.1
    have h2_sh : e1.shifts ≤ ef.shifts := hrec.2.1
    have hpow : e1.shifts - e.shifts + (ef.shifts - e1.shifts) = ef.shifts - e.shifts := by omega
    refine ⟨hrec.1, Nat.le_trans hs.2.1 hrec.2.1, ?_, ?_⟩
    · have h1 := Nat.mul_le_mul_right (2 ^ (ef.shifts - e1.shifts)) hs.2.2.1
      rw [Nat.mul_assoc, ← Nat.pow_add, hpow] at h1
      exact Nat.le_trans h1 hrec.2.2.1
    · have h1 := Nat.mul_le_mul_right (2 ^ (ef.shifts - e1.shifts)) hs.2.2.2
      rw [Nat.mul_assoc, ← Nat.pow_add, hpow] at h1
      exact Nat.le_trans hrec.2.2.2 h1

/-! ### Exact Byte-Level VP8 Encoder (RFC 6386 §7.3 `init_bool_encoder`, `write_bool`, `flush_bool_encoder`) -/

/-- Exact state of RFC 6386 §7.3 `bool_encoder`. -/
structure Vp8ByteEnc where
  bytes : List Nat := []
  range : Nat := 255
  bottom : Nat := 0
  bitCount : Nat := 24
  shifts : Nat := 0
deriving Repr, DecidableEq

/-- One shift iteration of RFC 6386 §7.3 `write_bool`. -/
def vp8ByteShiftOnce (e : Vp8ByteEnc) : Vp8ByteEnc :=
  let range1 := e.range * 2
  let bytes1 := if e.bottom ≥ 2 ^ 31 then addOne e.bytes else e.bytes
  let bottom1 := (e.bottom * 2) % 2 ^ 32
  let bc1 := e.bitCount - 1
  if bc1 = 0 then
    { bytes := bytes1 ++ [bottom1 / 2 ^ 24]
      range := range1
      bottom := bottom1 % 2 ^ 24
      bitCount := 8
      shifts := e.shifts + 1 }
  else
    { bytes := bytes1
      range := range1
      bottom := bottom1
      bitCount := bc1
      shifts := e.shifts + 1 }

def vp8ByteShift : Nat → Vp8ByteEnc → Vp8ByteEnc
  | 0, e => e
  | fuel + 1, e => if e.range < 128 then vp8ByteShift fuel (vp8ByteShiftOnce e) else e

/-- Exact model of RFC 6386 §7.3 `write_bool`. -/
def vp8ByteEncStep (e : Vp8ByteEnc) (prob : Nat) (b : Bool) : Vp8ByteEnc :=
  let split := vp8Split e.range prob
  let e1 := if b then { e with bottom := e.bottom + split, range := e.range - split }
            else { e with range := split }
  vp8ByteShift 7 e1

def vp8ByteEncAux (probFn : List Bool → Nat) (hist : List Bool) (e : Vp8ByteEnc) :
    List Bool → Vp8ByteEnc
  | [] => e
  | b :: bs => vp8ByteEncAux probFn (hist ++ [b]) (vp8ByteEncStep e (probFn hist) b) bs

def vp8ByteEnc (probFn : List Bool → Nat) (bs : List Bool) : Vp8ByteEnc :=
  vp8ByteEncAux probFn [] {} bs

/-- Exact model of RFC 6386 §7.3 `flush_bool_encoder`. -/
def vp8ByteEncFlush (e : Vp8ByteEnc) : List Nat :=
  let c := e.bitCount
  let bytes1 := if e.bottom ≥ 2 ^ (32 - c) then addOne e.bytes else e.bytes
  let v := (e.bottom * 2 ^ c) % 2 ^ 32
  bytes1 ++ toBytesBE 4 v

/-- Projection from the byte-level encoder to the interval encoder. -/
def Vp8ByteEnc.toEnc (e : Vp8ByteEnc) : Vp8Enc :=
  { low := outVal e.bytes * 2 ^ (32 - e.bitCount) + e.bottom
    range := e.range
    shifts := e.shifts }

/-- Full invariant of `Vp8ByteEnc` (including exact carry bound and no-underflow guarantee). -/
structure Vp8ByteEncInv (e : Vp8ByteEnc) : Prop where
  all_lt : e.bytes.all (· < 256) = true
  shifts_eq : e.shifts + e.bitCount = 8 * e.bytes.length + 24
  range_lo : 1 ≤ e.range
  range_hi : e.range ≤ 255
  bc_pos : 1 ≤ e.bitCount
  bc_hi : if e.bytes.length = 0 then e.bitCount ≤ 24 else e.bitCount ≤ 8
  top_bound : outVal e.bytes * 2 ^ (32 - e.bitCount) + e.bottom + e.range ≤ 255 * 2 ^ e.shifts
  bottom_bound :
    if e.bytes.length = 0 then e.bottom + e.range ≤ 2 ^ (32 - e.bitCount)
    else e.bottom + e.range < 2 ^ (32 - e.bitCount) + 2 ^ (16 - e.bitCount)

private theorem vp8ByteEncInv_no_carry_overflow {e : Vp8ByteEnc} (h : Vp8ByteEncInv e)
    (hcarry : e.bottom ≥ 2 ^ (32 - e.bitCount)) :
    e.bytes.length ≠ 0 ∧ outVal e.bytes + 1 < 256 ^ e.bytes.length := by
  have hne : e.bytes.length ≠ 0 := by
    intro h0
    have hb := h.bottom_bound
    simp only [h0, ↓reduceIte] at hb
    have := h.range_lo; omega
  have hbc : e.bitCount ≤ 8 := by have := h.bc_hi; simp only [hne, ↓reduceIte] at this; exact this
  have htop := h.top_bound
  have hs := h.shifts_eq
  have hpow : 2 ^ e.shifts = 2 ^ (8 * e.bytes.length - 8) * 2 ^ (32 - e.bitCount) := by
    rw [← Nat.pow_add]; congr 1; omega
  have h256 : 256 ^ e.bytes.length = 256 * 2 ^ (8 * e.bytes.length - 8) := by
    have h1 : 256 ^ e.bytes.length = 2 ^ (8 * e.bytes.length) := by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
    rw [h1]
    have hsplit : 8 * e.bytes.length = 8 + (8 * e.bytes.length - 8) := by omega
    calc 2 ^ (8 * e.bytes.length) = 2 ^ (8 + (8 * e.bytes.length - 8)) := by rw [← hsplit]
      _ = 2 ^ 8 * 2 ^ (8 * e.bytes.length - 8) := Nat.pow_add _ _ _
      _ = 256 * 2 ^ (8 * e.bytes.length - 8) := rfl
  have hpos : 0 < 2 ^ (8 * e.bytes.length - 8) * 2 ^ (32 - e.bitCount) :=
    Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have hlt1 : 255 * 2 ^ e.shifts < 256 ^ e.bytes.length * 2 ^ (32 - e.bitCount) := by
    rw [hpow, h256, Nat.mul_assoc 256]
    exact Nat.mul_lt_mul_of_pos_right (by decide : 255 < 256) hpos
  have hlt2 : (outVal e.bytes + 1) * 2 ^ (32 - e.bitCount) ≤ 255 * 2 ^ e.shifts := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  exact ⟨hne, Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hlt2 hlt1)⟩

private theorem vp8ByteShiftOnce_step {e : Vp8ByteEnc} (h : Vp8ByteEncInv e)
    (hr : e.range < 128) :
    Vp8ByteEncInv (vp8ByteShiftOnce e) ∧
    (vp8ByteShiftOnce e).toEnc.low = e.toEnc.low * 2 ∧
    (vp8ByteShiftOnce e).toEnc.range = e.range * 2 ∧
    (vp8ByteShiftOnce e).toEnc.shifts = e.shifts + 1 := by
  have hbc_pos := h.bc_pos
  have hbc_hi24 : e.bitCount ≤ 24 := by
    have := h.bc_hi; split at this <;> omega
  have hcarry_implies : e.bottom ≥ 2 ^ 31 → e.bytes.length ≠ 0 ∧ e.bitCount = 1 := by
    intro hc
    by_cases h0 : e.bytes.length = 0
    · have hb := h.bottom_bound; simp only [h0, ↓reduceIte] at hb
      have hle : 2 ^ (32 - e.bitCount) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) (by omega)
      have := h.range_lo
      omega
    · have hb := h.bottom_bound; simp only [h0, ↓reduceIte] at hb
      have hbc8 : e.bitCount ≤ 8 := by have := h.bc_hi; simp only [h0, ↓reduceIte] at this; exact this
      by_cases h1 : e.bitCount = 1
      · exact ⟨h0, h1⟩
      · have hle1 : 2 ^ (32 - e.bitCount) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) (by omega)
        have hle2 : 2 ^ (16 - e.bitCount) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by omega) (by omega)
        have hc' : 2 ^ 31 ≤ e.bottom := hc
        have : 2 ^ 30 + 2 ^ 14 < 2 ^ 31 := by decide
        omega
  have hval_carry :
      let bytes1 := if e.bottom ≥ 2 ^ 31 then addOne e.bytes else e.bytes
      let bottom1 := (e.bottom * 2) % 2 ^ 32
      bytes1.length = e.bytes.length ∧
      bytes1.all (· < 256) = true ∧
      outVal bytes1 * 2 ^ (32 - (e.bitCount - 1)) + bottom1 =
        (outVal e.bytes * 2 ^ (32 - e.bitCount) + e.bottom) * 2 := by
    intro bytes1 bottom1
    by_cases hc : e.bottom ≥ 2 ^ 31
    · obtain ⟨hne, hbc1⟩ := hcarry_implies hc
      obtain ⟨_, hno⟩ := vp8ByteEncInv_no_carry_overflow h (by rw [hbc1]; exact hc)
      obtain ⟨hlen, hok, hoval⟩ := addOne_spec h.all_lt hno
      have hb := h.bottom_bound; simp only [hne, ↓reduceIte, hbc1] at hb
      have h2_31 : (2 ^ 31 : Nat) = 2147483648 := by decide
      have h2_15 : (2 ^ 15 : Nat) = 32768 := by decide
      have h2_32 : (2 ^ 32 : Nat) = 4294967296 := by decide
      have hmod : (e.bottom * 2) % 2 ^ 32 = e.bottom * 2 - 2 ^ 32 := by omega
      refine ⟨by simp [bytes1, hc, hlen], by simp [bytes1, hc, hok], ?_⟩
      simp only [bytes1, bottom1, hc, ↓reduceIte, hoval, hbc1, hmod]
      rw [show 32 - (1 - 1) = 32 by decide, Nat.add_mul, Nat.one_mul, Nat.add_mul,
          show (2 ^ (32 - 1) : Nat) = 2147483648 by decide]
      omega
    · have hb_lt : e.bottom * 2 < 2 ^ 32 := by omega
      have hmod : (e.bottom * 2) % 2 ^ 32 = e.bottom * 2 := Nat.mod_eq_of_lt hb_lt
      refine ⟨by simp [bytes1, hc], by simp [bytes1, hc, h.all_lt], ?_⟩
      simp only [bytes1, bottom1, hc, ↓reduceIte, hmod]
      rw [show 32 - (e.bitCount - 1) = (32 - e.bitCount) + 1 by omega, Nat.pow_succ,
          Nat.add_mul, Nat.mul_assoc]
  obtain ⟨hlen1, hok1, hlow1⟩ := hval_carry
  let bytes1 := if e.bottom ≥ 2 ^ 31 then addOne e.bytes else e.bytes
  let bottom1 := (e.bottom * 2) % 2 ^ 32
  have hlow1' : outVal bytes1 * 2 ^ (32 - (e.bitCount - 1)) + bottom1 = e.toEnc.low * 2 := hlow1
  have htop1 : outVal bytes1 * 2 ^ (32 - (e.bitCount - 1)) + bottom1 + e.range * 2 ≤
      255 * 2 ^ (e.shifts + 1) := by
    rw [hlow1', Nat.pow_succ]
    have ht : e.toEnc.low + e.range ≤ 255 * 2 ^ e.shifts := h.top_bound
    have hm := Nat.mul_le_mul_right 2 ht
    rw [Nat.add_mul, Nat.mul_assoc] at hm
    exact hm
  unfold vp8ByteShiftOnce
  dsimp only
  by_cases hbc1 : e.bitCount - 1 = 0
  · have hbc_eq : e.bitCount = 1 := by omega
    simp only [hbc1, ↓reduceIte]
    have hbot_lt : bottom1 < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
    have hbyte_lt : bottom1 / 2 ^ 24 < 256 := by
      have : (2 ^ 32 : Nat) = 256 * 2 ^ 24 := by decide
      omega
    have hnew_low : outVal (bytes1 ++ [bottom1 / 2 ^ 24]) * 2 ^ (32 - 8) + bottom1 % 2 ^ 24 =
        e.toEnc.low * 2 := by
      rw [outVal_snoc, show 32 - 8 = 24 by decide, Nat.add_mul, Nat.mul_assoc,
          show 256 * 2 ^ 24 = 2 ^ 32 by decide]
      have hre : outVal bytes1 * 2 ^ 32 + bottom1 = e.toEnc.low * 2 := by
        simpa [hbc_eq] using hlow1'
      have hdiv_mod : bottom1 / 2 ^ 24 * 2 ^ 24 + bottom1 % 2 ^ 24 = bottom1 := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod bottom1 (2 ^ 24)
      rw [← hre, Nat.add_assoc]
      exact congrArg (outVal bytes1 * 2 ^ 32 + ·) hdiv_mod
    have hbyte_lt' : bottom1 / 2 ^ 24 < 256 := hbyte_lt
    refine ⟨{
      all_lt := by
        rw [List.all_append, hok1, Bool.true_and]
        exact List.all_cons.trans (by simp; exact hbyte_lt')
      shifts_eq := by
        change (e.shifts + 1) + 8 = 8 * (bytes1 ++ [bottom1 / 2 ^ 24]).length + 24
        rw [List.length_append, List.length_singleton, hlen1]; have := h.shifts_eq; omega
      range_lo := by change 1 ≤ e.range * 2; have := h.range_lo; omega
      range_hi := by change e.range * 2 ≤ 255; omega
      bc_pos := by change 1 ≤ 8; decide
      bc_hi := by simp [List.length_append]
      top_bound := by
        change outVal (bytes1 ++ [bottom1 / 2 ^ 24]) * 2 ^ (32 - 8) + bottom1 % 2 ^ 24 + e.range * 2 ≤
          255 * 2 ^ (e.shifts + 1)
        rw [hnew_low, ← hlow1']; exact htop1
      bottom_bound := by
        simp only [List.length_append, List.length_singleton, Nat.succ_ne_zero, ↓reduceIte]
        have hrem : bottom1 % 2 ^ 24 < 2 ^ 24 := Nat.mod_lt _ (Nat.two_pow_pos 24)
        change bottom1 % 2 ^ 24 + e.range * 2 < 2 ^ 24 + 2 ^ 8
        have : e.range * 2 < 2 ^ 8 := by rw [show (2 ^ 8 : Nat) = 256 by decide]; omega
        exact Nat.add_lt_add hrem this
    }, hnew_low, rfl, rfl⟩
  · simp only [hbc1, ↓reduceIte]
    have hbc_ge2 : 2 ≤ e.bitCount := by omega
    have hnc : ¬ e.bottom ≥ 2 ^ 31 := fun hc => by have := (hcarry_implies hc).2; omega
    have hbot_eq : bottom1 = e.bottom * 2 := Nat.mod_eq_of_lt (by omega)
    refine ⟨{
      all_lt := hok1
      shifts_eq := by
        change (e.shifts + 1) + (e.bitCount - 1) = 8 * bytes1.length + 24
        rw [hlen1]; have := h.shifts_eq; omega
      range_lo := by change 1 ≤ e.range * 2; have := h.range_lo; omega
      range_hi := by change e.range * 2 ≤ 255; omega
      bc_pos := by change 1 ≤ e.bitCount - 1; omega
      bc_hi := by
        change if bytes1.length = 0 then e.bitCount - 1 ≤ 24 else e.bitCount - 1 ≤ 8
        rw [hlen1]
        have hbh := h.bc_hi
        by_cases h0 : e.bytes.length = 0
        · simp only [h0, ↓reduceIte] at hbh ⊢; omega
        · simp only [h0, ↓reduceIte] at hbh ⊢; omega
      top_bound := htop1
      bottom_bound := by
        change if bytes1.length = 0 then bottom1 + e.range * 2 ≤ 2 ^ (32 - (e.bitCount - 1))
               else bottom1 + e.range * 2 < 2 ^ (32 - (e.bitCount - 1)) + 2 ^ (16 - (e.bitCount - 1))
        rw [hlen1, hbot_eq]
        have hb := h.bottom_bound
        by_cases h0 : e.bytes.length = 0
        · simp only [h0, ↓reduceIte] at hb ⊢
          have hmul := Nat.mul_le_mul_right 2 hb
          rw [Nat.add_mul, show 2 ^ (32 - e.bitCount) * 2 = 2 ^ (32 - (e.bitCount - 1)) by
            rw [show 32 - (e.bitCount - 1) = (32 - e.bitCount) + 1 by omega, Nat.pow_succ]] at hmul
          exact hmul
        · simp only [h0, ↓reduceIte] at hb ⊢
          have hbc8 : e.bitCount ≤ 8 := by
            have := h.bc_hi; simp only [h0, ↓reduceIte] at this; exact this
          have hmul := Nat.mul_lt_mul_of_pos_right hb (by decide : 0 < 2)
          rw [Nat.add_mul, Nat.add_mul,
              show 2 ^ (32 - e.bitCount) * 2 = 2 ^ (32 - (e.bitCount - 1)) by
                rw [show 32 - (e.bitCount - 1) = (32 - e.bitCount) + 1 by omega, Nat.pow_succ],
              show 2 ^ (16 - e.bitCount) * 2 = 2 ^ (16 - (e.bitCount - 1)) by
                rw [show 16 - (e.bitCount - 1) = (16 - e.bitCount) + 1 by omega, Nat.pow_succ]] at hmul
          exact hmul
    }, hlow1', rfl, rfl⟩

private theorem vp8ByteShift_eq (fuel : Nat) (e : Vp8ByteEnc) (h : Vp8ByteEncInv e)
    (hf : 128 ≤ e.range * 2 ^ fuel) :
    let e' := vp8ByteShift fuel e
    let k := vp8RenormCount fuel e.range
    Vp8ByteEncInv e' ∧
    e'.toEnc = { low := e.toEnc.low * 2 ^ k, range := e.range * 2 ^ k, shifts := e.shifts + k } := by
  induction fuel generalizing e with
  | zero => simp [vp8ByteShift, vp8RenormCount, Vp8ByteEnc.toEnc, h]
  | succ f ih =>
    simp only [vp8ByteShift, vp8RenormCount]
    by_cases hlt : e.range < 128
    · simp only [hlt, ↓reduceIte]
      obtain ⟨h1, hl1, hr1, hs1⟩ := vp8ByteShiftOnce_step h hlt
      have hr1' : (vp8ByteShiftOnce e).range = e.range * 2 := hr1
      have hf' : 128 ≤ (vp8ByteShiftOnce e).range * 2 ^ f := by
        rw [hr1', ← mul_pow_succ_2 e.range f]; exact hf
      obtain ⟨h2, he2⟩ := ih (vp8ByteShiftOnce e) h1 hf'
      refine ⟨h2, ?_⟩
      rw [he2]
      have hl : (vp8ByteShiftOnce e).toEnc.low * 2 ^ vp8RenormCount f (vp8ByteShiftOnce e).range =
          e.toEnc.low * 2 ^ (1 + vp8RenormCount f (e.range * 2)) := by
        rw [hl1, hr1', Nat.add_comm 1, mul_pow_succ_2 e.toEnc.low]
      have hr : (vp8ByteShiftOnce e).range * 2 ^ vp8RenormCount f (vp8ByteShiftOnce e).range =
          e.range * 2 ^ (1 + vp8RenormCount f (e.range * 2)) := by
        rw [hr1', Nat.add_comm 1, mul_pow_succ_2 e.range]
      have hs : (vp8ByteShiftOnce e).shifts + vp8RenormCount f (vp8ByteShiftOnce e).range =
          e.shifts + (1 + vp8RenormCount f (e.range * 2)) := by
        change (vp8ByteShiftOnce e).toEnc.shifts + vp8RenormCount f (vp8ByteShiftOnce e).range = _
        rw [hs1, hr1']; omega
      simp only [hl, hr, hs]
    · simp only [hlt, ↓reduceIte]
      simp [Vp8ByteEnc.toEnc, h]

theorem vp8ByteEncStep_spec {e : Vp8ByteEnc} {prob : Nat} {b : Bool}
    (h : Vp8ByteEncInv e) (hrlo : 128 ≤ e.range) (hp : prob ≤ 255) :
    Vp8ByteEncInv (vp8ByteEncStep e prob b) ∧
    (vp8ByteEncStep e prob b).toEnc = vp8EncStep e.toEnc prob b := by
  obtain ⟨hslo, hshi⟩ := vp8Split_bounds hrlo h.range_hi hp
  let split := vp8Split e.range prob
  let e1 := if b then { e with bottom := e.bottom + split, range := e.range - split }
            else { e with range := split }
  have h1 : Vp8ByteEncInv e1 := {
    all_lt := by cases b <;> exact h.all_lt
    shifts_eq := by cases b <;> exact h.shifts_eq
    range_lo := by cases b <;> simp only [e1, Bool.false_eq_true, ↓reduceIte] <;> omega
    range_hi := by
      cases b <;> simp only [e1, Bool.false_eq_true, ↓reduceIte] <;> have := h.range_hi <;> omega
    bc_pos := by cases b <;> exact h.bc_pos
    bc_hi := by cases b <;> exact h.bc_hi
    top_bound := by
      cases b <;> simp only [e1, Bool.false_eq_true, ↓reduceIte] <;> have := h.top_bound <;> omega
    bottom_bound := by
      cases b <;> simp only [e1, Bool.false_eq_true, ↓reduceIte]
      · have hb := h.bottom_bound
        by_cases h0 : e.bytes.length = 0 <;> simp only [h0, ↓reduceIte] at hb ⊢ <;> omega
      · have hb := h.bottom_bound
        by_cases h0 : e.bytes.length = 0 <;> simp only [h0, ↓reduceIte] at hb ⊢ <;> omega }
  have hf : 128 ≤ e1.range * 2 ^ 7 := by
    rw [show (2 ^ 7 : Nat) = 128 by decide]; have := h1.range_lo; omega
  obtain ⟨h2, heq⟩ := vp8ByteShift_eq 7 e1 h1 hf
  refine ⟨h2, ?_⟩
  change (vp8ByteShift 7 e1).toEnc = vp8EncStep e.toEnc prob b
  rw [heq]
  cases b <;> simp [e1, vp8EncStep, Vp8ByteEnc.toEnc, split, Nat.add_assoc]

theorem vp8ByteEncAux_spec (probFn : List Bool → Nat) (hp : ∀ h, probFn h ≤ 255)
    (hist : List Bool) (e : Vp8ByteEnc) (bs : List Bool)
    (h : Vp8ByteEncInv e) (hrlo : 128 ≤ e.range) :
    Vp8ByteEncInv (vp8ByteEncAux probFn hist e bs) ∧
    (vp8ByteEncAux probFn hist e bs).toEnc = vp8EncAux probFn hist e.toEnc bs := by
  induction bs generalizing hist e with
  | nil => exact ⟨h, rfl⟩
  | cons b bs ih =>
    obtain ⟨h1, heq1⟩ := vp8ByteEncStep_spec h hrlo (hp hist) (b := b)
    have hrlo1 : 128 ≤ (vp8ByteEncStep e (probFn hist) b).range := by
      have := congrArg Vp8Enc.range heq1
      change (vp8ByteEncStep e (probFn hist) b).range = _ at this
      rw [this]
      exact (vp8EncStep_inv ⟨hrlo, h.range_hi, h.top_bound⟩ (hp hist)).1.1
    obtain ⟨h2, heq2⟩ := ih (hist ++ [b]) (vp8ByteEncStep e (probFn hist) b) h1 hrlo1
    exact ⟨h2, heq2.trans (by rw [heq1]; rfl)⟩

theorem vp8ByteEnc_spec (probFn : List Bool → Nat) (hp : ∀ h, probFn h ≤ 255) (bs : List Bool) :
    Vp8ByteEncInv (vp8ByteEnc probFn bs) ∧
    (vp8ByteEnc probFn bs).toEnc = vp8Enc probFn bs :=
  vp8ByteEncAux_spec probFn hp [] {} bs
    ⟨rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩ (by decide)

/-- Exact zero-loss flush theorem for RFC 6386 §7.3 `flush_bool_encoder`:
the flushed buffer has length `e.bytes.length + 4`, all bytes `< 256`, and its big-endian integer
value equals `e.toEnc.low * 2 ^ e.bitCount` exactly. -/
theorem vp8ByteEncFlush_spec {e : Vp8ByteEnc} (h : Vp8ByteEncInv e) :
    let out := vp8ByteEncFlush e
    out.length = e.bytes.length + 4 ∧
    out.all (· < 256) = true ∧
    outVal out = e.toEnc.low * 2 ^ e.bitCount ∧
    8 * out.length = e.shifts + e.bitCount + 8 := by
  have hbc_pos := h.bc_pos
  have hbc_le24 : e.bitCount ≤ 24 := by
    have := h.bc_hi; split at this <;> omega
  have hpow32 : 2 ^ (32 - e.bitCount) * 2 ^ e.bitCount = 2 ^ 32 := by
    rw [← Nat.pow_add, show 32 - e.bitCount + e.bitCount = 32 by omega]
  have hres : (vp8ByteEncFlush e).length = e.bytes.length + 4 ∧
      (vp8ByteEncFlush e).all (· < 256) = true ∧
      outVal (vp8ByteEncFlush e) = e.toEnc.low * 2 ^ e.bitCount := by
    unfold vp8ByteEncFlush
    by_cases hc : e.bottom ≥ 2 ^ (32 - e.bitCount)
    · obtain ⟨hne, hno⟩ := vp8ByteEncInv_no_carry_overflow h hc
      obtain ⟨hlen, hok, hoval⟩ := addOne_spec h.all_lt hno
      have hbc8 : e.bitCount ≤ 8 := by have := h.bc_hi; simp only [hne, ↓reduceIte] at this; exact this
      have hb := h.bottom_bound; simp only [hne, ↓reduceIte] at hb
      have hmul_ge : 2 ^ 32 ≤ e.bottom * 2 ^ e.bitCount := by
        rw [← hpow32]; exact Nat.mul_le_mul_right _ hc
      have hmul_lt : e.bottom * 2 ^ e.bitCount < 2 ^ 32 + 2 ^ 32 := by
        have h1 : e.bottom < 2 ^ (32 - e.bitCount) + 2 ^ (16 - e.bitCount) := by omega
        have h2 := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos e.bitCount)
        rw [Nat.add_mul, hpow32, ← Nat.pow_add,
            show 16 - e.bitCount + e.bitCount = 16 by omega] at h2
        have : (2 ^ 16 : Nat) < 2 ^ 32 := by decide
        omega
      have hmod : (e.bottom * 2 ^ e.bitCount) % 2 ^ 32 = e.bottom * 2 ^ e.bitCount - 2 ^ 32 := by
        omega
      simp only [hc, ↓reduceIte]
      refine ⟨by simp [hlen, toBytesBE_length],
        by simp [List.all_append, hok, toBytesBE_all_lt], ?_⟩
      rw [outVal_append, toBytesBE_length, outVal_toBytesBE 4 _ (Nat.mod_lt _ (Nat.two_pow_pos 32)),
          hoval, hmod, show (256 ^ 4 : Nat) = 2 ^ 32 by decide]
      change (outVal e.bytes + 1) * 2 ^ 32 + (e.bottom * 2 ^ e.bitCount - 2 ^ 32) =
        (outVal e.bytes * 2 ^ (32 - e.bitCount) + e.bottom) * 2 ^ e.bitCount
      calc (outVal e.bytes + 1) * 2 ^ 32 + (e.bottom * 2 ^ e.bitCount - 2 ^ 32)
          = outVal e.bytes * 2 ^ 32 + (2 ^ 32 + (e.bottom * 2 ^ e.bitCount - 2 ^ 32)) := by
              rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        _ = outVal e.bytes * 2 ^ 32 + e.bottom * 2 ^ e.bitCount := by
              exact congrArg (outVal e.bytes * 2 ^ 32 + ·) (Nat.add_sub_cancel' hmul_ge)
        _ = (outVal e.bytes * 2 ^ (32 - e.bitCount) + e.bottom) * 2 ^ e.bitCount := by
              rw [Nat.add_mul, Nat.mul_assoc, hpow32]
    · simp only [hc, ↓reduceIte]
      have hmul_lt : e.bottom * 2 ^ e.bitCount < 2 ^ 32 := by
        rw [← hpow32]; exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
      refine ⟨by simp [toBytesBE_length],
        by simp [List.all_append, h.all_lt, toBytesBE_all_lt], ?_⟩
      rw [outVal_append, toBytesBE_length,
          outVal_toBytesBE 4 _ (by rw [Nat.mod_eq_of_lt hmul_lt]; exact hmul_lt),
          Nat.mod_eq_of_lt hmul_lt, show (256 ^ 4 : Nat) = 2 ^ 32 by decide]
      change outVal e.bytes * 2 ^ 32 + e.bottom * 2 ^ e.bitCount =
        (outVal e.bytes * 2 ^ (32 - e.bitCount) + e.bottom) * 2 ^ e.bitCount
      rw [Nat.add_mul, Nat.mul_assoc, hpow32]
  exact ⟨hres.1, hres.2.1, hres.2.2, by have := h.shifts_eq; rw [hres.1]; omega⟩

/-! ## Part 3: VP8 Decoder Model and Round-Trip Theorem (RFC 6386 §7.3 & §20.2) -/

/-- Exact state of RFC 6386 §7.3 / §20.2 `bool_decoder` (with zero-padding past end of `data`). -/
structure Vp8Dec where
  value : Nat
  range : Nat
  bitCount : Nat
  pos : Nat
  shifts : Nat
deriving Repr, DecidableEq

/-- Initialize the VP8 boolean decoder on `data` (zero-padded past `data.length`). -/
def vp8DecInit (data : List Nat) : Vp8Dec :=
  { value := byteAt data 0 * 256 + byteAt data 1
    range := 255
    bitCount := 0
    pos := 2
    shifts := 0 }

/-- One renormalization iteration of RFC 6386 §7.3 `read_bool` / §20.2 `bool_get`. -/
def vp8DecShiftOnce (data : List Nat) (d : Vp8Dec) : Vp8Dec :=
  let v1 := d.value * 2
  let r1 := d.range * 2
  let bc1 := d.bitCount + 1
  if bc1 = 8 then
    { value := v1 ||| byteAt data d.pos
      range := r1
      bitCount := 0
      pos := d.pos + 1
      shifts := d.shifts + 1 }
  else
    { value := v1
      range := r1
      bitCount := bc1
      pos := d.pos
      shifts := d.shifts + 1 }

def vp8DecShift (data : List Nat) : Nat → Vp8Dec → Vp8Dec
  | 0, d => d
  | fuel + 1, d => if d.range < 128 then vp8DecShift data fuel (vp8DecShiftOnce data d) else d

/-- One decode step matching RFC 6386 §7.3 `read_bool` and §20.2 `bool_get` verbatim. -/
def vp8DecStep (data : List Nat) (d : Vp8Dec) (prob : Nat) : Bool × Vp8Dec :=
  let split := vp8Split d.range prob
  let bigSplit := split * 256
  if d.value ≥ bigSplit then
    (true, vp8DecShift data 7 { d with range := d.range - split, value := d.value - bigSplit })
  else
    (false, vp8DecShift data 7 { d with range := split })

def vp8DecAux (data : List Nat) (probFn : List Bool → Nat) (hist : List Bool) (d : Vp8Dec) :
    Nat → List Bool × Vp8Dec
  | 0 => ([], d)
  | n + 1 =>
    let (b, d') := vp8DecStep data d (probFn hist)
    let (bs, d'') := vp8DecAux data probFn (hist ++ [b]) d' n
    (b :: bs, d'')

def vp8Decode (data : List Nat) (probFn : List Bool → Nat) (n : Nat) : List Bool :=
  (vp8DecAux data probFn [] (vp8DecInit data) n).1

private theorem or_eq_add_of_dvd {a b : Nat} (hb : b < 256) (hdvd : 256 ∣ a) :
    a ||| b = a + b := by
  have h1 : a = (a / 256) <<< 8 := by
    rw [Nat.shiftLeft_eq, show (2 ^ 8 : Nat) = 256 by decide]
    obtain ⟨k, rfl⟩ := hdvd; omega
  rw [h1]
  exact (Nat.shiftLeft_add_eq_or_of_lt (i := 8) (by change b < 256; exact hb) (a / 256)).symm

private structure Vp8Lock (data : List Nat) (d : Vp8Dec) (e : Vp8Enc) (M : Nat) : Prop where
  data_ok : data.all (· < 256) = true
  range_eq : d.range = e.range
  shifts_eq : d.shifts = e.shifts
  bc_lt : d.bitCount < 8
  pos_eq : d.pos = 2 + d.shifts / 8
  bc_eq : d.bitCount = d.shifts % 8
  val_dvd : 2 ^ d.bitCount ∣ d.value
  val_eq : e.low * 256 + d.value = readBits data 0 (8 * d.pos) * 2 ^ d.bitCount
  val_lt : d.value < d.range * 256
  target_lo : e.low * 2 ^ (8 * M - (e.shifts + 8)) ≤ readBits data 0 (8 * M)
  target_hi : readBits data 0 (8 * M) < (e.low + e.range) * 2 ^ (8 * M - (e.shifts + 8))
  fits_M : e.shifts + 16 ≤ 8 * M

private theorem vp8Lock_shiftOnce {data : List Nat} {d : Vp8Dec} {e : Vp8Enc} {M : Nat}
    (h : Vp8Lock data d e M) (hfit : e.shifts + 1 + 16 ≤ 8 * M) :
    Vp8Lock data (vp8DecShiftOnce data d)
      { low := e.low * 2, range := e.range * 2, shifts := e.shifts + 1 } M := by
  have hbyte_lt := byteAt_lt_256 h.data_ok d.pos
  have hlo_next : (e.low * 2) * 2 ^ (8 * M - (e.shifts + 1 + 8)) ≤ readBits data 0 (8 * M) := by
    have hlo := h.target_lo
    rw [show 8 * M - (e.shifts + 8) = (8 * M - (e.shifts + 1 + 8)) + 1 by omega,
        mul_pow_succ_2] at hlo
    exact hlo
  have hhi_next : readBits data 0 (8 * M) <
      (e.low * 2 + e.range * 2) * 2 ^ (8 * M - (e.shifts + 1 + 8)) := by
    have hhi := h.target_hi
    rw [show 8 * M - (e.shifts + 8) = (8 * M - (e.shifts + 1 + 8)) + 1 by omega,
        mul_pow_succ_2, Nat.add_mul] at hhi
    exact hhi
  unfold vp8DecShiftOnce
  dsimp only
  by_cases hbc : d.bitCount + 1 = 8
  · have hbc7 : d.bitCount = 7 := by omega
    simp only [hbc, ↓reduceIte]
    have hdvd256 : 256 ∣ d.value * 2 := by
      have := h.val_dvd; rw [hbc7] at this; obtain ⟨k, hk⟩ := this; exact ⟨k, by omega⟩
    have hor : (d.value * 2) ||| byteAt data d.pos = d.value * 2 + byteAt data d.pos :=
      or_eq_add_of_dvd hbyte_lt hdvd256
    have hbc_lt : d.bitCount < 8 := h.bc_lt
    have hpos_eq : d.pos = 2 + d.shifts / 8 := h.pos_eq
    have hbc_eq : d.bitCount = d.shifts % 8 := h.bc_eq
    refine {
      data_ok := h.data_ok
      range_eq := by change d.range * 2 = e.range * 2; rw [h.range_eq]
      shifts_eq := by change d.shifts + 1 = e.shifts + 1; rw [h.shifts_eq]
      bc_lt := by change 0 < 8; decide
      pos_eq := by change d.pos + 1 = 2 + (d.shifts + 1) / 8; omega
      bc_eq := by change 0 = (d.shifts + 1) % 8; omega
      val_dvd := by change 2 ^ 0 ∣ _; simp
      val_eq := by
        have hpos_add : 8 * (d.pos + 1) = 8 * d.pos + 8 := by omega
        change (e.low * 2) * 256 + ((d.value * 2) ||| byteAt data d.pos) =
          readBits data 0 (8 * (d.pos + 1)) * 2 ^ 0
        rw [hor, hpos_add, readBits_add, Nat.zero_add,
            readBits_byte (byteAt data d.pos) hbyte_lt data d.pos rfl, Nat.pow_zero, Nat.mul_one]
        have hv := h.val_eq; rw [hbc7, show (2 ^ 7 : Nat) = 128 by decide] at hv
        have h2 : (e.low * 2) * 256 + d.value * 2 = (e.low * 256 + d.value) * 2 := by
          rw [Nat.add_mul, Nat.mul_right_comm]
        rw [← Nat.add_assoc, h2, hv, Nat.mul_assoc, show (128 * 2 : Nat) = 256 by decide]
      val_lt := by
        change ((d.value * 2) ||| byteAt data d.pos) < (d.range * 2) * 256
        rw [hor]; have := h.val_lt; omega
      target_lo := hlo_next
      target_hi := hhi_next
      fits_M := hfit }
  · simp only [hbc, ↓reduceIte]
    have hbc_lt : d.bitCount < 8 := h.bc_lt
    have hpos_eq : d.pos = 2 + d.shifts / 8 := h.pos_eq
    have hbc_eq : d.bitCount = d.shifts % 8 := h.bc_eq
    refine {
      data_ok := h.data_ok
      range_eq := by change d.range * 2 = e.range * 2; rw [h.range_eq]
      shifts_eq := by change d.shifts + 1 = e.shifts + 1; rw [h.shifts_eq]
      bc_lt := by change d.bitCount + 1 < 8; omega
      pos_eq := by change d.pos = 2 + (d.shifts + 1) / 8; omega
      bc_eq := by change d.bitCount + 1 = (d.shifts + 1) % 8; omega
      val_dvd := by
        change 2 ^ (d.bitCount + 1) ∣ d.value * 2
        obtain ⟨k, hk⟩ := h.val_dvd; exact ⟨k, by rw [Nat.pow_succ, hk, Nat.mul_right_comm]⟩
      val_eq := by
        have hv := h.val_eq
        change (e.low * 2) * 256 + d.value * 2 = readBits data 0 (8 * d.pos) * 2 ^ (d.bitCount + 1)
        rw [Nat.pow_succ, ← Nat.mul_assoc, ← hv, Nat.add_mul, Nat.mul_right_comm]
      val_lt := by change d.value * 2 < (d.range * 2) * 256; have := h.val_lt; omega
      target_lo := hlo_next
      target_hi := hhi_next
      fits_M := hfit }

private theorem vp8Lock_shift {data : List Nat} (fuel : Nat) {d : Vp8Dec} {e : Vp8Enc} {M : Nat}
    (h : Vp8Lock data d e M) (hf : 128 ≤ d.range * 2 ^ fuel)
    (hfit : e.shifts + vp8RenormCount fuel d.range + 16 ≤ 8 * M) :
    let k := vp8RenormCount fuel d.range
    Vp8Lock data (vp8DecShift data fuel d)
      { low := e.low * 2 ^ k, range := e.range * 2 ^ k, shifts := e.shifts + k } M := by
  induction fuel generalizing d e with
  | zero => simp [vp8DecShift, vp8RenormCount, h]
  | succ f ih =>
    simp only [vp8DecShift, vp8RenormCount] at hfit ⊢
    by_cases hlt : d.range < 128
    · simp only [hlt, ↓reduceIte] at hfit ⊢
      have h1 := vp8Lock_shiftOnce h (by omega)
      have hr1 : (vp8DecShiftOnce data d).range = d.range * 2 := by
        unfold vp8DecShiftOnce; dsimp only; split <;> rfl
      have hf' : 128 ≤ (vp8DecShiftOnce data d).range * 2 ^ f := by
        rw [hr1, ← mul_pow_succ_2]; exact hf
      have h2 := ih h1 hf'
        (by change e.shifts + 1 + vp8RenormCount f (vp8DecShiftOnce data d).range + 16 ≤ 8 * M
            rw [hr1]; omega)
      have heq_l : e.low * 2 * 2 ^ vp8RenormCount f (d.range * 2) =
          e.low * 2 ^ (1 + vp8RenormCount f (d.range * 2)) := by
        rw [Nat.add_comm 1, mul_pow_succ_2]
      have heq_r : e.range * 2 * 2 ^ vp8RenormCount f (d.range * 2) =
          e.range * 2 ^ (1 + vp8RenormCount f (d.range * 2)) := by
        rw [Nat.add_comm 1, mul_pow_succ_2]
      have heq_s : e.shifts + 1 + vp8RenormCount f (d.range * 2) =
          e.shifts + (1 + vp8RenormCount f (d.range * 2)) := by omega
      simpa only [hr1, heq_l, heq_r, heq_s] using h2
    · simp only [hlt, ↓reduceIte] at hfit ⊢
      simpa using h

private theorem vp8DecStep_eq {data : List Nat} {d : Vp8Dec} {e : Vp8Enc} {M prob : Nat} {b : Bool}
    (h : Vp8Lock data d e M) (hrlo : 128 ≤ e.range) (hrhi : e.range ≤ 255) (hp : prob ≤ 255)
    (htlo : (vp8EncStep e prob b).low * 2 ^ (8 * M - ((vp8EncStep e prob b).shifts + 8)) ≤
      readBits data 0 (8 * M))
    (hthi : readBits data 0 (8 * M) <
      ((vp8EncStep e prob b).low + (vp8EncStep e prob b).range) *
        2 ^ (8 * M - ((vp8EncStep e prob b).shifts + 8)))
    (hfit : (vp8EncStep e prob b).shifts + 16 ≤ 8 * M) :
    (vp8DecStep data d prob).1 = b ∧
    Vp8Lock data (vp8DecStep data d prob).2 (vp8EncStep e prob b) M := by
  obtain ⟨hslo, hshi⟩ := vp8Split_bounds hrlo hrhi hp
  let split := vp8Split e.range prob
  have hpos_shifts : 8 * d.pos + d.bitCount = d.shifts + 16 := by
    have := h.pos_eq; have := h.bc_eq; omega
  have hread_prefix :
      readBits data 0 (8 * d.pos) * 2 ^ d.bitCount + readBits data (8 * d.pos) d.bitCount =
        readBits data 0 (d.shifts + 16) := by
    have h1 := (readBits_add data 0 (8 * d.pos) d.bitCount).symm
    rwa [Nat.zero_add, hpos_shifts] at h1
  have hp_lt : readBits data (8 * d.pos) d.bitCount < 2 ^ d.bitCount := readBits_lt _ _ _
  have htarget_div : readBits data 0 (8 * M) / 2 ^ (8 * M - (e.shifts + 16)) =
      readBits data 0 (e.shifts + 16) := div_prefix_eq h.fits_M
  have hdec_iff : d.value ≥ split * 256 ↔
      (e.low + split) * 2 ^ (8 * M - (e.shifts + 8)) ≤ readBits data 0 (8 * M) := by
    have hpow : 2 ^ (8 * M - (e.shifts + 8)) = 256 * 2 ^ (8 * M - (e.shifts + 16)) := by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_add]; congr 1; have := h.fits_M; omega
    have hdiv_iff : (e.low + split) * 2 ^ (8 * M - (e.shifts + 8)) ≤ readBits data 0 (8 * M) ↔
        (e.low + split) * 256 ≤ readBits data 0 (e.shifts + 16) := by
      rw [hpow, ← Nat.mul_assoc, ← htarget_div]
      exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).symm
    rw [hdiv_iff, ← h.shifts_eq, ← hread_prefix, ← h.val_eq]
    have hval_div : d.value / 256 = (d.value + readBits data (8 * d.pos) d.bitCount) / 256 := by
      obtain ⟨q, hq⟩ := h.val_dvd
      have h2bc_dvd : 2 ^ d.bitCount ∣ 256 := by
        rw [show (256 : Nat) = 2 ^ 8 by decide]
        exact Nat.pow_dvd_pow 2 (by have := h.bc_lt; omega)
      obtain ⟨m, hm⟩ := h2bc_dvd
      have hm_pos : 0 < m :=
        Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.mul_zero] at hm; exact by omega)
      have hq_mod : q = m * (q / m) + q % m := (Nat.div_add_mod q m).symm
      have hq_rem : q % m < m := Nat.mod_lt q hm_pos
      have hv_eq : d.value = 256 * (q / m) + 2 ^ d.bitCount * (q % m) := by
        calc d.value = 2 ^ d.bitCount * (m * (q / m) + q % m) := by rw [hq, ← hq_mod]
          _ = 2 ^ d.bitCount * m * (q / m) + 2 ^ d.bitCount * (q % m) := by
                rw [Nat.mul_add, ← Nat.mul_assoc]
          _ = 256 * (q / m) + 2 ^ d.bitCount * (q % m) := by rw [← hm]
      have hrem_lt1 : 2 ^ d.bitCount * (q % m) < 256 := by
        rw [hm]; exact Nat.mul_lt_mul_of_pos_left hq_rem (Nat.two_pow_pos _)
      have hrem_lt2 : 2 ^ d.bitCount * (q % m) + readBits data (8 * d.pos) d.bitCount < 256 := by
        have h1 : 2 ^ d.bitCount * (q % m) + readBits data (8 * d.pos) d.bitCount <
            2 ^ d.bitCount * (q % m + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        have h2 : 2 ^ d.bitCount * (q % m + 1) ≤ 2 ^ d.bitCount * m :=
          Nat.mul_le_mul_left _ hq_rem
        omega
      rw [hv_eq, Nat.add_assoc, Nat.mul_add_div (by decide), Nat.mul_add_div (by decide),
          Nat.div_eq_of_lt hrem_lt1, Nat.div_eq_of_lt hrem_lt2]
    omega
  have hstep_b : (e.low + split) * 2 ^ (8 * M - (e.shifts + 8)) ≤ readBits data 0 (8 * M) ↔
      b = true := by
    let k := vp8RenormCount 7 (if b then e.range - split else split)
    have hpow_k : 2 ^ (8 * M - (e.shifts + 8)) = 2 ^ k * 2 ^ (8 * M - (e.shifts + k + 8)) := by
      rw [← Nat.pow_add]; congr 1
      have hsh : (vp8EncStep e prob b).shifts = e.shifts + k := by cases b <;> rfl
      rw [hsh] at hfit; omega
    cases b with
    | false =>
      simp only [Bool.false_eq_true, iff_false, Nat.not_le]
      have hhi' : readBits data 0 (8 * M) <
          (e.low + split) * 2 ^ k * 2 ^ (8 * M - (e.shifts + k + 8)) := by
        simpa [vp8EncStep, split, k, Nat.add_mul] using hthi
      rwa [Nat.mul_assoc, ← hpow_k] at hhi'
    | true =>
      simp only [iff_true]
      have hlo' : (e.low + split) * 2 ^ k * 2 ^ (8 * M - (e.shifts + k + 8)) ≤
          readBits data 0 (8 * M) := by
        simpa [vp8EncStep, split, k] using htlo
      rwa [Nat.mul_assoc, ← hpow_k] at hlo'
  have hcond : (d.value ≥ split * 256) ↔ b = true := hdec_iff.trans hstep_b
  cases b with
  | false =>
    have hnot : ¬ d.value ≥ vp8Split d.range prob * 256 := by
      rw [h.range_eq]; exact mt hcond.mp (by decide)
    have hnot_s : ¬ d.value ≥ split * 256 := by rwa [h.range_eq] at hnot
    simp only [vp8DecStep, hnot, ↓reduceIte, true_and]
    have hhi_s : readBits data 0 (8 * M) < (e.low + split) * 2 ^ (8 * M - (e.shifts + 8)) :=
      Nat.lt_of_not_ge (fun hge => hnot_s (hdec_iff.mpr hge))
    have hlock1 : Vp8Lock data { d with range := split } { e with range := split } M :=
      { data_ok := h.data_ok
        range_eq := rfl
        shifts_eq := h.shifts_eq
        bc_lt := h.bc_lt
        pos_eq := h.pos_eq
        bc_eq := h.bc_eq
        val_dvd := h.val_dvd
        val_eq := h.val_eq
        val_lt := by change d.value < split * 256; omega
        target_lo := h.target_lo
        target_hi := hhi_s
        fits_M := h.fits_M }
    have hlock1' : Vp8Lock data { d with range := vp8Split d.range prob }
        { e with range := split } M := by
      have : vp8Split d.range prob = split := by rw [h.range_eq]
      rwa [this]
    have hf' : 128 ≤ vp8Split d.range prob * 2 ^ 7 := by
      rw [h.range_eq, show (2 ^ 7 : Nat) = 128 by decide]; omega
    have hfit' : e.shifts + vp8RenormCount 7 (vp8Split d.range prob) + 16 ≤ 8 * M := by
      rw [h.range_eq]; exact hfit
    simpa [vp8EncStep, split, h.range_eq] using vp8Lock_shift 7 hlock1' hf' hfit'
  | true =>
    have hyes : d.value ≥ vp8Split d.range prob * 256 := by rw [h.range_eq]; exact hcond.mpr rfl
    have hyes_s : d.value ≥ split * 256 := by rwa [h.range_eq] at hyes
    simp only [vp8DecStep, hyes, ↓reduceIte, true_and]
    have hbc_dvd256 : 2 ^ d.bitCount ∣ split * 256 :=
      Nat.dvd_trans
        (by rw [show (256 : Nat) = 2 ^ 8 by decide]
            exact Nat.pow_dvd_pow 2 (by have := h.bc_lt; omega))
        (Nat.dvd_mul_left _ _)
    have hlo_s : (e.low + split) * 2 ^ (8 * M - (e.shifts + 8)) ≤ readBits data 0 (8 * M) :=
      hdec_iff.mp hyes_s
    have hlock1 : Vp8Lock data { d with range := d.range - split, value := d.value - split * 256 }
        { e with low := e.low + split, range := e.range - split } M :=
      { data_ok := h.data_ok
        range_eq := by rw [h.range_eq]
        shifts_eq := h.shifts_eq
        bc_lt := h.bc_lt
        pos_eq := h.pos_eq
        bc_eq := h.bc_eq
        val_dvd := Nat.dvd_sub h.val_dvd hbc_dvd256
        val_eq := by
          have hv := h.val_eq
          change (e.low + split) * 256 + (d.value - split * 256) =
            readBits data 0 (8 * d.pos) * 2 ^ d.bitCount
          rw [Nat.add_mul, Nat.add_assoc, Nat.add_sub_cancel' hyes_s, hv]
        val_lt := by
          have hvlt := h.val_lt
          change d.value - split * 256 < (d.range - split) * 256
          rw [Nat.sub_mul]; omega
        target_lo := hlo_s
        target_hi := by
          have := h.target_hi
          rwa [show e.low + split + (e.range - split) = e.low + e.range by omega]
        fits_M := h.fits_M }
    have hf : 128 ≤ (d.range - split) * 2 ^ 7 := by
      rw [h.range_eq, show (2 ^ 7 : Nat) = 128 by decide]; omega
    have hfit' : e.shifts + vp8RenormCount 7 (d.range - split) + 16 ≤ 8 * M := by
      rw [h.range_eq]; exact hfit
    simpa [vp8EncStep, split, h.range_eq] using vp8Lock_shift 7 hlock1 hf hfit'

private theorem vp8DecAux_lock {data : List Nat} (probFn : List Bool → Nat) (hp : ∀ h, probFn h ≤ 255)
    (M : Nat) (hist : List Bool) (d : Vp8Dec) (e : Vp8Enc) (bs : List Bool)
    (hlock : Vp8Lock data d e M) (hinv : Vp8EncInv 255 e)
    (hfinal_lo : (vp8EncAux probFn hist e bs).low *
        2 ^ (8 * M - ((vp8EncAux probFn hist e bs).shifts + 8)) ≤ readBits data 0 (8 * M))
    (hfinal_hi : readBits data 0 (8 * M) <
        ((vp8EncAux probFn hist e bs).low + (vp8EncAux probFn hist e bs).range) *
          2 ^ (8 * M - ((vp8EncAux probFn hist e bs).shifts + 8)))
    (hfinal_fit : (vp8EncAux probFn hist e bs).shifts + 16 ≤ 8 * M) :
    (vp8DecAux data probFn hist d bs.length).1 = bs := by
  induction bs generalizing hist d e with
  | nil => rfl
  | cons b bs ih =>
    have hs := vp8EncStep_inv hinv (hp hist) (b := b)
    have htail := vp8EncAux_inv probFn hp (hist ++ [b]) (vp8EncStep e (probFn hist) b) bs hs.1
    have h1_sh : (vp8EncStep e (probFn hist) b).shifts ≤
        (vp8EncAux probFn (hist ++ [b]) (vp8EncStep e (probFn hist) b) bs).shifts := htail.2.1
    let e1 := vp8EncStep e (probFn hist) b
    let ef := vp8EncAux probFn (hist ++ [b]) e1 bs
    have hpow : 2 ^ (8 * M - (e1.shifts + 8)) =
        2 ^ (ef.shifts - e1.shifts) * 2 ^ (8 * M - (ef.shifts + 8)) := by
      rw [← Nat.pow_add]; congr 1
      have hf' : ef.shifts + 16 ≤ 8 * M := hfinal_fit
      have hs' : e1.shifts ≤ ef.shifts := h1_sh
      omega
    have h1_lo : e1.low * 2 ^ (8 * M - (e1.shifts + 8)) ≤ readBits data 0 (8 * M) := by
      rw [hpow, ← Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right _ htail.2.2.1) hfinal_lo
    have h1_hi : readBits data 0 (8 * M) < (e1.low + e1.range) * 2 ^ (8 * M - (e1.shifts + 8)) := by
      rw [hpow, ← Nat.mul_assoc]
      exact Nat.lt_of_lt_of_le hfinal_hi (Nat.mul_le_mul_right _ htail.2.2.2)
    have h1_fit : e1.shifts + 16 ≤ 8 * M := by
      have hf' : ef.shifts + 16 ≤ 8 * M := hfinal_fit
      have hs' : e1.shifts ≤ ef.shifts := h1_sh
      omega
    obtain ⟨hb, hlock1⟩ := vp8DecStep_eq hlock hinv.1 hinv.2.1 (hp hist) h1_lo h1_hi h1_fit
    simp only [List.length_cons, vp8DecAux, hb]
    rw [ih (hist ++ [b]) (vp8DecStep data d (probFn hist)).2 e1 hlock1 hs.1
        hfinal_lo hfinal_hi hfinal_fit]

private theorem vp8ByteEncFlush_byte0_lt_255 (probFn : List Bool → Nat) (hp : ∀ h, probFn h ≤ 255)
    (bs : List Bool) :
    let be := vp8ByteEnc probFn bs
    let out := vp8ByteEncFlush be
    out.length = be.bytes.length + 4 ∧
    out.all (· < 256) = true ∧
    outVal out = be.toEnc.low * 2 ^ be.bitCount ∧
    byteAt out 0 < 255 ∧
    vp8Decode out probFn bs.length = bs := by
  obtain ⟨hinv, hproj⟩ := vp8ByteEnc_spec probFn hp bs
  obtain ⟨hlen, hok, hval, hbits⟩ := vp8ByteEncFlush_spec hinv
  let be := vp8ByteEnc probFn bs
  let out := vp8ByteEncFlush be
  let ef := vp8Enc probFn bs
  have he_inv : Vp8EncInv 255 ef := (vp8EncAux_inv probFn hp [] {} bs
    ⟨by decide, by decide, by decide⟩).1
  have hsh_eq : ef.shifts = be.shifts := by
    have hp' : be.toEnc = ef := hproj
    rw [← hp']; rfl
  let M := out.length + 1
  have hM_bits : 8 * M = ef.shifts + be.bitCount + 16 := by
    have hlen' : 8 * out.length = be.shifts + be.bitCount + 8 := hbits
    rw [hsh_eq]
    change 8 * (out.length + 1) = _
    omega
  have hread_M : readBits out 0 (8 * M) = ef.low * 2 ^ (8 * M - (ef.shifts + 8)) := by
    have hpad := readBits_add out 0 (8 * out.length) 8
    rw [show 8 * M = 8 * out.length + 8 by change 8 * (out.length + 1) = _; omega,
        hpad, Nat.zero_add,
        readBits_past_end out (8 * out.length) 8 (Nat.le_refl _), Nat.add_zero,
        readBits_bytes out hok]
    have hmap : (List.range out.length).map (byteAt out) = out := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, byteAt]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
    rw [hmap, hval, hproj]
    have hdiff : 8 * out.length + 8 - (ef.shifts + 8) = be.bitCount + 8 := by
      have : 8 * M = 8 * out.length + 8 := by change 8 * (out.length + 1) = _; omega
      omega
    rw [hdiff, Nat.pow_add, show (2 ^ 8 : Nat) = 256 by decide, Nat.mul_assoc]
  have hhi_ef : readBits out 0 (8 * M) < 255 * 2 ^ (8 * M - 8) := by
    rw [hread_M]
    have h1 : (1 : Nat) ≤ ef.range := by have := he_inv.1; omega
    have h2 : ef.low + ef.range ≤ 255 * 2 ^ ef.shifts := he_inv.2.2
    have hlt_low : ef.low < 255 * 2 ^ ef.shifts := by omega
    have h3 := Nat.mul_lt_mul_of_pos_right hlt_low (Nat.two_pow_pos (8 * M - (ef.shifts + 8)))
    have hpos_bc : 1 ≤ be.bitCount := hinv.bc_pos
    have hsub_eq : ef.shifts + (8 * M - (ef.shifts + 8)) = 8 * M - 8 := by omega
    rwa [Nat.mul_assoc, ← Nat.pow_add, hsub_eq] at h3
  have hbyte0_lt : byteAt out 0 < 255 := by
    have hb0 : readBits out 0 8 = byteAt out 0 := by
      have h := readBits_bytes out hok 1
      simpa [List.range_succ, outVal] using h
    have hdiv : readBits out 0 (8 * M) / 2 ^ (8 * M - 8) = byteAt out 0 := by
      rw [← hb0]; exact div_prefix_eq (by omega)
    have hlt := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (8 * M - 8))).mpr hhi_ef
    rwa [hdiv] at hlt
  have hlock0 : Vp8Lock out (vp8DecInit out) {} M := by
    have hinit_read : readBits out 0 16 = byteAt out 0 * 256 + byteAt out 1 := by
      have h := readBits_bytes out hok 2
      simpa [List.range_succ, outVal] using h
    refine {
      data_ok := hok
      range_eq := rfl
      shifts_eq := rfl
      bc_lt := by change 0 < 8; decide
      pos_eq := by change 2 = 2 + 0 / 8; decide
      bc_eq := rfl
      val_dvd := by simp [vp8DecInit]
      val_eq := by simp [vp8DecInit, hinit_read]
      val_lt := by
        change byteAt out 0 * 256 + byteAt out 1 < 255 * 256
        have hb0 : byteAt out 0 < 255 := hbyte0_lt
        have hb1 : byteAt out 1 < 256 := byteAt_lt_256 hok 1
        omega
      target_lo := by change 0 * _ ≤ _; simp
      target_hi := by
        change readBits out 0 (8 * M) < (0 + 255) * 2 ^ (8 * M - (0 + 8))
        simpa using hhi_ef
      fits_M := by change 0 + 16 ≤ 8 * M; omega }
  have hlo_f : ef.low * 2 ^ (8 * M - (ef.shifts + 8)) ≤ readBits out 0 (8 * M) :=
    Nat.le_of_eq hread_M.symm
  have hhi_f : readBits out 0 (8 * M) < (ef.low + ef.range) * 2 ^ (8 * M - (ef.shifts + 8)) := by
    rw [hread_M]
    have hpos_r : 0 < ef.range := by have := he_inv.1; omega
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
  have hbc1 : 1 ≤ be.bitCount := hinv.bc_pos
  have hfit_f : ef.shifts + 16 ≤ 8 * M := by omega
  exact ⟨hlen, hok, hval, hbyte0_lt,
    vp8DecAux_lock probFn hp M [] _ {} bs hlock0 ⟨by decide, by decide, by decide⟩ hlo_f hhi_f hfit_f⟩

/-- **VP8 Boolean Decoder Inverse (RFC 6386 §7.3 & §20.2)**:
For every adaptive probability function `probFn : List Bool → Nat` bounded by `255` and every
boolean sequence `bs`, the byte-level `uint32` carry-propagating encoder (`vp8ByteEnc` +
`vp8ByteEncFlush`) produces a valid byte stream `out` whose zero-padded decoding via `vp8Decode`
recovers `bs` exactly. -/
theorem vp8_bool_decoder_inverse (probFn : List Bool → Nat) (hp : ∀ h, probFn h ≤ 255)
    (bs : List Bool) :
    let be := vp8ByteEnc probFn bs
    let out := vp8ByteEncFlush be
    out.all (· < 256) = true ∧
    outVal out = be.toEnc.low * 2 ^ be.bitCount ∧
    vp8Decode out probFn bs.length = bs := by
  obtain ⟨_, hok, hval, _, hdec⟩ := vp8ByteEncFlush_byte0_lt_255 probFn hp bs
  exact ⟨hok, hval, hdec⟩

/-- Direct arithmetic agreement with `Codecs.C.Vp8.bool_get` (RFC 6386 §20.2):
`split = 1 + (((range - 1) * probability) >>> 8)` and `SPLIT = split <<< 8`. -/
theorem vp8_bool_get_split_eq (range prob : Nat) (hr_lo : 128 ≤ range) (hr_hi : range ≤ 255)
    (hp : prob ≤ 255) :
    (1 + (((range.toUInt32 - 1) * prob.toUInt32) >>> (8 : UInt32))).toNat = vp8Split range prob ∧
    ((1 + (((range.toUInt32 - 1) * prob.toUInt32) >>> (8 : UInt32))) <<< (8 : UInt32)).toNat =
      vp8Split range prob * 256 := by
  have hsplit : vp8Split range prob < 256 := by
    have := (vp8Split_bounds hr_lo hr_hi hp).2; omega
  have hmul : (range - 1) * prob < 2 ^ 32 := by
    have : (range - 1) * prob ≤ 254 * 255 := Nat.mul_le_mul (by omega) hp
    omega
  have hs1 : (1 + (((range.toUInt32 - 1) * prob.toUInt32) >>> (8 : UInt32))).toNat =
      vp8Split range prob := by
    unfold vp8Split
    have hr_u : range.toUInt32.toNat = range := by
      simp [UInt32.toNat_ofNat', show range < 4294967296 by omega]
    have hsub : (range.toUInt32 - (1 : UInt32)).toNat = range - 1 := by
      rw [UInt32.toNat_sub_of_le range.toUInt32 1 (by
        rw [UInt32.le_iff_toNat_le, hr_u]; change 1 ≤ range; omega), hr_u]
      rfl
    have hp_u : prob.toUInt32.toNat = prob := by
      simp [UInt32.toNat_ofNat', show prob < 4294967296 by omega]
    have hm : ((range.toUInt32 - 1) * prob.toUInt32).toNat = (range - 1) * prob := by
      rw [UInt32.toNat_mul, hsub, hp_u, Nat.mod_eq_of_lt hmul]
    have hsr : (((range.toUInt32 - 1) * prob.toUInt32) >>> (8 : UInt32)).toNat =
        (range - 1) * prob / 256 := by
      rw [UInt32.toNat_shiftRight, hm]
      simp [Nat.shiftRight_eq_div_pow]
    rw [UInt32.toNat_add, hsr]
    have h1 : (1 : UInt32).toNat = 1 := rfl
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hs1, ?_⟩
  rw [UInt32.toNat_shiftLeft, hs1]
  change (vp8Split range prob <<< (8 % 32)) % 4294967296 = vp8Split range prob * 256
  rw [show (8 % 32 : Nat) = 8 by decide, Nat.shiftLeft_eq,
      show (2 ^ 8 : Nat) = 256 by decide, Nat.mod_eq_of_lt (by omega)]

/-! ## Part 4: Direct Refinement Link to `Codecs.C.Vp8.init_bool_decoder` and `bool_get` -/

open Codecs.C

/-! ### ByteArray and 32-bit memory primitives (self-contained) -/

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

private theorem place_add_eq {a : UInt32} {k : Nat}
    (ha_lo : first.toNat ≤ a.toNat) (ha_hi : a.toNat + k < 2 ^ 32) :
    place (a + UInt32.ofNat k) = place a + k := by
  unfold place
  have hfn : first.toNat = 0x10000 := rfl
  rw [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_sub]
  change (2 ^ 32 - 0x10000 + (a.toNat + k % 2 ^ 32) % 2 ^ 32) % 2 ^ 32 =
    (2 ^ 32 - 0x10000 + a.toNat) % 2 ^ 32 + k
  omega

private theorem u32_of_bytes {a : UInt32} {m : ByteArray}
    (hsz : place a + 3 < m.size)
    (v : UInt32)
    (h0 : m[place a]'(by omega) = v.toUInt8)
    (h1 : m[place a + 1]'(by omega) = (v >>> 8).toUInt8)
    (h2 : m[place a + 2]'(by omega) = (v >>> 16).toUInt8)
    (h3 : m[place a + 3]'hsz = (v >>> 24).toUInt8) :
    u32 a m = .ok v m := by
  unfold u32
  rw [dite_eq_left hsz, h0, h1, h2, h3]
  have hval :
      v.toUInt8.toUInt32 ||| (v >>> 8).toUInt8.toUInt32 <<< 8 |||
      (v >>> 16).toUInt8.toUInt32 <<< 16 ||| (v >>> 24).toUInt8.toUInt32 <<< 24 = v := by
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
      UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    have h8 : (8 : UInt32).toNat % 32 = 8 := rfl
    have h16 : (16 : UInt32).toNat % 32 = 16 := rfl
    have h24 : (24 : UInt32).toNat % 32 = 24 := rfl
    rw [h8, h16, h24]
    have hlt : v.toNat < 2 ^ 32 := UInt32.toNat_lt v
    let b0 := v.toNat % 256
    let b1 := (v.toNat / 256) % 256
    let b2 := (v.toNat / 65536) % 256
    let b3 := (v.toNat / 16777216) % 256
    change (b0 ||| b1 * 256 % 4294967296 ||| b2 * 65536 % 4294967296 |||
        b3 * 16777216 % 4294967296) = v.toNat
    have hb0 : b0 < 256 := Nat.mod_lt _ (by decide)
    have hb1 : b1 < 256 := Nat.mod_lt _ (by decide)
    have hb2 : b2 < 256 := Nat.mod_lt _ (by decide)
    have hb3 : b3 < 256 := Nat.mod_lt _ (by decide)
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have h1_or : b0 ||| b1 * 256 = b1 * 256 + b0 := by
      rw [Nat.or_comm]; exact or_eq_add_of_dvd hb0 ⟨b1, by omega⟩
    have h2_or : (b1 * 256 + b0) ||| b2 * 65536 = b2 * 65536 + (b1 * 256 + b0) := by
      rw [Nat.or_comm]
      have hdvd : 256 ∣ b2 * 65536 := ⟨b2 * 256, by omega⟩
      have heq : b2 * 65536 = (b2 * 256) <<< 8 := by
        rw [Nat.shiftLeft_eq, show (2 ^ 8 : Nat) = 256 by decide]; omega
      have h16_eq : b2 * 65536 = b2 <<< 16 := by
        rw [Nat.shiftLeft_eq, show (2 ^ 16 : Nat) = 65536 by decide]
      rw [h16_eq]
      exact (Nat.shiftLeft_add_eq_or_of_lt (i := 16) (by show b1 * 256 + b0 < 65536; omega) b2).symm
    have h3_or : (b2 * 65536 + (b1 * 256 + b0)) ||| b3 * 16777216 =
        b3 * 16777216 + (b2 * 65536 + (b1 * 256 + b0)) := by
      rw [Nat.or_comm]
      have h24_eq : b3 * 16777216 = b3 <<< 24 := by
        rw [Nat.shiftLeft_eq, show (2 ^ 24 : Nat) = 16777216 by decide]
      rw [h24_eq]
      exact (Nat.shiftLeft_add_eq_or_of_lt (i := 24)
        (by show b2 * 65536 + (b1 * 256 + b0) < 16777216; omega) b3).symm
    rw [h1_or, h2_or, h3_or]
    omega
  rw [hval]

private theorem m_bind_ok {α β : Type} {x : M α} {f : α → M β} {m m1 : ByteArray} {a : α}
    (hx : x m = .ok a m1) : (x >>= f) m = f a m1 := by
  dsimp only [Bind.bind, EStateM.instMonad, EStateM.bind]
  rw [hx]

private theorem put32_exact (a v : UInt32) (m : ByteArray)
    (ha_lo : first.toNat ≤ a.toNat) (ha_hi : a.toNat + 4 ≤ 2 ^ 32)
    (hin : place a + 4 ≤ m.size) :
    ∃ (m' : ByteArray) (hsz : m'.size = m.size),
      put32 a v m = .ok () m' ∧
      u32 a m' = .ok v m' ∧
      (∀ i (hi : i < m.size), (i < place a ∨ place a + 4 ≤ i) →
        m'[i]'(by omega) = m[i]'hi) := by
  have p1 : place (a + 1) = place a + 1 := by simpa using place_add_eq (a := a) (k := 1) ha_lo (by omega)
  have p2 : place (a + 2) = place a + 2 := by simpa using place_add_eq (a := a) (k := 2) ha_lo (by omega)
  have p3 : place (a + 3) = place a + 3 := by simpa using place_add_eq (a := a) (k := 3) ha_lo (by omega)
  have hlt3 : place (a + 3) < m.size := by omega
  let m1 := m.set (place (a + 3)) (v >>> 24).toUInt8 hlt3
  have hs1 : m1.size = m.size := byteArray_size_set _ _ _ hlt3
  have hlt2 : place (a + 2) < m1.size := by omega
  let m2 := m1.set (place (a + 2)) (v >>> 16).toUInt8 hlt2
  have hs2 : m2.size = m.size := by rw [byteArray_size_set, hs1]
  have hlt1 : place (a + 1) < m2.size := by omega
  let m3 := m2.set (place (a + 1)) (v >>> 8).toUInt8 hlt1
  have hs3 : m3.size = m.size := by rw [byteArray_size_set, hs2]
  have hlt0 : place a < m3.size := by omega
  let m4 := m3.set (place a) v.toUInt8 hlt0
  have hs4 : m4.size = m.size := by rw [byteArray_size_set, hs3]
  refine ⟨m4, hs4, ?_, ?_, ?_⟩
  · have hp3 : put8 (a + 3) (v >>> 24) m = .ok () m1 := by unfold put8; rw [dite_eq_left hlt3]
    have hp2 : put8 (a + 2) (v >>> 16) m1 = .ok () m2 := by unfold put8; rw [dite_eq_left hlt2]
    have hp1 : put8 (a + 1) (v >>> 8) m2 = .ok () m3 := by unfold put8; rw [dite_eq_left hlt1]
    have hp0 : put8 a v m3 = .ok () m4 := by unfold put8; rw [dite_eq_left hlt0]
    unfold put32
    rw [m_bind_ok hp3, m_bind_ok hp2, m_bind_ok hp1, hp0]
  · apply u32_of_bytes (by omega) v
    · exact byteArray_getElem_set_self m3 (place a) v.toUInt8 hlt0
    · have hne0 : place a ≠ place a + 1 := by omega
      have h1 : m4[place a + 1]'(by omega) = m3[place a + 1]'(by omega) :=
        byteArray_getElem_set_ne m3 (place a) (place a + 1) v.toUInt8 hlt0 (by omega) hne0
      have h2 : m3[place (a + 1)]'(by omega) = (v >>> 8).toUInt8 :=
        byteArray_getElem_set_self m2 (place (a + 1)) (v >>> 8).toUInt8 hlt1
      have h2' : m3[place a + 1]'(by omega) = (v >>> 8).toUInt8 := by
        simpa only [p1] using h2
      exact h1.trans h2'
    · have hne0 : place a ≠ place a + 2 := by omega
      have hne1 : place (a + 1) ≠ place a + 2 := by omega
      have h1 : m4[place a + 2]'(by omega) = m3[place a + 2]'(by omega) :=
        byteArray_getElem_set_ne m3 (place a) (place a + 2) v.toUInt8 hlt0 (by omega) hne0
      have h2 : m3[place a + 2]'(by omega) = m2[place a + 2]'(by omega) :=
        byteArray_getElem_set_ne m2 (place (a + 1)) (place a + 2) (v >>> 8).toUInt8 hlt1 (by omega) hne1
      have h3 : m2[place (a + 2)]'(by omega) = (v >>> 16).toUInt8 :=
        byteArray_getElem_set_self m1 (place (a + 2)) (v >>> 16).toUInt8 hlt2
      have h3' : m2[place a + 2]'(by omega) = (v >>> 16).toUInt8 := by
        simpa only [p2] using h3
      exact h1.trans (h2.trans h3')
    · have hne0 : place a ≠ place a + 3 := by omega
      have hne1 : place (a + 1) ≠ place a + 3 := by omega
      have hne2 : place (a + 2) ≠ place a + 3 := by omega
      have h1 : m4[place a + 3]'(by omega) = m3[place a + 3]'(by omega) :=
        byteArray_getElem_set_ne m3 (place a) (place a + 3) v.toUInt8 hlt0 (by omega) hne0
      have h2 : m3[place a + 3]'(by omega) = m2[place a + 3]'(by omega) :=
        byteArray_getElem_set_ne m2 (place (a + 1)) (place a + 3) (v >>> 8).toUInt8 hlt1 (by omega) hne1
      have h3 : m2[place a + 3]'(by omega) = m1[place a + 3]'(by omega) :=
        byteArray_getElem_set_ne m1 (place (a + 2)) (place a + 3) (v >>> 16).toUInt8 hlt2 (by omega) hne2
      have h4 : m1[place (a + 3)]'(by omega) = (v >>> 24).toUInt8 :=
        byteArray_getElem_set_self m (place (a + 3)) (v >>> 24).toUInt8 hlt3
      have h4' : m1[place a + 3]'(by omega) = (v >>> 24).toUInt8 := by
        simpa only [p3] using h4
      exact h1.trans (h2.trans (h3.trans h4'))
  · intro i hi hdisj
    rw [byteArray_getElem_set_ne m3 _ _ _ hlt0 (by omega) (by omega),
        byteArray_getElem_set_ne m2 _ _ _ hlt1 (by omega) (by omega),
        byteArray_getElem_set_ne m1 _ _ _ hlt2 (by omega) (by omega),
        byteArray_getElem_set_ne m _ _ _ hlt3 hi (by omega)]

private theorem u32_frame_preserves {a b r : UInt32} {m m' : ByteArray}
    (hsz : m'.size = m.size)
    (hpres : ∀ i (hi : i < m.size), (i < place a ∨ place a + 4 ≤ i) → m'[i]'(by omega) = m[i]'hi)
    (hdisj : place b + 4 ≤ place a ∨ place a + 4 ≤ place b)
    (hread : u32 b m = .ok r m) :
    u32 b m' = .ok r m' := by
  unfold u32 at hread ⊢
  split at hread
  · rename_i hlt
    cases hread
    rw [dite_eq_left (by omega)]
    rw [hpres (place b) (by omega) (by omega),
        hpres (place b + 1) (by omega) (by omega),
        hpres (place b + 2) (by omega) (by omega),
        hpres (place b + 3) hlt (by omega)]
  · cases hread

private theorem s32_of_u32 {a v : UInt32} {m : ByteArray} (h : u32 a m = .ok v m) :
    s32 a m = .ok v.toInt32 m := by
  unfold s32
  rw [m_bind_ok h]
  rfl

private theorem u8_of_byte {a : UInt32} {m : ByteArray} {b : Nat}
    (hlt : place a < m.size) (hb : m[place a]'hlt = b.toUInt8) (hb_lt : b < 256) :
    u8 a m = .ok (Int32.ofNat b) m := by
  unfold u8
  rw [dite_eq_left hlt, hb]
  have heq : b.toUInt8.toUInt32.toInt32 = Int32.ofNat b := by
    apply Int32.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    have hl : b.toUInt8.toUInt32.toInt32.toBitVec.toNat = b := by
      rw [show b.toUInt8.toUInt32.toInt32.toBitVec.toNat = b.toUInt8.toNat from rfl]
      change b % 256 = b
      exact Nat.mod_eq_of_lt hb_lt
    have hr : (Int32.ofNat b).toBitVec.toNat = b := by
      change b % 4294967296 = b
      exact Nat.mod_eq_of_lt (by omega)
    exact hl.trans hr.symm
  rw [heq]

private theorem nat_toUInt32_toNat {n : Nat} (hn : n < 2 ^ 32) : n.toUInt32.toNat = n := by
  simp [UInt32.toNat_ofNat', show n < 4294967296 by omega]

private theorem int32_toUInt32_toNat_of_bounds {p : Int32} (lo : 0 ≤ p) (hi : p ≤ 255) :
    p.toUInt32.toNat ≤ 255 ∧ p.toUInt32.toNat.toUInt32 = p.toUInt32 := by
  have hlo : (0 : Int32).toInt ≤ p.toInt := Int32.le_iff_toInt_le.mp lo
  have hhi : p.toInt ≤ (255 : Int32).toInt := Int32.le_iff_toInt_le.mp hi
  have h0 : (0 : Int32).toInt = 0 := rfl
  have h255 : (255 : Int32).toInt = 255 := rfl
  rw [h0] at hlo
  rw [h255] at hhi
  have hle : p.toUInt32.toNat ≤ 255 := by
    have hbv : p.toUInt32.toNat = p.toBitVec.toNat := rfl
    have hbi : p.toInt = p.toBitVec.toInt := rfl
    rw [hbv]; rw [hbi] at hlo hhi
    have := BitVec.toInt_eq_toNat_cond p.toBitVec
    split at this <;> omega
  exact ⟨hle, UInt32.toNat_inj.mp (nat_toUInt32_toNat (by omega))⟩

/-- Frame predicate: `m'` has the same size as `m` and agrees on every byte outside `[d, d + 20)`. -/
def DecFrame (d : UInt32) (m m' : ByteArray) : Prop :=
  ∃ hsz : m'.size = m.size,
  ∀ i (hi : i < m.size), (i < place d ∨ place d + 20 ≤ i) → m'[i]'(by omega) = m[i]'hi

private theorem decFrame_refl (d : UInt32) (m : ByteArray) : DecFrame d m m :=
  ⟨rfl, fun _ _ _ => rfl⟩

private theorem decFrame_trans {d : UInt32} {m1 m2 m3 : ByteArray}
    (h12 : DecFrame d m1 m2) (h23 : DecFrame d m2 m3) : DecFrame d m1 m3 := by
  refine ⟨h23.1.trans h12.1, fun i hi hdisj => ?_⟩
  have hi2 : i < m2.size := by have := h12.1; omega
  exact (h23.2 i hi2 hdisj).trans (h12.2 i hi hdisj)

private theorem decFrame_of_field_put {d : UInt32} {k : Nat} {m m' : ByteArray}
    (hd_lo : first.toNat ≤ d.toNat) (hd_hi : d.toNat + 20 ≤ 2 ^ 32)
    (hk : k + 4 ≤ 20)
    (hsz : m'.size = m.size)
    (hpres : ∀ i (hi : i < m.size),
      (i < place (d + UInt32.ofNat k) ∨ place (d + UInt32.ofNat k) + 4 ≤ i) →
      m'[i]'(by omega) = m[i]'hi) :
    DecFrame d m m' := by
  have hpk : place (d + UInt32.ofNat k) = place d + k := place_add_eq hd_lo (by omega)
  exact ⟨hsz, fun i hi hdisj => hpres i hi (by omega)⟩

/-- Representation invariant relating the 20-byte `struct bool_decoder` at `d` and the input
byte buffer `data` at `buf` in memory `m` to the mathematical decoder state `s : Vp8Dec`. -/
structure DecMemAt (d buf : UInt32) (data : List Nat) (s : Vp8Dec) (m : ByteArray) : Prop where
  d_lo : first.toNat ≤ d.toNat
  d_hi : d.toNat + 20 ≤ 2 ^ 32
  d_in : place d + 20 ≤ m.size
  buf_lo : first.toNat ≤ buf.toNat
  buf_hi : buf.toNat + data.length ≤ 2 ^ 32
  buf_in : place buf + data.length ≤ m.size
  disjoint : place buf + data.length ≤ place d ∨ place d + 20 ≤ place buf
  data_ok : data.all (· < 256) = true
  buf_bytes : ∀ i (hi : i < data.length), m[place buf + i]'(by omega) = data[i].toUInt8
  input_ptr : s.pos < data.length → u32 (d + 0) m = .ok (buf + s.pos.toUInt32) m
  input_len : u32 (d + 4) m = .ok (data.length - s.pos).toUInt32 m
  range_eq : u32 (d + 8) m = .ok s.range.toUInt32 m
  value_eq : u32 (d + 12) m = .ok s.value.toUInt32 m
  bit_count_eq : u32 (d + 16) m = .ok s.bitCount.toUInt32 m
  range_lo : 1 ≤ s.range
  range_hi : s.range ≤ 255
  value_lt : s.value < s.range * 256
  bc_lt : s.bitCount < 8
  val_dvd : 2 ^ s.bitCount ∣ s.value

/-- Helper to update one of the 5 `UInt32` fields of `struct bool_decoder` at offset `k ∈ {0,4,8,12,16}`. -/
private theorem put_field {d : UInt32} {k : Nat} (v : UInt32) {m : ByteArray}
    (hd_lo : first.toNat ≤ d.toNat) (hd_hi : d.toNat + 20 ≤ 2 ^ 32)
    (hd_in : place d + 20 ≤ m.size)
    (hk : k = 0 ∨ k = 4 ∨ k = 8 ∨ k = 12 ∨ k = 16) :
    ∃ m',
      put32 (d + UInt32.ofNat k) v m = .ok () m' ∧
      u32 (d + UInt32.ofNat k) m' = .ok v m' ∧
      DecFrame d m m' ∧
      (∀ j r, (j = 0 ∨ j = 4 ∨ j = 8 ∨ j = 12 ∨ j = 16) → j ≠ k →
        u32 (d + UInt32.ofNat j) m = .ok r m →
        u32 (d + UInt32.ofNat j) m' = .ok r m') := by
  have hk_le : k + 4 ≤ 20 := by rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
  have hpk : place (d + UInt32.ofNat k) = place d + k := place_add_eq hd_lo (by omega)
  have hlo_k : first.toNat ≤ (d + UInt32.ofNat k).toNat := by
    rw [UInt32.toNat_add]; change first.toNat ≤ (d.toNat + k % 2 ^ 32) % 2 ^ 32; omega
  have hhi_k : (d + UInt32.ofNat k).toNat + 4 ≤ 2 ^ 32 := by
    rw [UInt32.toNat_add]; change (d.toNat + k % 2 ^ 32) % 2 ^ 32 + 4 ≤ 2 ^ 32; omega
  obtain ⟨m', hsz, hput, hself, hpres⟩ := put32_exact (d + UInt32.ofNat k) v m hlo_k hhi_k (by omega)
  refine ⟨m', hput, hself, decFrame_of_field_put hd_lo hd_hi hk_le hsz hpres, ?_⟩
  intro j r hj hne hread
  have hj_le : j + 4 ≤ 20 := by rcases hj with rfl | rfl | rfl | rfl | rfl <;> omega
  have hpj : place (d + UInt32.ofNat j) = place d + j := place_add_eq hd_lo (by omega)
  have hdisj : place (d + UInt32.ofNat j) + 4 ≤ place (d + UInt32.ofNat k) ∨
      place (d + UInt32.ofNat k) + 4 ≤ place (d + UInt32.ofNat j) := by
    rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> omega
  exact u32_frame_preserves hsz hpres hdisj hread

private theorem decFrame_buf_bytes {d buf : UInt32} {data : List Nat} {m m' : ByteArray}
    (hdisj : place buf + data.length ≤ place d ∨ place d + 20 ≤ place buf)
    (hbuf_in : place buf + data.length ≤ m.size)
    (hframe : DecFrame d m m')
    (hbytes : ∀ i (hi : i < data.length), m[place buf + i]'(by omega) = data[i].toUInt8) :
    ∀ i (hi : i < data.length), m'[place buf + i]'(by have := hframe.1; omega) = data[i].toUInt8 := by
  intro i hi
  have hi_m : place buf + i < m.size := by omega
  have hdisj_i : place buf + i < place d ∨ place d + 20 ≤ place buf + i := by omega
  exact (hframe.2 (place buf + i) hi_m hdisj_i).trans (hbytes i hi)

private theorem vp8DecShiftOnce_valid {data : List Nat} {d : Vp8Dec}
    (hdok : data.all (· < 256) = true)
    (hrlo : 1 ≤ d.range) (hrlt : d.range < 128)
    (hvlt : d.value < d.range * 256) (hbc : d.bitCount < 8)
    (hdvd : 2 ^ d.bitCount ∣ d.value) :
    let d' := vp8DecShiftOnce data d
    1 ≤ d'.range ∧ d'.range ≤ 255 ∧ d'.value < d'.range * 256 ∧
    d'.bitCount < 8 ∧ 2 ^ d'.bitCount ∣ d'.value := by
  unfold vp8DecShiftOnce
  dsimp only
  by_cases h8 : d.bitCount + 1 = 8
  · simp only [h8, ↓reduceIte]
    have hbc7 : d.bitCount = 7 := by omega
    have hbyte_lt := byteAt_lt_256 hdok d.pos
    have hdvd256 : 256 ∣ d.value * 2 := by
      rw [hbc7] at hdvd; obtain ⟨q, hq⟩ := hdvd; exact ⟨q, by omega⟩
    have hor : (d.value * 2) ||| byteAt data d.pos = d.value * 2 + byteAt data d.pos :=
      or_eq_add_of_dvd hbyte_lt hdvd256
    refine ⟨by omega, by omega, ?_, by decide, by simp⟩
    change ((d.value * 2) ||| byteAt data d.pos) < (d.range * 2) * 256
    rw [hor]; omega
  · simp only [h8, ↓reduceIte]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    obtain ⟨q, hq⟩ := hdvd
    exact ⟨q, by rw [Nat.pow_succ, hq, Nat.mul_right_comm]⟩

/-- Direct refinement theorem for `Codecs.C.Vp8.init_bool_decoder` (RFC 6386 §20.2):
initializes the 20-byte `struct bool_decoder` at `d` from the buffer at `buf` of length
`data.length`, establishing `DecMemAt d buf data (vp8DecInit data) m'` and preserving every
byte outside `[d, d + 20)`. -/
theorem init_bool_decoder_eq (d buf : UInt32) (data : List Nat) (m : ByteArray)
    (hd_lo : first.toNat ≤ d.toNat) (hd_hi : d.toNat + 20 ≤ 2 ^ 32)
    (hd_in : place d + 20 ≤ m.size)
    (hbuf_lo : first.toNat ≤ buf.toNat) (hbuf_hi : buf.toNat + data.length ≤ 2 ^ 32)
    (hbuf_in : place buf + data.length ≤ m.size)
    (hdisj : place buf + data.length ≤ place d ∨ place d + 20 ≤ place buf)
    (hdok : data.all (· < 256) = true)
    (hbytes : ∀ i (hi : i < data.length), m[place buf + i]'(by omega) = data[i].toUInt8)
    (hb0 : byteAt data 0 < 255) :
    ∃ m',
      Codecs.C.Vp8.init_bool_decoder d buf data.length.toUInt32 m = .ok () m' ∧
      DecMemAt d buf data (vp8DecInit data) m' ∧
      DecFrame d m m' := by
  have hfirst : first.toNat = 0x10000 := rfl
  have hlen_lt : data.length < 2 ^ 32 := by omega
  have hsz_nat : data.length.toUInt32.toNat = data.length := nat_toUInt32_toNat hlen_lt
  have hval_lt : (vp8DecInit data).value < 255 * 256 := by
    change byteAt data 0 * 256 + byteAt data 1 < 255 * 256
    have hb1 := byteAt_lt_256 hdok 1
    omega
  by_cases hge2 : data.length ≥ 2
  · have hge2_u : data.length.toUInt32 ≥ 2 := by
      change 2 ≤ data.length.toUInt32.toNat; omega
    have hb0_eq : byteAt data 0 = data[0]'(by omega) := by
      unfold byteAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hb1_eq : byteAt data 1 = data[1]'(by omega) := by
      unfold byteAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hu8_0 : u8 buf m = .ok (Int32.ofNat (byteAt data 0)) m :=
      u8_of_byte (by omega) (by rw [hb0_eq]; simpa using hbytes 0 (by omega)) (byteAt_lt_256 hdok 0)
    have hp1 : place (buf + 1) = place buf + 1 := by
      simpa using place_add_eq (a := buf) (k := 1) hbuf_lo (by omega)
    have hu8_1 : u8 (buf + 1) m = .ok (Int32.ofNat (byteAt data 1)) m :=
      u8_of_byte (by omega) (by
        have h := hbytes 1 (by omega)
        simpa only [hp1, hb1_eq] using h) (byteAt_lt_256 hdok 1)
    have hval_word :
        ((Int32.ofNat (byteAt data 0) <<< (8 : Int32)) ||| Int32.ofNat (byteAt data 1)).toUInt32 =
        (byteAt data 0 * 256 + byteAt data 1).toUInt32 := by
      have h0_lt := byteAt_lt_256 hdok 0
      have h1_lt := byteAt_lt_256 hdok 1
      apply UInt32.toNat_inj.mp
      have hl : (Int32.ofNat (byteAt data 0) <<< (8 : Int32)).toUInt32.toNat =
          byteAt data 0 * 256 := by
        change ((((byteAt data 0) % 4294967296) <<< 8) % 4294967296) = byteAt data 0 * 256
        rw [Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
            show (2 ^ 8 : Nat) = 256 by decide, Nat.mod_eq_of_lt (by omega)]
      have hr : (Int32.ofNat (byteAt data 1)).toUInt32.toNat = byteAt data 1 := by
        change (byteAt data 1) % 4294967296 = byteAt data 1
        exact Nat.mod_eq_of_lt (by omega)
      change (Int32.ofNat (byteAt data 0) <<< (8 : Int32)).toUInt32.toNat |||
          (Int32.ofNat (byteAt data 1)).toUInt32.toNat = _
      rw [hl, hr, nat_toUInt32_toNat (by omega),
          or_eq_add_of_dvd h1_lt ⟨byteAt data 0, by omega⟩]
    obtain ⟨m1, hp1_ok, hr1_12, hf1, _⟩ := put_field (d := d) (k := 12) (m := m)
      (byteAt data 0 * 256 + byteAt data 1).toUInt32 hd_lo hd_hi hd_in (by decide)
    obtain ⟨m2, hp2_ok, hr2_0, hf2, hp2_prev⟩ := put_field (d := d) (k := 0) (m := m1)
      (buf + (2 : Nat).toUInt32) hd_lo hd_hi (by have := hf1.1; omega) (by decide)
    have hr2_12 := hp2_prev 12 _ (by decide) (by decide) hr1_12
    have hsub2 : data.length.toUInt32 - 2 = (data.length - 2).toUInt32 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub_of_le data.length.toUInt32 2 (by
        rw [UInt32.le_iff_toNat_le, hsz_nat]; exact hge2), hsz_nat,
        nat_toUInt32_toNat (by omega)]
      simp
    obtain ⟨m3, hp3_ok, hr3_4, hf3, hp3_prev⟩ := put_field (d := d) (k := 4) (m := m2)
      (data.length - 2).toUInt32 hd_lo hd_hi (by have := hf1.1; have := hf2.1; omega) (by decide)
    have hr3_0 := hp3_prev 0 _ (by decide) (by decide) hr2_0
    have hr3_12 := hp3_prev 12 _ (by decide) (by decide) hr2_12
    obtain ⟨m4, hp4_ok, hr4_8, hf4, hp4_prev⟩ := put_field (d := d) (k := 8) (m := m3)
      (255 : Nat).toUInt32 hd_lo hd_hi
      (by have := hf1.1; have := hf2.1; have := hf3.1; omega) (by decide)
    have hr4_0 := hp4_prev 0 _ (by decide) (by decide) hr3_0
    have hr4_4 := hp4_prev 4 _ (by decide) (by decide) hr3_4
    have hr4_12 := hp4_prev 12 _ (by decide) (by decide) hr3_12
    obtain ⟨m5, hp5_ok, hr5_16, hf5, hp5_prev⟩ := put_field (d := d) (k := 16) (m := m4)
      (0 : Nat).toUInt32 hd_lo hd_hi
      (by have := hf1.1; have := hf2.1; have := hf3.1; have := hf4.1; omega) (by decide)
    have hfall : DecFrame d m m5 :=
      decFrame_trans hf1 (decFrame_trans hf2 (decFrame_trans hf3 (decFrame_trans hf4 hf5)))
    refine ⟨m5, ?_, ?_, hfall⟩
    · unfold Codecs.C.Vp8.init_bool_decoder
      simp only [hge2_u, ↓reduceIte]
      have p1' : put32 (d + 12) (byteAt data 0 * 256 + byteAt data 1).toUInt32 m = .ok () m1 := hp1_ok
      have p2' : put32 (d + 0) (buf + 2) m1 = .ok () m2 := hp2_ok
      have p3' : put32 (d + 4) (data.length - 2).toUInt32 m2 = .ok () m3 := hp3_ok
      have p4' : put32 (d + 8) 255 m3 = .ok () m4 := hp4_ok
      have p5' : put32 (d + 16) 0 m4 = .ok () m5 := hp5_ok
      rw [m_bind_ok hu8_0, m_bind_ok hu8_1, hval_word, m_bind_ok p1',
          m_bind_ok p2', hsub2, m_bind_ok p3', m_bind_ok p4', p5']
    · refine {
        d_lo := hd_lo
        d_hi := hd_hi
        d_in := by have := hfall.1; omega
        buf_lo := hbuf_lo
        buf_hi := hbuf_hi
        buf_in := by have := hfall.1; omega
        disjoint := hdisj
        data_ok := hdok
        buf_bytes := decFrame_buf_bytes hdisj hbuf_in hfall hbytes
        input_ptr := fun _ => hp5_prev 0 _ (by decide) (by decide) hr4_0
        input_len := hp5_prev 4 _ (by decide) (by decide) hr4_4
        range_eq := hp5_prev 8 _ (by decide) (by decide) hr4_8
        value_eq := hp5_prev 12 _ (by decide) (by decide) hr4_12
        bit_count_eq := hr5_16
        range_lo := by change 1 ≤ 255; decide
        range_hi := by change 255 ≤ 255; decide
        value_lt := hval_lt
        bc_lt := by change 0 < 8; decide
        val_dvd := by simp [vp8DecInit] }
  · have hlt2_u : ¬ (data.length.toUInt32 ≥ 2) := by
      change ¬ (2 ≤ data.length.toUInt32.toNat); omega
    have hb1_zero : byteAt data 1 = 0 := byteAt_past_end data 1 (by omega)
    have hval_eq : (vp8DecInit data).value = byteAt data 0 * 256 := by
      simp [vp8DecInit, hb1_zero]
    have hrun_val : ∃ t1 : Int32,
        (if data.length.toUInt32 != 0 then
          do return (← u8 buf) <<< (8 : Int32)
         else pure (0 : Int32)) m = .ok t1 m ∧
        t1.toUInt32 = (vp8DecInit data).value.toUInt32 := by
      by_cases hnz : data.length = 0
      · have hb0_z : byteAt data 0 = 0 := byteAt_past_end data 0 (by omega)
        have hnz_u : (data.length.toUInt32 != 0) = false := by
          simp [hnz]
        exact ⟨0, by simp [hnz_u, Pure.pure, EStateM.pure], by simp [hval_eq, hb0_z]; rfl⟩
      · have hnz_u : (data.length.toUInt32 != 0) = true := by
          have : data.length.toUInt32 ≠ 0 := by
            intro h0; have := congrArg UInt32.toNat h0; rw [hsz_nat] at this; exact hnz this
          simp [this]
        have hb0_eq : byteAt data 0 = data[0]'(by omega) := by
          unfold byteAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hu8_0 : u8 buf m = .ok (Int32.ofNat (byteAt data 0)) m :=
          u8_of_byte (by omega) (by rw [hb0_eq]; simpa using hbytes 0 (by omega)) (byteAt_lt_256 hdok 0)
        refine ⟨Int32.ofNat (byteAt data 0) <<< (8 : Int32), ?_, ?_⟩
        · simp only [hnz_u, ↓reduceIte]
          rw [m_bind_ok hu8_0]; rfl
        · rw [hval_eq]
          have h0_lt := byteAt_lt_256 hdok 0
          apply UInt32.toNat_inj.mp
          have hl : (Int32.ofNat (byteAt data 0) <<< (8 : Int32)).toUInt32.toNat =
              byteAt data 0 * 256 := by
            change ((((byteAt data 0) % 4294967296) <<< 8) % 4294967296) = byteAt data 0 * 256
            rw [Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
                show (2 ^ 8 : Nat) = 256 by decide, Nat.mod_eq_of_lt (by omega)]
          rw [hl, nat_toUInt32_toNat (by omega)]
    obtain ⟨t1, ht1_ok, ht1_val⟩ := hrun_val
    obtain ⟨m1, hp1_ok, hr1_12, hf1, _⟩ := put_field (d := d) (k := 12) (m := m)
      (vp8DecInit data).value.toUInt32 hd_lo hd_hi hd_in (by decide)
    obtain ⟨m2, hp2_ok, hr2_0, hf2, hp2_prev⟩ := put_field (d := d) (k := 0) (m := m1)
      0 hd_lo hd_hi (by have := hf1.1; omega) (by decide)
    have hr2_12 := hp2_prev 12 _ (by decide) (by decide) hr1_12
    obtain ⟨m3, hp3_ok, hr3_4, hf3, hp3_prev⟩ := put_field (d := d) (k := 4) (m := m2)
      (data.length - 2).toUInt32 hd_lo hd_hi (by have := hf1.1; have := hf2.1; omega) (by decide)
    have hr3_0 := hp3_prev 0 _ (by decide) (by decide) hr2_0
    have hr3_12 := hp3_prev 12 _ (by decide) (by decide) hr2_12
    obtain ⟨m4, hp4_ok, hr4_8, hf4, hp4_prev⟩ := put_field (d := d) (k := 8) (m := m3)
      (255 : Nat).toUInt32 hd_lo hd_hi
      (by have := hf1.1; have := hf2.1; have := hf3.1; omega) (by decide)
    have hr4_0 := hp4_prev 0 _ (by decide) (by decide) hr3_0
    have hr4_4 := hp4_prev 4 _ (by decide) (by decide) hr3_4
    have hr4_12 := hp4_prev 12 _ (by decide) (by decide) hr3_12
    obtain ⟨m5, hp5_ok, hr5_16, hf5, hp5_prev⟩ := put_field (d := d) (k := 16) (m := m4)
      (0 : Nat).toUInt32 hd_lo hd_hi
      (by have := hf1.1; have := hf2.1; have := hf3.1; have := hf4.1; omega) (by decide)
    have hfall : DecFrame d m m5 :=
      decFrame_trans hf1 (decFrame_trans hf2 (decFrame_trans hf3 (decFrame_trans hf4 hf5)))
    have hsub_z : data.length - 2 = 0 := by omega
    refine ⟨m5, ?_, ?_, hfall⟩
    · unfold Codecs.C.Vp8.init_bool_decoder
      simp only [hlt2_u, ↓reduceIte]
      have p1' : put32 (d + 12) (vp8DecInit data).value.toUInt32 m = .ok () m1 := hp1_ok
      have p2' : put32 (d + 0) 0 m1 = .ok () m2 := hp2_ok
      have p3' : put32 (d + 4) 0 m2 = .ok () m3 := by
        have h : (data.length - 2).toUInt32 = 0 := by rw [hsub_z]; rfl
        rw [h] at hp3_ok; exact hp3_ok
      have p4' : put32 (d + 8) 255 m3 = .ok () m4 := hp4_ok
      have p5' : put32 (d + 16) 0 m4 = .ok () m5 := hp5_ok
      by_cases hnz : data.length = 0
      · have hnz_u : (data.length.toUInt32 != 0) = false := by simp [hnz]
        simp only [hnz_u, Bool.false_eq_true, ↓reduceIte] at ht1_ok ⊢
        cases ht1_ok
        have h0_eq : (0 : Int32).toUInt32 = (vp8DecInit data).value.toUInt32 := ht1_val
        rw [h0_eq, m_bind_ok p1', m_bind_ok p2', m_bind_ok p3', m_bind_ok p4', p5']
      · have hnz_u : (data.length.toUInt32 != 0) = true := by
          have : data.length.toUInt32 ≠ 0 := by
            intro h0; have := congrArg UInt32.toNat h0; rw [hsz_nat] at this; exact hnz this
          simp [this]
        simp only [hnz_u, ↓reduceIte] at ht1_ok ⊢
        have hb0_eq : byteAt data 0 = data[0]'(by omega) := by
          unfold byteAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hu8_0 : u8 buf m = .ok (Int32.ofNat (byteAt data 0)) m :=
          u8_of_byte (by omega) (by rw [hb0_eq]; simpa using hbytes 0 (by omega)) (byteAt_lt_256 hdok 0)
        rw [m_bind_ok hu8_0] at ht1_ok ⊢
        cases ht1_ok
        rw [ht1_val, m_bind_ok p1', m_bind_ok p2', m_bind_ok p3', m_bind_ok p4', p5']
    · refine {
        d_lo := hd_lo
        d_hi := hd_hi
        d_in := by have := hfall.1; omega
        buf_lo := hbuf_lo
        buf_hi := hbuf_hi
        buf_in := by have := hfall.1; omega
        disjoint := hdisj
        data_ok := hdok
        buf_bytes := decFrame_buf_bytes hdisj hbuf_in hfall hbytes
        input_ptr := fun hlt => by change 2 < data.length at hlt; omega
        input_len := hp5_prev 4 _ (by decide) (by decide) hr4_4
        range_eq := hp5_prev 8 _ (by decide) (by decide) hr4_8
        value_eq := hp5_prev 12 _ (by decide) (by decide) hr4_12
        bit_count_eq := hr5_16
        range_lo := by change 1 ≤ 255; decide
        range_hi := by change 255 ≤ 255; decide
        value_lt := hval_lt
        bc_lt := by change 0 < 8; decide
        val_dvd := by simp [vp8DecInit] }

/-- One iteration of `Codecs.C.Vp8.bool_get`'s normalization `while` loop. -/
private def bool_get_norm_step (d : UInt32) (_ : PUnit.{1}) : M (ForInStep PUnit.{1}) := do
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

private theorem bool_get_norm_step_eq (d buf : UInt32) (data : List Nat) (s : Vp8Dec) (m : ByteArray)
    (hmem : DecMemAt d buf data s m) :
    if s.range < 128 then
      ∃ m',
        bool_get_norm_step d PUnit.unit m = .ok (.yield PUnit.unit) m' ∧
        DecMemAt d buf data (vp8DecShiftOnce data s) m' ∧
        DecFrame d m m'
    else
      bool_get_norm_step d PUnit.unit m = .ok (.done PUnit.unit) m := by
  have hr_u : s.range.toUInt32.toNat = s.range := nat_toUInt32_toNat (by have := hmem.range_hi; omega)
  by_cases hlt : s.range < 128
  · simp only [hlt, ↓reduceIte]
    have hlt_u : s.range.toUInt32 < 128 := by change s.range.toUInt32.toNat < 128; omega
    have hv_lt16 : s.value < 2 ^ 16 := by have := hmem.value_lt; omega
    have hv_shl : s.value.toUInt32 <<< (1 : UInt32) = (s.value * 2).toUInt32 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_shiftLeft, nat_toUInt32_toNat (by omega), nat_toUInt32_toNat (by omega)]
      change (s.value <<< (1 % 32)) % 4294967296 = s.value * 2
      rw [show (1 % 32 : Nat) = 1 by decide, Nat.shiftLeft_eq,
          show (2 ^ 1 : Nat) = 2 by decide, Nat.mod_eq_of_lt (by omega)]
    have hr_shl : s.range.toUInt32 <<< (1 : UInt32) = (s.range * 2).toUInt32 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_shiftLeft, hr_u, nat_toUInt32_toNat (by omega)]
      change (s.range <<< (1 % 32)) % 4294967296 = s.range * 2
      rw [show (1 % 32 : Nat) = 1 by decide, Nat.shiftLeft_eq,
          show (2 ^ 1 : Nat) = 2 by decide, Nat.mod_eq_of_lt (by omega)]
    have hvalid := vp8DecShiftOnce_valid hmem.data_ok hmem.range_lo hlt hmem.value_lt hmem.bc_lt hmem.val_dvd
    obtain ⟨m1, hp1_ok, hr1_12, hf1, hp1_prev⟩ := put_field (d := d) (k := 12) (m := m)
      (s.value * 2).toUInt32 hmem.d_lo hmem.d_hi hmem.d_in (by decide)
    have hr1_8 := hp1_prev 8 _ (by decide) (by decide) hmem.range_eq
    have hr1_16 := hp1_prev 16 _ (by decide) (by decide) hmem.bit_count_eq
    have hr1_4 := hp1_prev 4 _ (by decide) (by decide) hmem.input_len
    obtain ⟨m2, hp2_ok, hr2_8, hf2, hp2_prev⟩ := put_field (d := d) (k := 8) (m := m1)
      (s.range * 2).toUInt32 hmem.d_lo hmem.d_hi (by have := hf1.1; have := hmem.d_in; omega) (by decide)
    have hr2_12 := hp2_prev 12 _ (by decide) (by decide) hr1_12
    have hr2_16 := hp2_prev 16 _ (by decide) (by decide) hr1_16
    have hr2_4 := hp2_prev 4 _ (by decide) (by decide) hr1_4
    have ht1_eq : s.bitCount.toUInt32.toInt32 + 1 = Int32.ofNat (s.bitCount + 1) := by
      have hbc := hmem.bc_lt
      apply Int32.toBitVec_inj.mp
      apply BitVec.eq_of_toNat_eq
      change (((s.bitCount % 4294967296) + 1) % 4294967296) = (s.bitCount + 1) % 4294967296
      rw [Nat.mod_eq_of_lt (show s.bitCount < 4294967296 by omega)]
    have ht1_u : (Int32.ofNat (s.bitCount + 1)).toUInt32 = (s.bitCount + 1).toUInt32 := rfl
    obtain ⟨m3, hp3_ok, hr3_16, hf3, hp3_prev⟩ := put_field (d := d) (k := 16) (m := m2)
      (s.bitCount + 1).toUInt32 hmem.d_lo hmem.d_hi
      (by have := hf1.1; have := hf2.1; have := hmem.d_in; omega) (by decide)
    have hr3_8 := hp3_prev 8 _ (by decide) (by decide) hr2_8
    have hr3_12 := hp3_prev 12 _ (by decide) (by decide) hr2_12
    have hr3_4 := hp3_prev 4 _ (by decide) (by decide) hr2_4
    have hrun_prefix :
        bool_get_norm_step d PUnit.unit m =
        (do
          if Int32.ofNat (s.bitCount + 1) == 8 then
            put32 (d + 16) 0
            if (← u32 (d + 4)) != 0 then
              let t2 := d + 12
              let t3 ← u32 t2
              let t4 ← u32 (d + 0)
              put32 (d + 0) (t4 + 1)
              put32 t2 (t3 ||| (← u8 t4).toUInt32)
              put32 (d + 4) ((← u32 (d + 4)) - 1)
          return (ForInStep.yield PUnit.unit : ForInStep PUnit.{1})) m3 := by
      have hp1' : put32 (d + 12) (s.value * 2).toUInt32 m = .ok () m1 := hp1_ok
      have hr1_8' : u32 (d + 8) m1 = .ok s.range.toUInt32 m1 := hr1_8
      have hp2' : put32 (d + 8) (s.range * 2).toUInt32 m1 = .ok () m2 := hp2_ok
      have hr2_16' : u32 (d + 16) m2 = .ok s.bitCount.toUInt32 m2 := hr2_16
      have hp3' : put32 (d + 16) (s.bitCount + 1).toUInt32 m2 = .ok () m3 := hp3_ok
      unfold bool_get_norm_step
      rw [m_bind_ok hmem.range_eq]
      simp only [hlt_u, ↓reduceIte]
      rw [m_bind_ok hmem.value_eq, hv_shl, m_bind_ok hp1',
          m_bind_ok hr1_8', hr_shl, m_bind_ok hp2',
          m_bind_ok (s32_of_u32 hr2_16'), ht1_eq, ht1_u, m_bind_ok hp3']
    have hf13 : DecFrame d m m3 := decFrame_trans hf1 (decFrame_trans hf2 hf3)
    by_cases h8 : s.bitCount + 1 = 8
    · have h8_i : (Int32.ofNat (s.bitCount + 1) == 8) = true := by simp [h8]
      obtain ⟨m4, hp4_ok, hr4_16, hf4, hp4_prev⟩ := put_field (d := d) (k := 16) (m := m3)
        (0 : Nat).toUInt32 hmem.d_lo hmem.d_hi (by have := hf13.1; have := hmem.d_in; omega) (by decide)
      have hr4_8 := hp4_prev 8 _ (by decide) (by decide) hr3_8
      have hr4_12 := hp4_prev 12 _ (by decide) (by decide) hr3_12
      have hr4_4 := hp4_prev 4 _ (by decide) (by decide) hr3_4
      have hf14 : DecFrame d m m4 := decFrame_trans hf13 hf4
      have hfirst : first.toNat = 0x10000 := rfl
      have hbuf_lo := hmem.buf_lo
      have hlen_lt : data.length < 2 ^ 32 := by have := hmem.buf_hi; omega
      by_cases hpos_lt : s.pos < data.length
      · have hr4_0 : u32 (d + 0) m4 = .ok (buf + s.pos.toUInt32) m4 :=
          hp4_prev 0 _ (by decide) (by decide)
            (hp3_prev 0 _ (by decide) (by decide)
              (hp2_prev 0 _ (by decide) (by decide)
                (hp1_prev 0 _ (by decide) (by decide) (hmem.input_ptr hpos_lt))))
        have hnz_u : ((data.length - s.pos).toUInt32 != 0) = true := by
          have : (data.length - s.pos).toUInt32 ≠ 0 := by
            intro h0
            have := congrArg UInt32.toNat h0
            rw [nat_toUInt32_toNat (by omega)] at this
            have h0n : (0 : UInt32).toNat = 0 := rfl
            omega
          simp [this]
        have hp_pos : place (buf + s.pos.toUInt32) = place buf + s.pos :=
          place_add_eq hmem.buf_lo (by have := hmem.buf_hi; omega)
        have hbyte_at : byteAt data s.pos = data[s.pos]'hpos_lt := by
          unfold byteAt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos_lt, Option.getD_some]
        have hptr_inc : (buf + s.pos.toUInt32) + 1 = buf + (s.pos + 1).toUInt32 := by
          apply UInt32.toNat_inj.mp
          have hbuf_hi := hmem.buf_hi
          rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_add,
              nat_toUInt32_toNat (by omega), nat_toUInt32_toNat (by omega)]
          have : (1 : UInt32).toNat = 1 := rfl
          rw [this]
          omega
        have hlen_dec : (data.length - s.pos).toUInt32 - 1 = (data.length - (s.pos + 1)).toUInt32 := by
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_sub_of_le _ 1 (by
            rw [UInt32.le_iff_toNat_le, nat_toUInt32_toNat (by omega)]
            change 1 ≤ data.length - s.pos; omega),
            nat_toUInt32_toNat (by omega), nat_toUInt32_toNat (by omega)]
          rfl
        have hor_u : (s.value * 2).toUInt32 ||| (Int32.ofNat (byteAt data s.pos)).toUInt32 =
            ((s.value * 2) ||| byteAt data s.pos).toUInt32 := by
          have hb_lt := byteAt_lt_256 hmem.data_ok s.pos
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_or, nat_toUInt32_toNat (by omega)]
          change (s.value * 2) ||| (byteAt data s.pos % 4294967296) =
            ((s.value * 2) ||| byteAt data s.pos) % 4294967296
          rw [Nat.mod_eq_of_lt (by omega),
              or_eq_add_of_dvd hb_lt (by
                have hbc7 : s.bitCount = 7 := by omega
                have := hmem.val_dvd; rw [hbc7] at this; obtain ⟨q, hq⟩ := this; exact ⟨q, by omega⟩),
              Nat.mod_eq_of_lt (by omega)]
        obtain ⟨m5, hp5_ok, hr5_0, hf5, hp5_prev⟩ := put_field (d := d) (k := 0) (m := m4)
          (buf + (s.pos + 1).toUInt32) hmem.d_lo hmem.d_hi (by have := hf14.1; have := hmem.d_in; omega) (by decide)
        have hr5_4 := hp5_prev 4 _ (by decide) (by decide) hr4_4
        have hr5_8 := hp5_prev 8 _ (by decide) (by decide) hr4_8
        have hr5_12 := hp5_prev 12 _ (by decide) (by decide) hr4_12
        have hr5_16 := hp5_prev 16 _ (by decide) (by decide) hr4_16
        have hf15 : DecFrame d m m5 := decFrame_trans hf14 hf5
        have hu8_m5 : u8 (buf + s.pos.toUInt32) m5 = .ok (Int32.ofNat (byteAt data s.pos)) m5 := by
          apply u8_of_byte (by have := hf15.1; have := hmem.buf_in; omega)
          · have hbuf_eq := decFrame_buf_bytes hmem.disjoint hmem.buf_in hf15 hmem.buf_bytes s.pos hpos_lt
            simpa only [hp_pos, hbyte_at] using hbuf_eq
          · exact byteAt_lt_256 hmem.data_ok s.pos
        obtain ⟨m6, hp6_ok, hr6_12, hf6, hp6_prev⟩ := put_field (d := d) (k := 12) (m := m5)
          ((s.value * 2) ||| byteAt data s.pos).toUInt32 hmem.d_lo hmem.d_hi
          (by have := hf15.1; have := hmem.d_in; omega) (by decide)
        have hr6_0 := hp6_prev 0 _ (by decide) (by decide) hr5_0
        have hr6_4 := hp6_prev 4 _ (by decide) (by decide) hr5_4
        have hr6_8 := hp6_prev 8 _ (by decide) (by decide) hr5_8
        have hr6_16 := hp6_prev 16 _ (by decide) (by decide) hr5_16
        obtain ⟨m7, hp7_ok, hr7_4, hf7, hp7_prev⟩ := put_field (d := d) (k := 4) (m := m6)
          (data.length - (s.pos + 1)).toUInt32 hmem.d_lo hmem.d_hi
          (by have := hf15.1; have := hf6.1; have := hmem.d_in; omega) (by decide)
        have hfall : DecFrame d m m7 := decFrame_trans hf15 (decFrame_trans hf6 hf7)
        refine ⟨m7, ?_, ?_, hfall⟩
        · have hp4' : put32 (d + 16) 0 m3 = .ok () m4 := hp4_ok
          have hr4_4' : u32 (d + 4) m4 = .ok (data.length - s.pos).toUInt32 m4 := hr4_4
          have hr4_12' : u32 (d + 12) m4 = .ok (s.value * 2).toUInt32 m4 := hr4_12
          have hr4_0' : u32 (d + 0) m4 = .ok (buf + s.pos.toUInt32) m4 := hr4_0
          have hp5' : put32 (d + 0) (buf + (s.pos + 1).toUInt32) m4 = .ok () m5 := hp5_ok
          have hp6' : put32 (d + 12) ((s.value * 2) ||| byteAt data s.pos).toUInt32 m5 = .ok () m6 := hp6_ok
          have hr6_4' : u32 (d + 4) m6 = .ok (data.length - s.pos).toUInt32 m6 := hr6_4
          have hp7' : put32 (d + 4) (data.length - (s.pos + 1)).toUInt32 m6 = .ok () m7 := hp7_ok
          rw [hrun_prefix]
          simp only [h8_i, ↓reduceIte]
          rw [m_bind_ok hp4', m_bind_ok hr4_4']
          simp only [hnz_u, ↓reduceIte]
          rw [m_bind_ok hr4_12', m_bind_ok hr4_0', hptr_inc, m_bind_ok hp5',
              m_bind_ok hu8_m5, hor_u, m_bind_ok hp6',
              m_bind_ok hr6_4', hlen_dec, m_bind_ok hp7']
          rfl
        · have hsd : vp8DecShiftOnce data s =
              { value := (s.value * 2) ||| byteAt data s.pos, range := s.range * 2,
                bitCount := 0, pos := s.pos + 1, shifts := s.shifts + 1 } := by
            simp [vp8DecShiftOnce, h8]
          rw [hsd] at hvalid ⊢
          refine {
            d_lo := hmem.d_lo
            d_hi := hmem.d_hi
            d_in := by have := hfall.1; have := hmem.d_in; omega
            buf_lo := hmem.buf_lo
            buf_hi := hmem.buf_hi
            buf_in := by have := hfall.1; have := hmem.buf_in; omega
            disjoint := hmem.disjoint
            data_ok := hmem.data_ok
            buf_bytes := decFrame_buf_bytes hmem.disjoint hmem.buf_in hfall hmem.buf_bytes
            input_ptr := fun _ => hp7_prev 0 _ (by decide) (by decide) hr6_0
            input_len := hr7_4
            range_eq := hp7_prev 8 _ (by decide) (by decide) hr6_8
            value_eq := hp7_prev 12 _ (by decide) (by decide) hr6_12
            bit_count_eq := hp7_prev 16 _ (by decide) (by decide) hr6_16
            range_lo := hvalid.1
            range_hi := hvalid.2.1
            value_lt := hvalid.2.2.1
            bc_lt := hvalid.2.2.2.1
            val_dvd := hvalid.2.2.2.2 }
      · have hz_u : ((data.length - s.pos).toUInt32 != 0) = false := by
          have : data.length - s.pos = 0 := by omega
          simp [this]
        have hbpast : byteAt data s.pos = 0 := byteAt_past_end data s.pos (by omega)
        refine ⟨m4, ?_, ?_, hf14⟩
        · have hp4' : put32 (d + 16) 0 m3 = .ok () m4 := hp4_ok
          have hr4_4' : u32 (d + 4) m4 = .ok (data.length - s.pos).toUInt32 m4 := hr4_4
          rw [hrun_prefix]
          simp only [h8_i, ↓reduceIte]
          rw [m_bind_ok hp4', m_bind_ok hr4_4']
          simp only [hz_u, Bool.false_eq_true, ↓reduceIte]
          rfl
        · have hsd : vp8DecShiftOnce data s =
              { value := s.value * 2, range := s.range * 2,
                bitCount := 0, pos := s.pos + 1, shifts := s.shifts + 1 } := by
            simp [vp8DecShiftOnce, h8, hbpast]
          rw [hsd] at hvalid ⊢
          refine {
            d_lo := hmem.d_lo
            d_hi := hmem.d_hi
            d_in := by have := hf14.1; have := hmem.d_in; omega
            buf_lo := hmem.buf_lo
            buf_hi := hmem.buf_hi
            buf_in := by have := hf14.1; have := hmem.buf_in; omega
            disjoint := hmem.disjoint
            data_ok := hmem.data_ok
            buf_bytes := decFrame_buf_bytes hmem.disjoint hmem.buf_in hf14 hmem.buf_bytes
            input_ptr := fun h => by change s.pos + 1 < data.length at h; omega
            input_len := by
              have hlen_eq : data.length - (s.pos + 1) = data.length - s.pos := by omega
              have h4 : u32 (d + 4) m4 = .ok (data.length - s.pos).toUInt32 m4 := hr4_4
              rwa [hlen_eq]
            range_eq := hr4_8
            value_eq := hr4_12
            bit_count_eq := hr4_16
            range_lo := hvalid.1
            range_hi := hvalid.2.1
            value_lt := hvalid.2.2.1
            bc_lt := hvalid.2.2.2.1
            val_dvd := hvalid.2.2.2.2 }
    · have h8_i : (Int32.ofNat (s.bitCount + 1) == 8) = false := by
        have hbc := hmem.bc_lt
        simp only [beq_eq_false_iff_ne]
        intro heq
        have hnat := congrArg (fun x : Int32 => x.toBitVec.toNat) heq
        change (s.bitCount + 1) % 4294967296 = 8 % 4294967296 at hnat
        omega
      refine ⟨m3, ?_, ?_, hf13⟩
      · rw [hrun_prefix]; simp only [h8_i, Bool.false_eq_true, ↓reduceIte]; rfl
      · have hsd : vp8DecShiftOnce data s =
            { value := s.value * 2, range := s.range * 2,
              bitCount := s.bitCount + 1, pos := s.pos, shifts := s.shifts + 1 } := by
          simp [vp8DecShiftOnce, h8]
        rw [hsd] at hvalid ⊢
        refine {
          d_lo := hmem.d_lo
          d_hi := hmem.d_hi
          d_in := by have := hf13.1; have := hmem.d_in; omega
          buf_lo := hmem.buf_lo
          buf_hi := hmem.buf_hi
          buf_in := by have := hf13.1; have := hmem.buf_in; omega
          disjoint := hmem.disjoint
          data_ok := hmem.data_ok
          buf_bytes := decFrame_buf_bytes hmem.disjoint hmem.buf_in hf13 hmem.buf_bytes
          input_ptr := fun hp =>
            hp3_prev 0 _ (by decide) (by decide)
              (hp2_prev 0 _ (by decide) (by decide)
                (hp1_prev 0 _ (by decide) (by decide) (hmem.input_ptr hp)))
          input_len := hr3_4
          range_eq := hr3_8
          value_eq := hr3_12
          bit_count_eq := hr3_16
          range_lo := hvalid.1
          range_hi := hvalid.2.1
          value_lt := hvalid.2.2.1
          bc_lt := hvalid.2.2.2.1
          val_dvd := hvalid.2.2.2.2 }
  · simp only [hlt, ↓reduceIte]
    have hge_u : ¬ s.range.toUInt32 < 128 := by change ¬ s.range.toUInt32.toNat < 128; omega
    unfold bool_get_norm_step
    rw [m_bind_ok hmem.range_eq]
    simp only [hge_u, ↓reduceIte]
    rfl

private theorem bool_get_norm_loop_eq (d buf : UInt32) (data : List Nat) :
    ∀ (k most : Nat) (s : Vp8Dec) (m : ByteArray),
      DecMemAt d buf data s m →
      128 ≤ s.range * 2 ^ k →
      k < most →
      ∃ m',
        Loop.run (bool_get_norm_step d) most PUnit.unit m = .ok PUnit.unit m' ∧
        DecMemAt d buf data (vp8DecShift data k s) m' ∧
        128 ≤ (vp8DecShift data k s).range ∧
        DecFrame d m m'
  | _, 0, _, _, _, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | 0, _ + 1, s, m, hmem, hfuel, _ => by
    have hnotlt : ¬ s.range < 128 := by simp at hfuel; omega
    have hstep := bool_get_norm_step_eq d buf data s m hmem
    simp only [hnotlt, ↓reduceIte] at hstep
    refine ⟨m, ?_, hmem, by change 128 ≤ s.range; omega, decFrame_refl d m⟩
    unfold Loop.run
    rw [m_bind_ok hstep]; rfl
  | k + 1, most + 1, s, m, hmem, hfuel, hlt => by
    have hstep := bool_get_norm_step_eq d buf data s m hmem
    by_cases hrlt : s.range < 128
    · simp only [hrlt, ↓reduceIte] at hstep
      obtain ⟨m1, hs_ok, hmem1, hf1⟩ := hstep
      have hr1 : (vp8DecShiftOnce data s).range = s.range * 2 := by
        unfold vp8DecShiftOnce; dsimp only; split <;> rfl
      have hfuel1 : 128 ≤ (vp8DecShiftOnce data s).range * 2 ^ k := by
        rw [hr1, ← mul_pow_succ_2]; exact hfuel
      obtain ⟨m', hloop_ok, hmem', hr', hf2⟩ :=
        bool_get_norm_loop_eq d buf data k most (vp8DecShiftOnce data s) m1 hmem1 hfuel1 (by omega)
      refine ⟨m', ?_, ?_, ?_, decFrame_trans hf1 hf2⟩
      · unfold Loop.run; rw [m_bind_ok hs_ok]; exact hloop_ok
      · simpa only [vp8DecShift, hrlt, ↓reduceIte] using hmem'
      · simpa only [vp8DecShift, hrlt, ↓reduceIte] using hr'
    · simp only [hrlt, ↓reduceIte] at hstep
      refine ⟨m, ?_, ?_, ?_, decFrame_refl d m⟩
      · unfold Loop.run; rw [m_bind_ok hstep]; rfl
      · simpa only [vp8DecShift, hrlt, ↓reduceIte] using hmem
      · simp only [vp8DecShift, hrlt, ↓reduceIte]; omega

/-- **Direct Link Theorem for `Codecs.C.Vp8.bool_get` (RFC 6386 §20.2)**:
when `d` holds a valid 20-byte `struct bool_decoder` representing `s : Vp8Dec` reading from a
disjoint input buffer `data` at `buf`, and `probability ∈ [0, 255]`, executing the generated
`Codecs.C.Vp8.bool_get d probability m` returns `1` or `0` matching `(vp8DecStep ...).1`,
updates the memory struct at `d` to match `(vp8DecStep ...).2` verbatim (including `range`,
`value`, `bit_count`, `input`, and `input_len`), leaves `range' ∈ [128, 255]`, and preserves every
byte outside `[d, d + 20)`. -/
theorem bool_get_eq (d buf : UInt32) (data : List Nat) (s : Vp8Dec) (probability : Int32)
    (m : ByteArray)
    (hmem : DecMemAt d buf data s m)
    (hrlo : 128 ≤ s.range)
    (least : 0 ≤ probability) (most : probability ≤ 255) :
    ∃ m',
      let res := vp8DecStep data s probability.toUInt32.toNat
      Codecs.C.Vp8.bool_get d probability m = .ok (if res.1 then 1 else 0) m' ∧
      DecMemAt d buf data res.2 m' ∧
      128 ≤ res.2.range ∧
      DecFrame d m m' := by
  have ⟨hpn, hp_eq⟩ := int32_toUInt32_toNat_of_bounds least most
  let p := probability.toUInt32.toNat
  have hsp := vp8Split_bounds hrlo hmem.range_hi hpn
  have hsplit_eq := vp8_bool_get_split_eq s.range p hrlo hmem.range_hi hpn
  let split := vp8Split s.range p
  let splitU : UInt32 := 1 + (((s.range.toUInt32 - 1) * probability.toUInt32) >>> (8 : UInt32))
  let bigSplitU : UInt32 := splitU <<< (8 : UInt32)
  have hsplitU_nat : splitU.toNat = split := by
    show (1 + (((s.range.toUInt32 - 1) * probability.toUInt32) >>> (8 : UInt32))).toNat = _
    rw [← hp_eq]; exact hsplit_eq.1
  have hsplitU_eq : splitU = split.toUInt32 := by
    have hshi : split < s.range := hsp.2
    have hrhi : s.range ≤ 255 := hmem.range_hi
    apply UInt32.toNat_inj.mp
    rw [hsplitU_nat, nat_toUInt32_toNat (show split < 2 ^ 32 by omega)]
  have hbigSplitU_nat : bigSplitU.toNat = split * 256 := by
    show ((1 + (((s.range.toUInt32 - 1) * probability.toUInt32) >>> (8 : UInt32))) <<< (8 : UInt32)).toNat = _
    rw [← hp_eq]; exact hsplit_eq.2
  have hv_lt16 : s.value < 2 ^ 16 := by have := hmem.value_lt; have := hmem.range_hi; omega
  have hv_u : s.value.toUInt32.toNat = s.value := nat_toUInt32_toNat (by omega)
  have hge_iff : s.value.toUInt32 ≥ bigSplitU ↔ s.value ≥ split * 256 := by
    change bigSplitU.toNat ≤ s.value.toUInt32.toNat ↔ _
    rw [hbigSplitU_nat, hv_u]
  have hsplit_eq_goal :
      1 + (((s.range.toUInt32 - 1) * probability.toUInt32) >>> (8 : UInt32)) = splitU := rfl
  by_cases hge : s.value ≥ split * 256
  · have hge_u : s.value.toUInt32 ≥ bigSplitU := hge_iff.mpr hge
    have hdiff_r : s.range.toUInt32 - splitU = (s.range - split).toUInt32 := by
      have hrhi := hmem.range_hi
      have hslo : 1 ≤ split := hsp.1
      have hshi : split < s.range := hsp.2
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub_of_le _ _ (by
        rw [UInt32.le_iff_toNat_le, hsplitU_nat, nat_toUInt32_toNat (by omega)]
        omega), hsplitU_nat, nat_toUInt32_toNat (by omega),
        nat_toUInt32_toNat (by omega)]
    have hdiff_v : s.value.toUInt32 - bigSplitU = (s.value - split * 256).toUInt32 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub_of_le _ _ (by
        rw [UInt32.le_iff_toNat_le, hbigSplitU_nat, hv_u]; omega),
        hbigSplitU_nat, hv_u, nat_toUInt32_toNat (by omega)]
    let s1 : Vp8Dec := { s with range := s.range - split, value := s.value - split * 256 }
    obtain ⟨m1, hp1_ok, hr1_8, hf1, hp1_prev⟩ := put_field (d := d) (k := 8) (m := m)
      (s.range - split).toUInt32 hmem.d_lo hmem.d_hi hmem.d_in (by decide)
    have hr1_12 := hp1_prev 12 _ (by decide) (by decide) hmem.value_eq
    have hr1_16 := hp1_prev 16 _ (by decide) (by decide) hmem.bit_count_eq
    have hr1_4 := hp1_prev 4 _ (by decide) (by decide) hmem.input_len
    obtain ⟨m2, hp2_ok, hr2_12, hf2, hp2_prev⟩ := put_field (d := d) (k := 12) (m := m1)
      (s.value - split * 256).toUInt32 hmem.d_lo hmem.d_hi (by have := hf1.1; have := hmem.d_in; omega) (by decide)
    have hf12 : DecFrame d m m2 := decFrame_trans hf1 hf2
    have hbc_dvd256 : 2 ^ s.bitCount ∣ split * 256 :=
      Nat.dvd_trans
        (by rw [show (256 : Nat) = 2 ^ 8 by decide]
            exact Nat.pow_dvd_pow 2 (by have := hmem.bc_lt; omega))
        (Nat.dvd_mul_left _ _)
    have hmem2 : DecMemAt d buf data s1 m2 := {
      d_lo := hmem.d_lo
      d_hi := hmem.d_hi
      d_in := by have := hf12.1; have := hmem.d_in; omega
      buf_lo := hmem.buf_lo
      buf_hi := hmem.buf_hi
      buf_in := by have := hf12.1; have := hmem.buf_in; omega
      disjoint := hmem.disjoint
      data_ok := hmem.data_ok
      buf_bytes := decFrame_buf_bytes hmem.disjoint hmem.buf_in hf12 hmem.buf_bytes
      input_ptr := fun hp =>
        hp2_prev 0 _ (by decide) (by decide)
          (hp1_prev 0 _ (by decide) (by decide) (hmem.input_ptr hp))
      input_len := hp2_prev 4 _ (by decide) (by decide) hr1_4
      range_eq := hp2_prev 8 _ (by decide) (by decide) hr1_8
      value_eq := hr2_12
      bit_count_eq := hp2_prev 16 _ (by decide) (by decide) hr1_16
      range_lo := Nat.succ_le_of_lt (Nat.sub_pos_of_lt hsp.2)
      range_hi := by change s.range - split ≤ 255; have := hmem.range_hi; omega
      value_lt := by
        change s.value - split * 256 < (s.range - split) * 256
        have := hmem.value_lt; rw [Nat.sub_mul]; omega
      bc_lt := hmem.bc_lt
      val_dvd := Nat.dvd_sub hmem.val_dvd hbc_dvd256 }
    have hfuel : 128 ≤ s1.range * 2 ^ 7 := by
      have h1 : 1 ≤ s1.range := hmem2.range_lo
      rw [show (2 ^ 7 : Nat) = 128 by decide]
      exact Nat.le_mul_of_pos_left 128 h1
    obtain ⟨m', hloop_ok, hmem', hr', hf3⟩ :=
      bool_get_norm_loop_eq d buf data 7 (2 ^ 32) s1 m2 hmem2 hfuel (by decide)
    have hstep_eq : vp8DecStep data s probability.toUInt32.toNat = (true, vp8DecShift data 7 s1) := by
      simp [vp8DecStep, p, split, s1, hge]
    refine ⟨m', ?_, ?_, ?_, decFrame_trans hf12 hf3⟩
    · have hp1' : put32 (d + 8) (s.range - split).toUInt32 m = .ok () m1 := hp1_ok
      have hr1_12' : u32 (d + 12) m1 = .ok s.value.toUInt32 m1 := hr1_12
      have hp2' : put32 (d + 12) (s.value - split * 256).toUInt32 m1 = .ok () m2 := hp2_ok
      have hbind_loop : (Loop.run (bool_get_norm_step d) (2 ^ 32) PUnit.unit >>= fun _ => EStateM.pure (1 : Int32)) m2 =
          .ok (if (vp8DecStep data s probability.toUInt32.toNat).1 then 1 else 0) m' := by
        rw [hstep_eq]; exact m_bind_ok hloop_ok
      unfold Codecs.C.Vp8.bool_get
      rw [m_bind_ok hmem.range_eq, m_bind_ok hmem.value_eq]
      simp only [hsplit_eq_goal, show bigSplitU = splitU <<< (8 : UInt32) from rfl] at *
      rw [ite_eq_left hge_u]
      rw [m_bind_ok hmem.range_eq, hdiff_r, m_bind_ok hp1',
          m_bind_ok hr1_12', hdiff_v, m_bind_ok hp2']
      exact hbind_loop
    · rw [hstep_eq]; exact hmem'
    · rw [hstep_eq]; exact hr'
  · have hnot_u : ¬ s.value.toUInt32 ≥ bigSplitU := mt hge_iff.mp hge
    let s1 : Vp8Dec := { s with range := split }
    obtain ⟨m1, hp1_ok, hr1_8, hf1, hp1_prev⟩ := put_field (d := d) (k := 8) (m := m)
      split.toUInt32 hmem.d_lo hmem.d_hi hmem.d_in (by decide)
    have hmem1 : DecMemAt d buf data s1 m1 := {
      d_lo := hmem.d_lo
      d_hi := hmem.d_hi
      d_in := by have := hf1.1; have := hmem.d_in; omega
      buf_lo := hmem.buf_lo
      buf_hi := hmem.buf_hi
      buf_in := by have := hf1.1; have := hmem.buf_in; omega
      disjoint := hmem.disjoint
      data_ok := hmem.data_ok
      buf_bytes := decFrame_buf_bytes hmem.disjoint hmem.buf_in hf1 hmem.buf_bytes
      input_ptr := fun hp => hp1_prev 0 _ (by decide) (by decide) (hmem.input_ptr hp)
      input_len := hp1_prev 4 _ (by decide) (by decide) hmem.input_len
      range_eq := hr1_8
      value_eq := hp1_prev 12 _ (by decide) (by decide) hmem.value_eq
      bit_count_eq := hp1_prev 16 _ (by decide) (by decide) hmem.bit_count_eq
      range_lo := hsp.1
      range_hi := Nat.le_trans (Nat.le_of_lt hsp.2) hmem.range_hi
      value_lt := by change s.value < split * 256; omega
      bc_lt := hmem.bc_lt
      val_dvd := hmem.val_dvd }
    have hfuel : 128 ≤ s1.range * 2 ^ 7 := by
      have h1 : 1 ≤ s1.range := hsp.1
      rw [show (2 ^ 7 : Nat) = 128 by decide]
      exact Nat.le_mul_of_pos_left 128 h1
    obtain ⟨m', hloop_ok, hmem', hr', hf2⟩ :=
      bool_get_norm_loop_eq d buf data 7 (2 ^ 32) s1 m1 hmem1 hfuel (by decide)
    have hstep_eq : vp8DecStep data s probability.toUInt32.toNat = (false, vp8DecShift data 7 s1) := by
      simp [vp8DecStep, p, split, s1, hge]
    refine ⟨m', ?_, ?_, ?_, decFrame_trans hf1 hf2⟩
    · have hp1' : put32 (d + 8) split.toUInt32 m = .ok () m1 := hp1_ok
      have hbind_loop : (Loop.run (bool_get_norm_step d) (2 ^ 32) PUnit.unit >>= fun _ => EStateM.pure (0 : Int32)) m1 =
          .ok (if (vp8DecStep data s probability.toUInt32.toNat).1 then 1 else 0) m' := by
        rw [hstep_eq]; exact m_bind_ok hloop_ok
      unfold Codecs.C.Vp8.bool_get
      rw [m_bind_ok hmem.range_eq, m_bind_ok hmem.value_eq]
      simp only [hsplit_eq_goal, show bigSplitU = splitU <<< (8 : UInt32) from rfl] at *
      rw [ite_eq_right hnot_u]
      rw [hsplitU_eq, m_bind_ok hp1']
      exact hbind_loop
    · rw [hstep_eq]; exact hmem'
    · rw [hstep_eq]; exact hr'

/-! ## Part 5: End-to-End VP8 Round-Trip on `Codecs.C.Vp8.bool_get` in Memory -/

/-- Run `n` adaptive calls to `Codecs.C.Vp8.bool_get` in memory, collecting the decoded booleans. -/
def bool_get_aux (d : UInt32) (probFn : List Bool → Nat) (hist : List Bool) :
    Nat → M (List Bool)
  | 0 => pure []
  | n + 1 => do
    let r ← Codecs.C.Vp8.bool_get d (Int32.ofNat (probFn hist))
    let b := r != 0
    let bs ← bool_get_aux d probFn (hist ++ [b]) n
    pure (b :: bs)

/-- Initialize `struct bool_decoder` at `d` from `(buf, sz)` and decode `n` adaptive booleans
using the generated `Codecs.C.Vp8.init_bool_decoder` and `Codecs.C.Vp8.bool_get`. -/
def bool_decode_mem (d buf sz : UInt32) (probFn : List Bool → Nat) (n : Nat) : M (List Bool) := do
  Codecs.C.Vp8.init_bool_decoder d buf sz
  bool_get_aux d probFn [] n

/-- Iterated refinement theorem: `bool_get_aux` executes `vp8DecAux` step-for-step in memory. -/
theorem bool_get_aux_eq (d buf : UInt32) (data : List Nat) (probFn : List Bool → Nat)
    (hp : ∀ h, probFn h ≤ 255) (hist : List Bool) (s : Vp8Dec) (n : Nat) (m : ByteArray)
    (hmem : DecMemAt d buf data s m) (hrlo : 128 ≤ s.range) :
    ∃ m',
      let res := vp8DecAux data probFn hist s n
      bool_get_aux d probFn hist n m = .ok res.1 m' ∧
      DecMemAt d buf data res.2 m' ∧
      128 ≤ res.2.range ∧
      DecFrame d m m' := by
  induction n generalizing hist s m with
  | zero => exact ⟨m, rfl, hmem, hrlo, decFrame_refl d m⟩
  | succ k ih =>
    have hlo_i : (0 : Int32) ≤ Int32.ofNat (probFn hist) := by
      apply Int32.le_iff_toInt_le.mpr
      have hp_lt := hp hist
      change (0 : Int) ≤ (Int32.ofNat (probFn hist)).toInt
      have hnat : (Int32.ofNat (probFn hist)).toInt = (probFn hist : Int) := by
        show (BitVec.ofNat 32 (probFn hist)).toInt = _
        rw [BitVec.toInt_eq_toNat_cond]
        have hm : (BitVec.ofNat 32 (probFn hist)).toNat = probFn hist := by
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show probFn hist < 2 ^ 32 by omega)]
        rw [hm, ite_eq_left (by omega)]
      omega
    have hhi_i : Int32.ofNat (probFn hist) ≤ 255 := by
      apply Int32.le_iff_toInt_le.mpr
      have hp_lt := hp hist
      change (Int32.ofNat (probFn hist)).toInt ≤ 255
      have hnat : (Int32.ofNat (probFn hist)).toInt = (probFn hist : Int) := by
        show (BitVec.ofNat 32 (probFn hist)).toInt = _
        rw [BitVec.toInt_eq_toNat_cond]
        have hm : (BitVec.ofNat 32 (probFn hist)).toNat = probFn hist := by
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show probFn hist < 2 ^ 32 by omega)]
        rw [hm, ite_eq_left (by omega)]
      omega
    have hpn_eq : (Int32.ofNat (probFn hist)).toUInt32.toNat = probFn hist := by
      have hp_lt := hp hist
      exact nat_toUInt32_toNat (by omega)
    obtain ⟨m1, hget_ok, hmem1, hr1, hf1⟩ :=
      bool_get_eq d buf data s (Int32.ofNat (probFn hist)) m hmem hrlo hlo_i hhi_i
    rw [hpn_eq] at hget_ok hmem1 hr1
    let step := vp8DecStep data s (probFn hist)
    have hb_eq : ((if step.1 then (1 : Int32) else 0) != 0) = step.1 := by
      cases step.1 <;> decide
    obtain ⟨m2, hrec_ok, hmem2, hr2, hf2⟩ :=
      ih (hist ++ [step.1]) step.2 m1 hmem1 hr1
    refine ⟨m2, ?_, ?_, ?_, decFrame_trans hf1 hf2⟩
    · simp only [bool_get_aux, vp8DecAux]
      rw [m_bind_ok hget_ok, hb_eq, m_bind_ok hrec_ok]
      rfl
    · simpa [vp8DecAux] using hmem2
    · simpa [vp8DecAux] using hr2

/-- **End-to-End VP8 Boolean Coder Round-Trip on `Codecs.C.Vp8.bool_get` (RFC 6386 §7.3, §20.2)**:
For every adaptive probability function `probFn : List Bool → Nat` bounded by `255` and every
boolean sequence `bs`, placing the encoded byte stream `out := vp8ByteEncFlush (vp8ByteEnc probFn bs)`
at any buffer address `buf` disjoint from a 20-byte `struct bool_decoder` at `d`, calling the
generated `Codecs.C.Vp8.init_bool_decoder` followed by `bs.length` calls to the generated
`Codecs.C.Vp8.bool_get` succeeds and returns the exact input sequence `bs`, leaving the struct
equal to `vp8DecAux` and preserving every byte outside `[d, d + 20)`. -/
theorem vp8_bool_decode_mem_encode (d buf : UInt32) (probFn : List Bool → Nat)
    (hp : ∀ h, probFn h ≤ 255) (bs : List Bool) (m : ByteArray)
    (hd_lo : first.toNat ≤ d.toNat) (hd_hi : d.toNat + 20 ≤ 2 ^ 32)
    (hd_in : place d + 20 ≤ m.size)
    (hbuf_lo : first.toNat ≤ buf.toNat)
    (hbuf_hi : buf.toNat + (vp8ByteEncFlush (vp8ByteEnc probFn bs)).length ≤ 2 ^ 32)
    (hbuf_in : place buf + (vp8ByteEncFlush (vp8ByteEnc probFn bs)).length ≤ m.size)
    (hdisj : place buf + (vp8ByteEncFlush (vp8ByteEnc probFn bs)).length ≤ place d ∨
             place d + 20 ≤ place buf)
    (hbytes : ∀ i (hi : i < (vp8ByteEncFlush (vp8ByteEnc probFn bs)).length),
      m[place buf + i]'(by omega) =
        (vp8ByteEncFlush (vp8ByteEnc probFn bs))[i].toUInt8) :
    ∃ m',
      let out := vp8ByteEncFlush (vp8ByteEnc probFn bs)
      bool_decode_mem d buf out.length.toUInt32 probFn bs.length m = .ok bs m' ∧
      DecMemAt d buf out (vp8DecAux out probFn [] (vp8DecInit out) bs.length).2 m' ∧
      DecFrame d m m' := by
  obtain ⟨_, hok, _, hbyte0, hdec⟩ := vp8ByteEncFlush_byte0_lt_255 probFn hp bs
  let out := vp8ByteEncFlush (vp8ByteEnc probFn bs)
  obtain ⟨m1, hinit_ok, hmem1, hf1⟩ :=
    init_bool_decoder_eq d buf out m hd_lo hd_hi hd_in hbuf_lo hbuf_hi hbuf_in hdisj hok hbytes hbyte0
  obtain ⟨m2, haux_ok, hmem2, _, hf2⟩ :=
    bool_get_aux_eq d buf out probFn hp [] (vp8DecInit out) bs.length m1 hmem1 (by change 128 ≤ 255; decide)
  refine ⟨m2, ?_, hmem2, decFrame_trans hf1 hf2⟩
  unfold bool_decode_mem
  rw [m_bind_ok hinit_ok]
  have heq : (vp8DecAux out probFn [] (vp8DecInit out) bs.length).1 = bs := hdec
  rwa [heq] at haux_ok

end Codecs.Vp8
