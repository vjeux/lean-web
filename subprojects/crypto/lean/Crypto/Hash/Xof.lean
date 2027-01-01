import Crypto.Hash.Sha3

/-!
# SHAKE in pieces

FIPS 203 (4.1) and FIPS 204 (3.7) use SHAKE a piece at a time, by an API that SP 800-185 describes: strings are absorbed one after the other, and then the
output is taken in parts of any length. What comes out is SHAKE of all strings together, whatever the pieces are (`Xof.inPieces_eq`).
-/

namespace Crypto.Sha3

/-- A context: the rate in bytes, what was absorbed, and how many bytes of the output are taken. -/
structure Xof where
  rate : Nat
  absorbed : ByteArray := .empty
  taken : Nat := 0

/-- Init() of SHAKE128 and of SHAKE256. -/
def Xof.init128 : Xof := { rate := 168 }
def Xof.init256 : Xof := { rate := 136 }

/-- Absorb(ctx, str). -/
def Xof.absorb (ctx : Xof) (str : ByteArray) : Xof := { ctx with absorbed := ctx.absorbed ++ str }

/-- The first `n` bytes of the output of a context. -/
def Xof.output (ctx : Xof) (n : Nat) : ByteArray := keccak ctx.rate .xof ctx.absorbed (8 * ctx.absorbed.size) (8 * n)

/-- Squeeze(ctx, 8 z): the next z bytes, and the context behind them. -/
def Xof.squeeze (ctx : Xof) (z : Nat) : Xof × ByteArray :=
  ({ ctx with taken := ctx.taken + z }, (ctx.output (ctx.taken + z)).extract ctx.taken (ctx.taken + z))

/-- The output of a context in pieces of these lengths, put together. -/
def Xof.squeezeAll : Xof → List Nat → ByteArray
  | _, [] => .empty
  | ctx, z :: rest => (ctx.squeeze z).2 ++ (ctx.squeeze z).1.squeezeAll rest

/-- Strings absorbed one after the other, and then pieces of the output (FIPS 203, Algorithm 2). -/
def Xof.inPieces (ctx : Xof) (strs : List ByteArray) (lengths : List Nat) : ByteArray := (strs.foldl Xof.absorb ctx).squeezeAll lengths

/-! ## The pieces are those of one call -/

theorem squeeze_begins (rate : Nat) (k : Nat) (a : State) (out : ByteArray) : ∃ rest, squeeze rate k a out = out ++ rest := by
  induction k generalizing a out with
  | zero => exact ⟨_, rfl⟩
  | succ k ih =>
    obtain ⟨rest, h⟩ := ih (permute a) (out ++ a.bytes.extract 0 rate)
    exact ⟨a.bytes.extract 0 rate ++ rest, by rw [squeeze, h, ByteArray.append_assoc]⟩

theorem squeeze_more (rate : Nat) (n k : Nat) (a : State) (out : ByteArray) : ∃ rest, squeeze rate (n + k) a out = squeeze rate n a out ++ rest := by
  induction n generalizing a out with
  | zero =>
    cases k with
    | zero => exact ⟨.empty, by simp⟩
    | succ k =>
      obtain ⟨rest, h⟩ := squeeze_begins rate k (permute a) (out ++ a.bytes.extract 0 rate)
      exact ⟨rest, by rw [Nat.zero_add]; exact h⟩
  | succ n ih =>
    obtain ⟨rest, h⟩ := ih (permute a) (out ++ a.bytes.extract 0 rate)
    exact ⟨rest, by rw [Nat.add_right_comm]; exact h⟩

/-- A shorter output is how a longer one begins (FIPS 202, 6.2 and A.2). -/
theorem Xof.output_begins (ctx : Xof) (h : 0 < ctx.rate) (h' : ctx.rate ≤ 200) {n m : Nat} (le : n ≤ m) : (ctx.output m).extract 0 n = ctx.output n := by
  have room (d : Nat) : d ≤ ((8 * d - 1) / (8 * ctx.rate) + 1) * ctx.rate := by
    have := Nat.lt_div_mul_add (a := 8 * d - 1) (b := 8 * ctx.rate) (by omega)
    rw [Nat.succ_mul]
    rw [Nat.mul_left_comm] at this
    omega
  have blocks : (8 * n - 1) / (8 * ctx.rate) ≤ (8 * m - 1) / (8 * ctx.rate) := Nat.div_le_div_right (by omega)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le blocks
  simp only [Xof.output, keccak, Nat.mul_mod_right, ite_true, Nat.mul_div_cancel_left _ (show 0 < 8 by decide)]
  obtain ⟨rest, more⟩ := squeeze_more ctx.rate ((8 * n - 1) / (8 * ctx.rate)) k
    (absorbAll (pad ctx.rate ctx.absorbed (8 * ctx.absorbed.size) .xof) ctx.rate
      ((pad ctx.rate ctx.absorbed (8 * ctx.absorbed.size) .xof).size / ctx.rate) 0 .zero) .empty
  rw [hk, more, ByteArray.extract_extract, Nat.zero_add, Nat.zero_add, Nat.min_eq_left le, ByteArray.extract_append]
  have size := size_squeeze h' ((8 * n - 1) / (8 * ctx.rate))
    (absorbAll (pad ctx.rate ctx.absorbed (8 * ctx.absorbed.size) .xof) ctx.rate
      ((pad ctx.rate ctx.absorbed (8 * ctx.absorbed.size) .xof).size / ctx.rate) 0 .zero) .empty
  rw [size, ByteArray.size_empty, Nat.zero_add, Nat.zero_sub, Nat.sub_eq_zero_of_le (room n), ByteArray.extract_same, ByteArray.append_empty]

theorem Xof.size_output (ctx : Xof) (h : 0 < ctx.rate) (h' : ctx.rate ≤ 200) (n : Nat) : (ctx.output n).size = n := by
  rw [Xof.output, size_keccak h h']; omega

theorem Xof.squeezeAll_eq (ctx : Xof) (h : 0 < ctx.rate) (h' : ctx.rate ≤ 200) (lengths : List Nat) :
    ctx.output ctx.taken ++ ctx.squeezeAll lengths = ctx.output (ctx.taken + lengths.sum) := by
  induction lengths generalizing ctx with
  | nil => simp [Xof.squeezeAll]
  | cons z rest ih =>
    have step : ctx.output ctx.taken ++ (ctx.squeeze z).2 = ctx.output (ctx.taken + z) := by
      rw [Xof.squeeze, ← ctx.output_begins h h' (Nat.le_add_right ctx.taken z), ByteArray.extract_append_extract, Nat.zero_min,
        Nat.max_eq_right (Nat.le_add_right ..)]
      have whole := ByteArray.extract_zero_size (b := ctx.output (ctx.taken + z))
      rwa [ctx.size_output h h'] at whole
    have next := ih (ctx.squeeze z).1 h h'
    rw [Xof.squeezeAll, ← ByteArray.append_assoc, step, List.sum_cons, ← Nat.add_assoc]
    exact next

theorem Xof.absorb_all (ctx : Xof) (strs : List ByteArray) :
    strs.foldl Xof.absorb ctx = { ctx with absorbed := strs.foldl (· ++ ·) ctx.absorbed } := by
  induction strs generalizing ctx with
  | nil => rfl
  | cons s rest ih => rw [List.foldl_cons, ih, Xof.absorb, List.foldl_cons]

/-- spec 063 FR7: **absorbing strings one after the other and taking the output in pieces is one call of SHAKE** with all strings together, for as many bytes as the
pieces have, whether or not any of them is a whole block (FIPS 203, (4.6); FIPS 204, 3.7). -/
theorem Xof.inPieces_eq (strs : List ByteArray) (lengths : List Nat) :
    Xof.init128.inPieces strs lengths = shake128 (strs.foldl (· ++ ·) .empty) (8 * lengths.sum) ∧
      Xof.init256.inPieces strs lengths = shake256 (strs.foldl (· ++ ·) .empty) (8 * lengths.sum) := by
  have nothing (ctx : Xof) (h : 0 < ctx.rate) (h' : ctx.rate ≤ 200) : ctx.output 0 = .empty :=
    ByteArray.size_eq_zero_iff.mp (ctx.size_output h h' 0)
  constructor
  · have := Xof.squeezeAll_eq (strs.foldl Xof.absorb .init128) (by simp [Xof.absorb_all, Xof.init128]) (by simp [Xof.absorb_all, Xof.init128]) lengths
    rw [Xof.absorb_all] at this
    rw [Xof.inPieces, Xof.absorb_all]
    simp only [Xof.init128] at this nothing ⊢
    rw [nothing _ (by simp) (by simp), ByteArray.empty_append, Nat.zero_add] at this
    exact this
  · have := Xof.squeezeAll_eq (strs.foldl Xof.absorb .init256) (by simp [Xof.absorb_all, Xof.init256]) (by simp [Xof.absorb_all, Xof.init256]) lengths
    rw [Xof.absorb_all] at this
    rw [Xof.inPieces, Xof.absorb_all]
    simp only [Xof.init256] at this nothing ⊢
    rw [nothing _ (by simp) (by simp), ByteArray.empty_append, Nat.zero_add] at this
    exact this

end Crypto.Sha3
