import Compression.Encoders.Zlib.Trees

/-!
# The bits that zlib has written

`Bits` keeps whole bytes and the bits that are left over. As a list these are the bits that have been sent, one after the other.
-/

namespace Compression.Encoders.Zlib

namespace Bits

/-- The bits that have been written. -/
def list (b : Bits) : List Bool := bytesBits b.bytes ++ numberBits b.valid b.buffer

/-- Fewer than eight bits are left over, and nothing stands above them. -/
structure Right (b : Bits) : Prop where
  few : b.valid < 8
  small : b.buffer < 2 ^ b.valid

theorem right_empty : Right {} := ⟨by decide, by decide⟩

theorem list_empty : list {} = [] := rfl

theorem list_length (b : Bits) : b.list.length = 8 * b.bytes.size + b.valid := by
  rw [list, List.length_append, bytesBits_length, numberBits_length]

theorem numberBits_split {n v : Nat} (h : 8 ≤ n) : numberBits n v = numberBits 8 (v % 256) ++ numberBits (n - 8) (v / 256) := by
  have := numberBits_add 8 (n - 8) (v % 256) (v / 256) (Nat.mod_lt _ (by decide))
  rw [Nat.add_sub_cancel' h, show 2 ^ 8 = 256 from rfl, Nat.mod_add_div] at this
  exact this

theorem out_spec (fuel : Nat) : ∀ (bytes : ByteArray) (buffer valid : Nat), valid ≤ 8 * fuel + 7 → buffer < 2 ^ valid →
    (out bytes fuel buffer valid).Right ∧ (out bytes fuel buffer valid).list = bytesBits bytes ++ numberBits valid buffer := by
  induction fuel with
  | zero => intro bytes buffer valid h1 h2; exact ⟨⟨by unfold out; dsimp only; omega, h2⟩, rfl⟩
  | succ fuel ih =>
    intro bytes buffer valid h1 h2
    unfold out
    split
    · next h => exact ⟨⟨h, h2⟩, rfl⟩
    · next h =>
      have small : buffer / 256 < 2 ^ (valid - 8) := by
        rw [Nat.div_lt_iff_lt_mul (by decide), show 256 = 2 ^ 8 from rfl, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
        exact h2
      have ⟨h3, h4⟩ := ih (bytes.push buffer.toUInt8) (buffer / 256) (valid - 8) (by omega) small
      refine ⟨h3, ?_⟩
      rw [h4, bytesBits_push, List.append_assoc, numberBits_split (n := valid) (by omega)]
      rfl

/-- What is sent stands behind what there was. -/
theorem send_spec {b : Bits} (h : b.Right) {value length : Nat} (hv : value < 2 ^ length) :
    (b.send value length).Right ∧ (b.send value length).list = b.list ++ numberBits length value := by
  have small : b.buffer + value * 2 ^ b.valid < 2 ^ (b.valid + length) := by
    have := Nat.mul_le_mul_right (2 ^ b.valid) (Nat.succ_le_of_lt hv)
    have := h.small
    rw [Nat.pow_add, Nat.mul_comm (2 ^ b.valid)]
    rw [Nat.succ_mul] at *
    omega
  have ⟨h1, h2⟩ := out_spec ((b.valid + length) / 8) b.bytes _ _ (by omega) small
  refine ⟨h1, h2.trans ?_⟩
  rw [Nat.mul_comm value, numberBits_add _ _ _ _ h.small, ← List.append_assoc]
  rfl

theorem numberBits_zero (n : Nat) : numberBits n 0 = List.replicate n false := by
  apply List.ext_getElem
  · rw [numberBits_length, List.length_replicate]
  · intro i h1 h2
    simp [numberBits]

/-- `bi_windup`: zeros up to the end of the byte. -/
theorem windup_spec {b : Bits} (h : b.Right) : b.windup.Right ∧ b.windup.valid = 0 ∧
    ∃ n, b.windup.list = b.list ++ List.replicate n false ∧ b.list.length + n = 8 * ((b.list.length + 7) / 8) := by
  have few := h.few
  unfold windup
  split
  · next h0 => exact ⟨h, h0, 0, (List.append_nil _).symm, by rw [list_length]; omega⟩
  · next h0 =>
    have ⟨h1, h2⟩ := send_spec h (value := 0) (length := 8 - b.valid) (Nat.two_pow_pos _)
    rw [numberBits_zero] at h2
    refine ⟨h1, ?_, 8 - b.valid, h2, by rw [list_length]; omega⟩
    have := congrArg List.length h2
    rw [list_length, List.length_append, list_length, List.length_replicate] at this
    have := h1.few
    omega

/-- Bytes behind whole bytes. -/
theorem list_append {b : Bits} (h : b.valid = 0) (bytes : ByteArray) :
    ({ b with bytes := b.bytes ++ bytes } : Bits).list = b.list ++ bytesBits bytes := by
  unfold list
  dsimp only
  rw [h, bytesBits_append]
  simp [numberBits]

end Bits

end Compression.Encoders.Zlib
