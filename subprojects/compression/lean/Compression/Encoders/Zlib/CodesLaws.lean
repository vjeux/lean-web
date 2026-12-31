import Compression.Encoders.Zlib.BitsLaws
import Compression.Kraft

/-!
# The codes that zlib sends are those of RFC 1951

`gen_codes` turns the bits of each code around, since `send_bits` writes the lowest bit first and a code is read from its first bit on. What is sent for a symbol is then the code that §3.2.2 gives it.
-/

namespace Compression.Encoders.Zlib

theorem reverseBits_lt : ∀ length code : Nat, reverseBits length code < 2 ^ length
  | 0, _ => by simp [reverseBits]
  | length + 1, code => by
    have := reverseBits_lt length (code / 2)
    rw [reverseBits, Nat.pow_succ]
    have : code % 2 < 2 := Nat.mod_lt _ (by decide)
    have : code % 2 * 2 ^ length ≤ 1 * 2 ^ length := Nat.mul_le_mul_right _ (by omega)
    omega

theorem testBit_reverseBits : ∀ (length code i : Nat), i < length → (reverseBits length code).testBit i = code.testBit (length - 1 - i)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | length + 1, code, i, h => by
    have small := reverseBits_lt length (code / 2)
    rw [reverseBits, Nat.mul_comm, Nat.add_comm, Nat.testBit_two_pow_mul_add _ small]
    split
    · next hi =>
      rw [testBit_reverseBits length _ i hi, Nat.testBit_div_two]
      congr 1
      omega
    · next hi =>
      have : i = length := by omega
      subst this
      rw [Nat.sub_self, Nat.add_sub_cancel, Nat.sub_self, Nat.testBit_zero, Nat.testBit_zero, Nat.mod_mod]

theorem getElem_codeBits : ∀ (length code i : Nat) (h : i < (codeBits length code).length), (codeBits length code)[i] = code.testBit (length - 1 - i)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | length + 1, code, 0, _ => by simp [codeBits]
  | length + 1, code, i + 1, h => by
    have h' : i < (codeBits length code).length := by simpa [codeBits] using h
    simp only [codeBits, List.getElem_cons_succ]
    rw [getElem_codeBits length code i h']
    congr 1
    omega

/-- What `send_bits` writes for a code that was turned around is the code from its first bit on. -/
theorem numberBits_reverseBits (length code : Nat) : numberBits length (reverseBits length code) = codeBits length code := by
  apply List.ext_getElem
  · rw [numberBits_length, codeBits_length]
  · intro i h1 h2
    rw [getElem_codeBits]
    have h1' : i < length := by simpa [numberBits_length] using h1
    simp only [numberBits, List.getElem_map, List.getElem_range]
    exact testBit_reverseBits length code i h1'

/-- The codes of zlib, beside those of the text: the symbol of a place has the bits that `assignCodes` gives it. -/
theorem genCodesFrom_spec : ∀ (lengths : List Nat) (next : Array Nat) (s n : Nat), n < lengths.length → lengths.getD n 0 ≠ 0 →
    let code := (genCodesFrom next lengths).getD n (0, 0)
    code.2 = lengths.getD n 0 ∧ code.1 < 2 ^ code.2 ∧ (s + n, numberBits code.2 code.1) ∈ assignCodes next s lengths
  | [], _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | 0 :: lengths, next, s, 0, _, h => absurd rfl h
  | 0 :: lengths, next, s, n + 1, h, h0 => by
    have := genCodesFrom_spec lengths next (s + 1) n (by simpa using h) (by simpa using h0)
    rw [Nat.add_right_comm, Nat.add_assoc] at this
    simpa [genCodesFrom, assignCodes] using this
  | (l + 1) :: lengths, next, s, 0, _, _ => by
    simp only [genCodesFrom, assignCodes, List.getD_cons_zero]
    refine ⟨trivial, reverseBits_lt _ _, ?_⟩
    rw [numberBits_reverseBits]
    exact List.mem_cons_self ..
  | (l + 1) :: lengths, next, s, n + 1, h, h0 => by
    have := genCodesFrom_spec lengths (next.set! (l + 1) (next[l + 1]! + 1)) (s + 1) n (by simpa using h) (by simpa using h0)
    rw [Nat.add_right_comm] at this
    simp only [genCodesFrom, assignCodes, List.getD_cons_succ]
    exact ⟨this.1, this.2.1, List.mem_cons_of_mem _ this.2.2⟩

theorem genCodesFrom_length : ∀ (lengths : List Nat) (next : Array Nat), (genCodesFrom next lengths).length = lengths.length
  | [], _ => rfl
  | 0 :: lengths, next => by simp [genCodesFrom, genCodesFrom_length lengths]
  | (l + 1) :: lengths, next => by simp [genCodesFrom, genCodesFrom_length lengths]

/-- Codes as zlib keeps them, each a number and how many bits it has, are those of a code when what is sent for each symbol that comes up leads to it. -/
def Sends (codes : Array (Nat × Nat)) (c : Code) (s : Nat) : Prop :=
  codes[s]!.1 < 2 ^ codes[s]!.2 ∧ c.Leads (numberBits codes[s]!.2 codes[s]!.1) s

/-- spec 062 FR17: what `gen_codes` gives from the lengths of a code is that code. -/
theorem genCodes_sends {lengths : List Nat} {c : Code} (hc : Code.ofLengths 15 lengths = some c) {s : Nat} (hs : s < lengths.length)
    (h0 : lengths.getD s 0 ≠ 0) : Sends (genCodes lengths) c s := by
  have ⟨_, h2, h3⟩ := genCodesFrom_spec lengths (0 :: smallestCodes lengths 15 1 0).toArray 0 s hs h0
  have at_ : (genCodes lengths)[s]! = (genCodesFrom (0 :: smallestCodes lengths 15 1 0).toArray lengths).getD s (0, 0) := by
    unfold genCodes
    rw [getElem!_pos _ _ (by rw [List.size_toArray, genCodesFrom_length]; exact hs), List.getElem_toArray, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [genCodesFrom_length]; exact hs)]
    rfl
  unfold Sends
  rw [at_]
  rw [Nat.zero_add] at h3
  exact ⟨h2, Code.leads_ofLengths hc _ h3⟩

/-- The same for the code of the lengths, whose codes have at most seven bits: they are the same as with fifteen. -/
theorem smallestCodes_more (lengths : List Nat) : ∀ (left more length code : Nat),
    smallestCodes lengths (left + more) length code = smallestCodes lengths left length code ++
      (smallestCodes lengths (left + more) length code).drop left
  | 0, _, _, _ => by simp [smallestCodes]
  | left + 1, more, length, code => by
    rw [show left + 1 + more = (left + more) + 1 by omega, smallestCodes, smallestCodes, List.cons_append, List.drop_succ_cons]
    exact congrArg _ (smallestCodes_more lengths left more _ _)

end Compression.Encoders.Zlib
