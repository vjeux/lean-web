import Crypto.Cipher.Block

/-!
# AES

FIPS 197: a block cipher with keys of 128, 192 or 256 bits.
-/

namespace Crypto.Aes

/-- The product with {02} in GF(2^8), of a byte as a polynomial (4.2, 4.5). -/
@[inline] def xtimes (b : UInt8) : UInt8 := b <<< 1 ^^^ (if b < 0x80 then 0 else 0x1b)

/-- The products with {0e}, {0b}, {0d} and {09}, from {02} • b, {04} • b and {08} • b (4.5). -/
@[inline] def times14 (b : UInt8) : UInt8 := let b2 := xtimes b; let b4 := xtimes b2; xtimes b4 ^^^ b4 ^^^ b2
@[inline, inherit_doc times14] def times11 (b : UInt8) : UInt8 := let b2 := xtimes b; xtimes (xtimes b2) ^^^ b2 ^^^ b
@[inline, inherit_doc times14] def times13 (b : UInt8) : UInt8 := let b4 := xtimes (xtimes b); xtimes b4 ^^^ b4 ^^^ b
@[inline, inherit_doc times14] def times9 (b : UInt8) : UInt8 := xtimes (xtimes (xtimes b)) ^^^ b

/-- The bytes that the rows of a table are, each row a number of 16 bytes. -/
def table (rows : List Nat) : ByteArray := rows.foldl (fun bytes row => bytes ++ ofNatBE 16 row) .empty

/-- The values of the S-box (Table 4), which 5.1.1 defines: see `Crypto.Test.Aes.sbox_values`. -/
def sboxTable : ByteArray := table [
  0x637c777bf26b6fc53001672bfed7ab76, 0xca82c97dfa5947f0add4a2af9ca472c0, 0xb7fd9326363ff7cc34a5e5f171d83115,
  0x04c723c31896059a071280e2eb27b275, 0x09832c1a1b6e5aa0523bd6b329e32f84, 0x53d100ed20fcb15b6acbbe394a4c58cf,
  0xd0efaafb434d338545f9027f503c9fa8, 0x51a3408f929d38f5bcb6da2110fff3d2, 0xcd0c13ec5f974417c4a77e3d645d1973,
  0x60814fdc222a908846eeb814de5e0bdb, 0xe0323a0a4906245cc2d3ac629195e479, 0xe7c8376d8dd54ea96c56f4ea657aae08,
  0xba78252e1ca6b4c6e8dd741f4bbd8b8a, 0x703eb5664803f60e613557b986c11d9e, 0xe1f8981169d98e949b1e87e9ce5528df,
  0x8ca1890dbfe6426841992d0fb054bb16]

/-- The values of the inverse of the S-box (Table 6). -/
def invSboxTable : ByteArray := table [
  0x52096ad53036a538bf40a39e81f3d7fb, 0x7ce339829b2fff87348e4344c4dee9cb, 0x547b9432a6c2233dee4c950b42fac34e,
  0x082ea16628d924b2765ba2496d8bd125, 0x72f8f66486689816d4a45ccc5d65b692, 0x6c704850fdedb9da5e154657a78d9d84,
  0x90d8ab008cbcd30af7e45805b8b34506, 0xd02c1e8fca3f0f02c1afbd0301138a6b, 0x3a9111414f67dcea97f2cfcef0b4e673,
  0x96ac7422e7ad3585e2f937e81c75df6e, 0x47f11a711d29c5896fb7620eaa18be1b, 0xfc563e4bc6d279209adbc0fe78cd5af4,
  0x1fdda8338807c731b11210592780ec5f, 0x60517fa919b54a0d2de57a9f93c99cef, 0xa0e03b4dae2af5b0c8ebbb3c83539961,
  0x172b047eba77d626e169146355210c7d]

/-- SBOX() (5.1.1). -/
@[inline] def sbox (b : UInt8) : UInt8 := sboxTable[b.toNat]!

/-- INVSBOX() (5.3.2). -/
@[inline] def invSbox (b : UInt8) : UInt8 := invSboxTable[b.toNat]!

/-- Four bytes: a word of the key schedule, or a column of the state from its row 0 to its row 3 (3.5). -/
structure Word where
  (a0 a1 a2 a3 : UInt8)
deriving DecidableEq

namespace Word

@[inline] def xor (v w : Word) : Word := ⟨v.a0 ^^^ w.a0, v.a1 ^^^ w.a1, v.a2 ^^^ w.a2, v.a3 ^^^ w.a3⟩

/-- ROTWORD() (5.10). -/
@[inline] def rot (w : Word) : Word := ⟨w.a1, w.a2, w.a3, w.a0⟩

/-- SUBWORD() (5.11). -/
@[inline] def sub (w : Word) : Word := ⟨sbox w.a0, sbox w.a1, sbox w.a2, sbox w.a3⟩

/-- INVSBOX() on each byte. -/
@[inline] def invSub (w : Word) : Word := ⟨invSbox w.a0, invSbox w.a1, invSbox w.a2, invSbox w.a3⟩

/-- MIXCOLUMNS() on a column (5.8), where {03} • b is ({02} • b) ⊕ b. -/
@[inline] def mix (w : Word) : Word :=
  let (b0, b1, b2, b3) := (xtimes w.a0, xtimes w.a1, xtimes w.a2, xtimes w.a3)
  ⟨b0 ^^^ (b1 ^^^ w.a1) ^^^ w.a2 ^^^ w.a3, w.a0 ^^^ b1 ^^^ (b2 ^^^ w.a2) ^^^ w.a3,
   w.a0 ^^^ w.a1 ^^^ b2 ^^^ (b3 ^^^ w.a3), (b0 ^^^ w.a0) ^^^ w.a1 ^^^ w.a2 ^^^ b3⟩

/-- INVMIXCOLUMNS() on a column (5.15). -/
@[inline] def invMix (w : Word) : Word :=
  ⟨times14 w.a0 ^^^ times11 w.a1 ^^^ times13 w.a2 ^^^ times9 w.a3,
   times9 w.a0 ^^^ times14 w.a1 ^^^ times11 w.a2 ^^^ times13 w.a3,
   times13 w.a0 ^^^ times9 w.a1 ^^^ times14 w.a2 ^^^ times11 w.a3,
   times11 w.a0 ^^^ times13 w.a1 ^^^ times9 w.a2 ^^^ times14 w.a3⟩

/-- The word whose bits are those of the four bytes, from the first bit on. -/
@[inline] def toUInt32 (w : Word) : UInt32 := wordBE w.a0 w.a1 w.a2 w.a3

@[inline] def ofUInt32 (w : UInt32) : Word := ⟨(w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8⟩

end Word

/-- The state, by columns (3.4, 3.5); a round key is one too. -/
structure State where
  (v0 v1 v2 v3 : Word)
deriving DecidableEq

namespace State

/-- ADDROUNDKEY() (5.1.4), its own inverse. -/
@[inline] def addRoundKey (s k : State) : State := ⟨s.v0.xor k.v0, s.v1.xor k.v1, s.v2.xor k.v2, s.v3.xor k.v3⟩

/-- SUBBYTES() (5.1.1). -/
@[inline] def subBytes (s : State) : State := ⟨s.v0.sub, s.v1.sub, s.v2.sub, s.v3.sub⟩

/-- SHIFTROWS() (5.5): in the row `r` of the column `c` comes what was in the column `c + r`. -/
@[inline] def shiftRows (s : State) : State :=
  ⟨⟨s.v0.a0, s.v1.a1, s.v2.a2, s.v3.a3⟩, ⟨s.v1.a0, s.v2.a1, s.v3.a2, s.v0.a3⟩,
   ⟨s.v2.a0, s.v3.a1, s.v0.a2, s.v1.a3⟩, ⟨s.v3.a0, s.v0.a1, s.v1.a2, s.v2.a3⟩⟩

/-- MIXCOLUMNS() (5.1.3). -/
@[inline] def mixColumns (s : State) : State := ⟨s.v0.mix, s.v1.mix, s.v2.mix, s.v3.mix⟩

/-- INVSUBBYTES() (5.3.2). -/
@[inline] def invSubBytes (s : State) : State := ⟨s.v0.invSub, s.v1.invSub, s.v2.invSub, s.v3.invSub⟩

/-- INVSHIFTROWS() (5.12): in the row `r` of the column `c` comes what was in the column `c - r`. -/
@[inline] def invShiftRows (s : State) : State :=
  ⟨⟨s.v0.a0, s.v3.a1, s.v2.a2, s.v1.a3⟩, ⟨s.v1.a0, s.v0.a1, s.v3.a2, s.v2.a3⟩,
   ⟨s.v2.a0, s.v1.a1, s.v0.a2, s.v3.a3⟩, ⟨s.v3.a0, s.v2.a1, s.v1.a2, s.v0.a3⟩⟩

/-- INVMIXCOLUMNS() (5.3.3). -/
@[inline] def invMixColumns (s : State) : State := ⟨s.v0.invMix, s.v1.invMix, s.v2.invMix, s.v3.invMix⟩

/-- The state that a block is copied to (3.6). -/
@[inline] def ofBlock (b : Block) : State :=
  ⟨.ofUInt32 (b.high >>> 32).toUInt32, .ofUInt32 b.high.toUInt32, .ofUInt32 (b.low >>> 32).toUInt32, .ofUInt32 b.low.toUInt32⟩

/-- The block that a state is copied to (3.7). -/
@[inline] def toBlock (s : State) : Block :=
  ⟨s.v0.toUInt32.toUInt64 <<< 32 ||| s.v1.toUInt32.toUInt64, s.v2.toUInt32.toUInt64 <<< 32 ||| s.v3.toUInt32.toUInt64⟩

end State

/-! ## The key schedule (5.2) -/

/-- The first word of a key schedule from `n` more words on, where `w` has the ones before them (Algorithm 2, lines 7 to 16).
`nk` is Nk, and `rcon` the first byte of the next round constant. -/
def expandWords (nk : Nat) : (n : Nat) → (rcon : UInt8) → Array Word → Array Word
  | 0, _, w => w
  | n + 1, rcon, w =>
    let zero : Word := ⟨0, 0, 0, 0⟩
    let i := w.size
    let temp := w.getD (i - 1) zero
    let before := w.getD (i - nk) zero
    if i % nk = 0 then expandWords nk n (xtimes rcon) (w.push (before.xor (temp.rot.sub.xor ⟨rcon, 0, 0, 0⟩)))
    else if 6 < nk ∧ i % nk = 4 then expandWords nk n rcon (w.push (before.xor temp.sub))
    else expandWords nk n rcon (w.push (before.xor temp))

/-- KEYEXPANSION() (5.2): the round keys for `rounds` rounds, one more than there are rounds. -/
def expandKey (key : ByteArray) (rounds : Nat) : List State :=
  let nk := key.size / 4
  let word := fun i => (⟨key[4 * i]!, key[4 * i + 1]!, key[4 * i + 2]!, key[4 * i + 3]!⟩ : Word)
  let w := expandWords nk (4 * (rounds + 1) - nk) 0x01 (Array.ofFn fun i : Fin nk => word i)
  let get := fun i => w.getD i ⟨0, 0, 0, 0⟩
  (List.range (rounds + 1)).map fun r => ⟨get (4 * r), get (4 * r + 1), get (4 * r + 2), get (4 * r + 3)⟩

/-! ## The cipher and its inverse -/

/-- The rounds that a list of round keys is for, the last of them without MIXCOLUMNS() (Algorithm 1, lines 4 to 12). -/
def rounds : List State → State → State
  | [], s => s
  | [k], s => (s.subBytes.shiftRows).addRoundKey k
  | k :: ks, s => rounds ks ((s.subBytes.shiftRows.mixColumns).addRoundKey k)

/-- CIPHER() (Algorithm 1), with the round keys. -/
def cipher (keys : List State) (s : State) : State :=
  match keys with
  | [] => s
  | k :: ks => rounds ks (s.addRoundKey k)

/-- The rounds of the inverse that a list of round keys is for, the last one first (Algorithm 3, lines 4 to 12). -/
def invRounds : List State → State → State
  | [], s => s
  | [k], s => (s.invShiftRows.invSubBytes).addRoundKey k
  | k :: ks, s => invRounds ks ((s.invShiftRows.invSubBytes).addRoundKey k).invMixColumns

/-- INVCIPHER() (Algorithm 3), with the round keys from the last one to the first. -/
def invCipher (reversed : List State) (s : State) : State :=
  match reversed with
  | [] => s
  | k :: ks => invRounds ks (s.addRoundKey k)

/-! ## The inverse undoes the cipher, and the cipher its inverse -/

set_option maxRecDepth 100000 in
theorem map_invSbox : sboxTable.data.toList.map invSbox = (List.range 256).map Nat.toUInt8 := by decide +kernel

set_option maxRecDepth 100000 in
theorem map_sbox : invSboxTable.data.toList.map sbox = (List.range 256).map Nat.toUInt8 := by decide +kernel

/-- What a function makes of the entry of a table for `b`, from what it makes of the whole table. `g b` is that entry. -/
theorem of_map {table : ByteArray} {f g : UInt8 → UInt8} (h : table.data.toList.map f = (List.range 256).map Nat.toUInt8)
    (hg : ∀ b, g b = table[b.toNat]!) (b : UInt8) : f (g b) = b := by
  have lt : b.toNat < 256 := b.toNat_lt
  have size : table.data.toList.length = 256 := by simpa using congrArg List.length h
  have at_b : (table.data.toList.map f)[b.toNat]'(by simp [size, lt]) = b := by simp [h]
  rw [List.getElem_map] at at_b
  rw [hg, getElem!_eq_getElem (by show b.toNat < table.data.size; rw [← Array.length_toList, size]; exact lt)]
  exact at_b

theorem invSbox_sbox (b : UInt8) : invSbox (sbox b) = b := of_map map_invSbox (fun _ => by unfold sbox; rfl) b
theorem sbox_invSbox (b : UInt8) : sbox (invSbox b) = b := of_map map_sbox (fun _ => by unfold invSbox; rfl) b

theorem xor_cancel_left (a b : UInt8) : a ^^^ (a ^^^ b) = b := by rw [← UInt8.xor_assoc, UInt8.xor_self, UInt8.zero_xor]
theorem xor_left_comm (a b c : UInt8) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← UInt8.xor_assoc, ← UInt8.xor_assoc, UInt8.xor_comm a]

/-- Multiplication with {02} is linear. -/
theorem xtimes_xor (a b : UInt8) : xtimes (a ^^^ b) = xtimes a ^^^ xtimes b := by
  have high (x : UInt8) : (x < 0x80) = (x.toBitVec.msb = false) := by
    rw [UInt8.lt_iff_toBitVec_lt, BitVec.lt_def, BitVec.msb_eq_decide]
    simp
  have shift : (a ^^^ b) <<< 1 = a <<< 1 ^^^ b <<< 1 := by
    apply UInt8.toBitVec_inj.mp
    simp [BitVec.shiftLeft_xor_distrib]
  simp only [xtimes, high, UInt8.toBitVec_xor, BitVec.msb_xor, shift]
  cases a.toBitVec.msb <;> cases b.toBitVec.msb <;>
    simp [UInt8.xor_assoc, UInt8.xor_comm, xor_left_comm]

namespace Word

@[simp] theorem xor_xor_self (v w : Word) : (v.xor w).xor w = v := by simp [xor, UInt8.xor_assoc]

/-- Sums of products of one byte, with every pair of equal terms taken away. -/
local macro "sums" : tactic => `(tactic| simp only [times14, times11, times13, times9, xtimes_xor, UInt8.xor_assoc,
  UInt8.xor_comm, xor_left_comm, xor_cancel_left, UInt8.xor_self, UInt8.xor_zero, UInt8.zero_xor])

theorem times_xor (a b : UInt8) : times14 (a ^^^ b) = times14 a ^^^ times14 b ∧ times11 (a ^^^ b) = times11 a ^^^ times11 b ∧
    times13 (a ^^^ b) = times13 a ^^^ times13 b ∧ times9 (a ^^^ b) = times9 a ^^^ times9 b := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> sums

/-- A row of the product of the two matrices, on a column: what each byte adds to it, and that only the first one stays. -/
theorem invMix_mix_byte (a b c d : UInt8) :
    times14 (xtimes a ^^^ (xtimes b ^^^ b) ^^^ c ^^^ d) ^^^ times11 (a ^^^ xtimes b ^^^ (xtimes c ^^^ c) ^^^ d) ^^^
      times13 (a ^^^ b ^^^ xtimes c ^^^ (xtimes d ^^^ d)) ^^^ times9 ((xtimes a ^^^ a) ^^^ b ^^^ c ^^^ xtimes d) = a := by
  have ha : times14 (xtimes a) ^^^ times11 a ^^^ times13 a ^^^ (times9 (xtimes a) ^^^ times9 a) = a := by sums
  have hb : times14 (xtimes b) ^^^ times14 b ^^^ times11 (xtimes b) ^^^ times13 b ^^^ times9 b = 0 := by sums
  have hc : times14 c ^^^ times11 (xtimes c) ^^^ times11 c ^^^ times13 (xtimes c) ^^^ times9 c = 0 := by sums
  have hd : times14 d ^^^ times11 d ^^^ times13 (xtimes d) ^^^ times13 d ^^^ times9 (xtimes d) = 0 := by sums
  simp only [(times_xor _ _).1, (times_xor _ _).2.1, (times_xor _ _).2.2.1, (times_xor _ _).2.2.2]
  refine Eq.trans (b := (times14 (xtimes a) ^^^ times11 a ^^^ times13 a ^^^ (times9 (xtimes a) ^^^ times9 a)) ^^^
    (times14 (xtimes b) ^^^ times14 b ^^^ times11 (xtimes b) ^^^ times13 b ^^^ times9 b) ^^^
    (times14 c ^^^ times11 (xtimes c) ^^^ times11 c ^^^ times13 (xtimes c) ^^^ times9 c) ^^^
    (times14 d ^^^ times11 d ^^^ times13 (xtimes d) ^^^ times13 d ^^^ times9 (xtimes d))) (by ac_rfl) ?_
  rw [ha, hb, hc, hd]
  simp

@[inherit_doc invMix_mix_byte] theorem mix_invMix_byte (a b c d : UInt8) :
    xtimes (times14 a ^^^ times11 b ^^^ times13 c ^^^ times9 d) ^^^
      (xtimes (times9 a ^^^ times14 b ^^^ times11 c ^^^ times13 d) ^^^ (times9 a ^^^ times14 b ^^^ times11 c ^^^ times13 d)) ^^^
      (times13 a ^^^ times9 b ^^^ times14 c ^^^ times11 d) ^^^ (times11 a ^^^ times13 b ^^^ times9 c ^^^ times14 d) = a := by
  have ha : xtimes (times14 a) ^^^ xtimes (times9 a) ^^^ times9 a ^^^ times13 a ^^^ times11 a = a := by sums
  have hb : xtimes (times11 b) ^^^ xtimes (times14 b) ^^^ times14 b ^^^ times9 b ^^^ times13 b = 0 := by sums
  have hc : xtimes (times13 c) ^^^ xtimes (times11 c) ^^^ times11 c ^^^ times14 c ^^^ times9 c = 0 := by sums
  have hd : xtimes (times9 d) ^^^ xtimes (times13 d) ^^^ times13 d ^^^ times11 d ^^^ times14 d = 0 := by sums
  simp only [xtimes_xor]
  refine Eq.trans (b := (xtimes (times14 a) ^^^ xtimes (times9 a) ^^^ times9 a ^^^ times13 a ^^^ times11 a) ^^^
    (xtimes (times11 b) ^^^ xtimes (times14 b) ^^^ times14 b ^^^ times9 b ^^^ times13 b) ^^^
    (xtimes (times13 c) ^^^ xtimes (times11 c) ^^^ times11 c ^^^ times14 c ^^^ times9 c) ^^^
    (xtimes (times9 d) ^^^ xtimes (times13 d) ^^^ times13 d ^^^ times11 d ^^^ times14 d)) (by ac_rfl) ?_
  rw [ha, hb, hc, hd]
  simp

/-- The other rows are the first one with the bytes turned. -/
theorem invMix_mix (w : Word) : w.mix.invMix = w := by
  refine congr (congr (congr (congrArg Word.mk ?_) ?_) ?_) ?_
  · exact invMix_mix_byte w.a0 w.a1 w.a2 w.a3
  · exact Eq.trans (by simp only [mix]; ac_rfl) (invMix_mix_byte w.a1 w.a2 w.a3 w.a0)
  · exact Eq.trans (by simp only [mix]; ac_rfl) (invMix_mix_byte w.a2 w.a3 w.a0 w.a1)
  · exact Eq.trans (by simp only [mix]; ac_rfl) (invMix_mix_byte w.a3 w.a0 w.a1 w.a2)

@[inherit_doc invMix_mix] theorem mix_invMix (w : Word) : w.invMix.mix = w := by
  refine congr (congr (congr (congrArg Word.mk ?_) ?_) ?_) ?_
  · exact mix_invMix_byte w.a0 w.a1 w.a2 w.a3
  · exact Eq.trans (by simp only [invMix]; ac_rfl) (mix_invMix_byte w.a1 w.a2 w.a3 w.a0)
  · exact Eq.trans (by simp only [invMix]; ac_rfl) (mix_invMix_byte w.a2 w.a3 w.a0 w.a1)
  · exact Eq.trans (by simp only [invMix]; ac_rfl) (mix_invMix_byte w.a3 w.a0 w.a1 w.a2)

@[simp] theorem ofUInt32_toUInt32 (w : Word) : ofUInt32 w.toUInt32 = w := by
  simp [ofUInt32, toUInt32, bytes_wordBE]

@[simp] theorem toUInt32_ofUInt32 (w : UInt32) : (ofUInt32 w).toUInt32 = w := wordBE_bytes w

end Word

namespace State

@[simp] theorem addRoundKey_addRoundKey (s k : State) : (s.addRoundKey k).addRoundKey k = s := by simp [addRoundKey]

@[simp] theorem invMixColumns_mixColumns (s : State) : s.mixColumns.invMixColumns = s := by
  simp [mixColumns, invMixColumns, Word.invMix_mix]

@[simp] theorem mixColumns_invMixColumns (s : State) : s.invMixColumns.mixColumns = s := by
  simp [mixColumns, invMixColumns, Word.mix_invMix]

@[simp] theorem inv_subBytes_shiftRows (s : State) : s.subBytes.shiftRows.invShiftRows.invSubBytes = s := by
  simp [subBytes, shiftRows, invShiftRows, invSubBytes, Word.sub, Word.invSub, invSbox_sbox]

@[simp] theorem subBytes_shiftRows_inv (s : State) : s.invShiftRows.invSubBytes.subBytes.shiftRows = s := by
  simp [subBytes, shiftRows, invShiftRows, invSubBytes, Word.sub, Word.invSub, sbox_invSbox]

@[simp] theorem ofBlock_toBlock (s : State) : ofBlock s.toBlock = s := by
  simp only [ofBlock, toBlock, high_half, low_half, Word.ofUInt32_toUInt32]

@[simp] theorem toBlock_ofBlock (b : Block) : (ofBlock b).toBlock = b := by
  simp only [ofBlock, toBlock, halves, Word.toUInt32_ofUInt32]

end State

/-- The rounds with some more keys after them, undone as far as those before them. -/
theorem invCipher_rounds (ks rest : List State) (h : ks ≠ []) (h' : rest ≠ []) (s : State) :
    invCipher (ks.reverse ++ rest) (rounds ks s) = invRounds rest s.subBytes.shiftRows := by
  induction ks generalizing rest s with
  | nil => exact absurd rfl h
  | cons k ks ih =>
    cases ks with
    | nil => simp [rounds, invCipher]
    | cons k' ks =>
      rw [List.reverse_cons, List.append_assoc, rounds, ih _ (by simp) (by simp)]
      · cases rest with
        | nil => exact absurd rfl h'
        | cons r rest => simp [invRounds]
      · simp

/-- spec 063 FR5: the inverse of the cipher undoes the cipher, for any round keys. -/
theorem invCipher_cipher (keys : List State) (s : State) : invCipher keys.reverse (cipher keys s) = s := by
  cases keys with
  | nil => rfl
  | cons k ks =>
    cases ks with
    | nil => simp [cipher, rounds, invCipher, invRounds]
    | cons k' ks =>
      rw [cipher, List.reverse_cons, invCipher_rounds _ _ (by simp) (by simp)]
      simp [invRounds]

/-- The rounds of the inverse, undone as far as the keys after them. -/
theorem cipher_invRounds (reversed ks : List State) (h : reversed ≠ []) (h' : ks ≠ []) (s : State) :
    cipher (reversed.reverse ++ ks) (invRounds reversed s) = rounds ks s.invShiftRows.invSubBytes := by
  induction reversed generalizing ks s with
  | nil => exact absurd rfl h
  | cons k reversed ih =>
    cases reversed with
    | nil => simp [invRounds, cipher]
    | cons k' reversed =>
      rw [List.reverse_cons, List.append_assoc, invRounds, ih _ (by simp) (by simp)]
      · cases ks with
        | nil => exact absurd rfl h'
        | cons r ks => simp [rounds]
      · simp

/-- The cipher undoes its inverse, for any round keys. -/
theorem cipher_invCipher (keys : List State) (s : State) : cipher keys (invCipher keys.reverse s) = s := by
  obtain ⟨reversed, rfl⟩ : ∃ reversed : List State, reversed.reverse = keys := ⟨keys.reverse, by simp⟩
  rw [List.reverse_reverse]
  cases reversed with
  | nil => rfl
  | cons k ks =>
    cases ks with
    | nil => simp [cipher, rounds, invCipher, invRounds]
    | cons k' ks =>
      rw [invCipher, List.reverse_cons, cipher_invRounds _ _ (by simp) (by simp)]
      simp [rounds]

/-- How many rounds there are for a key of so many bytes (Table 3); `none` for a key that AES does not have. -/
def roundsFor : (keyBytes : Nat) → Option Nat
  | 16 => some 10
  | 24 => some 12
  | 32 => some 14
  | _ => none

/-- AES-128, AES-192 or AES-256 under a key of 16, 24 or 32 bytes (5.1). -/
def withKey (key : ByteArray) : Option BlockCipher :=
  -- [RFC 3565: 1.1/14]
  (roundsFor key.size).map fun rounds =>
    let keys := expandKey key rounds
    let reversed := keys.reverse
    { encrypt := fun b => (cipher keys (.ofBlock b)).toBlock
      decrypt := fun b => (invCipher reversed (.ofBlock b)).toBlock
      decrypt_encrypt := fun b => by simp [reversed, invCipher_cipher]
      encrypt_decrypt := fun b => by simp [reversed, cipher_invCipher] }

/-! ## The equivalent inverse cipher (5.3.5) -/

/-- The modified key schedule dw of KEYEXPANSIONEIC() (Algorithm 5), here from the last round key to the first: INVMIXCOLUMNS() on all but the first and the last one. -/
def invSchedule : List State → List State
  | [] => []
  | k :: ks => k :: inner ks
where
  inner : List State → List State
    | [] => []
    | [k] => [k]
    | k :: ks => k.invMixColumns :: inner ks

/-- The rounds of EQINVCIPHER() (Algorithm 4, lines 4 to 12), in the order of those of CIPHER(). -/
def eqInvRounds : List State → State → State
  | [], s => s
  | [k], s => (s.invSubBytes.invShiftRows).addRoundKey k
  | k :: ks, s => eqInvRounds ks ((s.invSubBytes.invShiftRows.invMixColumns).addRoundKey k)

/-- EQINVCIPHER() (Algorithm 4), with the modified schedule from the last round key to the first. -/
def eqInvCipher (schedule : List State) (s : State) : State :=
  match schedule with
  | [] => s
  | k :: ks => eqInvRounds ks (s.addRoundKey k)

/-- The state that a ciphertext is decrypted to in this way, with the schedule of a key for so many rounds. -/
def eqInvBlock (key : ByteArray) (rounds : Nat) (b : Block) : Block := (eqInvCipher (invSchedule (expandKey key rounds).reverse) (.ofBlock b)).toBlock

/-- INVSUBBYTES() and INVSHIFTROWS() can change places. -/
theorem State.invShiftRows_invSubBytes (s : State) : s.invShiftRows.invSubBytes = s.invSubBytes.invShiftRows := by
  simp only [State.invShiftRows, State.invSubBytes, Word.invSub]

theorem Word.invMix_xor (v w : Word) : (v.xor w).invMix = v.invMix.xor w.invMix := by
  simp only [Word.invMix, Word.xor, times_xor, Word.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [UInt8.xor_assoc, xor_left_comm, UInt8.xor_comm]

/-- INVMIXCOLUMNS() is linear. -/
theorem State.invMixColumns_addRoundKey (s k : State) : (s.addRoundKey k).invMixColumns = s.invMixColumns.addRoundKey k.invMixColumns := by
  simp [State.invMixColumns, State.addRoundKey, Word.invMix_xor]

/-- spec 063 FR5: the equivalent inverse cipher is the inverse cipher (5.3.5). -/
theorem eqInvCipher_eq (reversed : List State) (s : State) : eqInvCipher (invSchedule reversed) s = invCipher reversed s := by
  have inner (ks : List State) (s : State) : eqInvRounds (invSchedule.inner ks) s = invRounds ks s := by
    induction ks generalizing s with
    | nil => rfl
    | cons k ks ih =>
      cases ks with
      | nil => simp [invSchedule.inner, eqInvRounds, invRounds, State.invShiftRows_invSubBytes]
      | cons k' ks =>
        have more : invSchedule.inner (k' :: ks) ≠ [] := by cases ks <;> simp [invSchedule.inner]
        rw [show invSchedule.inner (k :: k' :: ks) = k.invMixColumns :: invSchedule.inner (k' :: ks) from rfl]
        rw [eqInvRounds.eq_3 _ _ _ more, ih, show invRounds (k :: k' :: ks) s = invRounds (k' :: ks) ((s.invShiftRows.invSubBytes).addRoundKey k).invMixColumns from rfl,
          State.invMixColumns_addRoundKey, State.invShiftRows_invSubBytes]
  cases reversed with
  | nil => rfl
  | cons k ks => rw [invSchedule, eqInvCipher, inner, invCipher]

end Crypto.Aes
