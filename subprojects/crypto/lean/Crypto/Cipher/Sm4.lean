import Crypto.Cipher.Feistel
import Crypto.Cipher.Gen.Sm4

/-!
# SM4

GB/T 32907-2016: a block cipher with keys of 128 bits. It changes one word of four in each of its 32 rounds.
-/

namespace Crypto.Sm4

/-- The S-box (GB/T 32907-2016, 6.2). -/
@[inline] def sbox (b : UInt8) : UInt8 := Gen.sbox[b.toNat]!

/-- The nonlinear transformation τ: four bytes, each through the S-box (6.2). -/
@[inline] def tau (a : UInt32) : UInt32 :=
  wordBE (sbox (a >>> 24).toUInt8) (sbox (a >>> 16).toUInt8) (sbox (a >>> 8).toUInt8) (sbox a.toUInt8)

/-- The linear transformation L (6.2). -/
@[inline] def l (b : UInt32) : UInt32 := b ^^^ rotl32 b 2 ^^^ rotl32 b 10 ^^^ rotl32 b 18 ^^^ rotl32 b 24

/-- What takes its place in the key expansion, L′ (7.3). -/
@[inline] def l' (b : UInt32) : UInt32 := b ^^^ rotl32 b 13 ^^^ rotl32 b 23

/-- Four words: X_i to X_(i + 3) of 7.1, or K_i to K_(i + 3) of 7.3. -/
structure State where
  (x0 x1 x2 x3 : UInt32)
deriving DecidableEq

/-- A round (6.1, 7.1): F gives the next word, and the first one falls out. -/
@[inline] def round (rk : UInt32) (s : State) : State := ⟨s.x1, s.x2, s.x3, s.x0 ^^^ l (tau (s.x1 ^^^ s.x2 ^^^ s.x3 ^^^ rk))⟩

/-- The reverse transformation R (7.1). -/
def State.reverse (s : State) : State := ⟨s.x3, s.x2, s.x1, s.x0⟩

/-- Four words from a block, the first bits first, and back. -/
def State.ofBlock (b : Block) : State := ⟨(b.high >>> 32).toUInt32, b.high.toUInt32, (b.low >>> 32).toUInt32, b.low.toUInt32⟩
@[inherit_doc State.ofBlock] def State.toBlock (s : State) : Block :=
  ⟨s.x0.toUInt64 <<< 32 ||| s.x1.toUInt64, s.x2.toUInt64 <<< 32 ||| s.x3.toUInt64⟩

/-- The round keys from K_i to K_(i + 3) on, one for each of the constants that are left (7.3). -/
def expand : (ck : List UInt32) → State → List UInt32
  | [], _ => []
  | ck :: rest, s =>
    let next := s.x0 ^^^ l' (tau (s.x1 ^^^ s.x2 ^^^ s.x3 ^^^ ck))
    next :: expand rest ⟨s.x1, s.x2, s.x3, next⟩

/-- The 32 round keys of a cipher key (7.3): the key expansion begins with its words and the system parameter. -/
def roundKeys (mk : State) : List UInt32 :=
  match Gen.fk with
  | [fk0, fk1, fk2, fk3] => expand Gen.ck ⟨mk.x0 ^^^ fk0, mk.x1 ^^^ fk1, mk.x2 ^^^ fk2, mk.x3 ^^^ fk3⟩
  | _ => []

/-- 32 rounds and the reverse transformation (7.1). Decryption is the same with the round keys from the last to the first (7.2). -/
def apply (keys : List UInt32) (b : Block) : Block := (Feistel.run round keys (.ofBlock b)).reverse.toBlock

@[simp] theorem ofBlock_toBlock (s : State) : State.ofBlock s.toBlock = s := by simp only [State.ofBlock, State.toBlock, high_half, low_half]
@[simp] theorem toBlock_ofBlock (b : Block) : (State.ofBlock b).toBlock = b := by simp only [State.ofBlock, State.toBlock, halves]
@[simp] theorem reverse_reverse (s : State) : s.reverse.reverse = s := rfl

theorem round_round (rk : UInt32) (s : State) : round rk (round rk s).reverse = s.reverse := by
  have order : s.x3 ^^^ s.x2 ^^^ s.x1 ^^^ rk = s.x1 ^^^ s.x2 ^^^ s.x3 ^^^ rk := by
    rw [UInt32.xor_comm s.x3, UInt32.xor_comm _ s.x1, ← UInt32.xor_assoc]
  simp only [round, State.reverse, order, UInt32.xor_assoc _ (l _) (l _), UInt32.xor_self, UInt32.xor_zero]

/-- spec 063 FR5: decryption is encryption with the round keys in the other order (7.2). -/
theorem apply_apply (keys : List UInt32) (b : Block) : apply keys.reverse (apply keys b) = b := by
  have back := Feistel.run_turn (other := id) round_round keys (.ofBlock b)
  rw [List.map_id] at back
  simp [apply, back]

/-- SM4 under a key of 16 bytes. -/
def withKey (key : ByteArray) : Option BlockCipher :=
  if key.size = 16 then
    let keys := roundKeys (.ofBlock (Block.read key 0))
    let reversed := keys.reverse
    some {
      encrypt := apply keys
      decrypt := apply reversed
      decrypt_encrypt := apply_apply keys
      encrypt_decrypt := fun b => by
        have := apply_apply keys.reverse b
        rwa [List.reverse_reverse] at this }
  else none

end Crypto.Sm4
