import Crypto.Cipher.Gen.Rc2
import Crypto.Cipher.TripleDesWrap

/-!
# RC2

RFC 2268: a cipher with blocks of 64 bits and keys of 1 to 128 bytes, of which fewer bits can count than there are. Old messages of CMS have it, and the envelopes of old PDF files, and nothing else here (spec 063 DEC-3). Its key wrap is that of RFC 3217, 4.
-/

namespace Crypto.Rc2

/-- The byte of PITABLE at a place (2). -/
def pi (i : UInt8) : UInt8 := Gen.piTable[i.toNat]!

/-- The first loop of the key's expansion (2): bytes behind those of the key, each of the one before it and of the one that stands as many places before as the key has bytes. -/
def lengthen (size : Nat) : (n : Nat) → ByteArray → ByteArray
  | 0, l => l
  | n + 1, l => lengthen size n (l.push (pi (l[l.size - 1]! + l[l.size - size]!)))

/-- The second loop (2): bytes in front of the last ones, each of the one behind it and of the one that stands `t8` places behind. -/
def backwards (t8 : Nat) : (n : Nat) → List UInt8 → List UInt8
  | 0, l => l
  | n + 1, l => backwards t8 n (pi (l.headD 0 ^^^ l.getD (t8 - 1) 0) :: l)

/-- The expanded key K[0] to K[63] (2), of which `bits`, T1, count. The step between the two loops leaves that many of the last bytes. -/
def expand (key : ByteArray) (bits : Nat) : Array UInt16 :=
  -- [RFC 2268: 2/11, 15]
  let t8 := (bits + 7) / 8
  -- [RFC 2268: 2/15, 18]
  let mask : UInt8 := (255 % 2 ^ (8 + bits - 8 * t8)).toUInt8
  -- [RFC 2268: 2/4, 14]
  let l := lengthen key.size (128 - key.size) key
  -- [RFC 2268: 2/31]
  let last := (l.extract (128 - t8) 128).toList
  let all := (backwards t8 (128 - t8) (pi (last.headD 0 &&& mask) :: last.drop 1)).toArray
  -- [RFC 2268: 2/3, 6; 3.5/6; 4.5/6]
  Array.ofFn fun i : Fin 64 => all[2 * i.val]!.toUInt16 + 256 * all[2 * i.val + 1]!.toUInt16

/-- The words R[0] to R[3], from the one that is changed next on. Every step puts the word that it changes behind the others, so that after four of them each is at its own place again. -/
structure State where
  (a b c d : UInt16)
deriving DecidableEq

/-- A word of 16 bits rotated to the left: `rol` (3). [RFC 2268: 3/2] -/
def rol (x : UInt16) (n : Nat) : UInt16 := ⟨x.toBitVec.rotateLeft n⟩
/-- And to the right: `ror` (4). [RFC 2268: 4/3] -/
def ror (x : UInt16) (n : Nat) : UInt16 := ⟨x.toBitVec.rotateRight n⟩

/-- A step: to mix a word up with the next one of the key and then rotate it by so many places (3.1), or to mash it (3.3). [RFC 2268: 3/1] -/
inductive Step where
  /-- [RFC 2268: 3/1] -/
  | mix (k : UInt16) (places : Nat)
  /-- [RFC 2268: 3/1] -/
  | mash

/-- What is added to a word R[i]: with b, c and d for R[i-3], R[i-2] and R[i-1] (3.1, 3.3). -/
def Step.addend (keys : Array UInt16) (b c d : UInt16) : Step → UInt16
  -- [RFC 2268: 3.1/4 to 6]
  | .mix k _ => k + (d &&& c) + (~~~d &&& b)
  -- [RFC 2268: 3.3/3, 4; 4.3/4]
  | .mash => keys[(d &&& 63).toNat]!

def Step.places : Step → Nat
  | .mix _ places => places
  | .mash => 0

/-- "Mix up R[i]" and "Mash R[i]" (3.1, 3.3). [RFC 2268: 3.1/4, 5, 7; 3.3/3] -/
def Step.apply (keys : Array UInt16) (s : State) (step : Step) : State := ⟨s.b, s.c, s.d, rol (s.a + step.addend keys s.b s.c s.d) step.places⟩

/-- "R-Mix up R[i]" and "R-Mash R[i]" (4.1, 4.3), which undo them. [RFC 2268: 4/1, 2; 4.1/3, 5 to 7; 4.3/3, 4] -/
def Step.undo (keys : Array UInt16) (s : State) (step : Step) : State := ⟨ror s.d step.places - step.addend keys s.a s.b s.c, s.a, s.b, s.c⟩

/-- The whole of an encryption (3.5): five mixing rounds, a mashing one, six, one and five. A round changes each of the words once, and a mixing one takes the next four words of the key and rotates by 1, 2, 3 and 5. -/
def steps (keys : Array UInt16) : List Step :=
  -- [RFC 2268: 3.1/8; 3.2/2; 3.5/2, 8]
  let mixing := fun (from_ rounds : Nat) => (List.range rounds).flatMap fun r => [1, 2, 3, 5].zipIdx.map fun (places, i) => Step.mix keys[4 * (from_ + r) + i]! places
  -- [RFC 2268: 3.4/2]
  let mashing := List.replicate 4 Step.mash
  -- [RFC 2268: 3.5/1, 10, 12, 14, 16, 18]
  mixing 0 5 ++ mashing ++ mixing 5 6 ++ mashing ++ mixing 11 5

/-- A word with its two bytes in the other order. -/
def swap (w : UInt16) : UInt16 := ⟨w.toBitVec.rotateLeft 8⟩

/-- The words of a block of eight bytes, the low byte of each before the high one, as those of a key (2). -/
def State.ofBlock (w : UInt64) : State := ⟨swap (w >>> 48).toUInt16, swap (w >>> 32).toUInt16, swap (w >>> 16).toUInt16, swap w.toUInt16⟩

def State.toBlock (s : State) : UInt64 := (swap s.a).toUInt64 <<< 48 ||| (swap s.b).toUInt64 <<< 32 ||| (swap s.c).toUInt64 <<< 16 ||| (swap s.d).toUInt64

/-! ## Decryption undoes encryption -/

theorem ror_rol (x : UInt16) (n : Nat) : ror (rol x n) n = x := by
  apply UInt16.toBitVec_inj.mp
  ext i h
  simp only [ror, rol, BitVec.getElem_rotateRight, BitVec.getElem_rotateLeft]
  split <;> split <;> first
    | omega
    | (congr 1; omega)

theorem rol_ror (x : UInt16) (n : Nat) : rol (ror x n) n = x := by
  apply UInt16.toBitVec_inj.mp
  ext i h
  simp only [ror, rol, BitVec.getElem_rotateRight, BitVec.getElem_rotateLeft]
  split <;> split <;> first
    | omega
    | (congr 1; omega)

theorem undo_apply (keys : Array UInt16) (s : State) (step : Step) : step.undo keys (step.apply keys s) = s := by
  simp only [Step.undo, Step.apply, ror_rol, UInt16.add_sub_cancel]

theorem apply_undo (keys : Array UInt16) (s : State) (step : Step) : step.apply keys (step.undo keys s) = s := by
  simp only [Step.undo, Step.apply, rol_ror, UInt16.sub_add_cancel]

/-- Steps one after the other, and then their inverses from the last to the first, change nothing; and so the other way round. -/
theorem foldl_reverse {f g : State → Step → State} (h : ∀ s step, g (f s step) step = s) (all : List Step) (s : State) : all.reverse.foldl g (all.foldl f s) = s := by
  induction all generalizing s with
  | nil => rfl
  | cons step all ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons (l := all), ih]
    exact h s step

theorem swap_swap (w : UInt16) : swap (swap w) = w := by
  apply UInt16.toBitVec_inj.mp
  ext i h
  simp only [swap, BitVec.getElem_rotateLeft]
  split <;> split <;> first
    | omega
    | (congr 1; omega)

/-- Four words of 16 bits are a word of 64, and come out of it again. -/
theorem word_of_four (a b c d : UInt16) :
    let w := a.toUInt64 <<< 48 ||| b.toUInt64 <<< 32 ||| c.toUInt64 <<< 16 ||| d.toUInt64
    (w >>> 48).toUInt16 = a ∧ (w >>> 32).toUInt16 = b ∧ (w >>> 16).toUInt16 = c ∧ w.toUInt16 = d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt16.toBitVec_inj.mp <;> ext i h <;>
    simp [BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth] <;> grind

theorem ofBlock_toBlock (s : State) : State.ofBlock s.toBlock = s := by
  obtain ⟨a, b, c, d⟩ := s
  have all := word_of_four (swap a) (swap b) (swap c) (swap d)
  simp only [State.ofBlock, State.toBlock] at *
  obtain ⟨ha, hb, hc, hd⟩ := all
  rw [ha, hb, hc, hd, swap_swap, swap_swap, swap_swap, swap_swap]

/-- What is left of a number modulo 2^16 are its last 16 bits. -/
theorem getElem_mod (x : BitVec 64) (i : Nat) (h : i < 64) : (x % 65536#64)[i] = (decide (i < 16) && x[i]) := by
  have same : x % 65536#64 = BitVec.setWidth 64 (BitVec.setWidth 16 x) := by
    apply BitVec.eq_of_toNat_eq
    simp
    omega
  rw [same]
  simp [BitVec.getElem_setWidth]
  cases hd : decide (i < 16) <;> simp_all

theorem toBlock_ofBlock (w : UInt64) : (State.ofBlock w).toBlock = w := by
  simp only [State.ofBlock, State.toBlock, swap_swap]
  apply UInt64.toBitVec_inj.mp
  ext i h
  simp [getElem_mod]
  have four : i < 16 ∨ 16 ≤ i ∧ i < 32 ∨ 32 ≤ i ∧ i < 48 ∨ 48 ≤ i := by omega
  rcases four with h | ⟨h, h'⟩ | ⟨h, h'⟩ | h <;> grind

/-- The cipher under an expanded key. -/
def cipher (keys : Array UInt16) : CipherOn UInt64 :=
  let all := steps keys
  -- [RFC 2268: 4.1/4; 4.2/2; 4.4/2; 4.5/2, 8, 10, 12, 14, 16, 18]
  let back := all.reverse
  -- [RFC 2268: 3.5/4]
  { encrypt := fun w => (all.foldl (Step.apply keys) (.ofBlock w)).toBlock
    -- [RFC 2268: 4.5/1, 4]
    decrypt := fun w => (back.foldl (Step.undo keys) (.ofBlock w)).toBlock
    decrypt_encrypt := fun w => by rw [ofBlock_toBlock, foldl_reverse (undo_apply keys), toBlock_ofBlock]
    encrypt_decrypt := fun w => by
      have := foldl_reverse (apply_undo keys) all.reverse (.ofBlock w)
      rw [List.reverse_reverse] at this
      rw [ofBlock_toBlock, this, toBlock_ofBlock] }

/-- RC2 under a key of 1 to 128 bytes, of which so many bits count, 1 to 1,024 (2): "regardless of T, the algorithm has a maximum effective key length in bits, denoted T1". [RFC 2631: 2.1.4/3] -/
def withKey (key : ByteArray) (bits : Nat := 8 * key.size) : Option (CipherOn UInt64) :=
  -- [RFC 3217: erratum 639]
  if 1 ≤ key.size ∧ key.size ≤ 128 ∧ 1 ≤ bits ∧ bits ≤ 1024 then some (cipher (expand key bits)) else none

/-- The number of effective key bits that a version number says (6): by the table below 256, and itself from there to 1,024. [RFC 3370: 4.3.2/9, 10; 5.2/6, 7] -/
def bitsOfVersion (version : Nat) : Option Nat :=
  -- [RFC 2268: 6/7; erratum 465]
  if version < 256 then (Gen.versions.toList.idxOf? version.toUInt8).filter (1 ≤ ·) else if version ≤ 1024 then some version else none

/-- The version number for so many bits (6): "If the number EKB of effective key bits is in the range 1-255, then the version number is given by Table[EKB]", and "in the range 256-1024, then the version number is simply EKB". [RFC 3370: 4.3.2/9, 10; 5.2/6, 7] -/
def versionOfBits (bits : Nat) : Option Nat :=
  -- [RFC 3217: 4.3/7 to 9]
  if 1 ≤ bits ∧ bits < 256 then some Gen.versions[bits]!.toNat else if 256 ≤ bits ∧ bits ≤ 1024 then some bits else none

/-! ## Key wrap (RFC 3217, 4) -/

/-- The RC2 key wrap (RFC 3217, 4.1) of a key of any length that a byte can say, with the octets for its padding, as many as make whole blocks, and the vector; both are drawn by who calls. [RFC 3217: 4/2; 4.1/1, 17, 30] -/
def wrap (kek : CipherOn UInt64) (iv : UInt64) (padding key : ByteArray) : Option ByteArray :=
  -- [RFC 3217: 4.1/4, 7, 9; 4.4/3; RFC 3370: 4.3.2/14]
  let text := ByteArray.empty.push key.size.toUInt8 ++ key ++ padding
  -- [RFC 3217: 4/3; 4.1/5, 10, 11; 4.4/3]
  if key.size < 256 ∧ padding.size < 8 ∧ text.size % 8 = 0 then TripleDesWrap.wrapText kek iv text else none

/-- The RC2 key unwrap (RFC 3217, 4.2): `none` for a length that isn't one of whole blocks (step 1), another checksum (step 7) and more padding than seven octets (step 9), as for a length that there isn't. [RFC 3370: 4.3.2/15] -/
def unwrap (kek : CipherOn UInt64) (wrapped : ByteArray) : Option ByteArray := do
  -- [RFC 3217: 4.2/1]
  let text ← TripleDesWrap.unwrapText kek wrapped
  -- [RFC 3217: 4.2/28, 29]
  let size := text[0]!.toNat
  -- [RFC 3217: 4.2/28, 30, 31, 33]
  if size + 1 ≤ text.size ∧ text.size - (size + 1) ≤ 7 then some (text.extract 1 (size + 1)) else none

end Crypto.Rc2
