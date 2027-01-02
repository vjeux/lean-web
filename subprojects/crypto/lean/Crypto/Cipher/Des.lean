import Crypto.Cipher.Feistel
import Crypto.Cipher.Gen.Des
import Crypto.Cipher.Places

/-!
# DES and Triple DES

SP 800-67. DES, whose key a search finds, is here as a part of Triple DES only (spec 063 DEC-3). A string of `n` bits is a number here, with its first bit the one for 2^(n - 1).
-/

namespace Crypto.Des

open Places (select)

/-- The selection functions S1 to S8, each by its four rows (A). -/
def functions : List (List Nat) := [Gen.s1, Gen.s2, Gen.s3, Gen.s4, Gen.s5, Gen.s6, Gen.s7, Gen.s8]

/-- What a selection function gives for six bits (2.3): the first and the last are the number of a row, and the four between them that of a column. -/
def selected (s : List Nat) (b : Nat) : Nat := s.getD (16 * (2 * (b / 32) + b % 2) + b / 2 % 16) 0

/-- S_(i + 1)(B_(i + 1)) in its place among the eight blocks of four bits, for the 48 bits B1B2...B8 (2.3). -/
def block (b : UInt64) (i : Nat) : UInt64 := (selected (functions.getD i []) (b >>> (42 - 6 * i).toUInt64 &&& 63).toNat).toUInt64 <<< (28 - 4 * i).toUInt64

/-- f(R, K) (2.3, (6) and (7)): the eight blocks of K ⊕ E(R), each through its selection function, and what they give together through P. -/
def f (r : UInt32) (k : UInt64) : UInt32 :=
  (select 32 Gen.p ((List.range 8).foldl (fun out i => out ^^^ block (k ^^^ select 32 Gen.e r.toUInt64) i) 0)).toUInt32

/-- The initial permutation and its inverse (2.1). -/
def ip (w : UInt64) : UInt64 := select 64 Gen.ip w
@[inherit_doc ip] def ipInverse (w : UInt64) : UInt64 := select 64 Gen.ipInverse w

/-! ## The same with tables

Compiled code uses them, and only in what is defined after them: so all of this stands before the iterations. -/

/-- The bits of R that E takes, as one string of 34 bits: its last bit, R, and its first bit. Each six bits that begin four bits after the ones before are those of a block. -/
@[inline] def spread (r : UInt64) : UInt64 :=
  let r := r &&& 0xffffffff
  r <<< 1 ^^^ (r &&& 1) <<< 33 ^^^ r >>> 31

set_option maxRecDepth 100000 in
theorem spread_blocks (i : Nat) (h : i < 8) (r : UInt64) :
    select 32 Gen.e r >>> (42 - 6 * i).toUInt64 &&& (63 : UInt64) = spread r >>> (28 - 4 * i).toUInt64 &&& (63 : UInt64) := by
  have masked := Places.linear_id.and 0xffffffff
  have two : Places.Linear spread := ((masked.shiftLeft 1).xor ((masked.and 1).shiftLeft 33)).xor (masked.shiftRight 31)
  have all : ∀ i < 8, ∀ j < 64, select 32 Gen.e (UInt64.ofNat (2 ^ j)) >>> (42 - 6 * i).toUInt64 &&& (63 : UInt64) =
      spread (UInt64.ofNat (2 ^ j)) >>> (28 - 4 * i).toUInt64 &&& (63 : UInt64) := by decide +kernel
  exact (((Places.select_linear 32 Gen.e).shiftRight _).and 63).ext ((two.shiftRight _).and 63) (all i h) r

/-- For each selection function and each six bits, what P makes of the four bits that it gives: at 64 i + b for S_(i + 1). -/
def boxes : Array UInt32 := Array.ofFn (n := 512) fun n =>
  (select 32 Gen.p ((selected (functions.getD (n.val / 64) []) (n.val % 64)).toUInt64 <<< (28 - 4 * (n.val / 64)).toUInt64)).toUInt32

theorem boxes_at {i : Nat} (h : i < 8) (b : UInt64) :
    boxes[64 * i + (b &&& 63).toNat]! = (select 32 Gen.p ((selected (functions.getD i []) (b &&& 63).toNat).toUInt64 <<< (28 - 4 * i).toUInt64)).toUInt32 := by
  have small : (b &&& 63).toNat < 64 := by
    rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have inside : 64 * i + (b &&& 63).toNat < 512 := by omega
  rw [boxes, Places.getElem!_ofFn _ inside]
  rw [show (64 * i + (b &&& 63).toNat) % 64 = (b &&& 63).toNat by omega, show (64 * i + (b &&& 63).toNat) / 64 = i by omega]

/-- f with the table. -/
def fByTable (r : UInt32) (k : UInt64) : UInt32 :=
  let e := spread r.toUInt64
  boxes[((k >>> 42 ^^^ e >>> 28) &&& 63).toNat]! ^^^ boxes[64 + ((k >>> 36 ^^^ e >>> 24) &&& 63).toNat]! ^^^ boxes[128 + ((k >>> 30 ^^^ e >>> 20) &&& 63).toNat]! ^^^
  boxes[192 + ((k >>> 24 ^^^ e >>> 16) &&& 63).toNat]! ^^^ boxes[256 + ((k >>> 18 ^^^ e >>> 12) &&& 63).toNat]! ^^^ boxes[320 + ((k >>> 12 ^^^ e >>> 8) &&& 63).toNat]! ^^^
  boxes[384 + ((k >>> 6 ^^^ e >>> 4) &&& 63).toNat]! ^^^ boxes[448 + ((k ^^^ e) &&& 63).toNat]!

/-- spec 063 FR5: f with the table is f. -/
@[csimp] theorem f_eq_fByTable : @f = @fByTable := by
  funext r k
  have one (i : Nat) (h : i < 8) : (select 32 Gen.p (block (k ^^^ select 32 Gen.e r.toUInt64) i)).toUInt32 =
      boxes[64 * i + ((k >>> (42 - 6 * i).toUInt64 ^^^ spread r.toUInt64 >>> (28 - 4 * i).toUInt64) &&& 63).toNat]! := by
    rw [boxes_at h, block, UInt64.shiftRight_xor, Places.xor_and, Places.xor_and, spread_blocks i h]
  rw [f, (Places.select_linear 32 Gen.p).foldl, (Places.select_linear 32 Gen.p).zero]
  simp only [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.foldl_cons, List.foldl_nil, UInt64.toUInt32_xor]
  rw [one 0 (by decide), one 1 (by decide), one 2 (by decide), one 3 (by decide), one 4 (by decide), one 5 (by decide), one 6 (by decide), one 7 (by decide)]
  simp [fByTable]

def ipTable : Array UInt64 := Places.byteTable fun w => select 64 Gen.ip w
def ipInverseTable : Array UInt64 := Places.byteTable fun w => select 64 Gen.ipInverse w
def ipByTable (w : UInt64) : UInt64 := Places.byBytes ipTable w
def ipInverseByTable (w : UInt64) : UInt64 := Places.byBytes ipInverseTable w

/-- spec 063 FR5: the permutations with the tables are the permutations. -/
@[csimp] theorem ip_eq_ipByTable : @ip = @ipByTable := funext fun w => (Places.byBytes_eq (Places.select_linear 64 Gen.ip) w).symm
@[csimp, inherit_doc ip_eq_ipByTable] theorem ipInverse_eq_ipInverseByTable : @ipInverse = @ipInverseByTable :=
  funext fun w => (Places.byBytes_eq (Places.select_linear 64 Gen.ipInverse) w).symm

/-! ## The transformation -/

/-- L and R (2.1). -/
structure State where
  (l r : UInt32)
deriving DecidableEq

/-- An iteration (2.1, (1)) with a block of 48 bits of the key. -/
def round (k : UInt64) (s : State) : State := ⟨s.r, s.l ^^^ f s.r k⟩

/-- The two halves in the other order, as the pre-output block has them: R16 L16 (2.1). -/
def State.turn (s : State) : State := ⟨s.r, s.l⟩

def State.ofWord (w : UInt64) : State := ⟨(w >>> 32).toUInt32, w.toUInt32⟩
def State.toWord (s : State) : UInt64 := s.l.toUInt64 <<< 32 ||| s.r.toUInt64

/-- A word of 28 bits, rotated to the left by `n` places (A). -/
def turn28 (w : UInt64) (n : Nat) : UInt64 := (w <<< n.toUInt64 ||| w >>> (28 - n).toUInt64) &&& 0xfffffff

/-- The blocks Kn from C and D on, for the shifts that are left (A): both are rotated, and permuted choice 2 takes its bits of them. -/
def choose : (shifts : List Nat) → (c d : UInt64) → List UInt64
  | [], _, _ => []
  | n :: rest, c, d => select 56 Gen.pc2 (turn28 c n <<< 28 ||| turn28 d n) :: choose rest (turn28 c n) (turn28 d n)

/-- The key schedule KS (A): K1 to K16 of a key. Permuted choice 1 leaves the bits 8, 16, …, 64 of the key out, which are for its parity. -/
def schedule (key : UInt64) : List UInt64 :=
  let cd := select 64 Gen.pc1 key
  choose Gen.shifts (cd >>> 28) (cd &&& 0xfffffff)

/-- The transformation under the blocks of a key (2.1): the initial permutation, 16 iterations, the two halves in the other order, and the inverse of the permutation. The forward
transformation takes K1 to K16, and the inverse one K16 to K1 (2.2). -/
def transform (keys : List UInt64) (block : UInt64) : UInt64 :=
  ipInverse (Feistel.run round keys (.ofWord (ip block))).turn.toWord

/-! ## The inverse transformation -/

set_option maxRecDepth 100000 in
/-- The two permutations undo each other. -/
theorem ip_ipInverse (w : UInt64) : ip (ipInverse w) = w :=
  ((Places.select_linear _ _).comp (Places.select_linear _ _)).ext Places.linear_id (by decide +kernel) w

set_option maxRecDepth 100000 in
@[inherit_doc ip_ipInverse] theorem ipInverse_ip (w : UInt64) : ipInverse (ip w) = w :=
  ((Places.select_linear _ _).comp (Places.select_linear _ _)).ext Places.linear_id (by decide +kernel) w

theorem ofWord_toWord (s : State) : State.ofWord s.toWord = s := by simp only [State.ofWord, State.toWord, high_half, low_half]
theorem toWord_ofWord (w : UInt64) : (State.ofWord w).toWord = w := by simp only [State.ofWord, State.toWord, halves]

theorem round_round (k : UInt64) (s : State) : round k (round k s).turn = s.turn := by
  simp [round, State.turn, UInt32.xor_assoc]

/-- spec 063 FR5: the inverse transformation is the forward one with the round keys in the other order (2.2). -/
theorem transform_transform (keys : List UInt64) (w : UInt64) : transform keys.reverse (transform keys w) = w := by
  have back := Feistel.run_turn (other := id) round_round keys (.ofWord (ip w))
  rw [List.map_id] at back
  rw [transform, transform, ip_ipInverse, ofWord_toWord, back, show ∀ s : State, s.turn.turn = s from fun _ => rfl, toWord_ofWord, ipInverse_ip]

/-- The engine under a key: F and I of 3.1. [RFC 3211: 3/4] -/
def cipher (key : UInt64) : CipherOn UInt64 :=
  let keys := schedule key
  let reversed := keys.reverse
  { encrypt := transform keys
    decrypt := transform reversed
    decrypt_encrypt := transform_transform keys
    encrypt_decrypt := fun w => by
      have := transform_transform keys.reverse w
      rwa [List.reverse_reverse] at this }

/-- A byte with its last bit such that the number of its bits 1 is odd (A). -/
def oddParity (b : UInt8) : UInt8 :=
  let sum := (List.range 7).foldl (fun sum i => sum ^^^ b >>> (i + 1).toUInt8) 1
  b &&& 0xfe ||| sum &&& 1

end Crypto.Des

namespace Crypto.TripleDes

/-- Triple DES under the three keys of a bundle (3.1): O = F_Key3(I_Key2(F_Key1(d))), and back O = I_Key1(F_Key2(I_Key3(d))). -/
def ofKeys (key1 key2 key3 : UInt64) : CipherOn UInt64 :=
  let (c1, c2, c3) := (Des.cipher key1, Des.cipher key2, Des.cipher key3)
  -- [RFC 3370: 5.1/2]
  { encrypt := fun d => c3.encrypt (c2.decrypt (c1.encrypt d))
    decrypt := fun d => c1.decrypt (c2.encrypt (c3.decrypt d))
    decrypt_encrypt := fun d => by rw [c3.decrypt_encrypt, c2.encrypt_decrypt, c1.decrypt_encrypt]
    encrypt_decrypt := fun d => by rw [c1.encrypt_decrypt, c2.decrypt_encrypt, c3.encrypt_decrypt] }

/-- Triple DES under a key of 24 bytes, three keys, or of 16, of which the first is the third too (3.1). Whether the keys may be a bundle is another question: see `isBundle`. -/
def withKey (key : ByteArray) : Option (CipherOn UInt64) :=
  match key.size with
  -- [RFC 3370: 5.1/3]
  | 24 => some (ofKeys (read64BE key 0) (read64BE key 8) (read64BE key 16))
  -- [RFC 3370: 5.1/4]
  | 16 => some (ofKeys (read64BE key 0) (read64BE key 8) (read64BE key 0))
  | _ => none

/-- Whether the keys are a bundle (3.1): three that differ from each other, or for what is there already two, of which the first is used twice. The bits for the parity do not count, for they have no effect. -/
def isBundle (key : ByteArray) (takesTwo : Bool := false) : Bool :=
  let own := fun (i : Nat) => read64BE (tabulate 8 fun j => key[i + j]! >>> 1) 0
  match key.size with
  | 24 => own 0 != own 8 && own 8 != own 16 && (takesTwo || own 0 != own 16)
  | 16 => takesTwo && own 0 != own 8
  | _ => false

end Crypto.TripleDes
