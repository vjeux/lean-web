import Net.Wire.Bits
import Net.Wire.Part

/-!
# QUIC's numbers

QUIC, and HTTP/3 and capsules after it, write a number in 1, 2, 4 or 8 bytes (RFC 9000, 16). Which of them is a choice where the number
has room in fewer: "Values do not need to be encoded on the minimum number of bytes necessary, with the sole exception of the Frame Type
field". So a number here comes with how many bytes it takes.
-/

namespace Net

/-- The least number of bytes that has room for a number: "integers are encoded on 1, 2, 4, or 8 bytes and can encode 6-, 14-, 30-, or
62-bit values, respectively" (RFC 9000, 16). [RFC 9000: 16/2] -/
def VarInt.shortest (value : Nat) : Nat :=
  if value < 2 ^ 6 then 1 else if value < 2 ^ 14 then 2 else if value < 2 ^ 30 then 4 else 8

/-- A number, and how many bytes it takes: the least that have room for it when nobody says another number. -/
structure VarInt where
  value : Nat
  bytes : Nat := VarInt.shortest value
deriving DecidableEq

namespace VarInt

/-- A number in as few bytes as it can be. -/
def of (value : Nat) : VarInt := { value }

instance (n : Nat) : OfNat VarInt n := ⟨of n⟩

instance : Coe Nat VarInt := ⟨of⟩

instance : Repr VarInt := ⟨fun v prec =>
  if v.bytes = shortest v.value then reprPrec v.value prec
  else Repr.addAppParen s!"VarInt.mk {v.value} {v.bytes}" prec⟩

/-- The numbers that take `2 ^ log` bytes: "The QUIC variable-length integer encoding reserves the two most significant bits of the first
byte to encode the base-2 logarithm of the integer encoding length in bytes. The integer value is encoded on the remaining bits, in
network byte order" (RFC 9000, 16). [RFC 9000: A.1/4] -/
def ofLog (log : Nat) : Codec VarInt :=
  ((((Bits.number 2).constant log).and (Bits.number (8 * 2 ^ log - 2))).on (Codec.number (2 ^ log))).map
    (fun (_, value) => ⟨value, 2 ^ log⟩) (fun v => if v.bytes = 2 ^ log then some ((), v.value) else none)
    (fun _ v h => by split at h <;> cases h; simp [← ‹v.bytes = _›])
    (fun _ _ _ => ite_eq_left rfl)

/-- How a number is written. [RFC 9000: 12.4/37; 16/1, 5; A.1/3] -/
def codec : Codec VarInt :=
  .among (Codec.number 1) (· / 2 ^ 6) (fun v => Nat.log2 v.bytes) ofLog

/-- The number that stands at a place of some bytes, and the place behind it, or `none` while it is not whole. -/
def at? (own : Bytes) (pos : Nat := 0) : Option (Nat × Nat) :=
  match codec.read own pos with
  | .ok (number, next) => some (number.value, next)
  | .error _ => none

/-- How a number is written that has to be in as few bytes as it can. [RFC 9000: 12.4/37] -/
def least : Codec Nat :=
  (codec.only (fun v => v.bytes == shortest v.value) .value).map (·.value) (fun value => some { value })
    (fun _ _ h => by cases h; rfl)
    (fun ⟨value, bytes⟩ _ h => by
      have same : bytes = shortest value := eq_of_beq (Fault.demand_ok.mp h).1
      rw [same])

end VarInt

end Net
