import Crypto.Hash.Cshake

/-!
# TurboSHAKE and KangarooTwelve

RFC 9861: extendable-output functions on Keccak with 12 rounds, a tree mode on top of them, and a code made of that.
-/

namespace Crypto.TurboShake

open Sha3 (State Strength)

/-- KP, Keccak-p[1600, n_r=12]: the last 12 rounds of the permutation (RFC 9861, 2.2). -/
def permute (a : State) : State := (Sha3.roundConstants.drop 12).foldl (fun a rc => a.theta.rhoPi.chi.iota rc) a

/-- The state after `n` blocks, the first at a place in the padded message. -/
def absorb (padded : ByteArray) (rate : Nat) : (n start : Nat) → State → State
  | 0, _, a => a
  | n + 1, start, a => absorb padded rate n (start + rate) (permute (Sha3.absorb a padded start rate))

/-- The first `rate` bytes of this state and of the `n` that come after it. -/
def squeeze (rate : Nat) : (n : Nat) → State → ByteArray → ByteArray
  | 0, a, output => output ++ a.bytes.extract 0 rate
  | n + 1, a, output => squeeze rate n (permute a) (output ++ a.bytes.extract 0 rate)

/-- The message with its domain separation byte, zeros, and the byte 80 added to the last one (2.2). -/
def pad (rate : Nat) (m : ByteArray) (d : UInt8) : ByteArray :=
  let filled := fillTo rate (m.push d)
  tabulate filled.size fun i => if i + 1 = filled.size then filled[i]! ^^^ 0x80 else filled[i]!

/-- TurboSHAKE128(M, D, L) and TurboSHAKE256(M, D, L) (2.1, 2.2): `l` bytes. -/
def turbo (strength : Strength) (m : ByteArray) (d : UInt8) (l : Nat) : ByteArray :=
  let rate := strength.rate
  let padded := pad rate m d
  (squeeze rate ((l + rate - 1) / rate - 1) (absorb padded rate (padded.size / rate) 0 .zero) .empty).extract 0 l

/-- The functions as others call them: `none` for a domain separation byte that is not from 01 to 7F, and for no output (2.1). "By default, the domain separation byte is `1F`" (2.1). -/
def turboShake (strength : Strength) (m : ByteArray) (l : Nat) (d : UInt8 := 0x1f) : Option ByteArray :=
  if 1 ≤ d ∧ d ≤ 0x7f ∧ 1 ≤ l then some (turbo strength m d l) else none

/-- length_encode (3.3): the bytes of a number without zeros before it, none for 0, and how many they are. -/
def lengthEncode (x : Nat) : ByteArray :=
  let n := if x = 0 then 0 else Sha3.bytesOf x
  (ofNatBE n x).push n.toUInt8

/-- How many bytes a chaining value has: 32 in KT128 (3.2), and 64 in KT256 (3.4). -/
def chaining : Strength → Nat
  | .s128 => 32
  | .s256 => 64

/-- KT128(M, C, L) and KT256(M, C, L) (3.2, 3.4): one node for a string of up to 8,192 bytes, and a tree for a longer one. -/
def kangaroo (strength : Strength) (m c : ByteArray) (l : Nat) : ByteArray :=
  let s := m ++ c ++ lengthEncode c.size
  if s.size ≤ 8192 then turbo strength s 0x07 l
  else
    let n := (s.size + 8191) / 8192
    let values := (List.range (n - 1)).foldl
      (fun all i => all ++ turbo strength (s.extract (8192 * (i + 1)) (8192 * (i + 2))) 0x0b (chaining strength)) .empty
    let node := (s.extract 0 8192).push 0x03 ++ zeros 7 ++ values ++ lengthEncode (n - 1) ++ ofNatBE 2 0xffff
    turbo strength node 0x06 l

/-- KT128 and KT256 as others call them, with an output of a byte at least. "By default, the customization string is the empty string" (3.1). -/
def kt (strength : Strength) (m : ByteArray) (l : Nat) (c : ByteArray := .empty) : Option ByteArray :=
  if 1 ≤ l then some (kangaroo strength m c l) else none

/-- HopMAC128 and HopMAC256 (4): the outer call has the key as its message and a digest of 32 or 64 bytes as its customization. -/
def hopMac (strength : Strength) (key m c : ByteArray) (l : Nat) : Option ByteArray :=
  kt strength key l (kangaroo strength m c (chaining strength))

end Crypto.TurboShake
