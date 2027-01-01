import Crypto.Basic.Lemmas

/-!
# SipHash

The paper of its authors (Aumasson and Bernstein, 2012), 2: a pseudorandom function of short messages under a key of 16 bytes, with `c` rounds for each word and `d` at the end. Node has it with 2 and 4. The authors' reference code has an output of
16 bytes too, which the paper doesn't describe, and which Node gives when nothing else is asked.
-/

namespace Crypto.SipHash

structure State where
  (v0 v1 v2 v3 : UInt64)
deriving DecidableEq

/-- SipRound (2, Fig. 2.2). -/
@[inline] def round (s : State) : State :=
  let v0 := s.v0 + s.v1
  let v2 := s.v2 + s.v3
  let v1 := rotl64 s.v1 13 ^^^ v0
  let v3 := rotl64 s.v3 16 ^^^ v2
  let v0 := rotl64 v0 32
  let v2 := v2 + v1
  let v0 := v0 + v3
  let v1 := rotl64 v1 17 ^^^ v2
  let v3 := rotl64 v3 21 ^^^ v0
  ⟨v0, v1, rotl64 v2 32, v3⟩

def rounds : (n : Nat) → State → State
  | 0, s => s
  | n + 1, s => rounds n (round s)

/-- The compression (2, step 2) of `n` words, the first at a place in the padded message. -/
def compress (c : Nat) (words : ByteArray) : (n i : Nat) → State → State
  | 0, _, s => s
  | n + 1, i, s =>
    let m := read64LE words i
    let s := rounds c { s with v3 := s.v3 ^^^ m }
    compress c words n (i + 8) { s with v0 := s.v0 ^^^ m }

/-- The message as words (2, step 2): null bytes fill it, and the last byte is its length modulo 256. -/
def padded (message : ByteArray) : ByteArray := message ++ zeros (7 - message.size % 8) |>.push message.size.toUInt8

/-- SipHash-c-d(k, m) (2): `none` unless the key has 16 bytes. With `long`, the output of 16 bytes of the reference code: another start, another constant before the last rounds, and four more rounds. -/
def mac (c d : Nat) (key message : ByteArray) (long : Bool := false) : Option ByteArray :=
  if key.size = 16 then
    let (k0, k1) := (read64LE key 0, read64LE key 8)
    let first := k1 ^^^ 0x646f72616e646f6d
    let s : State := ⟨k0 ^^^ 0x736f6d6570736575, if long then first ^^^ 0xee else first, k0 ^^^ 0x6c7967656e657261, k1 ^^^ 0x7465646279746573⟩
    let words := padded message
    let s := compress c words (words.size / 8) 0 s
    let s := rounds d { s with v2 := s.v2 ^^^ (if long then 0xee else 0xff) }
    let out := push64LE .empty (s.v0 ^^^ s.v1 ^^^ s.v2 ^^^ s.v3)
    if long then
      let s := rounds d { s with v1 := s.v1 ^^^ 0xdd }
      some (push64LE out (s.v0 ^^^ s.v1 ^^^ s.v2 ^^^ s.v3))
    else some out
  else none

end Crypto.SipHash
