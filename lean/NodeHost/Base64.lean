import Ecma.Machine.Prim.Bytes
import NodeHost.Gen.Stops

/-!
# simdutf's base64 for Node's C++

`simdutf.h` says of its decoder that it "follows the WHATWG forgiving-base64 format" (Infra §8), and of its encoder that it writes RFC 4648's characters, with pads for the default alphabet and without for the one of URLs.
Here are both as functions, by those texts, on the memory of C++. Where a text is none, Infra gives failure and no reason; the header has two reasons: a character that can't be there, with its place, and one that is left
over when the others stand in fours.
-/

namespace NodeHost.Base64

open Node.Cpp (M Ptr Surroundings load store writeBytes)
open Node.Cpp.Library (bytesFrom)
open Ecma.Machine.Prim (encode64 value64)
open NodeProgram.Gen

/-- Why a text is none: `INVALID_BASE64_CHARACTER` with the place of the character, or `BASE64_INPUT_REMAINDER` with how many bytes there were before. -/
inductive Wrong where
  | character (at_ : Nat)
  | remainder (bytes : Nat)
deriving DecidableEq, Repr

/-- ASCII whitespace (Infra §4.6): "U+0009 TAB, U+000A LF, U+000C FF, U+000D CR, or U+0020 SPACE". -/
def isSpace (u : Nat) : Bool := [0x09, 0x0A, 0x0C, 0x0D, 0x20].contains u

/-- The six bits of a character (RFC 4648, 4 and 5): in the alphabet of URLs `-` and `_` stand where the other one has `+` and `/`. -/
def value (isUrl : Bool) (u : Nat) : Option Nat :=
  if isUrl then
    if u = 0x2D then some 62 else if u = 0x5F then some 63 else if u = 0x2B || u = 0x2F then none else value64 u
  else value64 u

/-- The bytes of groups of six bits: 24 bits at a time. "If buffer is not empty, it contains either 12 or 18 bits. If it contains 12 bits, then discard the last four and interpret the remaining eight as an 8-bit big-endian number. If
it contains 18 bits, then discard the last two and interpret the remaining 16 as two 8-bit big-endian numbers" (Infra §8, 9). -/
def join : List Nat → List UInt8
  | a :: b :: c :: d :: rest =>
    let n := ((a * 64 + b) * 64 + c) * 64 + d
    (n / 65536).toUInt8 :: (n / 256).toUInt8 :: n.toUInt8 :: join rest
  | [a, b, c] => let n := (a * 64 + b) * 64 + c; [(n / 1024).toUInt8, (n / 4).toUInt8]
  | [a, b] => [((a * 64 + b) / 16).toUInt8]
  | _ => []

/-- Forgiving-base64 decode (Infra §8) of some units. The steps are in its order but for 3 and 4, for the header names the character first where there are both reasons: whitespace goes, one or two `=` at the end go when the length
with them is divisible by four, no other character than those of the alphabet may be there, and none may be left over. -/
def decode (isUrl : Bool) (units : List Nat) : Except Wrong (List UInt8) := do
  let data := units.zipIdx.filter (!isSpace ·.1)
  let pads := if data.length % 4 ≠ 0 then 0 else (data.reverse.take 2).takeWhile (·.1 = 0x3D) |>.length
  let values ← (data.take (data.length - pads)).mapM fun (u, at_) => match value isUrl u with
    | some v => .ok v
    | none => .error (.character at_)
  if values.length % 4 = 1 then .error (.remainder (values.length / 4 * 3))
  return join values

/-! ## The functions, where a `simdutf::result` is a code at 0 and a count at 8 -/

variable [Surroundings]

/-- `base64_url` -/
def isUrl (options : UInt64) : Bool := options.toNat.testBit 0

/-- Whether pads are written: for the default alphabet, and `base64_reverse_padding` turns that around. -/
def hasPads (options : UInt64) : Bool := isUrl options == options.toNat.testBit 1

def putResult (to_ : Ptr) (code : Int32) (count : Nat) : M Unit := do
  Node.Cpp.zero size_of_simdutf_result to_
  store to_ code
  store (to_ +ₚ at_simdutf_result_count) (UInt64.ofNat count)

/-- How many characters some bytes become: four for three, and for one or two that are left over two or three, or four with the pads. -/
def length (length options : UInt64) : UInt64 :=
  if hasPads options then (length + 2) / 3 * 4 else length / 3 * 4 + (if length % 3 == 0 then 0 else length % 3 + 1)

/-- The most bytes that so many characters can stand for, one or two `=` at their end not counted. -/
def most (units : List Nat) : Nat :=
  let n := units.length - ((units.reverse.take 2).takeWhile (· = 0x3D)).length
  n / 4 * 3 + (n % 4 - 1)

def putBytes (to_ : Ptr) (all : List UInt8) : M Unit := writeBytes to_ (all.map .number)

/-- `binary_to_base64` -/
def write (from_ : Ptr) (count : UInt64) (to_ : Ptr) (options : UInt64) : M UInt64 := do
  let text := encode64 (isUrl options) (!hasPads options) ((← bytesFrom from_ count.toNat).map (·.toNat))
  putBytes to_ (text.map (·.toUInt8))
  return UInt64.ofNat text.length

/-- What `base64_to_binary` asks of its options: nothing that a run hasn't asked for yet. -/
def known (options last : UInt64) : M Unit := do
  if options > 1 || last != 0 then Node.Cpp.missing "simdutf's base64 with other options"

/-- `base64_to_binary`: the count is the number of bytes, or what the error says. -/
def read (result : Ptr) (units : List Nat) (to_ : Ptr) (options last : UInt64) : M Unit := do
  known options last
  match decode (isUrl options) units with
  | .ok all => putBytes to_ all; putResult result 0 all.length
  | .error (.character at_) => putResult result 7 at_
  | .error (.remainder bytes) => putResult result 8 bytes

/-- `base64_to_binary_safe`: no more bytes than there is room for. "When OUTPUT_BUFFER_TOO_SMALL, we return both the number of bytes written and the number of units processed"; what fits is then whole groups of three bytes.
Node looks at nothing of it but the code, and begins again with a reader of its own. -/
def readSafe (result : Ptr) (units : List Nat) (to_ room : Ptr) (options last : UInt64) (upToBad : Bool) : M Unit := do
  known options last
  if upToBad then Node.Cpp.missing "simdutf's base64 up to a wrong character"
  match decode (isUrl options) units with
  | .ok all =>
    let most := (← load UInt64 room).toNat
    if all.length ≤ most then
      putBytes to_ all
      store room (UInt64.ofNat all.length)
      putResult result 0 units.length
    else
      let fitting := all.take (most / 3 * 3)
      putBytes to_ fitting
      store room (UInt64.ofNat fitting.length)
      putResult result 10 (((units.zipIdx.filter (!isSpace ·.1)).drop (fitting.length / 3 * 4)).head?.map (·.2) |>.getD units.length)
  | .error (.character at_) => store room (0 : UInt64); putResult result 7 at_
  | .error (.remainder bytes) => store room (UInt64.ofNat bytes); putResult result 8 units.length

end NodeHost.Base64
