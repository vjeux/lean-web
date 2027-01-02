import Compression.Gen.Brotli.Tables

/-!
# Commands of Brotli's encoder

`command.h`, `prefix.h` and `metablock.c` of Brotli as Firefox has it: what a command is for the encoder, and the symbols that stand for its lengths and its distance.

The files, at the commit of Firefox that `external.toml` has:
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/modules/brotli/enc/command.h>,
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/modules/brotli/enc/metablock.c>,
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/modules/brotli/enc/prefix.h>.
-/

namespace Compression.Encoders.Brotli

/-- `BrotliDistanceParams`: NPOSTFIX and NDIRECT (RFC 7932 §4). -/
structure DistanceParams where
  npostfix : Nat := 0
  ndirect : Nat := 0
deriving Repr, DecidableEq

/-- `alphabet_size_max` and `alphabet_size_limit`, which are the same without a large window (`BrotliInitDistanceParams`). -/
def DistanceParams.alphabet (p : DistanceParams) : Nat := Gen.Brotli.distanceAlphabet p.npostfix p.ndirect

/-- `max_distance`: the largest distance code of `p`, with `BROTLI_MAX_DISTANCE_BITS`. -/
def DistanceParams.most (p : DistanceParams) : Nat := p.ndirect + 2 ^ (24 + p.npostfix + 2) - 2 ^ (p.npostfix + 2)

/-- `BROTLI_NUM_DISTANCE_SHORT_CODES` -/
def shortCodes : Nat := 16

/-- `Command`. The source keeps the length of a copy and what its code says more or less in one number, and the symbol of a distance with its extra bits in another. -/
structure Command where
  /-- `insert_len_` -/
  insert : Nat
  /-- `CommandCopyLen`: how many bytes the copy gives, none for what only inserts. -/
  copy : Nat
  /-- `CommandCopyLenCode`: the length that is written, which is that of the word for a word of the dictionary. -/
  code : Nat
  /-- `cmd_prefix_`: the insert-and-copy length code. -/
  symbol : Nat
  /-- `dist_prefix_ & 0x3FF`: the distance symbol. -/
  distance : Nat
  /-- `dist_prefix_ >> 10` and `dist_extra_`: how many extra bits the distance has, and what they say. -/
  extraBits : Nat
  extra : Nat
deriving Repr, DecidableEq, Inhabited

/-- `GetInsertLengthCode`, with `Log2FloorNonZero` -/
def insertCode (length : Nat) : Nat :=
  if length < 6 then length
  else if length < 130 then
    let bits := Nat.log2 (length - 2) - 1
    2 * bits + (length - 2) / 2 ^ bits + 2
  else if length < 2114 then Nat.log2 (length - 66) + 10
  else if length < 6210 then 21
  else if length < 22594 then 22
  else 23

/-- `GetCopyLengthCode` -/
def copyCode (length : Nat) : Nat :=
  if length < 10 then length - 2
  else if length < 134 then
    let bits := Nat.log2 (length - 6) - 1
    2 * bits + (length - 6) / 2 ^ bits + 4
  else if length < 2118 then Nat.log2 (length - 70) + 12
  else 23

/-- `CombineLengthCodes`: the symbol for both, whose first 128 say that the distance is the last one. `0x520D40` has how many cells the table of the text leaves out before each of the nine others. -/
def combine (insert copy : Nat) (usesLast : Bool) : Nat :=
  let low := copy % 8 + 8 * (insert % 8)
  if usesLast && insert < 8 && copy < 16 then if copy < 8 then low else low + 64
  else
    let cell := copy / 8 + 3 * (insert / 8)
    64 * (cell + 1) + (0x520D40 >>> (2 * cell + 6)) % 4 * 64 + low

/-- `PrefixEncodeCopyDistance`: the symbol of a distance code, how many extra bits it has, and what they say. -/
def encodeDistance (p : DistanceParams) (code : Nat) : Nat × Nat × Nat :=
  if code < shortCodes + p.ndirect then (code, 0, 0)
  else
    let dist := 2 ^ (p.npostfix + 2) + (code - shortCodes - p.ndirect)
    let bucket := Nat.log2 dist - 1
    let post := dist % 2 ^ p.npostfix
    let pre := dist / 2 ^ bucket % 2
    let bits := bucket - p.npostfix
    (shortCodes + p.ndirect + (2 * (bits - 1) + pre) * 2 ^ p.npostfix + post, bits, (dist - (2 + pre) * 2 ^ bucket) / 2 ^ p.npostfix)

/-- `CommandRestoreDistanceCode` -/
def Command.distanceCode (c : Command) (p : DistanceParams) : Nat :=
  if c.distance < shortCodes + p.ndirect then c.distance
  else
    let d := c.distance - p.ndirect - shortCodes
    let high := d / 2 ^ p.npostfix
    let offset := (2 + high % 2) * 2 ^ c.extraBits - 4
    (offset + c.extra) * 2 ^ p.npostfix + d % 2 ^ p.npostfix + p.ndirect + shortCodes

/-- `InitCommand`. The distance symbol 0 needs none of its own behind some lengths. -/
def Command.of (p : DistanceParams) (insert copy code distanceCode : Nat) : Command :=
  let (distance, extraBits, extra) := encodeDistance p distanceCode
  { insert, copy, code, symbol := combine (insertCode insert) (copyCode code) (distance = 0), distance, extraBits, extra }

/-- `InitInsertCommand`: literals without a copy behind them, whose length is written as 4. -/
def Command.ofInsert (insert : Nat) : Command :=
  { insert, copy := 0, code := 4, symbol := combine (insertCode insert) (copyCode 4) false, distance := shortCodes, extraBits := 0, extra := 0 }

/-- Whether a distance symbol is written for it. -/
@[inline] def Command.hasDistance (c : Command) : Bool := c.copy ≠ 0 && 128 ≤ c.symbol

/-- `CommandDistanceContext`: the context of the distance, by the code of the copy's length (RFC 7932 §7.2). -/
def Command.distanceContext (c : Command) : Nat :=
  let r := c.symbol / 64
  let low := c.symbol % 8
  if (r = 0 || r = 2 || r = 4 || r = 7) && low ≤ 2 then low else 3

end Compression.Encoders.Brotli
