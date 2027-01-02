import Compression.Encoders.Brotli.Store
import Compression.Encoders.Brotli.Zopfli

/-!
# The stream of Brotli's encoder

`encode.c` of Brotli as Firefox has it, with the quality 11 and a window of 2²² bytes, for the calls that Firefox makes: some input, more input, and the end.

What the encoder holds back until there is more is only whole blocks of 2¹⁸ bytes, and a meta-block has up to 2²³ bytes, so nothing of what it writes depends on how the input was cut into chunks, but for the last block: one that is just full is
looked at before the end is known.

The file, at the commit of Firefox that `external.toml` has:
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/modules/brotli/enc/encode.c>.
-/

namespace Compression.Encoders.Brotli

open Zlib (Bits)

/-- `InputBlockSize`: `1 << lgblock`, where `lgblock` is 18 for this quality and window (`ComputeLgBlock`). -/
def blockSize : Nat := 2 ^ 18
/-- `MaxMetablockSize` -/
def mostMetaBlock : Nat := 2 ^ 23

/-- `BrotliEncoderState`. The input is all that came, and what is written goes out when a meta-block ends. -/
structure Stream where
  input : ByteArray := .empty
  /-- `last_processed_pos_` and `last_flush_pos_`: up to where there are commands, and up to where they are written. -/
  processed : Nat := 0
  flushed : Nat := 0
  trees : Trees := {}
  chosen : Chosen := ⟨#[], Gen.Brotli.firstDistances, 0⟩
  /-- `saved_dist_cache_`: the last distances at the beginning of the meta-block. -/
  saved : List Nat := Gen.Brotli.firstDistances
  /-- What was written and did not go out, which `last_bytes_` has; at the beginning the window of 22 bits (`EncodeWindowBits`). -/
  out : Bits := Bits.send {} 11 4

/-- A command whose copy has so many bytes more. -/
def Command.longer (c : Command) (count : Nat) : Command :=
  { c with copy := c.copy + count, code := c.code + count, symbol := combine (insertCode c.insert) (copyCode (c.code + count)) (c.distance = 0) }

/-- `ExtendLastCommand`: the last copy goes on over the bytes that came since. Gives how many they are. -/
def extend (input : ByteArray) (processed : Nat) (c : Chosen) : Nat × Chosen :=
  match c.commands.back? with
  | none => (0, c)
  | some last =>
    let distance := c.last.headD 0
    let code := last.distanceCode {}
    let most := min (processed - last.copy) mostBackward
    if (code < shortCodes ∨ code - (shortCodes - 1) = distance) ∧ distance ≤ most then
      let count := matchLength input (processed - distance) processed (input.size - processed) 0
      (count, { c with commands := c.commands.set! (c.commands.size - 1) (last.longer count) })
    else (0, c)

/-- `ShouldCompress`: not when there are nearly only literals and these are like noise. -/
def shouldCompress (input : ByteArray) (pos size literals commands : Nat) : Bool :=
  if size ≤ 2 then false
  else if commands < size / 256 + 2 && 0.99 * float size < float literals then
    let counts := (List.range ((size + 12) / 13)).foldl (fun (counts : Array Nat) i => counts.modify input[pos + 13 * i]!.toNat (· + 1)) (.replicate 256 0)
    !(float size * 7.92 * (1 / 13) < bitsEntropy counts)
  else true

/-- `WriteMetaBlockInternal`: the input from `pos` on as a meta-block, compressed unless that makes it longer. It gives the last distances too, which are those of before when it isn't. -/
def writeMetaBlock (input : ByteArray) (pos : Nat) (isLast isText : Bool) (saved : List Nat) (c : Chosen) (b : Bits) : Bits × List Nat :=
  let size := input.size - pos
  let plainly := (storeUncompressed b (input.extract pos input.size) isLast, saved)
  if size = 0 then ((sendAll b [(3, 2)]).windup, c.last)
  else if !shouldCompress input pos size ((c.commands.map (·.insert)).foldl (· + ·) 0) c.commands.size then plainly
  else
    let p := chooseDistances c.commands {}
    let commands := c.commands.toList.map (·.withParams {} p)
    let plan := plan input pos isText p commands
    match header isText p plan with
    | none => plainly
    | some (e, fields) =>
      let out := storeCommands input isText plan commands pos e (sendAll b (kindFields isLast size ++ fields))
      let out := if isLast then out.windup else out
      -- `storage_ix` counts from this meta-block on, and not what waits from the ones before it in the same call.
      if size + 4 < out.bytes.size - b.bytes.size then plainly else (out, c.last)

/-- `WrapPosition`: "Wraps 64-bit input position to 32-bit ring-buffer position preserving "not-a-first-lap" feature." -/
def wrapped (pos : Nat) : Nat := if 3 * 2 ^ 30 ≤ pos then (1 + (pos / 2 ^ 30 - 1) % 2) * 2 ^ 30 + pos % 2 ^ 30 else pos

/-- The trees and the commands with the bytes since the last call: the first half of `EncodeData`. -/
def Stream.look (d : Dictionary) (s : Stream) : Trees × Chosen :=
  let size := s.input.size - s.processed
  let trees := (s.trees.grow s.input.size).stitch s.input s.processed size
  let (count, chosen) := if s.chosen.insert = 0 then extend s.input s.processed s.chosen else (0, s.chosen)
  let (trees, chosen) := choose d {} s.input (size - count) (s.processed + count) trees chosen
  (if wrapped s.input.size < wrapped s.processed then trees.reset else trees, chosen)

/-- All commands of a meta-block: the literals that wait for a copy are one more. -/
def Chosen.all (c : Chosen) : Chosen := if 0 < c.insert then { c with commands := c.commands.push (.ofInsert c.insert), insert := 0 } else c

/-- Whether `EncodeData` waits for more input: one more block has room in the meta-block, and there aren't too many literals or commands. -/
def Stream.waits (s : Stream) (c : Chosen) : Bool :=
  s.input.size - s.flushed + blockSize ≤ mostMetaBlock && (c.commands.map (·.insert)).foldl (· + ·) 0 < mostMetaBlock / 8 && c.commands.size < mostMetaBlock / 8

/-- `EncodeData`: commands for the bytes since the last call, and a meta-block when there are enough of them or at the end. What a stream without any input has is what one has whose last meta-block had none left. -/
def Stream.encode (d : Dictionary) (s : Stream) (isLast : Bool) : Stream :=
  let (trees, chosen) := s.look d
  if !isLast && s.waits chosen then { s with processed := s.input.size, trees, chosen }
  else
    let (out, last) := writeMetaBlock s.input s.flushed isLast (isMostlyUtf8 s.input s.flushed (s.input.size - s.flushed)) s.saved chosen.all s.out
    { s with processed := s.input.size, trees, flushed := s.input.size, chosen := ⟨#[], last, 0⟩, saved := last, out }

/-- The input that comes with a call, a block after the other: each that is full is encoded at once. -/
def Stream.feed (d : Dictionary) (chunk : ByteArray) : (fuel pos : Nat) → Stream → Stream
  | 0, _, s => s
  | fuel + 1, pos, s =>
    if chunk.size ≤ pos then s
    else
      let count := min (chunk.size - pos) (blockSize - (s.input.size - s.processed))
      let s := { s with input := chunk.copySlice pos s.input s.input.size count }
      feed d chunk fuel (pos + count) (if s.input.size - s.processed = blockSize then s.encode d false else s)

/-- What goes out, and the encoder without it. -/
def Stream.take (s : Stream) : ByteArray × Stream := (s.out.bytes, { s with out := { s.out with bytes := .empty } })

/-- `BrotliEncoderCompressStream` with `BROTLI_OPERATION_PROCESS`, until the encoder has nothing more to give. -/
def Stream.write (d : Dictionary) (s : Stream) (chunk : ByteArray) : ByteArray × Stream := (s.feed d chunk (chunk.size + 1) 0).take

/-- The same with `BROTLI_OPERATION_FINISH` and no more input. -/
def Stream.finish (d : Dictionary) (s : Stream) : ByteArray := (s.encode d true).out.bytes

end Compression.Encoders.Brotli
