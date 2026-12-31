/-!
# Sound

What an audio codec gives (spec 068 FR10 to FR13): the same number of samples for each channel, as whole numbers with their depth or as numbers of binary floating point, whichever its
text defines.
-/

namespace Codecs

/-- The samples of all channels, which come one after the other, each from its first sample on. -/
inductive Data where
  /-- Signed numbers of so many bits, 1 to 32. -/
  | whole (depth : Nat) (channels : Array (Array Int))
  /-- 1 is the loudest that a device plays, and larger numbers are not cut off here. -/
  | real (channels : Array (Array Float32))
deriving Inhabited

structure Samples where
  /-- How many samples of each channel are for a second. -/
  rate : Nat
  data : Data
deriving Inhabited

namespace Data

def channelCount : Data → Nat
  | whole _ all => all.size
  | real all => all.size

/-- How many samples each channel has; none when the channels have different numbers of them. -/
def length? (d : Data) : Option Nat :=
  let same (sizes : Array Nat) : Option Nat :=
    let first := sizes.getD 0 0
    if sizes.all (· == first) then some first else none
  match d with
  | whole _ all => same (all.map (·.size))
  | real all => same (all.map (·.size))

/-- The low bits of a number in so many bytes, the lowest first. -/
def littleEndian (count : Nat) (n : Nat) (out : ByteArray) : ByteArray :=
  count.fold (init := out) fun i _ out => out.push (n >>> (8 * i)).toUInt8

/-- All of it as bytes, which is what the suites compare: for each moment the sample of each channel, a whole number with its sign in as many bytes as its bits need, the lowest first,
as the checksum of FLAC has them, and a real one by its 32 bits. None when the channels have different numbers of samples. -/
def bytes? (d : Data) : Option ByteArray := do
  let count ← d.length?
  match d with
  | whole depth all =>
    let size := (depth + 7) / 8
    return count.fold (init := .empty) fun at' _ out =>
      all.foldl (init := out) fun out own => littleEndian size ((own.getD at' 0) % 2 ^ (8 * size)).toNat out
  | real all =>
    return count.fold (init := .empty) fun at' _ out =>
      all.foldl (init := out) fun out own => littleEndian 4 (own.getD at' 0).toBits.toNat out

end Data

end Codecs
