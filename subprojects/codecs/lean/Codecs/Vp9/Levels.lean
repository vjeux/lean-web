import Codecs.Vp9.Decode

/-!
# VP9's levels

What a stream may ask of a decoder at most: the rates, sizes and tiles of each level (Annex A). The numbers are those of the text's own table.
-/

namespace Codecs.Vp9.Levels

/-- What a level allows (§A.1). -/
structure Limits where
  name : String
  /-- Luma samples in a second, and of one frame. -/
  sampleRate : Nat
  picture : Nat
  /-- In thousands of bits: in a second, and of four frames. The text has no number yet for the buffer of four levels. -/
  bitrate : Nat
  buffer : Option Nat
  ratio : Nat
  tiles : Nat
  altRefDistance : Nat
  references : Nat
deriving Repr, DecidableEq, Inhabited

/-- The 14 levels, from the table of §A.1. [VP9: A.1/2] -/
def all : List Limits := ((printed.lookup "A.1/table-1").getD []).filterMap fun
  | [name, rate, picture, bitrate, buffer, ratio, tiles, distance, references, _] => do
    return {
      name := ← name.text?, sampleRate := ← rate.whole?, picture := ← picture.whole?, bitrate := ← bitrate.whole?, buffer := buffer.whole?
      ratio := ← ratio.whole?, tiles := ← tiles.whole?, altRefDistance := ← distance.whole?, references := ← references.whole? }
  | _ => none

/-- A frame that was decoded. -/
structure Decoded where
  width : Nat
  height : Nat
  /-- The bytes that it has. -/
  bytes : Nat
  isShown : Bool
  /-- How many columns of tiles it has. -/
  columns : Nat
  subX : Nat
  subY : Nat
  bitDepth : Nat
  isKey : Bool
  /-- The places for references that it writes or takes from. -/
  places : List Nat
deriving Repr, Inhabited

/-- Its luma samples. -/
def Decoded.size (f : Decoded) : Nat := f.width * f.height

/-- What the levels call a picture's size: with what the inverse transform writes beyond its right and its lower edge. The text says up to 32 samples and no formula; here it's up to the end of the
largest transform block, whose sides are 32 (docs/open-points.md). [VP9: A.1/6/1, 2] -/
def Decoded.extended (f : Decoded) : Nat := ((f.width + 31) / 32 * 32) * ((f.height + 31) / 32 * 32)

/-- An alternate reference frame: one that is decoded and not shown. -/
def Decoded.isAltRef (f : Decoded) : Bool := !f.isShown

/-- The bits of its samples without any compression. -/
def Decoded.rawBits (f : Decoded) : Nat :=
  let chroma := ((f.width + f.subX) >>> f.subX) * ((f.height + f.subY) >>> f.subY)
  (f.size + 2 * chroma) * f.bitDepth

/-- Frames in groups, each beginning with an alternate reference frame and ending before the next one. What stands before the first one is a group of its own. -/
def groups : List Decoded → List (List Decoded)
  | [] => []
  | f :: rest => match groups rest with
    | [] => [[f]]
    | own :: more => if (own.head?.map (·.isAltRef)).getD false then [f] :: own :: more else (f :: own) :: more

/-- The most luma samples that a number of frames one after the other have. -/
def mostIn (count : Nat) : List Decoded → Nat
  | [] => 0
  | f :: rest => max (((f :: rest).take count).map (·.size)).sum (mostIn count rest)

/-- Luma samples in a second at most, `rate` frames being shown in one: the mean over a group of frames that begins with an alternate reference frame. Without such a frame it's what any second
has, and of a stream that is shorter all of it, for as long as a second. [VP9: A.1/4/1, 2; A.1/21/1 to 5] -/
def sampleRate (frames : List Decoded) (rate : Rat) : Rat :=
  if !frames.any (·.isAltRef) then
    let count := min frames.length (max 1 rate.ceil.toNat)
    if count = 0 then 0 else mostIn count frames * rate / count
  else (groups frames).foldl (init := 0) fun most own =>
    let shown := own.countP (·.isShown)
    if shown = 0 then most else max most ((own.map (·.size)).sum * rate / shown)

/-- Bits in a second, over the whole stream. [VP9: A.1/8] -/
def bitrate (frames : List Decoded) (rate : Rat) : Rat :=
  let shown := frames.countP (·.isShown)
  if shown = 0 then 0 else 8 * (frames.map (·.bytes)).sum * rate / shown

/-- The bits of four frames that follow each other, at most. [VP9: A.1/10] -/
def bufferSize : List Decoded → Nat
  | [] => 0
  | f :: rest => max (8 * ((f :: rest.take 3).map (·.bytes)).sum) (bufferSize rest)

/-- How many times larger the samples are than what is coded; none where nothing is. [VP9: A.1/12] -/
def ratio (frames : List Decoded) : Option Rat :=
  let bits := 8 * (frames.map (·.bytes)).sum
  if bits = 0 then none else some (((frames.map (·.rawBits)).sum : Rat) / (bits : Rat))

/-- How many frames an alternate reference frame comes behind the one before, at least; none with fewer than two. [VP9: A.1/16] -/
def altRefDistance (frames : List Decoded) : Option Nat :=
  let places := frames.zipIdx.filterMap fun (f, n) => if f.isAltRef then some n else none
  ((places.drop 1).zip places).foldl (init := none) fun least (b, a) => some (min (b - a) (least.getD (b - a)))

/-- How many places for references are used at most. A key frame puts the same picture into all of them, so they're counted from there on: those that a frame behind it writes or takes from. The
text only says "used"; libvpx 1.17.0's encoder counts them so. [VP9: A.1/18] -/
def references (frames : List Decoded) : Nat :=
  (frames.foldl (init := (([] : List Nat), 0)) fun (seen, most) f =>
    if f.isKey then ([], most) else
      let seen := (seen ++ f.places).eraseDups
      (seen, max most seen.length)).2

/-- What of a stream is beyond a level, by the names that the text's table has for it. [VP9: A.1/14/1, 2] -/
def problems (own : Limits) (frames : List Decoded) (rate : Rat) : List String :=
  let kinds : List (String × Bool) := [
    ("sample rate", sampleRate frames rate > own.sampleRate),
    ("picture size", frames.any fun f => f.extended > own.picture),
    ("bitrate", bitrate frames rate > 1000 * own.bitrate),
    ("buffer size", own.buffer.any fun most => bufferSize frames > 1000 * most),
    ("compression ratio", (ratio frames).any fun (r : Rat) => r < (own.ratio : Rat)),
    ("tiles", frames.any fun f => f.columns > own.tiles),
    ("distance of alternate reference frames", (altRefDistance frames).any (· < own.altRefDistance)),
    ("reference frames", references frames > own.references)]
  kinds.filterMap fun (name, isBeyond) => if isBeyond then some name else none

/-- The lowest level that a stream keeps to. -/
def lowest? (frames : List Decoded) (rate : Rat) : Option Limits := all.find? fun own => (problems own frames rate).isEmpty

end Codecs.Vp9.Levels
