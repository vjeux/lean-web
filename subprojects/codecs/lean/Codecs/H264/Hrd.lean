import Codecs.Notation.Value

/-!
# The buffer of decoded pictures that goes by times (§C.2)

The text describes an imagined decoder that takes each picture out of one buffer at a time that the stream says, decodes it in no time, and keeps it in another buffer until its time to be shown has
come and no later picture needs it. A sequence promises how many frames that second buffer has at most (§C, unit 30; §E.2.1, unit 295), and a stream is held to it here.

A real decoder has no such times: it shows its pictures in their order as soon as it can (§C.4), and that is another buffer, which `codecs-notation` reads from the text.
-/

namespace Codecs.H264.Hrd

/-- The frames that are references at some moment, by their numbers, and how many there are besides that only stand in for missing ones. -/
structure References where
  numbers : List Int := []
  missing : Nat := 0
deriving Repr, DecidableEq, Inhabited

/-- What the buffer needs to know of a picture, in the order in which pictures are decoded. Two fields of one frame are two pictures with one number. -/
structure Picture where
  number : Int
  isReference : Bool
  isIdr : Bool
  /-- `no_output_of_prior_pics_flag`. -/
  dropsOthers : Bool
  /-- `PicWidthInMbs` and `FrameHeightInMbs`, and `max_dec_frame_buffering`. -/
  size : Nat × Nat
  buffers : Nat
  /-- When it is decoded, `tr( n )`, and when it is shown, `to,dpb( n )`. -/
  decoded : Rat
  shown : Rat
  /-- The references behind the frames that stand in for missing ones before it; none where there are no such frames. -/
  behindMissing : Option References := none
  /-- The references that it leaves, itself among them. -/
  behind : References := {}
deriving Repr, Inhabited

/-- The frames that have a place in the buffer, each with the time at which the last of its pictures is shown, and those that stand in for missing ones. Before the first picture there is none
(§C.2, unit 7). [H.264: C.2/7] -/
structure Buffer where
  frames : List (Int × Rat) := []
  missing : Nat := 0
deriving Repr, DecidableEq, Inhabited

/-- How many places are not empty (§C.2.1, unit 5; §C.2.3, unit 17). [H.264: C.2.1/5; C.2.3/17] -/
def Buffer.fullness (b : Buffer) : Nat := b.frames.length + b.missing

/-- `to,dpb( n ) = tr( n ) + tc * dpb_output_delay( n )` (C-12). [H.264: C.2.2/6, 7] -/
def shownAt (decoded tick : Rat) (delay : Nat) : Rat := decoded + tick * delay

/-- `∆to,dpb( n ) = to,dpb( nn ) − to,dpb( n )` (C-13), where the picture `nn` is the next one that is shown. [H.264: C.2.2/21 to 23] -/
def shownFor (shown next : Rat) : Rat := next - shown

/-- What came before a picture: the last one, and whether an IDR picture was among all of them. -/
structure Before where
  last : Option Picture := none
  hasIdr : Bool := false
deriving Repr, Inhabited

/-- First, frames that stand in for the numbers that were left out (§C.2.1). Each takes a place (unit 12). A reference that one of them drives out goes when its time to be shown has come (unit 10); a
picture that was no reference before stays here, also when its time has come, for only the third step takes it away. [H.264: C.2/14; C.2.1/11, 12] -/
def Buffer.standIn (b : Buffer) (p : Picture) (before : Before) : Buffer := match p.behindMissing with
  | none => b
  | some left =>
    let isDrivenOut (number : Int) : Bool := (before.last.any (·.behind.numbers.contains number)) && !left.numbers.contains number
    { frames := b.frames.filter fun (number, shown) => !isDrivenOut number || shown > p.decoded, missing := left.missing }

/-- Whether an IDR picture takes all others away without showing them: it says so, or it isn't the first IDR picture and its frames have another size or its sequence another buffer than that of the
picture before it (§C.2.3, units 26 and 29; §C.4.4, unit 22). [H.264: C.2.3/21, 26, 29] -/
def Picture.empties (p : Picture) (before : Before) : Bool :=
  p.isIdr && (p.dropsOthers || before.hasIdr && before.last.any fun own => own.size != p.size || own.buffers != p.buffers)

/-- Third, what goes before the picture is stored (§C.2.3): all pictures, or those that are no references any more and whose time to be shown has come (units 33 to 37). [H.264: C.2/18;
C.2.3/30, 33, 34, 36, 37] -/
def Buffer.remove (b : Buffer) (p : Picture) (before : Before) : Buffer :=
  if p.empties before then {} else
    { frames := b.frames.filter fun (number, shown) => p.behind.numbers.contains number || shown > p.decoded, missing := p.behind.missing }

/-- Fourth, the picture itself (§C.2.4): a reference is stored, and another picture when it isn't shown at once (§C.2.4.1, units 1 to 3; §C.2.4.2, units 1 to 8). The second field of a frame goes to
the place of the first one. [H.264: C.2/20; C.2.2/13, 16; C.2.4/5, 6; C.2.4.1/2, 3; C.2.4.2/2, 3, 5 to 8] -/
def Buffer.store (b : Buffer) (p : Picture) : Buffer :=
  if !p.isReference && p.shown ≤ p.decoded then b else
    let before := b.frames.lookup p.number
    { b with frames := (p.number, max p.shown (before.getD p.shown)) :: b.frames.filter (·.1 != p.number) }

/-- What one picture does to the buffer, in the order that the text has (§C.2, units 8 to 20), and how many places are taken at most when something was stored: behind the frames that stand in, if
there are any, and behind the picture itself. Decoding it, the second step, takes none: until it is stored it stands elsewhere (§C.2.2, unit 25), and a picture that is no reference and is shown at
once never comes in (unit 13; §C, unit 37). [H.264: C.2/16; C.2.2/25] -/
def Buffer.step (b : Buffer) (p : Picture) (before : Before) : Buffer × Nat :=
  let first := b.standIn p before
  let last := (first.remove p before).store p
  (last, max (if p.behindMissing.isSome then first.fullness else 0) last.fullness)

/-- How many places the pictures of a stream take at most, one behind the other, and how many its sequence has for each of them: at least one (§C, unit 30). [H.264: C/30] -/
def places (all : List Picture) : List (Nat × Nat) :=
  let (_, _, out) := all.foldl (init := (({} : Buffer), ({} : Before), ([] : List (Nat × Nat)))) fun (b, before, out) p =>
    let (b, most) := b.step p before
    (b, { last := some p, hasIdr := before.hasIdr || p.isIdr }, (most, max 1 p.buffers) :: out)
  out.reverse

/-- Whether a stream needs no more places than it says (§E.2.1, unit 296). [H.264: E.2.1/295] -/
def hasRoom (all : List Picture) : Bool := (places all).all fun (most, size) => most ≤ size

/-- spec 068 FR9: where each picture is shown when it is decoded and none is a reference, no place is ever taken. -/
theorem nothing_waits_that_is_shown (b : Buffer) (p : Picture) (before : Before) (h : p.isReference = false) (now : p.shown ≤ p.decoded) :
    (b.step p before).1 = (b.standIn p before).remove p before := by
  simp [Buffer.step, Buffer.store, h, now]

end Codecs.H264.Hrd
