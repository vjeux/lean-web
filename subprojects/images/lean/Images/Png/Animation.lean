import Images.Png.Decode

/-!
# Animations (PNG 3 §4.9, §11.3.6)

"An APNG stream is a normal PNG stream as defined in previous versions of the PNG Specification, with three additional chunk types describing the animation
and providing additional frame data." (§4.9.1) "Some PNG images — called Animated PNG (APNG) — also contain a frame-based animation sequence, the animated image. The first
frame of this may be — but need not be — the static image. Non-animation-capable displays (such as printers) will display the static image rather than the animation sequence. The static
image, and each individual frame of an animated image, corresponds to a reference image and is stored as a PNG image." (§4.1) Here are the frames that its chunks have, when each shows, and what each makes of the output buffer.
-/

namespace Images.Png

open Images.Gen.Png

/-! ## The frames of a datastream (§4.9.1, §4.9.2, §11.3.6) -/

/-- What is wrong with an animation. "Decoders shall treat out-of-order APNG chunks as an error." (§13.1) A frame is named by its number, from 0 on. -/
inductive AnimationProblem where
  /-- "The first fcTL chunk shall contain sequence number 0, and the sequence numbers in the remaining fcTL and fdAT chunks shall be in ascending order, with no
  gaps or duplicates." (§4.9.2) "sequence_number defines the sequence number of the animation chunk, starting from 0." (§11.3.6.2) -/
  | sequence (expected found : Nat)
  /-- "This must equal the number of fcTL chunks." (§11.3.6.1) "If this value does not equal the actual number of frames it should be treated as an error."
  (§11.3.6.1) -/
  | frameCount (said found : Nat)
  /-- "At least one fdAT chunk is required for each frame, except for the first frame, if that frame is represented by an IDAT chunk." (§11.3.6.3) -/
  | noData (frame : Nat)
  /-- Frame data before any frame: "Exactly one fcTL chunk chunk is required for each frame." (§11.3.6.2) -/
  | noControl
  /-- "The fcTL chunk corresponding to the default image, if it exists, has these restrictions:" (§11.3.6.2) "The x_offset and y_offset fields must be 0."
  (§11.3.6.2) "The width and height fields must equal the corresponding fields from the IHDR chunk." (§11.3.6.2) -/
  | defaultImage
  /-- The image data of a frame. -/
  | data (frame : Nat) (problem : DataProblem)
deriving Repr, DecidableEq

/-- A frame as the chunks have it: what its control chunk says, and its compressed image data. "The fdAT chunk serves the same purpose for animations as the IDAT chunks do for
static images; the set of fdAT chunks contains the image data for all frames (or, for animations which include the static image as first frame, for all frames after the first
one)." (§11.3.6.3) -/
structure Compressed where
  control : fcTL
  data : ByteArray := .empty
  /-- Whether a chunk with image data was there. -/
  hasData : Bool := false

/-- What was found so far while the chunks go by. -/
structure Search where
  /-- Whether the static image was there. -/
  hasImage : Bool := false
  /-- The frames, the last one first. -/
  frames : List Compressed := []
  /-- The sequence number that comes next. "The fcTL and fdAT chunks have a zero-based, 4 byte sequence number. Both chunk types share the sequence." (§4.9.2) -/
  next : Nat := 0
  problem : Option AnimationProblem := none

/-- With the first problem. What follows it is not looked at: "It is strongly recommended that when any error is encountered decoders should discard all
subsequent frames, stop the animation, and revert to displaying the static image. A decoder which detects an error before the animation has started should display the static
image." (§13.1) -/
def Search.stop (s : Search) (p : AnimationProblem) : Search := { s with problem := s.problem <|> some p }

/-- With more image data for the last frame. "The compressed datastream for each frame is then the concatenation, in ascending sequence number order, of the
contents of the frame_data fields of all the fdAT chunks within a frame." (§11.3.6.3) "Because of the sequence number, fdAT chunks may not be of zero length); however the
frame_data fields may be of zero length." (§11.3.6.3) -/
def Search.append (s : Search) (data : ByteArray) : Search := match s.frames with
  | [] => s
  | frame :: rest => { s with frames := { frame with data := frame.data ++ data, hasData := true } :: rest }

/-- One chunk. "The static image may be included as the first frame of the animation by the presence of a single fcTL chunk before IDAT. Otherwise, the static
image is not part of the animation. Subsequent frames are encoded in fdAT chunks, which have the same structure as IDAT chunks, except preceded by a sequence
number. Information for each frame about placement and rendering is stored in fcTL chunks." (§4.9.1) Of several in front of the image the last one counts, and each takes its number: all browsers play
such a file, see `DIFFERENCES.md`. -/
def Search.add (known : Header) (s : Search) (chunk : ChunkData) : Search :=
  if s.problem.isSome then s
  else match chunk with
  | .fcTL control =>
    if control.sequence_number != s.next then s.stop (.sequence s.next control.sequence_number)
    else if !s.hasImage then { s with frames := [{ control }], next := s.next + 1 }
    else if s.frames.any fun frame => !frame.hasData then s.stop (.noData (s.frames.length - 1))
    else { s with frames := { control } :: s.frames, next := s.next + 1 }
  | .fdAT data =>
    if data.sequence_number != s.next then s.stop (.sequence s.next data.sequence_number)
    else if s.frames.isEmpty then s.stop .noControl
    else { s.append data.frame_data with next := s.next + 1 }
  | .IDAT data =>
    let s := { s with hasImage := true }
    match s.frames with
    | [frame] =>
      if frame.control.x_offset = 0 && frame.control.y_offset = 0 && frame.control.width = known.width && frame.control.height = known.height then
        s.append data.imageData
      else s.stop .defaultImage
    | _ => s
  | _ => s

/-- A frame, decoded. "The fcTL chunk defines the dimensions, position, delay and disposal of an individual frame." (§11.3.6.2) "Each frame inherits every property specified by any critical or ancillary chunks before the first IDAT chunk in the file, except the width
and height, which come from the fcTL chunk." (§11.3.6.3) -/
structure Frame where
  control : fcTL
  decoded : Decoded

/-- An animation: "The acTL chunk declares that this is an animated PNG image, gives the number of frames, and the number of times to loop." (§11.3.6.1) -/
structure Animation where
  /-- "num_plays indicates the number of times that this animation should play; if it is 0, the animation should play indefinitely. If nonzero, the animation
  should come to rest on the final frame at the end of the last play." (§11.3.6.1) `none` is without end. -/
  plays : Option Nat
  /-- The frames up to the first thing that ends the animation: "Each frame is identical for each play, therefore it is safe for applications to
  cache the frames." (§4.9.1) One whose zlib datastream is over can have less than its whole image. -/
  frames : List Frame
  /-- The first thing that is wrong. The frames before it are there: "APNG is designed to allow incremental display of frames before the entire datastream has been
  read. This implies that some errors may not be detected until partway through the animation." (§13.1) -/
  problem : Option AnimationProblem

/-- The image of a frame. "When decompressed, the datastream is the complete pixel data of a PNG image, including the filter byte at the beginning of each
scanline, similar to the uncompressed data of all the IDAT chunks. It utilizes the same bit depth, color type, compression method, filter method, interlace
method, and palette (if any) as the static image." (§11.3.6.3) -/
def Reading.frameOf (r : Reading) (known : Header) (frame : Compressed) : Frame :=
  let header := { known with width := frame.control.width, height := frame.control.height }
  { control := frame.control, decoded := r.decode header frame.data }

/-- Whether something that is wrong with the image data of a frame ends an animation. Bytes behind them do not, which a decoder ignores (`DataProblem.unusedBytes`), and neither does an index
that the palette has no color for: how a decoder goes on there "is now required by this specification" (§13.1), so there is nothing to stop for. Where more data can come, it is no end when some
are not there. All browsers go on behind data that are too short, too long or have another check value, which the text advises against: see `DIFFERENCES.md`. -/
def DataProblem.endsAnimation (problem : DataProblem) (canGrow : Bool) : Bool :=
  match problem with
  | .unusedBytes | .indexBeyondPalette | .tooShort | .tooLong | .compressed .dataCheck => false
  | .needsInput => !canGrow
  | _ => true

/-- Whether the first frame is shown with what there is of it, though the animation ends with its image data: where these can't be decompressed. All browsers do so, and the text says: "A
decoder which detects an error before the animation has started should display the static image." (§13.1). See `DIFFERENCES.md`. -/
def DataProblem.leavesFirst : DataProblem → Bool
  | .compressed _ => true
  | _ => false

/-- What is wrong with the image data of a frame and ends the animation. -/
def Frame.problem? (frame : Frame) (canGrow : Bool) : Option DataProblem :=
  frame.decoded.problems.find? (·.endsAnimation canGrow)

/-- The first thing that is wrong with the image data of some frames, `count` of which came before. Only the last one can grow. -/
def firstOf (canGrow : Bool) : List Frame → (count : Nat := 0) → Option AnimationProblem
  | [], _ => none
  | frame :: rest, count => match frame.problem? (canGrow && rest.isEmpty) with
    | some problem => some (.data count problem)
    | none => firstOf canGrow rest (count + 1)

/-- The animation of a datastream, if it has one: "To be recognized as an APNG, an acTL chunk must appear in the stream before any IDAT chunks." (§4.9.1) "The
acTL chunk must appear before the first IDAT chunk within a valid PNG stream." (§11.3.6.1) One that stands behind has no place (`hasPlace`).

`stopped` says whether more chunks can come: "num_frames indicates the total number of frames in the animation." (§11.3.6.1) What is wrong with the data of a frame comes before what is
wrong with a chunk behind them, and the frames end there: "It is strongly recommended that when any error is encountered decoders should discard all subsequent frames, stop the animation, and
revert to displaying the static image." (§13.1) -/
def Reading.animation? (r : Reading) (stopped : Stopped) (limits : Limits := {}) : Option Animation :=
  match r.header? limits, r.find? fun | .acTL control => if (limits.beyond? 0 0 control.num_frames).isSome then none else some control | _ => none with
  | some known, some control =>
    let s : Search := r.chunks.foldl (fun s chunk => s.add known chunk) {}
    let isOver := stopped = .atEnd
    let s := if isOver && s.frames.any fun frame => !frame.hasData then s.stop (.noData (s.frames.length - 1)) else s
    let s := if control.num_frames < s.frames.length || isOver && s.frames.length < control.num_frames then
      s.stop (.frameCount control.num_frames s.frames.length) else s
    let frames := (s.frames.reverse.take control.num_frames).map (r.frameOf known)
    let isRight (frame : Frame) : Bool := (frame.problem? false).isNone
    let isShown (frame : Frame) : Bool := isRight frame || (frame.problem? false).any (·.leavesFirst)
    some
      { plays := if control.num_plays = 0 then none else some control.num_plays
        frames := if frames.head?.any isRight then frames.takeWhile isRight else (frames.take 1).filter isShown
        problem := firstOf (!isOver || s.problem.isSome) frames <|> s.problem }
  | _, _ => none

/-- How long a frame shows, in seconds: "delay_num and delay_den define the numerator and denominator of the delay fraction; indicating the time to display the
current frame, in seconds. If the denominator is 0, it is to be treated as if it were 100 (that is, delay_num then specifies 1/100ths of a second). If the the
value of the numerator is 0 the decoder should render the next frame as quickly as possible, though viewers may impose a reasonable lower bound." (§11.3.6.2)
"They are encoded as two-byte unsigned integers." (§11.3.6.2) "Frame timings should be independent of the time required for decoding and display of each frame, so that animations will run at the same rate regardless of the
performance of the decoder implementation." (§11.3.6.2) So this is all that a time line needs. -/
def Frame.delay (frame : Frame) : Rat :=
  (frame.control.delay_num : Rat) / (if frame.control.delay_den = 0 then 100 else frame.control.delay_den : Nat)

/-! ## The output buffer (§4.9.3, §11.3.6.2) -/

/-- "The output buffer is a pixel array with dimensions specified by the width and height parameters of the PNG IHDR chunk. Conceptually, each frame is
constructed in the output buffer before being composited onto the canvas. The contents of the output buffer are available to the decoder. The corners of the output buffer are mapped to the corners of the canvas." (§4.9.3) "The
boundaries of the entire animation are specified by the width and height parameters of the IHDR chunk, regardless of whether the default image is part of the
animation." (§4.9.1) Its samples have the depth of the image's. -/
structure Buffer where
  width : Nat
  height : Nat
  pixels : Array Pixel
deriving DecidableEq

/-- "Conceptually, at the beginning of each play the output buffer shall be completely initialized to a fully transparent black rectangle, with width and height
dimensions from the IHDR chunk." (§4.9.1) "As noted earlier, the output buffer must be completely initialized to fully transparent black at the beginning of each
play. This is to ensure that each play of the animation will be identical." (§11.3.6.2) -/
def Buffer.start (width height : Nat) : Buffer := ⟨width, height, .replicate (width * height) .transparentBlack⟩

/-- The pixel in the column `x` and the row `y`. -/
def Buffer.pixel (b : Buffer) (x y : Nat) : Pixel := b.pixels[y * b.width + x]?.getD .transparentBlack

/-- Another pixel in every place, by the one that is there. -/
def Buffer.map (b : Buffer) (f : (x y : Nat) → Pixel → Pixel) : Buffer :=
  { b with pixels := b.pixels.mapIdx fun i pixel => f (i % b.width) (i / b.width) pixel }

/-- Whether a pixel is in the region of a frame: "x_offset and y_offset define the x and y position of the following frame." (§11.3.6.2) "width and height define the
width and height of the following frame." (§11.3.6.2) -/
def isIn (control : fcTL) (x y : Nat) : Bool :=
  control.x_offset ≤ x && x < control.x_offset + control.width && control.y_offset ≤ y && y < control.y_offset + control.height

/-- One pixel over another, whose largest sample is `most`, each sample to the nearest one. "output = alpha * foreground + (1-alpha) * background" (§13.16) is for a
background that is opaque, and `over_opaque` says that this is the same there. The text does not say what becomes of a pixel that is transparent itself. This is
Porter and Duff's operator, whose colors are weighted by what each of the two leaves of the other. -/
def Pixel.over (most : Nat) (front back : Pixel) : Pixel :=
  let weightFront := front.alpha * most
  let weightBack := back.alpha * (most - front.alpha)
  let weight := weightFront + weightBack
  let mix (f b : Nat) := if weight = 0 then 0 else (2 * (weightFront * f + weightBack * b) + weight) / (2 * weight)
  ⟨mix front.red back.red, mix front.green back.green, mix front.blue back.blue, (2 * weight + most) / (2 * most)⟩

/-- How samples stand for light. -/
structure Light where
  /-- The intensity of a sample, where 1 is that of the largest one. -/
  intensity : Nat → Rat
  /-- The sample for an intensity. -/
  sample : Rat → Nat

/-- The same with intensities: "This computation should be performed with intensity samples (not gamma-encoded samples). For color images, the computation is done separately for R, G, and
B samples." (§13.16) "where alpha and the input and output sample values are expressed as fractions in the range 0 to 1." (§13.16) -/
def Pixel.overInLight (light : Light) (most : Nat) (front back : Pixel) : Pixel :=
  let alpha : Rat := front.alpha / most
  let behind : Rat := back.alpha / most * (1 - alpha)
  let mix (f b : Nat) := if alpha + behind = 0 then 0 else light.sample ((alpha * light.intensity f + behind * light.intensity b) / (alpha + behind))
  ⟨mix front.red back.red, mix front.green back.green, mix front.blue back.blue, (front.over most back).alpha⟩

/-- What a frame makes of the output buffer. "blend_op specifies whether the frame is to be alpha blended into the current output buffer content, or whether it
should completely replace its region in the output buffer." (§11.3.6.2) "If blend_op is APNG_BLEND_OP_SOURCE all color components of the frame, including alpha,
overwrite the current contents of the frame's output buffer region. If blend_op is APNG_BLEND_OP_OVER the frame should be composited onto the output buffer
based on its alpha, using a simple OVER operation as described in Alpha Channel Processing." (§11.3.6.2) With `light` it is done with intensities, as the text recommends, and without it with the
samples as they are. Where a pixel of the frame has not come, the buffer stays as it is. -/
def Frame.draw (frame : Frame) (buffer : Buffer) (light : Option Light := none) : Buffer :=
  buffer.map fun x y back =>
    match if isIn frame.control x y then frame.decoded.shown (x - frame.control.x_offset) (y - frame.control.y_offset) else none with
    | none => back
    | some front =>
      let most := frame.decoded.image.header.most
      if BlendOp.of? frame.control.blend_op = some .APNG_BLEND_OP_OVER then light.elim (front.over most back) (front.overInLight · most back) else front

/-- The output buffer when the time of a frame is over: "dispose_op defines the type of frame area disposal to be done after rendering this frame; in other words,
it specifies how the output buffer should be changed at the end of the delay (before rendering the next frame)." (§11.3.6.2)

- `APNG_DISPOSE_OP_NONE`: "no disposal is done on this frame before rendering the next; the contents of the output buffer are left as is." (§11.3.6.2)
- `APNG_DISPOSE_OP_BACKGROUND`: "the frame's region of the output buffer is to be cleared to fully transparent black before rendering the next frame." (§11.3.6.2)
- `APNG_DISPOSE_OP_PREVIOUS`: "the frame's region of the output buffer is to be reverted to the previous contents before rendering the next frame." (§11.3.6.2) "If
  the first fcTL chunk uses a dispose_op of APNG_DISPOSE_OP_PREVIOUS it should be treated as APNG_DISPOSE_OP_BACKGROUND." (§11.3.6.2) For the first frame both are the
  same, for the buffer before it is fully transparent black. -/
def Frame.dispose (frame : Frame) (before drawn : Buffer) : Buffer :=
  match DisposeOp.of? frame.control.dispose_op with
  | some .APNG_DISPOSE_OP_BACKGROUND => drawn.map fun x y pixel => if isIn frame.control x y then .transparentBlack else pixel
  | some .APNG_DISPOSE_OP_PREVIOUS => drawn.map fun x y pixel => if isIn frame.control x y then before.pixel x y else pixel
  | _ => drawn

/-- What the output buffer shows during each of some frames, from what it has before them. -/
def shown (buffer : Buffer) (light : Option Light := none) : List Frame → List Buffer
  | [] => []
  | frame :: rest => let drawn := frame.draw buffer light; drawn :: shown (frame.dispose buffer drawn) light rest

/-- What each frame of a play shows, with how long it does, in seconds. -/
def Animation.play (a : Animation) (width height : Nat) (light : Option Light := none) : List (Buffer × Rat) :=
  (shown (.start width height) light a.frames).zip (a.frames.map Frame.delay)

end Images.Png
