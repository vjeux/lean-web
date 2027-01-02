import Codecs.Av1.Decode
import Codecs.Av1.Model
import Codecs.Gen.Av1.Checked

/-!
# What a stream has to keep to

The text asks more of a stream than a decoder looks after. Here a stream is decoded by the same program with everything that is asked in its places (`checks.txt`), and what does not hold
is given by its paragraph. Beside that are what its frames, metadata and times are: the points at which decoding can begin (§7.6), and what its level allows (Annexes A and E).
-/

namespace Codecs.Av1

open Notation

/-- The program with what the text asks of streams, its names resolved. -/
def checkedLinked : Except String Linked := checked.link.map (·.lenient)

/-- At what kinds of frames decoding can begin (§7.6.2). -/
inductive Point where
  /-- A key frame that is shown, in a temporal unit with a sequence header: a key frame random access point. -/
  | shownKey
  /-- One that is not shown: a delayed random access point. -/
  | delayed
  /-- The frame that shows such a one again: a key frame dependent recovery point. -/
  | recovery
deriving Repr, DecidableEq, Inhabited

namespace Points

/-- What a frame's header is as such a point: its type and whether it is shown, whether its unit has a sequence header, and for a frame that is shown again whether that one was a
delayed point. -/
def kind (frameType : Nat) (isShown isShownAgain hasSequence wasDelayed : Bool) : Option Point :=
  if isShownAgain then if wasDelayed then some .recovery else none
  else if frameType != 0 || !hasSequence then none
  else if isShown then some .shownKey else some .delayed

end Points

/-- What the sequence header before a frame says of an operating point (§5.5, §E.1). -/
structure Said where
  /-- Which header it is: how many have come that differ from the one before in more than what this says of delays. Frames with one number are one stream for their level and for the model of a
  decoder. -/
  number : Nat
  level : Nat
  tier : Nat
  profile : Nat
  isStill : Bool
  parameters : Model.Parameters
deriving Inhabited

/-- What was seen of one frame of an operating point. -/
structure Seen where
  /-- The number of its temporal unit, and that of its coded video sequence. The checks count these, for a sequence begins with the first frame header of a unit, also with one that this operating point
  does not have (§7.5). -/
  unit : Nat
  sequence : Nat
  point : Option Point
  layer : Nat × Nat
  frame : Levels.Decoded
  header : List (String × Rat)
  /-- The bits of the OBUs from behind the last frame that was decoded to the end of this one, and those from the beginning of the unit on. -/
  bits : Nat
  unitBits : Nat
  /-- When it is taken out of the buffer, and when it is shown, in ticks. -/
  removal : Option Nat
  presentation : Option Nat
  /-- None where the header has no such operating point. -/
  said : Option Said
deriving Inhabited

/-- What a stream is and does wrong. -/
structure Report where
  /-- What the text asks and what does not hold, by its section and paragraphs, each once. -/
  problems : List String := []
  /-- Where the program of the text does not go on, for another reason than that. -/
  ended : End Error := .done
  frames : List Seen := []
  metadata : List OfLayer := []
  /-- The number of the coded video sequence that each temporal unit belongs to, by the number of the unit. -/
  sequences : Array Nat := #[0]
  /-- How many operating points its sequence headers have at most. -/
  points : Nat := 1
deriving Inhabited

/-- The names by which the model's functions ask of a header, beside the layer (§E.4.6, §E.5). -/
def headerNames : List String := ["show_existing_frame", "show_frame", "frame_type", "refresh_frame_flags", "frame_to_show_map_idx", "UpscaledWidth", "FrameHeight",
  "max_frame_width_minus_1", "max_frame_height_minus_1"]

/-- What is seen of a stream while it goes by. -/
structure Watch where
  report : Report := {}
  unit : Nat := 0
  hasSequence : Bool := false
  /-- The bits of the OBUs behind the last group, those of this unit, and the bytes of the OBUs of this frame. -/
  bits : Nat := 0
  unitBits : Nat := 0
  bytes : Nat := 0
  /-- The references that are delayed points. -/
  delayed : List Nat := []
deriving Inhabited

/-- The tiles of the frame whose header was read last (§A.3). -/
def tiles (l : Linked) (s : Notation.State) : List Levels.Tile :=
  let number (x : String) : Nat := ((l.number x s).getD 0).toNat
  let at_ (x : String) (i : Nat) : Nat := ((l.array x s).number i).toNat
  (List.range (number "TileRows")).flatMap fun row => (List.range (number "TileCols")).map fun column =>
    let (left, right) := (at_ "MiColStarts" column, at_ "MiColStarts" (column + 1))
    let (top, bottom) := (at_ "MiRowStarts" row, at_ "MiRowStarts" (row + 1))
    { width := (right - left) * 4, height := (bottom - top) * 4, isRightmost := right == number "MiCols"
      widthInside := number "FrameWidth" - left * 4, heightInside := number "FrameHeight" - top * 4 }

/-- What the sequence header that was read last says of the operating point that is decoded; none when it has fewer. What it does not say may still be there from one before it, so each is asked only
where the header has it. -/
def said (l : Linked) (s : Notation.State) : Option Said :=
  let number (x : String) : Nat := ((l.number x s).getD 0).toNat
  let has (x : String) : Bool := l.number x s == some 1
  let point := number "Operating_Point"
  let at_ (x : String) : Nat := ((l.array x s).number point).toNat
  if point > number "operating_points_cnt_minus_1" then none else
    let hasClock := has "timing_info_present_flag"
    let hasModel := hasClock && has "decoder_model_info_present_flag"
    let isScheduled := hasModel && at_ "decoder_model_present_for_this_op" == 1
    let isEqual := hasClock && has "equal_picture_interval"
    let start : Model.Parameters := { timeScale := 0, unitsInDisplayTick := 0 }
    some {
      number := number "Header_Number", level := at_ "seq_level_idx", tier := at_ "seq_tier", profile := number "seq_profile", isStill := has "still_picture"
      parameters := {
        timeScale := if hasClock then number "time_scale" else 0, unitsInDisplayTick := if hasClock then number "num_units_in_display_tick" else 0
        unitsInDecodingTick := if hasModel then number "num_units_in_decoding_tick" else 0
        isEqual, ticksPerPicture := if isEqual then number "num_ticks_per_picture_minus_1" + 1 else 1, isScheduled
        decoderDelay := if isScheduled then at_ "decoder_buffer_delay" else start.decoderDelay
        encoderDelay := if isScheduled then at_ "encoder_buffer_delay" else start.encoderDelay
        isLowDelay := isScheduled && at_ "low_delay_mode_flag" == 1
        displayDelay := if has "initial_display_delay_present_flag" && at_ "initial_display_delay_present_for_this_op" == 1 then some (at_ "initial_display_delay_minus_1" + 1) else none
        removalBits := if hasModel then number "buffer_removal_time_length_minus_1" + 1 else start.removalBits
        presentationBits := if hasModel then number "frame_presentation_time_length_minus_1" + 1 else start.presentationBits } }

/-- What the header that was read last says of its frame. A frame that is shown again has the size of its reference, and says nothing more (§5.9.2, §7.18.2). -/
def seen (l : Linked) (s : Notation.State) (w : Watch) : Seen :=
  let number (x : String) : Nat := ((l.number x s).getD 0).toNat
  let at_ (x : String) (i : Nat) : Nat := ((l.array x s).number i).toNat
  let has (x : String) : Bool := l.number x s == some 1
  let isShownAgain := has "show_existing_frame"
  let isShown := !isShownAgain && has "show_frame"
  let isExtended := has "obu_extension_flag"
  let layer := if isExtended then (number "temporal_id", number "spatial_id") else (0, 0)
  let again := number "frame_to_show_map_idx"
  let said := said l s
  let hasModel := has "timing_info_present_flag" && has "decoder_model_info_present_flag"
  { unit := w.unit, sequence := number "Sequence_Number"
    point := Points.kind (number "frame_type") isShown isShownAgain w.hasSequence (w.delayed.contains again)
    layer
    frame := {
      width := if isShownAgain then at_ "RefUpscaledWidth" again else number "UpscaledWidth", height := if isShownAgain then at_ "RefFrameHeight" again else number "FrameHeight"
      codedWidth := number "FrameWidth", denominator := number "SuperresDenom"
      usesSuperresolution := has "use_superres", isShown, isShownAgain, bytes := w.bytes, spatial := layer.2
      tiles := if isShownAgain then [] else tiles l s, columns := if isShownAgain then 0 else number "TileCols" }
    header := ("spatial_id", (layer.2 : Rat)) :: headerNames.filterMap fun x => (l.number x s).map fun value => (x, (value : Rat))
    bits := w.bits, unitBits := w.unitBits
    removal := if !isShownAgain && (said.any (·.parameters.isScheduled)) && has "buffer_removal_time_present_flag" then
      let v := (l.array "buffer_removal_time" s).number (number "Operating_Point"); if v = nothing then none else some v.toNat else none
    presentation := if (isShown || isShownAgain) && hasModel && !has "equal_picture_interval" then (l.number "frame_presentation_time" s).map (·.toNat) else none
    said }

/-- Add a place to those that are there. -/
def Report.with (r : Report) (place : String) : Report := if r.problems.contains place then r else { r with problems := r.problems ++ [place] }

/-- Call a function. Where a question of the text fails, note it and go through the same again without that question, so that everything that is wrong is found and not only the first. -/
def again (l : Linked) (f : String) (all : List Int) (before : Notation.State) (r : Report) : (count : Nat) → Notation.State × Report
  | 0 => (l.call f all before, r)
  | count + 1 =>
    let after := l.call f all before
    match after.signal, after.why with
    | .stopped, .refused place _ =>
      let quiet : Linked := { l with bodies := l.bodies.map fun b => { b with run := b.run.without (· == place) } }
      again quiet f all before (r.with place) count
    | _, _ => (after, r)

/-- One OBU by the checked program: its bytes begin at `s.position`. One of a layer that the operating point does not have is passed over, and counts for nothing (§5.3.1, §6.4.1). -/
def watch (l : Linked) (s : Notation.State) (w : Watch) (left : Nat) : Notation.State × Watch :=
  let start := s.position
  let number (x : String) (s : Notation.State) : Nat := ((l.number x s).getD 0).toNat
  let (after, report) := again l "open_bitstream_unit" [left] s w.report 64
  let w := { w with report }
  if after.signal != .on then
    let ended : End Error := match after.why with
      | .input => .needsInput
      | .nothing f _ => .error (.undefined f)
      | .refused f _ => .error (.refused f)
      | .limit name => .limit name
      | .unsupported what => .unsupported what
      | .none => .done
    (after, { w with report := { w.report with ended } })
  else
    let type := number "obu_type" after
    let size := (after.position - start) / 8
    let w := if type = 2 then { w with unit := w.unit + 1, hasSequence := false, unitBits := 0, bytes := 0, report := { w.report with sequences := w.report.sequences.push 0 } } else w
    let w := { w with report := { w.report with sequences := w.report.sequences.modify w.unit fun _ => number "Sequence_Number" after } }
    if l.number "Is_Dropped" after == some 1 then (after, w) else
    let w := { w with bits := w.bits + 8 * size, unitBits := w.unitBits + 8 * size }
    let w := match type with
      | 1 => { w with hasSequence := true, report := { w.report with points := max w.report.points (number "operating_points_cnt_minus_1" after + 1) } }
      | 5 => { w with bytes := w.bytes + size, report := { w.report with metadata := w.report.metadata ++ (metadata l after after.position w.unit).toList } }
      -- A header that comes once more is none of them (§A.3).
      | 3 | 4 | 6 => { w with bytes := w.bytes + size }
      | _ => w
    -- A header that is new, and a frame whose tiles are all there.
    let isHeader := type == 3 || type == 6
    let isDone := isHeader && l.number "show_existing_frame" after == some 1 || (type == 4 || type == 6) && l.number "SeenFrameHeader" after == some 0
    if !isDone then (after, w)
    else
      let own := seen l after w
      let isShownAgain := own.frame.isShownAgain
      let flags := number "refresh_frame_flags" after
      let isIn (i : Nat) : Bool := flags >>> i % 2 == 1
      let delayed := if own.point == some .delayed then (w.delayed.filter (!isIn ·)) ++ (List.range 8).filter isIn else w.delayed.filter fun i => !isIn i || isShownAgain
      (after, { w with
        report := { w.report with frames := w.report.frames ++ [own] }
        bytes := 0, delayed
        bits := if isShownAgain then w.bits else 0 })

/-- All OBUs. -/
def watchAll (l : Linked) : (count : Nat) → Notation.State → Watch → Notation.State × Watch
  | 0, s, w => (s, w)
  | count + 1, s, w =>
    let left := s.input.size - s.position / 8
    if left = 0 || s.signal != .on then (s, w) else
      let (s, w) := watch l s w left
      watchAll l count s w

/-- A length of `leb128( )` at a byte (§4.10.5), and the byte behind it. -/
def lengthAt (data : ByteArray) (at_ : Nat) : Option (Nat × Nat) := go 8 at_ 0 1
where
  go : (count n own factor : Nat) → Option (Nat × Nat)
    | 0, _, _, _ => none
    | count + 1, n, own, factor => if h : n < data.size then
        let byte := data[n].toNat
        let own := own + byte % 128 * factor
        if byte < 128 then some (own, n + 1) else go count (n + 1) own (factor * 128)
      else none

/-- What stands one after the other between two bytes, each with its length before it: where each begins, and behind its end. None when a length goes beyond the end. -/
def parts (data : ByteArray) (stop : Nat) : (count : Nat) → (start : Nat) → Option (List (Nat × Nat))
  | 0, _ => some []
  | count + 1, start => if start ≥ stop then some [] else do
    let (length, first) ← lengthAt data start
    if first + length > stop then none
    return (first, first + length) :: (← parts data stop count (first + length))

/-- The OBUs of a stream in temporal units and frame units with their lengths (Annex B), by the text's own functions for what is asked of these units. -/
def watchUnits (l : Linked) (data : ByteArray) (s : Notation.State) (w : Watch) : Notation.State × Watch := match parts data data.size data.size 0 with
  | none => (s, { w with report := { w.report with ended := .needsInput } })
  | some units => units.foldl (init := (s, w)) fun (s, w) (first, stop) => match parts data stop (stop - first) first with
    | none => (s, { w with report := { w.report with ended := .needsInput } })
    | some frames => (frames.zipIdx).foldl (init := (s, w)) fun (s, w) ((first, stop), n) => match parts data stop (stop - first) first with
      | none => (s, { w with report := { w.report with ended := .needsInput } })
      | some obus =>
        let set (x : String) (n : Nat) (s : Notation.State) := (l.set x (n : Nat) s).getD s
        let s := set "Frame_Units" (n + 1) (set "Unit_Frames" 0 (set "Unit_Obus" 0 s))
        let (s, w) := obus.foldl (init := (s, w)) fun (s, w) (first, stop) =>
          if s.signal != .on then (s, w) else watch l { s with position := 8 * first } w (stop - first)
        -- A frame is whole where its unit ends (§B.3).
        if s.signal = .on && l.number "SeenFrameHeader" s == some 1 then (s, { w with report := w.report.with "B.3/6" }) else (s, w)

/-- Decode one operating point of a stream, and say what it does not keep to. -/
def checkPoint (l : Linked) (data : ByteArray) (framing : Framing) (point : Nat) : Report :=
  let set (x : String) (n : Nat) (s : Notation.State) := (l.set x (n : Nat) s).getD s
  let s := set "Operating_Point" point { l.start with input := data }
  let (s, w) := match framing with
    | .plain => watchAll l data.size s {}
    | .delimited => watchUnits l data (set "Is_Delimited" 1 s) {}
  -- What is asked of a whole temporal unit is asked where the next one begins, and here.
  if s.signal != .on then w.report else (again l "temporal_delimiter_obu" [] s w.report 64).2

/-- A report for each operating point, those of all sequence headers together (§7.5). -/
def reports (data : ByteArray) (framing : Framing := .plain) : List Report := match checkedLinked with
  | .error why => [{ ended := .unsupported why }]
  | .ok l =>
    let first := checkPoint l data framing 0
    first :: (List.range (first.points - 1)).map fun n => checkPoint l data framing (n + 1)

/-- One report of these: what any of them has found, and the frames and the metadata of the first one. -/
def together : List Report → Report
  | [] => {}
  | first :: others => others.foldl (init := first) fun all own =>
    { own.problems.foldl Report.with all with ended := if all.ended == .done then own.ended else all.ended }

/-- Decode a stream and say what it does not keep to: each of its operating points has to (§7.5). The frames and the metadata are those of the first one. A decoder does not need this: it shows
what it can (`decode`). -/
def check (data : ByteArray) (framing : Framing := .plain) : Report := together (reports data framing)

/-- The structure of layers that each coded video sequence has, by its number, wherever in it the metadata stands (§6.7.5). -/
def Report.structures (r : Report) : Array (Option (Nat × Option Scalability)) :=
  let start : Array (Option (Nat × Option Scalability)) := .replicate (r.sequences.foldl max 0 + 1) none
  r.metadata.foldl (init := start) fun all one => match one.own with
    | .scalability mode own => all.modify (r.sequences.getD one.unit 0) (·.or (some (mode, own)))
    | _ => all

/-- The temporal units of some frames, with their times (§A.3): when the first frame of each is decoded, by the schedule, and when the first one of its frames that are shown is shown. A frame that is shown again
belongs to the group of the next one that is decoded, and is taken out of the buffer with it (§E.2). Without a schedule a unit is taken to be decoded as it is shown (docs/open-points.md). -/
def unitsOf (structures : Array (Option (Nat × Option Scalability))) (frames : List Seen) (s : Model.Stream) : List Levels.Unit :=
  let p := s.parameters
  let last := (frames.getLast?.map (·.unit)).getD 0
  -- The first time that there is for each unit.
  let first (times : List (Nat × Option Rat)) : Array (Option Rat) := times.foldl (init := .replicate (last + 1) none) fun all (unit, time) => all.modify unit (·.or time)
  let removals := Model.removalTimes s
  let decoded := first (outOfTheBuffer frames removals)
  let shown := first (((frames.filter fun f => f.frame.isShown || f.frame.isShownAgain).map (·.unit)).zip (if p.isEqual then [] else Model.shownTimes s))
  let tick := Model.displayTick p
  (frames.splitBy fun a b => a.unit == b.unit).map fun own =>
    let (n, sequence) := (own.head?.map fun f => (f.unit, f.sequence)).getD (0, 0)
    -- One picture after the other when all are shown for the same time.
    let shown : Option Rat := if p.timeScale = 0 then none else if p.isEqual then some (n * p.ticksPerPicture * tick) else shown.getD n none
    { frames := own.map (·.frame), decodeTime := if removals.isEmpty then shown else decoded.getD n none, displayTime := shown, sequence, scalability := structures.getD sequence none }
where
  outOfTheBuffer : List Seen → (removals : List Rat) → List (Nat × Option Rat)
    | [], _ => []
    | f :: rest, removals => (f.unit, removals.head?) :: outOfTheBuffer rest (if f.frame.isShownAgain then removals else removals.drop 1)

/-- Frames behind one sequence header, for its level and for the model of a decoder. -/
def streamOf (r : Report) (point : Nat) (first : Said) (frames : List Seen) (clock : Option Model.Parameters) : Model.Stream :=
  let parameters := if first.parameters.timeScale != 0 then first.parameters else match clock with
    | some clock => { clock with displayDelay := clock.displayDelay.or first.parameters.displayDelay }
    | none => first.parameters
  let structures := r.structures
  let groups := frames.map fun f : Seen =>
    let sizes : List (Nat × Nat) := match structures.getD f.sequence none with
      | some (_, some own) => own.sizes.getD []
      | _ => []
    { unit := f.unit, bits := f.bits, unitBits := f.unitBits, frame := f.frame, sizes
      header := ("spatial_layer_dimensions_present_flag", if sizes.isEmpty then 0 else 1) :: f.header
      delays := f.said.bind fun own => if own.parameters.isScheduled then some ⟨own.parameters.decoderDelay, own.parameters.encoderDelay, own.parameters.isLowDelay⟩ else none
      removal := f.removal, presentation := f.presentation
      isAccess := f.point == some .shownKey || f.point == some .delayed, isShownPoint := f.point == some .shownKey || f.point == some .recovery : Model.Group }
  let own (units : List Levels.Unit) : Model.Stream :=
    { point, own := { level := first.level, tier := first.tier, profile := first.profile, isStill := first.isStill, units }, parameters, groups }
  own (unitsOf structures frames (own []))

/-- What each operating point is for its level and for the model of a decoder, behind each sequence header of a stream that says something else than the one before: what a header says does not go on into
sequences behind another one (§E.1). The times are those that the stream says; `clock` gives them where it says none. -/
def pointsOf (reports : List Report) (clock : Option Model.Parameters := none) : List Model.Stream :=
  let numbers := ((reports.flatMap fun r => r.frames.filterMap fun f => f.said.map (·.number)).eraseDups).mergeSort
  numbers.flatMap fun number => reports.zipIdx.filterMap fun (r, point) =>
    let frames := r.frames.filter fun f => f.said.any (·.number == number)
    ((frames.head?).bind (·.said)).map fun first => streamOf r point first frames clock

/-- The same for a stream that nobody has looked at yet. -/
def operatingPoints (data : ByteArray) (framing : Framing := .plain) (clock : Option Model.Parameters := none) : List Model.Stream := pointsOf (reports data framing) clock

end Codecs.Av1
