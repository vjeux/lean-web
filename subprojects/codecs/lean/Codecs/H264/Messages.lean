import Codecs.H264.Units
import Codecs.Notation.Link

/-!
# What a stream of H.264 says beside its pictures

The messages of supplemental enhancement information that a browser looks at (§D.1, §D.2), as whoever shows the pictures wants them: when a picture is shown and as what, the colors that were
meant for another display, the grain that a film had, and what others have put into the stream. No sample is decoded by them. A message that is in no list here is passed over by its size (spec
068 FR9).
-/

namespace Codecs.H264

open Notation

/-- A place in the plane of colors, in units of 0.00002 (§D.2.29). A number outside of what it can be says nothing. -/
structure Chromaticity where
  x : Option Nat
  y : Option Nat
deriving Repr, DecidableEq, Inhabited

/-- One of the times that a picture can have, up to three: when it was taken, or is ideally shown (§D.2.3). -/
structure ClockTime where
  /-- How the picture was scanned: 0 line by line, 1 by every second line, 2 when nobody knows (Table D-2). -/
  scan : Nat
  /-- How values of `frames` are left out, by the number of a table (Table D-3), and whether one was left out here. -/
  counting : Nat
  hasDropped : Bool
  /-- Whether the time since the one before says nothing. -/
  isApart : Bool
  /-- Whether `frames` counts frames of two ticks, and not of one. -/
  isInFields : Bool
  frames : Nat
  /-- None where the time before says it. -/
  seconds : Option Nat
  minutes : Option Nat
  hours : Option Nat
  offset : Int
deriving Repr, DecidableEq, Inhabited

/-- What the buffer of coded pictures begins with (§D.2.2): for each way in which the bytes can come, how long the first picture waits there and how much longer a later one can come before its time,
in ticks of a clock of 90 kHz. Once for all NAL units, and once for slices alone. -/
structure Buffering where
  sequence : Nat
  all : List (Nat × Nat)
  slices : List (Nat × Nat)
deriving Repr, DecidableEq, Inhabited

/-- A part of the scale of a component with its own values of the grain (§D.2.21). -/
structure GrainInterval where
  lowest : Nat
  highest : Nat
  values : List Int
deriving Repr, DecidableEq, Inhabited

/-- The grain of a film that was taken out before the pictures were coded, so that it can be put in again (§D.2.21). -/
structure Grain where
  /-- 0: noise that went through a filter of frequencies; 1: each sample made from those beside it. -/
  model : Nat
  /-- The bits of the samples that it is meant for, of luma and of chroma, and their colors. -/
  lumaDepth : Nat
  chromaDepth : Nat
  isFull : Bool
  primaries : Nat
  transfer : Nat
  matrix : Nat
  /-- 0: added to a sample; 1: in proportion to it. -/
  blending : Nat
  scale : Nat
  /-- For luma, Cb and Cr; an empty list for one without grain. -/
  components : List (List GrainInterval)
  /-- 0 for this picture alone; 1 until something else is said; more, and something else is said within so many order counts. -/
  period : Nat
deriving Repr, DecidableEq, Inhabited

/-- One message (§D.1). -/
inductive Message where
  | buffering (own : Buffering)
  /-- How many ticks after the last buffering period the picture leaves the one buffer, and how many more until it is shown; whether that is as a frame or as fields, and how often (Table D-1); and
  its times. -/
  | timing (removal output shape : Option Nat) (clocks : List ClockTime)
  /-- One that is registered by ITU-T T.35: the code of a country, its second byte when it has one, and the bytes that the country's rules give a meaning. Captions are in these. -/
  | registered (country : Nat) (extension : Option Nat) (payload : ByteArray)
  /-- One that nobody has registered: the 16 bytes by which those who made it know it again, and the others. -/
  | user (number payload : ByteArray)
  /-- So many numbers of frames from here on the pictures are right when a decoder begins here (§D.2.8). -/
  | recovery (count : Nat) (isExact isBroken : Bool) (changing : Nat)
  /-- None takes back what was said before. -/
  | grain (own : Option Grain)
  /-- The display that the colors were made on: three primaries, by custom green, blue and red, its white, and how bright and how dark it gets, in ten thousandths of a candela for a square meter (§D.2.29). -/
  | mastering (colors : List Chromaticity) (white : Chromaticity) (most least : Option Nat)
  /-- The brightest sample, and the largest mean of a picture, in candelas per square meter; none where nothing is said (§D.2.31). -/
  | light (most mean : Option Nat)
  /-- The transfer function in the place of the one that the sequence has (§D.2.32). -/
  | transfer (own : Nat)
  /-- One that has no meaning here, by its type (§D.2.39). -/
  | other (type : Nat)
deriving Inhabited

/-- What messages say about a whole sequence, from the picture on at which they stand: the display that its colors were made on (§D.2.29), how bright it is (§D.2.31), and the transfer function
that is meant (§D.2.32). Each is none where nobody says it. -/
structure OfSequence where
  mastering : Option (List Chromaticity × Chromaticity × Option Nat × Option Nat) := none
  light : Option (Option Nat × Option Nat) := none
  transfer : Option Nat := none
deriving Repr, DecidableEq, Inhabited

/-- What is known of a sequence behind one message more. [H.264: D.2.29/8; D.2.31/12; D.2.32/4] -/
def OfSequence.hear (s : OfSequence) : Message → OfSequence
  | .mastering colors white most least => { s with mastering := some (colors, white, most, least) }
  | .light most mean => { s with light := some (most, mean) }
  | .transfer own => { s with transfer := some own }
  | _ => s

/-- The place whose condition a message does not keep to, `isFirst` when its picture begins the sequence: what is said of a sequence is said at its first picture, and no other time otherwise.
[H.264: 7.4.1.2.2/8] -/
def OfSequence.wrong (s : OfSequence) (isFirst : Bool) (own : Message) : Option String :=
  let is (isThere isSame : Bool) (first same : String) : Option String := if !isThere && !isFirst then some first else if isThere && !isSame then some same else none
  match own with
  | .mastering colors white most least => is s.mastering.isSome (s.mastering == some (colors, white, most, least)) "D.2.29/6" "D.2.29/7"
  | .light most mean => is s.light.isSome (s.light == some (most, mean)) "D.2.31/10" "D.2.31/11"
  | .transfer own => is s.transfer.isSome (s.transfer == some own) "D.2.32/3" "D.2.32/5"
  | _ => none

/-- A place in the plane of colors with each of its numbers that is within its bounds (§D.2.29). -/
def Chromaticity.of (x y : Nat) : Chromaticity :=
  { x := if 5 ≤ x && x ≤ 37000 then some x else none, y := if 5 ≤ y && y ≤ 42000 then some y else none }

/-- A number that says something within these bounds alone. -/
def within (least most own : Nat) : Option Nat := if least ≤ own && own ≤ most then some own else none

/-- The delays of each way in which bytes can come, as the message read them last, for one of the two sets of parameters, whose last way has the number `last` (§D.2.2). -/
def delaysOf (l : Linked) (s : Notation.State) (delay offset last : String) (isThere : Bool) : List (Nat × Nat) :=
  let count := if isThere then ((l.number last s).getD 0).toNat + 1 else 0
  (List.range count).map fun i : Nat => (((l.array delay s).number i).toNat, ((l.array offset s).number i).toNat)

/-- The time with this number of the message that was read last (§D.2.3). [H.264: D.2.3/66, 70, 72, 73, 77] -/
def clockOf (l : Linked) (s : Notation.State) (i : Nat) : Option ClockTime :=
  let at_ (x : String) : Option Nat := let v := (l.array x s).number i; if v == nothing || v < 0 then none else some v.toNat
  let signed (x : String) : Int := let v := (l.array x s).number i; if v == nothing then 0 else v
  if at_ "clock_timestamp_flag" != some 1 then none else do
    return { scan := ← at_ "ClockScan", counting := ← at_ "ClockCounting", hasDropped := at_ "ClockDropped" == some 1, isApart := at_ "ClockApart" == some 1
             isInFields := at_ "ClockInFields" == some 1, frames := ← at_ "ClockFrames", seconds := at_ "ClockSeconds", minutes := at_ "ClockMinutes", hours := at_ "ClockHours"
             offset := signed "ClockOffset" }

/-- What the message says that was read last, by its type and its bytes. None when a value is missing that its table has. [H.264: D.2.2/6, 10, 13, 15; D.2.3/56; D.2.6/2, 4; D.2.7/2, 3;
D.2.8/6, 10, 30 to 32; D.2.21/13, 17, 18, 35, 36, 38, 39, 41, 42, 44, 45, 54, 65, 67, 86; D.2.29/9 to 12, 14 to 17, 21, 22, 26, 27; D.2.31/13 to 16; D.2.32/6, 7] -/
def Message.of (l : Linked) (s : Notation.State) (type : Nat) (payload : ByteArray) : Option Message := do
  let number (x : String) : Option Nat := (l.number x s).map (·.toNat)
  let at_ (x : String) (i : Nat) : Nat := ((l.array x s).number i).toNat
  let has (x : String) : Bool := number x == some 1
  match type with
  | 0 => return .buffering {
      sequence := ← number "seq_parameter_set_id"
      all := delaysOf l s "NalDelay" "NalOffset" "LastNalBuffer" (has "NalHrdBpPresentFlag")
      slices := delaysOf l s "VclDelay" "VclOffset" "LastVclBuffer" (has "VclHrdBpPresentFlag") }
  | 1 =>
    let count := if has "pic_struct_present_flag" then (number "NumClockTS").getD 0 else 0
    return .timing (if has "CpbDpbDelaysPresentFlag" then number "cpb_removal_delay" else none) (if has "CpbDpbDelaysPresentFlag" then number "dpb_output_delay" else none)
      (if has "pic_struct_present_flag" then number "pic_struct" else none) ((List.range count).filterMap (clockOf l s))
  | 4 =>
    let country ← number "itu_t_t35_country_code"
    let isLonger := country == 255
    return .registered country (if isLonger then number "itu_t_t35_country_code_extension_byte" else none) (payload.extract (if isLonger then 2 else 1) payload.size)
  | 5 => return .user (payload.extract 0 16) (payload.extract 16 payload.size)
  | 6 => return .recovery (← number "recovery_frame_cnt") (has "exact_match_flag") (has "broken_link_flag") (← number "changing_slice_group_idc")
  | 19 =>
    if has "film_grain_characteristics_cancel_flag" then return .grain none
    -- Models and ways of blending that no version of the text has yet: such a message is ignored (§D.2.21, units 17 and 54).
    if (← number "film_grain_model_id") > 1 || (← number "blending_mode_id") > 1 then return .other type
    let interval (c i : Nat) : GrainInterval :=
      let values := ((l.array "comp_model_value" s).array (c : Nat)).array (i : Nat)
      { lowest := (((l.array "intensity_interval_lower_bound" s).array (c : Nat)).number i).toNat, highest := (((l.array "intensity_interval_upper_bound" s).array (c : Nat)).number i).toNat
        values := (List.range (at_ "num_model_values_minus1" c + 1)).map fun j : Nat => values.number j }
    return .grain (some {
      model := ← number "film_grain_model_id", lumaDepth := (← number "film_grain_bit_depth_luma_minus8") + 8, chromaDepth := (← number "film_grain_bit_depth_chroma_minus8") + 8
      isFull := has "film_grain_full_range_flag", primaries := ← number "film_grain_colour_primaries", transfer := ← number "film_grain_transfer_characteristics"
      matrix := ← number "film_grain_matrix_coefficients", blending := ← number "blending_mode_id", scale := ← number "log2_scale_factor"
      components := (List.range 3).map fun c =>
        if at_ "comp_model_present_flag" c == 1 then (List.range (at_ "num_intensity_intervals_minus1" c + 1)).map (interval c) else []
      period := ← number "film_grain_characteristics_repetition_period" })
  | 137 =>
    let colors := (List.range 3).map fun c => Chromaticity.of (at_ "display_primaries_x" c) (at_ "display_primaries_y" c)
    return .mastering colors (.of (← number "white_point_x") (← number "white_point_y"))
      (within 50000 100000000 (← number "max_display_mastering_luminance")) (within 1 50000 (← number "min_display_mastering_luminance"))
  | 144 => return .light (within 1 65535 (← number "max_content_light_level")) (within 1 65535 (← number "max_pic_average_light_level"))
  | 147 => return .transfer (← number "preferred_transfer_characteristics")
  | _ => return .other type

end Codecs.H264
