import Codecs.H264.Check
import Codecs.H264.Decode
import Codecs.H264.Grain
import Codecs.H264.Hrd
import Std.Data.HashSet

/-!
# A stream of H.264 that is held to what it says of its times

Messages say when a picture leaves the buffer of coded pictures and when it is shown (§C.1.2, §C.2.2, §D.2.2, §D.2.3), a sequence can promise a fixed rate of its pictures (§E.2.1), and a level
limits how much comes in so much time (§A.3). All of that speaks of one picture and the one before it, in the order in which they come or in the one in which they are shown. So it is asked here, of
what `decodeUnit` leaves of each picture, and in numbers without any rounding (§C, unit 82). No decoder asks it: a stream is held to it by `held`.
-/

namespace Codecs.H264

open Notation

/-- The references that the program has noted (`keep_references`): behind the last picture that ended (1), or behind the frames that stand in before the one that began (0). -/
def referencesOf (l : Linked) (s : Notation.State) (moment : Nat) : Hrd.References :=
  let of (name : String) : Arr := (l.array name s).array moment
  { numbers := (List.range 16).filterMap fun (i : Nat) => if (of "Is_Kept").number i = 1 then some ((of "Number_Kept").number i) else none
    missing := ((l.array "Missing_Kept" s).number moment).toNat }

/-- What a picture says of its time, and what the questions about it need of its sequence. Two fields are two pictures. -/
structure Seen where
  /-- Its number in the order of the stream, by which its frame comes out; the two fields of a frame have the same. -/
  number : Int
  /-- `frame_num`, and how many of these numbers there are. -/
  frame : Int
  mostNumbers : Int
  isIdr : Bool
  isReference : Bool
  /-- Whether an operation 5 stands in it, behind which the counts begin anew (§8.2.1). -/
  hasFive : Bool
  isField : Bool
  isBottom : Bool
  /-- `TopFieldOrderCnt` and `BottomFieldOrderCnt`, as far as it has them. -/
  top : Int
  bottom : Int
  /-- The sequence that is active: its bytes, by which two are the same, and its number. -/
  sequence : ByteArray
  sequenceNumber : Nat
  /-- The clock of the sequence: how many units a tick has, and how many a second. -/
  clock : Option (Nat × Nat)
  isFixed : Bool
  hasShape : Bool
  hasDelays : Bool
  /-- `NalHrdBpPresentFlag` or `VclHrdBpPresentFlag`. -/
  hasPeriods : Bool
  /-- How many bits a count of ticks has (§E.2.2). -/
  delayBits : Nat
  messages : List Message
  /-- The sequence that a message in front of it has put into effect, as `namedBy` has it. -/
  named : Option (Option ByteArray) := none
  /-- Its macroblocks, and what its level has of them in a second, of slices, and as least compression; none where the level has no limit (§A.3). -/
  blocks : Nat
  level : Nat
  blockRate : Option Nat
  sliceRate : Option Nat
  compression : Option Nat
  /-- Whether the limits of §A.3.1 hold for its profile, and not those of §A.3.2; and whether it is one of the high profiles for 4:2:0 in 8 bits. -/
  isOfFirst : Bool
  isOfHigh : Bool
  /-- Whether its slices have a limit in time: for who keeps to Main, by the number of its profile or by a flag, and for the high profiles (§A.3.3, units 1 and 2). -/
  hasSliceRate : Bool
  /-- `num_slice_groups_minus1` and `slice_group_map_type`. -/
  groups : Nat
  groupKind : Nat
  /-- `PicWidthInMbs`, `FrameHeightInMbs` and `max_dec_frame_buffering`. -/
  size : Nat × Nat
  buffers : Nat
  /-- Whether it is an IDR picture that says that no picture before it is shown any more (`no_output_of_prior_pics_flag`). -/
  dropsOthers : Bool
  /-- The references that the picture before it has left, and those behind the frames that stand in for missing ones, where such come before it. -/
  before : Hrd.References
  behindMissing : Option Hrd.References
  /-- The slices that came of it, and the bytes of all NAL units of its access unit. -/
  slices : Nat := 1
  bytes : Nat := 0
deriving Inhabited

/-- What is known of a picture behind its first slice. -/
def Seen.of (l : Linked) (s : State) : Seen :=
  let number (x : String) : Int := (l.number x s.own).getD 0
  let has (x : String) : Bool := l.number x s.own == some 1
  let asked (f : String) : Int := (l.asked f [] s.own).1.getD 0
  let limit (f : String) : Option Nat := let own := asked f; if own < 0 then none else some own.toNat
  let operations := l.array "memory_management_control_operation" s.own
  { number := number "PictureCount", frame := number "frame_num", mostNumbers := number "MaxFrameNum", isIdr := has "IdrPicFlag", isReference := number "nal_ref_idc" > 0
    hasFive := has "adaptive_ref_pic_marking_mode_flag" && !has "IdrPicFlag" && (List.range 67).any fun (i : Nat) => operations.number i = 5
    isField := has "field_pic_flag", isBottom := has "bottom_field_flag", top := number "TopFieldOrderCnt", bottom := number "BottomFieldOrderCnt"
    sequence := (s.active.map (·.1)).getD .empty, sequenceNumber := (number "seq_parameter_set_id").toNat
    clock := if has "timing_info_present_flag" then some ((number "num_units_in_tick").toNat, (number "time_scale").toNat) else none
    isFixed := has "fixed_frame_rate_flag", hasShape := has "pic_struct_present_flag", hasDelays := has "CpbDpbDelaysPresentFlag"
    hasPeriods := has "NalHrdBpPresentFlag" || has "VclHrdBpPresentFlag", delayBits := (number "cpb_removal_delay_length_minus1").toNat + 1, messages := s.said
    blocks := (number "PicSizeInMbs").toNat, level := (asked "LevelOf").toNat, blockRate := limit "blocks_each_second", sliceRate := limit "slices_each_second"
    compression := limit "least_compression", isOfFirst := asked "is_of_first_profiles" = 1, isOfHigh := asked "is_of_high_profiles" = 1
    hasSliceRate := asked "has_slice_rate" = 1
    groups := (number "num_slice_groups_minus1").toNat, groupKind := (number "slice_group_map_type").toNat
    size := ((number "PicWidthInMbs").toNat, (number "FrameHeightInMbs").toNat), buffers := (number "max_dec_frame_buffering").toNat
    dropsOthers := has "IdrPicFlag" && has "no_output_of_prior_pics_flag", before := referencesOf l s.own 1
    behindMissing := if has "Has_Missing" then some (referencesOf l s.own 0) else none }

/-- `PicOrderCnt( )` of a picture, by which it has its place among those that are shown (8-1). An operation 5 makes it the first one of those behind it. -/
def Seen.order (s : Seen) : Int := if s.hasFive then 0 else if s.isField then if s.isBottom then s.bottom else s.top else min s.top s.bottom

/-- What its message about time says: how many ticks until it leaves the one buffer and the other, as what it is shown, and its times of day. -/
def Seen.timing (s : Seen) : Option (Option Nat × Option Nat × Option Nat × List ClockTime) := s.messages.findSome? fun
  | .timing removal output shape clocks => some (removal, output, shape, clocks)
  | _ => none

def Seen.shape (s : Seen) : Option Nat := s.timing.bind (·.2.2.1)

def Seen.buffering (s : Seen) : Option Buffering := s.messages.findSome? fun
  | .buffering own => some own
  | _ => none

/-- A tick of the clock, in seconds (C-1). [H.264: C/82, 85; E.2.1/215, 219] -/
def Seen.tick (s : Seen) : Option Rat := s.clock.map fun (units, scale) => (units : Rat) / scale

/-! ## Times -/

/-- What is known of the times of a stream behind some of its pictures. -/
structure Times where
  /-- The nominal time at which the first picture of the last buffering period left the buffer of coded pictures, in seconds from the arrival of the first bit (§C.1.2, units 5 and 8). -/
  period : Option Rat := none
  /-- The last count of ticks since then, with what its few bits leave out. -/
  count : Nat := 0
  /-- The last seconds, minutes and hours that a time of day had (§D.2.3, units 95, 99 and 103). -/
  seconds : Option Nat := none
  minutes : Option Nat := none
  hours : Option Nat := none
deriving Inhabited

/-- A count of ticks of which only so many of the lowest bits are said (§D.2.3, unit 9), and which grows: the first one from the last one on that has these. [H.264: D.2.3/9] -/
def growing (bits last said : Nat) : Nat :=
  let own := last / 2 ^ bits * 2 ^ bits + said
  if own < last then own + 2 ^ bits else own

/-- When a picture leaves the buffer of coded pictures (C-7 to C-10), and when it is shown (C-12), with what is known behind it. The first picture with a buffering period begins the count of
time. None where the messages do not say it. That a picture of a stream with a low delay can be late is not asked, for it goes by when its bits come in (§C.1.1). [H.264: C/58, 59; C.1.2/1 to
4, 6, 7, 10, 11, 15; D.2.2/5; D.2.3/7, 11, 12] -/
def Times.next (t : Times) (s : Seen) : Option (Rat × Rat) × Times :=
  match s.tick, s.timing with
  | some tick, some (some removal, some output, _) => match t.period, s.buffering with
    | none, some own => match (own.all ++ own.slices).head? with
      | some (delay, _) => let time := (delay : Rat) / 90000; (some (time, Hrd.shownAt time tick output), { t with period := some time, count := 0 })
      | none => (none, t)
    | some period, own =>
      let count := growing s.delayBits t.count removal
      let time := period + tick * count
      (some (time, Hrd.shownAt time tick output), if own.isSome then { t with period := some time, count := 0 } else { t with count })
    | none, none => (none, t)
  | _, _ => (none, t)

/-- A time of day in units of the clock (D-1), with what the times before it say where it says nothing itself, and what is known behind it. [H.264: D.2.3/59, 60, 71, 93, 95, 97, 99, 101,
103, 104, 106] -/
def Times.stamp (t : Times) (clock : Option (Nat × Nat)) (own : ClockTime) : Option Int × Times :=
  let t := { t with seconds := own.seconds <|> t.seconds, minutes := own.minutes <|> t.minutes, hours := own.hours <|> t.hours }
  let value : Option Int := do
    let (units, scale) ← clock
    let seconds := ((← t.hours) * 60 + (← t.minutes)) * 60 + (← t.seconds)
    return (seconds * scale + own.frames * (units * (if own.isInFields then 2 else 1)) : Nat) + own.offset
  (value, t)

/-- A picture with its times: when it leaves the buffer of coded pictures, when it is shown, and the times of day that it has. -/
structure Timed extends Seen where
  times : Option (Rat × Rat)
  stamps : List (ClockTime × Option Int)
  /-- How many sequences began up to it, and how many counts of order. -/
  sequences : Nat
  counts : Nat
deriving Inhabited

/-- The pictures of a stream with their times, in the order of the stream. [H.264: A.3/2, 3] -/
def timed (all : List Seen) : List Timed :=
  let (_, out) := all.foldl (init := (({} : Times), ([] : List Timed))) fun (t, out) s =>
    let (times, t) := t.next s
    let (t, stamps) := ((s.timing.map (·.2.2.2)).getD []).foldl (init := (t, [])) fun (t, stamps) own => let (v, t) := t.stamp s.clock own; (t, stamps ++ [(own, v)])
    let isSecond := out.head?.any (·.number == s.number)
    let (sequences, counts) := (out.head?.map fun own => (own.sequences, own.counts)).getD (0, 0)
    let begins := s.isIdr && !isSecond
    (t, { s with times, stamps, sequences := if begins then sequences + 1 else sequences, counts := if begins || s.hasFive then counts + 1 else counts } :: out)
  out.reverse

/-! ## What is asked of a picture, and of two behind one another in the stream

Each of these gives the place in the text that is not kept to. -/

/-- The first of some places whose condition does not hold. -/
def firstWrong (all : List (String × Bool)) : Option String := (all.find? (!·.2)).map (·.1)

/-- Whether one number is at most another one, where both are known. -/
def atMost (a b : Option Rat) : Bool := match a, b with
  | some a, some b => a ≤ b
  | _, _ => true

/-- Whether its messages about buffers and times are there, once, and only where the sequence has such (§D.2.2, units 2 and 3; §D.2.3, units 5 and 6), and are of the sequence that is active
(§D.2.2, unit 7). A message about a buffer puts the sequence that it names into effect: that one has to be there before it, and stays what it is up to the picture (§7.4.1.2.1, units 17, 19 and 22). -/
def Seen.wrongPresence (s : Seen) : Option String :=
  let periods := s.messages.countP (· matches .buffering _)
  let timings := s.messages.countP (· matches .timing ..)
  let needsPeriod := s.isIdr || s.messages.any (· matches .recovery ..)
  firstWrong [
    ("D.2.2/2", !s.hasPeriods || periods ≤ 1 && (periods = 1 || !needsPeriod)),
    ("D.2.2/3", s.hasPeriods || periods = 0),
    ("D.2.2/7", s.buffering.all (·.sequence == s.sequenceNumber)),
    ("7.4.1.2.1/19", s.named != some none),
    ("7.4.1.2.1/22", s.named.join.all (· == s.sequence)),
    -- The message about the buffer is the first one of all (§7.4.1.2.3, unit 19).
    ("7.4.1.2.3/19", periods = 0 || s.messages.head?.any (· matches .buffering _)),
    ("D.2.3/5", !(s.hasDelays || s.hasShape) || timings = 1),
    ("D.2.3/6", s.hasDelays || s.hasShape || timings = 0)]

/-- Whether a picture can be shown as its message says: as a frame or as this field, with the field first that is earlier, and several times only at a fixed rate (Table D-1). [H.264:
D.2.3/25, 35] -/
def Seen.fits (s : Seen) (shape : Nat) : Bool := match shape with
  | 0 => !s.isField && s.top == s.bottom
  | 1 => s.isField && !s.isBottom
  | 2 => s.isField && s.isBottom
  | 3 | 5 => !s.isField && s.top ≤ s.bottom
  | 4 | 6 => !s.isField && s.bottom ≤ s.top
  | 7 | 8 => !s.isField && s.isFixed && s.top == s.bottom
  -- The others are reserved.
  | _ => false

/-- For each way in which the bytes can come, what the first picture of a buffering period waits and what a later one comes earlier are one sum in a whole sequence (§D.2.2, unit 16). `sums` are
those since its beginning. -/
def wrongSums (sums : List (Nat × List Nat × List Nat)) (s : Timed) : Option String × List (Nat × List Nat × List Nat) := match s.buffering with
  | none => (none, sums)
  | some own =>
    let now := (own.all.map fun (a, b) => a + b, own.slices.map fun (a, b) => a + b)
    match sums.lookup s.sequences with
    | none => (none, (s.sequences, now) :: sums)
    | some before => (if before == now then none else some "D.2.2/16", sums)

/-- What messages say of a whole sequence: at its first picture, and the same again wherever they say it (§D.2.29, units 6 and 7; §D.2.31, units 10 and 11; §D.2.32, units 3 and 5). -/
def wrongOfSequence (all : List Seen) : Option String :=
  (all.foldl (init := ((none, {}) : Option String × OfSequence)) fun (wrong, known) s =>
    s.messages.foldl (init := (wrong, if s.isIdr then {} else known)) fun (wrong, known) own => (wrong <|> known.wrong s.isIdr own, known.hear own)).1

/-- A message about grain that holds for so many counts of order is followed by another one within them, unless the stream or its sequence ends before a picture is shown there (§D.2.21, unit 159).
`out` has the pictures in the order in which they are shown. -/
def wrongGrain (out : List Timed) : Option String :=
  let saysGrain (own : Seen) : Bool := own.messages.any (· matches .grain _)
  out.zipIdx.findSome? fun (own, k) => own.messages.findSome? fun
    | .grain (some grain) =>
      let later := (out.drop (k + 1)).takeWhile (·.counts == own.counts)
      let within := later.takeWhile fun next => next.order ≤ own.order + grain.period
      if grain.period > 1 && !within.any (saysGrain ·.toSeen) && later.length > within.length then some "D.2.21/159" else none
    | _ => none

/-- The part of a second that even the smallest picture takes, `fR`: by the level of its sequence, and whether it is a frame or a field (§A.3, units 4 to 7). [H.264: A.3/4 to 7] -/
def Seen.part (s : Seen) : Rat := if s.level ≥ 60 then 1 / 300 else if s.isField then 1 / 344 else 1 / 172

/-- `Max( PicSizeInMbs ÷ MaxMBPS, fR )`: the least time that goes by the macroblocks of one picture, and by the part of a second of another one or of the same. [H.264: A.3.1/2, 3; A.3.2/3 to 5] -/
def Seen.least (s : Seen) (part : Rat) : Option Rat := s.blockRate.map fun rate => max ((s.blocks : Rat) / rate) part

/-- What a level allows a picture in the time since the one before it, or for the first one of a stream by its own size: that time itself, its slices, and the bytes of its access unit (§A.3.1, a, c
and d; §A.3.2, a; §A.3.3, a, b, i and j). The least time is for the macroblocks of the picture before it, at the rate of that one, and the part of a second is this picture's own. -/
def Timed.wrongRate (before : Option Timed) (s : Timed) : Option String :=
  let since : Option Rat := before.bind fun own => return (← s.times).1 - (← own.times).1
  let (first, later) := if s.isOfFirst then ("A.3.1/4", "A.3.1/5") else ("A.3.3/24", "A.3.3/26")
  -- Macroblocks that the level has in the time of this picture.
  let blocks : Option Rat := do
    let rate ← s.blockRate
    match before with
    | none => if s.times.isNone then none else some (max (s.blocks : Rat) (s.part * rate))
    | some _ => return rate * (← since)
  firstWrong [
    (if s.isOfFirst then "A.3.1/2" else "A.3.2/3", atMost (before.bind (·.least s.part)) since),
    (if before.isNone then "A.3.3/1" else "A.3.3/2", !s.hasSliceRate || atMost (s.sliceRate.map fun (rate : Nat) => ((s.slices * rate : Nat) : Rat)) blocks),
    (if before.isNone then first else later,
      !(s.isOfFirst || s.isOfHigh) || atMost (s.compression.map fun (least : Nat) => ((s.bytes * least : Nat) : Rat)) (blocks.map (384 * ·)))]

/-! ## What is asked of pictures in the order in which they are shown -/

/-- Each picture is shown later than the one before it (§D.2.3, units 17 to 20): `isShown` says whether both are. One that a later picture keeps from being shown has its place in the order, too, but
only among those of its own sequence, and since the counts began anew there (unit 20). -/
def Timed.wrongOrder (isShown : Bool) (a b : Timed) : Option String := do
  let (_, first) ← a.times
  let (_, second) ← b.times
  if first < second || !isShown && a.counts != b.counts then none else
    return if !isShown then "D.2.3/20" else if a.sequences != b.sequences then "D.2.3/17" else if a.number == b.number && !a.isReference then "D.2.3/18" else "D.2.3/19"

/-- By how much the time of a picture is divided to have that of one field or frame (Table E-6). [H.264: D.2.3/22; E.2.1/229] -/
def Seen.divisor (s : Seen) : Option Nat := if !s.hasShape then some (if s.isField then 1 else 2) else match s.shape with
  | some 1 | some 2 => some 1
  | some 0 | some 3 | some 4 => some 2
  | some 5 | some 6 => some 3
  | some 7 => some 4
  | some 8 => some 6
  | _ => none

/-- At a fixed rate the time up to the next picture (C-13) is so many ticks as its fields are (E-78), when the next one is of the same sequence, or of one that has the same rate (§E.2.1, units 223 to
228); and for each picture there is the least time of its level (§A.3.1, b; §A.3.2, b). [H.264: A.3.2/5; E.2.1/221, 223 to 225, 227, 228] -/
def Timed.wrongDistance (a b : Timed) : Option String :=
  let distance : Option Rat := do return Hrd.shownFor (← a.times).2 (← b.times).2
  let isAsked := a.isFixed && (a.sequences == b.sequences || b.isFixed && a.tick == b.tick)
  let fields : Option Rat := do return (← a.tick) * ((← a.divisor) : Nat)
  firstWrong [
    ("E.2.1/226", !isAsked || atMost distance fields && atMost fields distance),
    (if a.isOfFirst then "A.3.1/3" else "A.3.2/4", atMost (a.least a.part) distance)]

/-- Which field was the last one that was shown, behind a picture, where it is known: whether it was the lower one. At a fixed rate the two kinds come by turns (§D.2.3, units 41 to 53).
[H.264: D.2.3/43, 44, 46, 48, 50, 52, 53] -/
def Seen.lastField (last : Option Bool) (s : Seen) : Except String (Option Bool) :=
  let next (place : String) (isNot now : Bool) : Except String (Option Bool) := if last == some isNot then .error place else .ok (some now)
  if s.isField then next "D.2.3/42" s.isBottom s.isBottom else match s.shape with
    | some 3 => next "D.2.3/45" false true
    | some 5 => next "D.2.3/45" false false
    | some 4 => next "D.2.3/47" true false
    | some 6 => next "D.2.3/47" true true
    | _ => if s.top < s.bottom then next "D.2.3/49" false true else if s.top > s.bottom then next "D.2.3/51" true false else .ok last

/-- The same over all pictures that are shown. It begins anew with a sequence that is another one than that before it. [H.264: D.2.3/36, 38, 39, 41] -/
def wrongFields (all : List Timed) : Option String :=
  let out := all.foldl (init := (Except.ok (none, none) : Except String (Option Bool × Option ByteArray))) fun own s => do
    let (last, sequence) ← own
    let last := if sequence == some s.sequence then last else none
    if s.isFixed then return (← s.lastField last, some s.sequence) else return (last, some s.sequence)
  match out with
  | .error place => some place
  | .ok _ => none

/-- The frames that a second can have at most by its clock (D-2): a count of them stays below. -/
def Seen.mostFrames (s : Seen) : Option Nat := s.clock.map fun (units, scale) => ((scale : Rat) / (2 * units)).ceil.toNat

/-- What a time of day has where a value of its frames was left out before it (§D.2.3, units 82, 84, 86 and 89). `before` is the last count of frames of the picture that was shown before it. -/
def wrongDrop (s : Seen) (own : ClockTime) (seconds minutes : Option Nat) (before : Option Nat) : Option String :=
  if !own.hasDropped then none else
  let isBehind (all : List Nat) : Bool := !own.isApart && before.any all.contains
  let most := s.mostFrames
  match own.counting with
  | 2 => if own.frames = 1 && !isBehind [0] then none else some "D.2.3/82"
  | 3 => if own.frames = 0 && !isBehind (most.toList.map (· - 1)) then none else some "D.2.3/84"
  | 4 => if own.frames = 2 && seconds == some 0 && minutes.any (· % 10 != 0) && !isBehind [0, 1] then none else some "D.2.3/86"
  | 5 | 6 => if !own.isApart && (most.any fun most => before.any fun before => own.frames == (before + 1) % most) then some "D.2.3/89" else none
  | _ => none

/-- The times of day of a picture: they don't go back from one field of it to the next, nor from the picture that was shown before it, unless a time says that it stands apart; and two fields that were
taken at two times have two (§D.2.3, units 65, 69 and 76). [H.264: D.2.3/75] -/
def Timed.wrongStamps (before : Option Timed) (s : Timed) : Option String :=
  let values (own : Timed) : List Int := own.stamps.filterMap (·.2)
  let fields (own : Timed) : List (ClockTime × Option Int) := if own.shape.any fun n => 1 ≤ n && n ≤ 6 then own.stamps else []
  let inOrder (all : List (ClockTime × Option Int)) : List ((ClockTime × Option Int) × (ClockTime × Option Int)) := all.zip (all.drop 1)
  let last := (before.map fields).getD [] |>.getLast?
  let drops := s.stamps.filterMap fun (own, _) => wrongDrop s.toSeen own own.seconds own.minutes (before.bind fun own => own.stamps.getLast?.map (·.1.frames))
  (firstWrong [
    ("D.2.3/65", (values s).zip ((values s).drop 1) |>.all fun (a, b) => a ≤ b),
    ("D.2.3/69", (inOrder (last.toList ++ fields s)).all fun (a, b) => !(a.1.scan = 1 || b.1.scan = 1) || a.2.isNone || a.2 != b.2),
    ("D.2.3/76", s.stamps.all fun (own, v) => own.isApart || v.all fun v => ((before.map values).getD []).all (· ≤ v))]).orElse fun _ => drops.head?

/-! ## The buffer of decoded pictures at these times (§C.2) -/

/-- The pictures of a stream as the buffer that goes by times sees them (`Hrd`); none where a picture has no times. `last` are the references behind the last picture, and those behind any other are
what the next one finds. -/
def atTimes (all : List Timed) (last : Hrd.References) : Option (List Hrd.Picture) :=
  (all.zip ((all.drop 1).map (·.before) ++ [last])).mapM fun (s, behind) => do
    let (decoded, shown) ← s.times
    return { number := s.number, isReference := s.isReference, isIdr := s.isIdr, dropsOthers := s.dropsOthers, size := s.size, buffers := s.buffers, decoded, shown
             behindMissing := s.behindMissing, behind }

/-- The pictures of a stream need no more places for being shown at their times than its sequences say (§E.2.1, unit 296). Where no message says the times, nothing is asked. -/
def wrongRoom (all : List Timed) (last : Hrd.References) : Option String :=
  if ((atTimes all last).map Hrd.hasRoom).getD true then none else some "E.2.1/296"

/-! ## What is asked of several pictures behind one another -/

/-- Up to the point of recovery that a message promises, with a changing group of slices, each picture has two groups, which are laid out by one of the kinds 3, 4 and 5 (§D.2.8, units 35 and 36). -/
def wrongGroups : List Seen → Option String
  | [] => none
  | s :: later =>
    let wrong := s.messages.findSome? fun
      | .recovery count _ _ changing =>
        if changing = 0 then none else
          let isPoint (own : Seen) : Bool := own.isReference && (own.frame + own.mostNumbers - s.frame) % own.mostNumbers == count
          let all := s :: later
          let period := all.takeWhile (!isPoint ·) ++ ((all.dropWhile (!isPoint ·)).take 1)
          if period.any (·.groups = 0) then some "D.2.8/35"
          else if period.any fun own => own.groups != 1 || own.groupKind < 3 || own.groupKind > 5 then some "D.2.8/36" else none
      | _ => none
    wrong <|> wrongGroups later

/-- What stands around the units of a byte stream (§B.1.2). `firsts` are the numbers of those that begin an access unit. -/
def wrongStream (stream : ByteArray) (firsts : List Nat) (isOut : String → Bool) : Option String :=
  let firsts : Std.HashSet Nat := .ofList firsts
  wrongAround stream firsts.contains (!isOut ·)

/-! ## A whole stream -/

/-- The pictures in the order in which their frames are shown, and the first field first. -/
def inShownOrder (all : List Timed) (shown : List Int) : List Timed :=
  shown.flatMap fun number => (all.filter (·.number == number)).mergeSort fun a b => a.order ≤ b.order

/-- The first place that the pictures of a stream do not keep to, in the order in which they come or in the one in which their frames are shown. -/
def wrongTimes (seen : List Seen) (shown : List Int) : Option String :=
  let all := timed seen
  let pairs (own : List Timed) : List (Timed × Timed) := own.zip (own.drop 1)
  let out := inShownOrder all shown
  -- All pictures in their order, also those that are not shown.
  let ordered := all.mergeSort fun a b => a.counts < b.counts || a.counts == b.counts && a.order ≤ b.order
  let isShown (own : Timed) : Bool := shown.contains own.number
  (all.findSome? (·.wrongPresence))
    <|> wrongOfSequence seen
    <|> (all.findSome? fun own => own.shape.bind fun shape => if own.fits shape then none else some "D.2.3/35")
    <|> (all.foldl (init := (none, [])) fun (wrong, sums) own => let (now, sums) := wrongSums sums own; (wrong <|> now, sums)).1
    <|> (pairs out).findSome? (fun (a, b) => a.wrongOrder true b)
    <|> (pairs ordered).findSome? (fun (a, b) => a.wrongOrder (isShown a && isShown b) b)
    <|> wrongFields out
    <|> wrongGrain out
    <|> (pairs out).findSome? (fun (a, b) => a.wrongDistance b)
    <|> ((all.head?.bind (Timed.wrongRate none ·)) <|> (pairs all).findSome? fun (a, b) => Timed.wrongRate (some a) b)
    <|> ((out.head?.bind (Timed.wrongStamps none ·)) <|> (pairs out).findSome? fun (a, b) => Timed.wrongStamps (some a) b)

/-- What a stream leaves for these questions: its pictures, the last one first, the numbers of the frames that were shown, and the slices and bytes of the units that the next picture has. -/
structure Followed where
  seen : List Seen := []
  shown : List Int := []
  slices : Nat := 0
  bytes : Nat := 0
  /-- How many units came; the first one since the last slice that begins an access unit when a picture begins behind it; and those that did, by their places among all units (§7.4.1.2.3). -/
  count : Nat := 0
  first : Option Nat := none
  firsts : List Nat := []
  /-- The sequence that a message has named since the last picture began. -/
  named : Option (Option ByteArray) := none
  /-- The references behind the last picture. -/
  behind : Hrd.References := {}
  /-- What the decoders leave at the end of the stream. -/
  left : List Notation.State := []
deriving Inhabited

/-- One unit more: `isNew` when a picture began with it, and `d` is the decoder behind it. A unit belongs to the picture that is there, or to the next one where that has begun (§7.4.1.2.3).
[H.264: 7.4.1.2.3/6; C/22, 87, 88] -/
def Followed.next (l : Linked) (f : Followed) (data : ByteArray) (d : Decoder) (isNew : Bool) : Followed :=
  let type := (byte data 0).elim 0 (·.toNat % 32)
  let first := if 1 ≤ type && type ≤ 5 then none else f.first <|> if [6, 7, 8, 9, 14, 15, 16, 17, 18].contains type then some f.count else none
  let named := f.named <|> if type = 6 then d.own.messages.getLast?.bind (namedBy l d.own) else none
  let f := { f with count := f.count + 1, first, firsts := if isNew then f.first.getD f.count :: f.firsts else f.firsts, named := if isNew then none else named }
  let isSlice := (type = 1 || type = 2 || type = 5) && d.redundant = 0
  let (slices, bytes) := (if isSlice then 1 else 0, data.size)
  if isNew then { f with seen := { Seen.of l d.own with slices := f.slices + slices, bytes := f.bytes + bytes, named } :: f.seen, slices := 0, bytes := 0 }
  else match f.seen with
    | last :: others =>
      if d.standing.hasBegun || (1 ≤ type && type ≤ 5 && d.last.isNone) then { f with slices := f.slices + slices, bytes := f.bytes + bytes }
      else { f with seen := { last with slices := last.slices + slices, bytes := last.bytes + bytes } :: others }
    | [] => { f with slices := f.slices + slices, bytes := f.bytes + bytes }

/-- What is wrong with the header of a unit that a decoder passes over whole: an extension of a sequence parameter set, and the sequence parameter set of another annex, belong to references as all
parameter sets do (§7.4.1, unit 14). -/
def wrongHeader (l : Linked) (data : ByteArray) : Option Notation.State :=
  if (byte data 0).any fun own => [13, 15].contains (own.toNat % 32) then
    let left := run l "nal_unit" [data.size] data (beginning l).own
    if left.signal = .on then none else some left
  else none

/-- Where the planes of a picture are coded apart each one has a decoder, and a condition on the whole picture needs what all of them have counted. So before a unit, which can end the picture, each is
told the bytes and the decisions of the others. [H.264: 7.4.2.10/2, 3; E.2.1/263] -/
def sharing (l : Linked) (own : List Decoder) : List Decoder :=
  if own.length < 2 then own else
    let of (name : String) (d : Decoder) : Int := (l.number name d.own.own).getD 0
    let others (name : String) (d : Decoder) : Int := (own.map (of name)).sum - of name d
    own.map fun d =>
      let tell (name from_ : String) (s : Notation.State) : Notation.State := (l.set name (others from_ d) s).getD s
      { d with own.own := tell "Others_Bytes" "Vcl_Bytes" (tell "Others_Bins" "Bin_Count" d.own.own) }

/-- Decode a stream and keep what each picture says: something made of the frames that are shown, each with its number; what was followed, in the order of the stream; why the first message that is
wrong could not be read; and how the stream ended. -/
def followingFrom {α : Type} (l : Linked) (all : List ByteArray) (first : List Decoder) (give : α → Int → Frame → α) (start : α) : α × Followed × Option (End Error) × End Error :=
  let take (waiting : List (List (Int × Frame))) (more : List (List (Int × Frame))) (out : α) (f : Followed) : List (List (Int × Frame)) × α × Followed :=
    let (frames, waiting) := joined (waiting.zipWith (· ++ ·) more)
    let numbers := (more.headD []).map (·.1)
    (waiting, (numbers.zip frames).foldl (fun out (number, frame) => give out number frame) out, { f with shown := f.shown ++ numbers })
  let (own, waiting, out, f, end_) := all.foldl (init := (first, first.map fun _ => [], start, ({} : Followed), (.done : End Error))) fun (own, waiting, out, f, end_) data =>
    if let (some left, .done) := (wrongHeader l data, end_) then (own, waiting, out, f, ended left) else
    if end_ matches .done then
      let before := (own.head?.map (·.begun)).getD 0
      let (own, more, end_) := together (decodeUnit l data) (sharing l own)
      let (waiting, out, f) := take waiting more out f
      (own, waiting, out, match own.head? with | some d => f.next l data d (d.begun != before) | none => f, end_)
    else (own, waiting, out, f, end_)
  let (own, more, last) := together (finish l · end_) (sharing l own)
  let (_, out, f) := take waiting more out f
  (out, { f with seen := f.seen.reverse, left := own.map (·.own.own), behind := (own.head?.map fun d => referencesOf l d.own.own 1).getD {} }, (own.head?.bind (·.own.wrong)).map ended, last)

def following {α : Type} (l : Linked) (all : List ByteArray) (give : α → Int → Frame → α) (start : α) : α × Followed × Option (End Error) × End Error :=
  followingFrom l all (decoders l all) give start

/-! ## Points of recovery -/

/-- The program with other counts of order for the pictures that are missing where a stream begins at a point of recovery, and another count of turns of the numbers up to there (§D.2.8, units 18 to
27). -/
def assuming (l : Linked) (order cycles : Int) (own : List Decoder) : List Decoder :=
  own.map fun d => { d with own.own := let s := (l.set "Assumed_Order" order d.own.own).getD d.own.own; (l.set "Assumed_Cycles" cycles s).getD s }

/-- Where a stream can begin besides its first picture, and what it promises there: for each message about a point of recovery the units from its access unit on, with the parameter sets that came
before it in front, the number of its picture among those that begin, and its message (§D.2.8, units 2, 8 and 9). [H.264: D.2.8/2, 8, 9] -/
def recoveries (l : Linked) (all : List ByteArray) : List (List ByteArray × Nat × Message) :=
  let type (data : ByteArray) : Nat := (byte data 0).elim 0 (·.toNat % 32)
  let (_, out) := all.zipIdx.foldl (init := (({ own := beginning l } : Decoder), ([] : List (List ByteArray × Nat × Message)))) fun (d, out) (data, at_) =>
    let before := d.begun
    let (d, _, _) := decodeUnit l data d
    match d.own.said.find? (· matches .recovery ..) with
    | some message =>
      if d.begun = before then (d, out) else
        -- The units of its access unit that stand before its slice.
        let front := (all.take at_).reverse.takeWhile fun own => !(1 ≤ type own && type own ≤ 5)
        let sets := (all.take (at_ - front.length)).filter fun own => type own = 7 || type own = 8
        (d, (sets ++ front.reverse ++ all.drop at_, d.begun, message) :: out)
    | none => (d, out)
  out.reverse

/-- Whether the pictures from the point of recovery on, in the order in which they are shown, are those of the whole stream, where the message promises that: with these counts for the pictures that
are not there, and with others (§D.2.8, units 11 to 14 and 28). `whole` has the frames of the stream and `seen` its pictures. [H.264: D.2.8/12] -/
def wrongRecovery (l : Linked) (whole : List (Int × Frame)) (seen : List Seen) (own : List ByteArray × Nat × Message) : Option String :=
  let (units, number, message) := own
  match message with
  | .recovery count true _ _ =>
    let first := (seen[number - 1]?.map (·.number)).getD 0
    let run (order cycles : Int) : List (Int × Frame) :=
      let (frames, _) := followingFrom l units (assuming l order cycles (decoders l units)) (fun all number frame => (number + first - 1, frame) :: all) []
      frames.reverse
    -- The reference picture whose number is so many behind that of this one, and all that are shown from it on.
    let isPoint (own : Seen) : Bool := own.number ≥ first && own.isReference && (own.frame + own.mostNumbers - (seen[number - 1]?.map (·.frame)).getD 0) % own.mostNumbers == count
    let from_ (all : List (Int × Frame)) : List (List Plane) :=
      (all.dropWhile fun (n, _) => !(seen.find? isPoint).any (·.number == n)).map fun (_, frame) => frame.planes.toList
    let same (a b : List (List Plane)) : Bool := a.length == b.length && (a.zip b).all fun (a, b) => a.length == b.length && (a.zip b).all fun (a, b) => a.samples == b.samples
    let (a, b) := (from_ (run 0 0), from_ (run (-7) 3))
    if !same a (from_ whole) then some "D.2.8/13" else if !same a b then some "D.2.8/28" else none
  | _ => none

/-- What is asked of a whole stream behind its units: the first place of each kind that it does not keep to. -/
def wrongWhole (l : Linked) (all : List ByteArray) (stream : Option ByteArray) (isOut : String → Bool) (frames : List (Int × Frame)) (f : Followed) : List (Unit → Option String) :=
  let recovers (_ : Unit) : Option String :=
    if f.seen.any (·.messages.any (· matches .recovery _ true ..)) then (recoveries l all).findSome? (wrongRecovery l frames f.seen) else none
  [fun _ => wrongTimes f.seen f.shown, fun _ => wrongRoom (timed f.seen) f.behind, fun _ => wrongGroups f.seen, fun _ => stream.bind (wrongStream · f.firsts isOut), recovers].map fun ask _ =>
    (ask ()).filter (!isOut ·)

/-- `brokenBy`, by a program that does something besides, such as counting; and what its decoders leave at the end. -/
def brokenWith (besides : Program → Program) (all : List ByteArray) (stream : Option ByteArray := none) : Except String (List String × Linked × List Notation.State × End Error) := do
  let (l, places) ← collectingLinked besides
  let hasRecovery := all.any fun data => (byte data 0).any (·.toNat % 32 = 6)
  let (frames, f, wrong, last) := following l all (fun out number frame => if hasRecovery then (number, frame) :: out else (number, { frame with planes := #[] }) :: out) []
  let messages := match wrong with | some (.error (.refused place)) => [place] | _ => []
  let brokenOf (s : Notation.State) : List Nat := let (low, items, _) := (l.array broken s).allNumbers; (List.range items.size).filter (fun i => items[i]? == some 1) |>.map (· - low)
  let own := (f.left.flatMap brokenOf).eraseDups.filterMap (places[·]?) ++ messages ++ (wrongWhole l all stream (fun _ => false) frames.reverse f).filterMap (· ())
  return (own.eraseDups.mergeSort (· ≤ ·), l, f.left, last)

/-- All that a stream does not keep to, by the places in the text, and how it ended: the program goes on behind each of them. Of what is asked of several pictures at once it is the first place of each
kind. -/
def brokenBy (all : List ByteArray) (stream : Option ByteArray := none) : Except String (List String × End Error) := do
  let (places, _, _, ended) ← brokenWith id all stream
  return (places, ended)

/-- Hold a stream to everything that its text asks of it: how many of its frames are shown, or the first place that it does not keep to, be that of a unit, of a message, of its times or of what it
promises to who begins in its middle. `stream` is the byte stream that the units are in, when they come in one, and `isOut` says which places are not asked. [H.264: A.3.1/1; A.3.2/2] -/
def held (l : Linked) (all : List ByteArray) (stream : Option ByteArray := none) (isOut : String → Bool := fun _ => false) : Nat × End Error :=
  let l := l.without isOut
  let hasRecovery := all.any fun data => (byte data 0).any (·.toNat % 32 = 6)
  let (frames, f, wrong, last) := following l all (fun out number frame => if hasRecovery then (number, frame) :: out else (number, { frame with planes := #[] }) :: out) []
  let more := (wrongWhole l all stream isOut frames.reverse f).findSome? (· ())
  (frames.length, if last != .done then last else match wrong, more with
    | some own, _ => own
    | none, some place => .error (.refused place)
    | none, none => .done)

/-- The pictures of a stream with the grain that its messages describe (§D.2.21), for random numbers `noise` of each frame, by its number. A frame for which the text does not say how its grain
comes to it stays as it is. [H.264: D.2.21/4] -/
def decodeWithGrain (l : Linked) (all : List ByteArray) (noise : Nat → (component block place : Nat) → Rat) : List Frame × End Error :=
  let (frames, f, _, last) := following l all (fun all number frame => (number, frame) :: all) []
  let seen := timed f.seen
  let (_, _, out) := frames.reverse.foldl (init := ((none : Option Grain), 0, ([] : List Frame))) fun (now, sequence, out) (number, frame) =>
    -- The first field of a frame has the messages of both.
    let own := seen.filter (·.number == number)
    let current := (own.head?.map (·.sequences)).getD sequence
    let (grain, now) := FilmGrain.persisting now (current != sequence) (own.flatMap (·.messages))
    (now, current, (grain.bind fun grain => FilmGrain.synthesize grain (noise number.toNat) frame).getD frame :: out)
  (out.reverse, last)

end Codecs.H264
