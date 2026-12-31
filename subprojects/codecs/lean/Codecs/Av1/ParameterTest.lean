import Codecs.Av1.DecodeTest
import Codecs.Av1.Parameter

/-!
# Tests of AV1's name in a media type

The two strings that the text has as examples, and each rule on either side of where it changes. What browsers say of the same strings is in `docs/disagreements.md`.
-/

namespace Codecs.Av1.ParameterTest

open Codecs.Av1

/-- The first example: 10 bits, chroma that begins where luma does, and the numbers of ITU-R BT.2100 with PQ. -/
def first : Parameter := { profile := 0, level := 4, bitDepth := 10, chromaPlace := 2, primaries := 9, transfer := 16, «matrix» := 9 }
/-- The second one, with everything as it is when nothing is said. -/
def second : Parameter := { profile := 0, level := 1, bitDepth := 8 }

/-- spec 068 FR14, FR17 (av1-isobmff, section 5): the examples of the text, read and written. What stands at the end when nothing is said is left out. -/
def examples_are_read_and_written : Bool :=
  Parameter.read "av01.0.04M.10.0.112.09.16.09.0" == some first && first.write == "av01.0.04M.10.0.112.09.16.09.0" && Parameter.read "av01.0.01M.08" == some second && second.write == "av01.0.01M.08" &&
  Parameter.read "av01.0.01M.08.0.110.01.01.01.0" == some second && ({ second with isFull := true }).write == "av01.0.01M.08.0.110.01.01.01.1" &&
  Parameter.read "av01.1.08H.10.1.000.22.18.14.1" == some { profile := 1, level := 8, isHigh := true, bitDepth := 10, isMonochrome := true, subX := 0, subY := 0, primaries := 22, transfer := 18, «matrix» := 14, isFull := true }

/-- spec 068 FR17: the fields that have to be there, each in its range and with all of its digits; and of the others all or none. -/
def fields_are_whole : Bool :=
  let isWrong (own : String) : Bool := (Parameter.read own).isNone
  ["av01", "av01.", "av01.0", "av01.0.01M", "av01.0.01M.", "av01..01M.08", "av01.0..08", "av01.00.01M.08", "av01.3.01M.08", "av01.0.1M.08", "av01.0.01M.8", "av01.0.01M.080", "av01.0.24M.08", "av01.0.30M.08",
    "av01.0.32M.08", "av01.0.07H.08", "av01.0.01M.09", "av01.0.01.08", "av02.0.01M.08", "AV01.0.01M.08", " av01.0.01M.08", "", "avc1.42001e"].all isWrong &&
  [0, 7, 8, 23, 31].all (fun level => (Parameter.read s!"av01.0.{Parameter.twoDigits level}M.12").map (·.level) == some level) && (Parameter.read "av01.0.08H.08").map (·.isHigh) == some true &&
  [".0", ".0.110", ".0.110.01.01.01", ".0.110.01.01.01.0.5", ".0.110.01.01.01.0.", ".", ".2.110.01.01.01.0", ".0.11.01.01.01.0", ".0.1100.01.01.01.0", ".0.113.01.01.01.0", ".0.101.01.01.01.0", ".0.210.01.01.01.0",
    ".0.110.1.01.01.0", ".0.110.01.01.01.2", ".0.110.01.01.01.00"].all fun more => isWrong ("av01.0.01M.08" ++ more)

/-- spec 068 FR17: from the first character on that is none of the string's, nothing counts any more. A letter of a tier is one only behind the level. -/
def other_characters_end_it : Bool :=
  ["av01.0.01M.08 x", "av01.0.01M.08x", "av01.0.01M.08x.0.110", "av01.0.01M.08;", "av01.0.01M.08M", "av01.0.01M.08a", "av01.0.01M.08.0.110.01.01.01.0,av01"].all (Parameter.read · == some second) &&
  ["av01x.0.01M.08", "av01.0.01MM.08", "av01.0.01m.08", "av01.0.01M.0x8", "av01.0.01M.08.x", "av01.-0.01M.08", "av01.0.+1M.08"].all fun own => (Parameter.read own).isNone

/-- spec 068 FR17: the fields of a stream: by its first header, and by the numbers of its file before those of the header. -/
def streams_have_their_string : Bool :=
  let own : Sequence := {
    profile := 0, level := 4, tier := 0, bitDepth := 10, isMonochrome := false, subX := 1, subY := 1, width := 8, height := 8, hasColors := false
    signals := { primaries := 2, transfer := 2, «matrix» := 2, isFull := false, chromaPlace := some 2 } }
  let box : Signals := { primaries := 9, transfer := 16, «matrix» := 9, isFull := false }
  (Parameter.of own (some box)).write == "av01.0.04M.10.0.112.09.16.09.0" && (Parameter.of own).write == "av01.0.04M.10.0.112.01.01.01.0" &&
  -- Numbers that the header says itself, though they say nothing, are written.
  (Parameter.of { own with hasColors := true }).write == "av01.0.04M.10.0.112.02.02.02.0" &&
  (Parameter.of { own with level := 12, tier := 1, subY := 0, signals := { own.signals with isFull := true } }).write == "av01.0.12H.10.0.100.01.01.01.1" &&
  (sequence? DecodeTest.slope).map (fun own => (Parameter.of own).write) == some "av01.0.00M.08"

/-- spec 068 FR17: what is written is read as it was, for each profile, level, tier and depth. -/
def strings_come_back : Bool :=
  (List.range 3).all fun profile => ((List.range 32).filter fun n => n = 31 || n < 24).all fun level => [false, true].all fun isHigh => [8, 10, 12].all fun bitDepth =>
    let own : Parameter := { profile, level, isHigh := isHigh && 7 < level, bitDepth, isMonochrome := level % 2 = 1, subX := profile % 2, subY := 0, primaries := level, isFull := profile = 1 }
    Parameter.read own.write == some own

end Codecs.Av1.ParameterTest

open Codecs.Av1.ParameterTest

#guard examples_are_read_and_written
#guard fields_are_whole
#guard other_characters_end_it
#guard streams_have_their_string
#guard strings_come_back
