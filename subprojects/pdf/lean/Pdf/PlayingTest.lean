import Pdf.DocumentTest
import Pdf.Interactive.Media
import Pdf.Interactive.Model

/-!
# What the second reading of clause 13 found (ISO 32000-2)
-/

namespace Pdf.PlayingTest

open DocumentTest PageTest Media Model

private def place? : Option Place := (file? [] []).map (·.place)

private def dict (entries : Dictionary) : Object := .dictionary entries

/-- spec 070 FR24: a rendition that asks for a language can be played where the language here is the same, or a language alone with which one of them begins
(table 279). -/
def renditions_ask_for_a_language : Bool :=
  let isGood (wanted : List String) (own : String) : Bool := place?.any fun place => meetsCriteria place { language := own }
    [("MH", dict [("C", dict [("L", .array (wanted.map DocumentTest.text))])])]
  isGood ["en-US"] "en-us" && isGood ["en"] "EN" && isGood ["fr", "en-GB"] "en" && !isGood ["en"] "en-US" && !isGood ["en-US"] "en-GB" && !isGood ["en"] "fr"
    && isGood [] "fr"

#guard renditions_ask_for_a_language

/-- spec 070 FR24: a criterion for the size or the colors of a monitor is met by the monitor that `M` says, without `M` by the one that has most of the window, and by none where `M` is a
value that the table doesn't have (tables 280 and 281, 13.2.7.5). -/
def monitors_are_those_of_the_table : Bool :=
  let isGood (more : Dictionary) : Bool := place?.any fun place =>
    let system : System := { language := "en", monitor? := fun n => if n = 0 then some (8, 800, 600) else if n = 1 then some (24, 1600, 1200) else none }
    meetsCriteria place system [("MH", dict [("C", dict [("D", dict ([("V", .integer 8)] ++ more)), ("Z", dict ([("V", integers [800, 600])] ++ more))])])]
  isGood [] && isGood [("M", .integer 0)] && isGood [("M", .integer 1)] && !isGood [("M", .integer 7)] && !isGood [("M", .integer (-1))] && !isGood [("M", name "A")]

#guard monitors_are_those_of_the_table

private def span (type : String) (time : Int) : Object := dict [("S", name type), ("V", .integer time)]

/-- spec 070 FR24: a beginning that nobody can read makes a section of a clip unplayable where it has to be honored, and says nothing where it is only wished
(13.2.2, tables 296, 297 and 300). -/
def clips_begin_where_somebody_can_read_it : Bool :=
  let at' (key : String) (offset : Object) : Option (Option Span) := place?.bind fun place =>
    (clip? place (dict [("S", name "MCS"), (key, dict [("B", offset)]),
      ("D", dict [("S", name "MCD"), ("D", dict [("Type", name "Filespec"), ("F", DocumentTest.text "a.mp4")])])])).toOption.map
      (·.map fun clip => clip.span { duration := some 10 })
  let time (span : Object) : Object := dict [("S", name "T"), ("T", span)]
  let whole : Option (Option Span) := some (some { start := 0, stop := some 10 })
  at' "MH" (time (span "S" 2)) == some (some { start := 2, stop := some 10 }) && at' "BE" (time (span "S" 2)) == some (some { start := 2, stop := some 10 })
    && at' "MH" (time (span "S" (-2))) == some none && at' "BE" (time (span "S" (-2))) == whole
    && at' "MH" (time (span "X" 2)) == some none && at' "BE" (time (span "X" 2)) == whole
    && at' "MH" (dict [("S", name "Q")]) == some none && at' "BE" (dict [("S", name "Q")]) == whole

#guard clips_begin_where_somebody_can_read_it

/-- spec 070 FR24: how long something is played (table 292): a timespan below 0 or of an unknown type can't be honored. -/
def durations_can_be_honored : Bool :=
  let of (key : String) (own : Dictionary) : Option (Option (Option (Option Rat))) := place?.map fun place =>
    (Playback.read? place [(key, dict [("D", dict own)])]).map (·.duration)
  let timed (span : Object) : Dictionary := [("S", name "T"), ("T", span)]
  of "MH" (timed (span "S" 5)) == some (some (some (some 5))) && of "MH" (timed (span "S" (-5))) == some none && of "BE" (timed (span "S" (-5))) == some (some none)
    && of "MH" (timed (span "X" 5)) == some none && of "MH" [("S", name "F")] == some (some (some none)) && of "MH" [("S", name "I")] == some (some none)
    && of "MH" [("S", name "Z")] == some none && of "BE" [("S", name "Z")] == some (some none)

#guard durations_can_be_honored

/-- spec 070 FR24: a radial dimension has its text at the end of a line that is so many points of the page long, by the middle of its left side, and others by
their lower left corner (13.6.7.3, table 330). -/
def texts_of_measurements_have_a_point : Bool :=
  let of (type : String) (more : Dictionary) : Option Measurement := place?.bind fun place =>
    Measurement.read? place ([("Subtype", name type), ("A1", integers [0, 0, 0]), ("A2", integers [3, 4, 0]), ("TP", integers [6, 8, 0]), ("V", .integer 5),
      ("U", DocumentTest.text "m"), ("P", .integer 0), ("AP", integers [0, 0, 1]), ("TX", integers [1, 0, 0]), ("TY", integers [0, 1, 0])] ++ more)
  let radial := of "RD3" [("EL", .integer 30), ("TS", .integer 10)]
  radial.map (fun one => (one.textAt, one.textPoint, one.extension, one.lines)) == some (⟨6, 8, 0⟩, .leftMiddle, 30, [(⟨6, 8, 0⟩, ⟨3, 4, 0⟩)])
    && (of "RD3" []).map (·.extension) == some 60 && (of "LD3" []).map (fun one => (one.textPoint, one.extension)) == some (.lowerLeft, 0)
    && (of "3DC" []).map (·.textPoint) == some (.nearestTo ⟨0, 0, 0⟩)

#guard texts_of_measurements_have_a_point

/-- spec 070 FR24: the window of rich media is at the right by itself, and at the left for a language that is read from the right (13.7.2.2.6). -/
def windows_are_near_or_far_by_language : Bool :=
  let left (tag : String) : Option Rat := place?.map fun place => (richWindow place [] ⟨0, 0, 1000, 1000⟩ (isRightToLeft tag)).left
  left "en" == some (1000 - 288 - 18) && left "ar" == some 18 && left "" == some (1000 - 288 - 18)
    && ["he-IL", "FA", "az-IR", "az-Arab", "ur-Latn", "sr-Latn", "de", "az"].map isRightToLeft == [true, true, true, true, false, false, false, false]

#guard windows_are_near_or_far_by_language

/-- spec 070 FR24: a linear animation stays on its line, wherever that begins (`docs/spec-issues/pdf-linear-animation-off-its-line.md`), and a unit without a scale of
its own has that of the older one (`docs/spec-issues/pdf-scales-of-two-units.md`). -/
def what_two_sentences_say : Bool :=
  let at' (r₀ r₁ t : Rat) : Option Rat := place?.bind fun place => (Motion.read place [("Subtype", name "Linear"), ("PC", .integer (-1))] false).at? (fun _ => 1) 3 r₀ r₁ t
  let units (more : Dictionary) : Option (String × Rat) := place?.map fun place =>
    unitsOf place ([("TU", DocumentTest.text "ft"), ("TSm", .integer 2), ("UU", DocumentTest.text "m")] ++ more)
  [at' 0 10 3, at' 10 20 0, at' 10 20 3, at' 10 20 13] == [some 3, some 10, some 13, some 13]
    && units [("USn", .integer 3)] == some ("m", 2 / 3) && units [("USm", .integer 1), ("USn", .integer 3)] == some ("m", 1 / 3)

#guard what_two_sentences_say

end Pdf.PlayingTest
