import Intl.Dates.IntervalByIcu
import Intl.IdentifiersTest
import Intl.Implementation
import Intl.Syntax.Editions

/-!
# Intervals by the sentences of UTS #35

CLDR's own tests have no interval. So each check here is for one sentence of Part 4, `#intervalFormats` and `#Interval_Format_Algorithm`, with the example that stands beside it where there is one. What the engines do otherwise is beside it, and in
`tests/profiles/ranges-as-icu-finds-them.js`.
-/

namespace Intl.IntervalsTest

open Dates

/-- A language with the intervals that the text has for English, one that writes the last date first, one that says it in a pattern, and `root` with intervals of its own. -/
def release : Data.Release := IdentifiersTest.releaseOf [
  ("main/en", ["0|ldml", "1|dates", "2|calendars", "3|calendar|@type=gregorian", "4|dateTimeFormats",
    "5|dateTimeFormatLength|@type=medium", "6|dateTimeFormat|@type=atTime", "7|pattern|@type=standard|\"{1} 'at' {0}", "6|dateTimeFormat|@type=standard", "7|pattern|@type=standard|\"{1}, {0}",
    "5|availableFormats", "6|dateFormatItem|@id=MMMd|\"MMM d", "6|dateFormatItem|@id=yMMMd|\"MMM d, y", "6|dateFormatItem|@id=yMMM|\"MMM y", "6|dateFormatItem|@id=Hm|\"H:mm", "6|dateFormatItem|@id=hm|\"h:mm a", "6|dateFormatItem|@id=hmv|\"h:mm a v",
    "6|dateFormatItem|@id=Hms|\"H:mm:ss",
    "5|intervalFormats", "6|intervalFormatFallback|\"{0} – {1}",
    "6|intervalFormatItem|@id=yMMMd", "7|greatestDifference|@id=M|\"MMM d – MMM d, y", "7|greatestDifference|@id=d|\"MMM d–d, y", "7|greatestDifference|@id=y|\"MMM d, y – MMM d, y",
    "6|intervalFormatItem|@id=yMMM", "7|greatestDifference|@id=M|\"LLL – MMM, y",
    "6|intervalFormatItem|@id=Hm", "7|greatestDifference|@id=H|\"H:mm – H:mm", "7|greatestDifference|@id=m|\"H:mm – H:mm",
    "6|intervalFormatItem|@id=hm", "7|greatestDifference|@id=a|\"h:mm a – h:mm a", "7|greatestDifference|@id=h|\"h:mm–h:mm a", "7|greatestDifference|@id=m|\"h:mm–h:mm a",
    "6|intervalFormatItem|@id=hmv", "7|greatestDifference|@id=a|\"h:mm a – h:mm a v", "7|greatestDifference|@id=h|\"h:mm–h:mm a v"]),
  ("main/sl", ["0|ldml", "1|dates", "2|calendars", "3|calendar|@type=gregorian", "4|dateTimeFormats", "5|availableFormats", "6|dateFormatItem|@id=MMMd|\"d. MMM", "5|intervalFormats", "6|intervalFormatFallback|\"{1} - {0}",
    "6|intervalFormatItem|@id=MMMd", "7|greatestDifference|@id=d|\"d.–d. MMM", "7|greatestDifference|@id=M|\"earliestFirst:d. MMM – d. MMM"]),
  ("main/de", ["0|ldml", "1|dates", "2|calendars", "3|calendar|@type=gregorian", "4|dateTimeFormats", "5|availableFormats", "6|dateFormatItem|@id=MMMd|\"d. MMM", "6|dateFormatItem|@id=y|\"y", "5|intervalFormats", "6|intervalFormatFallback|\"{0} bis {1}",
    "6|intervalFormatItem|@id=MMMd", "7|greatestDifference|@id=d|\"latestFirst:d.–d. MMM"]),
  ("main/root", ["0|ldml", "1|dates", "2|calendars", "3|calendar|@type=gregorian", "4|dateTimeFormats", "5|intervalFormats", "6|intervalFormatItem|@id=y", "7|greatestDifference|@id=y|\"y‥y"]),
  ("bcp47/calendar", ["0|ldmlBCP47", "1|keyword", "2|key|%alias=calendar|@name=ca", "3|type|%alias=gregorian|@name=gregory"]), ("supplemental/supplementalMetadata", ["0|supplementalData", "1|metadata", "2|alias"])]

/-- A locale of the release, as the text has its data or as ICU has them. -/
def dataOf (locale : String) (asIcu : Bool := false) : CalendarData :=
  (Implementation.ofRelease Syntax.latest release (Zones.Database.of { version := "", main := [], backzone := "", zoneTab := "" } { countryOf := fun _ => none }) "en" id {} asIcu).calendarData locale "gregory"

/-- The two pieces as patterns, with a bar between them, the one of the last date behind `<`. -/
def show_ (p : Pieces) : String := (if p.latestFirst then "<" else "") ++ writePattern p.one ++ "|" ++ writePattern p.two

/-- Two dates by the fields in which they differ, each by its letter. -/
def differing (letters : String) (f : Field) : Bool := letters.toList.contains (match f.letter with | 'L' => 'M' | 'h' => 'H' | 'E' => 'd' | c => c)

/-- What is written for a request and two dates, by the text. -/
def ask (locale request letters : String) : Option String := ((dataOf locale).intervalByText (readSkeleton request) ((dataOf locale).inInterval (readSkeleton request)) (differing letters)).map show_

/-- spec 017 FR12 (UTS #35 Part 4, `#intervalFormats/prose-2`): the greatest field in which two dates differ chooses the pattern, for January 10 and 12 the day, and for January 10 and February 12 the month. -/
def greatestDifference : Bool :=
  [ask "en" "yMMMd" "d", ask "en" "yMMMd" "Md", ask "en" "yMMMd" "yM"] == ["MMM d–|d, y", "MMM d – |MMM d, y", "MMM d, y – |MMM d, y"].map some && greatestOf (differing "md") == some .day && greatestOf (differing "") == none

/-- spec 017 FR12 (UTS #35 Part 4, `#intervalFormats/prose-3`, `prose-4`): a pattern is broken where a field comes the second time. For the text `L` and `M` are one field; for ICU they are two, so that it finds the year in no second piece. -/
def brokenInTwo : Bool :=
  let pieces (same : Sameness) (pattern : String) : String := show_ (readPieces same "{0} - {1}" pattern)
  [pieces sameField "MMM d-d, y", pieces sameField "LLL d - MMM d, Y", pieces sameLetter "LLL d - MMM d, Y", pieces sameField "LLL – MMM, y", pieces sameLetter "LLL – MMM, y", pieces sameField "r(U) – r(U)"] ==
    ["MMM d-|d, y", "LLL d - |MMM d, Y", "LLL d - MMM |d, Y", "LLL – |MMM, y", "LLL – MMM, y|", "r(U) – |r(U)"]

/-- The two pieces of a pattern are the whole of it, in its order. -/
theorem breakAt_whole (same : Sameness) : ∀ (items before : List Item) (seen : List (Kind × Option Char)), (breakAt same before seen items).1 ++ (breakAt same before seen items).2 = before ++ items
  | [], before, seen => by simp [breakAt]
  | .literal t :: items, before, seen => by rw [breakAt, breakAt_whole same items]; simp
  | .field f :: items, before, seen => by
    rw [breakAt]
    split
    · rw [breakAt_whole same items]; simp
    · split
      · rfl
      · rw [breakAt_whole same items]; simp

/-- spec 017 FR12 (UTS #35 Part 4, `#intervalFormats/prose-5`, `prose-7`): the fallback says which date is first, and a pattern can say it for itself. The words of the fallback are no letters of a pattern. -/
def whichIsFirst : Bool :=
  [ask "sl" "MMMd" "d", ask "sl" "MMMd" "Md", ask "sl" "MMMd" "yM", ask "de" "MMMd" "d", ask "de" "MMMd" "Md"] == ["<d.–|d. MMM", "d. MMM – |d. MMM", "<d. MMM - |d. MMM", "<d.–|d. MMM", "d. MMM' bis '|d. MMM"].map some

/-- spec 017 FR12 (UTS #35 Part 4, `#Interval_Format_Algorithm/1/item-1`, `1/item-2`): the item of the request, or the closest one in the widths of the request and with its letters; never one of `root`. -/
def itemOfARequest : Bool :=
  [ask "en" "yMMMMd" "d", ask "en" "hmz" "aH", ask "en" "yMMMM" "M", ask "de" "y" "y"] == ["MMMM d–|d, y", "h:mm a – |h:mm a z", "LLLL – |MMMM, y", "y' bis '|y"].map some &&
    (((dataOf "de" true).intervalByIcu (readSkeleton "y") .year).map show_) == some "y‥|y"

/-- spec 017 FR12 (UTS #35 Part 4, `#Interval_Format_Algorithm/1/item-3`, `1/item-4`, `prose-1`, and `#dateTimeFormat/prose-4`): a date with a time is two whole ones for another day, and on one day the date beside an interval of times. Both are joined by the standard pattern, where a single
date has the one for a certain time. ICU has that one in two whole dates. -/
def datesWithTimes : Bool :=
  [ask "en" "MMMdHm" "d", ask "en" "MMMdHm" "H", ask "en" "MMMdHm" "m"] == ["MMM d, H:mm – |MMM d, H:mm", "MMM d, H:mm – |H:mm", "MMM d, H:mm – |H:mm"].map some &&
    writePattern ((dataOf "en").generator.best (readSkeleton "MMMdHm")) == "MMM d' at 'H:mm" && ((dataOf "en" true).intervalByIcu (readSkeleton "MMMdHm") .day).map show_ == some "MMM d' at 'H:mm – |MMM d' at 'H:mm"

/-- spec 017 FR12 (UTS #35 Part 4, `#Interval_Format_Algorithm/prose-1`, steps 4, 6 and 8): a single date where nothing of the pattern differs, the pattern for the greatest difference, and two whole dates where there is none. Hours up to 24 have no pattern for the halves of a day. ICU writes the
date of two times on other days. -/
def whatIsLeft : Bool :=
  [ask "en" "yMMM" "d", ask "sl" "MMMd" "y", ask "en" "hm" "s", ask "en" "hm" "aH", ask "en" "hm" "H", ask "en" "Hm" "aH", ask "en" "Hms" "H", ask "en" "hm" "d", ask "en" "hm" "dH"] ==
      [none, none, none, some "h:mm a – |h:mm a", some "h:mm–|h:mm a", some "H:mm – |H:mm", some "H:mm:ss – |H:mm:ss", none, some "h:mm a – |h:mm a"] &&
    ((dataOf "en" true).intervalByIcu (readSkeleton "hm") .day).map show_ == some "MMM d, y h:mm a – |MMM d, y h:mm a"

/-- spec 017 FR12 (§11.2.3.4): the parts of an interval for ECMA-402. What one piece has alone says something of both dates, also where it stands in the pattern of the last one. -/
def partsForEcma : Bool :=
  let parts (pattern : String) : List (Source × Bool × String) := ((readPieces sameField "{0} - {1}" pattern).parts sameField).map fun p => (p.source, p.isOfLast, writePattern p.items)
  parts "MMM d–d, y" == [(.shared, false, "MMM "), (.startRange, false, "d"), (.shared, false, "–"), (.endRange, true, "d"), (.shared, true, ", y")] && parts "h – h B" == [(.startRange, false, "h"), (.shared, false, " – "), (.endRange, true, "h"), (.shared, true, " B")] &&
    parts "G y" == [(.shared, false, "G y")]

#guard greatestDifference
#guard brokenInTwo
#guard whichIsFirst
#guard itemOfARequest
#guard datesWithTimes
#guard whatIsLeft
#guard partsForEcma

end Intl.IntervalsTest
