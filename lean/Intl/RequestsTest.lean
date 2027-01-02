import Intl.Answers.Zones
import Intl.BehaviourTest

/-!
# Patterns and names by the text, and as ICU finds them

A small release in which UTS #35 and ICU find other patterns, names and digits. What every engine does with the whole data is in `tests/profiles/requests-as-icu-answers-them.js`; what the text says with them is in CLDR's own
tests, the suite `cldr`.
-/

namespace Intl.RequestsTest

open Dates

/-- Two languages and `root`. The Spanish one has its time zones in brackets where a name is a word, its own periods of the day for hours up to 12 and another date for a day of the week with its whole name; the other one has
the separator of a date and a zone, and patterns that two requests are as near to. -/
def release : Data.Release := IdentifiersTest.releaseOf [
  ("main/es", ["0|ldml", "1|dates", "2|calendars", "3|calendar|@type=gregorian",
    "4|timeFormats", "5|timeFormatLength|@type=short", "6|timeFormat|@type=standard", "7|pattern|@type=standard|\"H:mm",
    "4|dateFormats", "5|dateFormatLength|@type=long", "6|dateFormat|@type=standard", "7|pattern|@type=standard|\"d 'de' MMMM",
    "4|dateTimeFormats", "5|dateTimeFormatLength|@type=long", "6|dateTimeFormat|@type=atTime", "7|pattern|@type=standard|\"{1}, 'a' {0}", "6|dateTimeFormat|@type=standard", "7|pattern|@type=standard|\"{1}, {0}",
    "5|dateTimeFormatLength|@type=short", "6|dateTimeFormat|@type=relative", "7|pattern|@type=standard|\"{1} 'a' {0}", "6|dateTimeFormat|@type=standard", "7|pattern|@type=standard|\"{1}; {0}",
    "5|availableFormats", "6|dateFormatItem|@id=MMMd|\"d MMM", "6|dateFormatItem|@id=MMMMd|\"d 'de' MMMM", "6|dateFormatItem|@id=MMMMdd|\"d 'de' MMMM", "6|dateFormatItem|@id=E|\"ccc", "6|dateFormatItem|@id=h|\"h B", "6|dateFormatItem|@id=H|\"HH",
    "6|dateFormatItem|@id=hm|\"h:mm B",
    "6|dateFormatItem|@id=hms|\"h:mm:ss a", "6|dateFormatItem|@id=hmsv|\"h:mm:ss a v", "6|dateFormatItem|@id=hmsvvvv|\"h:mm:ss a (vvvv)", "6|dateFormatItem|@id=m|\"m",
    "5|appendItems", "6|appendItem|@request=Timezone|\"{0} {1}",
    "1|localeDisplayNames", "2|localeDisplayPattern", "3|localePattern|\"{0} ({1})", "3|localeSeparator|\"{0}, {1}", "2|languages", "3|language|@type=hi_Latn|\"hindi (latino)", "3|language|@type=es|\"español",
    "2|territories", "3|territory|@type=MM|\"Myanmar (Birmania)"]),
  ("main/ja", ["0|ldml", "1|dates", "2|calendars", "3|calendar|@type=gregorian", "4|dateTimeFormats", "5|availableFormats",
    "6|dateFormatItem|@id=yMMMEEEEd|\"y年M月d日EEEE", "6|dateFormatItem|@id=yMMMMEd|\"y年M月d日(E)", "5|appendItems"] ++
    [("Date-Timezone", "{0} [{1}]"), ("Time-Day-Of-Week", "{1}の{0}")].map fun (parts, pattern) => s!"6|appendItem|@request={parts}|\"{pattern}"),
  ("main/root", ["0|ldml", "1|dates", "2|calendars", "3|calendar|@type=gregorian", "4|dateTimeFormats", "5|availableFormats", "6|dateFormatItem|@id=H|\"HH", "6|dateFormatItem|@id=d|\"d", "6|dateFormatItem|@id=yMd|\"y-MM-dd", "5|appendItems",
    "6|appendItem|@request=Month|\"{0} ({2}: {1})", "6|appendItem|@request=Day-Of-Week|\"{0} {1}", "6|appendItem|@request=Second|\"{0} ({2}: {1})", "2|fields", "3|field|@type=month", "4|displayName|\"Month", "3|field|@type=dayperiod",
    "4|displayName|\"AM/PM", "3|field|@type=second", "4|displayName|\"Second"]),
  ("bcp47/calendar", ["0|ldmlBCP47", "1|keyword", "2|key|%alias=calendar|@name=ca", "3|type|%alias=gregorian|@name=gregory"]), ("supplemental/supplementalMetadata", ["0|supplementalData", "1|metadata", "2|alias"])]

/-- The release as the text has it, and as ICU and every engine with it. -/
def I (asIcu : Bool) : Implementation :=
  Implementation.ofRelease Syntax.latest release (Zones.Database.of { version := "", main := [], backzone := "", zoneTab := "" } { countryOf := fun _ => none }) "es" id {} asIcu

/-- The pattern for a request, by the text and by ICU. -/
def both (locale request : String) (widths : Widths := {}) (widthsOfIcu : Widths := { widths with hours := true }) : List String :=
  let g (asIcu : Bool) : Generator := ((I asIcu).calendarData locale "gregory").generator
  [(g false).bestByText (readSkeleton request) widths, (g true).bestByIcu (readSkeleton request) widthsOfIcu].map writePattern

/-- spec 017 FR12 (UTS #35 Part 4, `#Matching_Skeletons`; `DIFFERENCES.md`, the section on how every engine reads the locale data): which pattern is the closest. By the text a width and a letter are small steps, so a zone with its
whole name has the brackets of the pattern for `vvvv`; ICU counts letter and width together, and `v` is nearer. A day of the week with its whole name has the pattern that the data have for it, though the month asked for is a longer one. -/
def closest : Bool :=
  both "es" "hmszzzz" == ["h:mm:ss a (zzzz)", "h:mm:ss a zzzz"] && both "es" "hmsz" == ["h:mm:ss a z", "h:mm:ss a z"] && both "es" "hmsvvvv" == ["h:mm:ss a (vvvv)", "h:mm:ss a (vvvv)"] &&
    both "ja" "yMMMMEEEEd" == ["y年M月d日EEEE", "y年M月d日EEEE"] && both "ja" "yMMMMEd" == ["y年M月d日(E)", "y年M月d日(EEE)"]

/-- spec 017 FR12 (UTS #35 Part 4, `#availableFormats_appendItems`, and `#Matching_Skeletons`): the period of a day is the one that the pattern has, unless another one is asked for by `b` or `B`; in ICU it is always the one that
is asked for, and that of a request without one is `a`. The numbers of a time have the width that is asked for only where somebody wants that, and all engines want it for the hours. -/
def periodsAndWidths : Bool :=
  both "es" "h" == ["h B", "h a"] && both "es" "hh" == ["h B", "hh a"] && both "es" "hb" == ["h b", "h b"] && both "es" "hmBBBB" == ["h:mm BBBB", "h:mm BBBB"] && both "es" "hh" { hours := true } {} == ["hh B", "h a"] &&
    both "es" "hhmm" { minutes := true } { minutes := true } == ["h:mm B", "h:mm a"] && both "es" "mm" == ["m", "m"] && both "es" "mm" { minutes := true } == ["mm", "mm"] && both "es" "hmss" { seconds := true } == ["h:mm:ss a", "h:mm:ss a"]

/-- spec 017 FR12 (UTS #35 Part 4, `#Missing_Skeleton_Fields`, step 3, and `#dateTimeFormat`): a date and a time are joined by the length of the date, for a certain time or for the current one; a zone alone and a day of the week
alone have patterns of their own by the text, where a version of the data has them, and in ICU they are joined as any other time and date. -/
def joinedDates : Bool :=
  let text (joined : Joined) (locale request : String) : String :=
    let v := (I false).dates locale "gregory"
    writePattern ((v.generator true joined).bestByText (readSkeleton request))
  both "es" "MMMMdHm" == ["d' de 'MMMM', a 'H:mm", "d' de 'MMMM', a 'H:mm"] && text .standard "es" "MMMMdHm" == "d' de 'MMMM, H:mm" && text .relative "es" "dH" == "d' a 'HH" && text .relative "es" "MMMMdHm" == "d' de 'MMMM, H:mm" &&
    both "ja" "dv" == ["d [v]", "d v"] && both "ja" "EH" == ["EのHH", "EEE HH"] && both "es" "dv" == ["d; v", "d; v"]

/-- spec 017 FR12 (UTS #35 Part 4, `#Missing_Skeleton_Fields`, its first and its last part; `DIFFERENCES.md`, the section on how every engine reads the locale data): what becomes of a field that the closest pattern does not have. By the text each one is put behind
it by itself, by what the data have for it, which is nothing for a period of the day and for a fraction without its second. In ICU one more pattern is put behind it and what this one lacks is lost, and a field for which the data have nothing has a form of the engine's own
(`fields-without-a-pattern`). Of two patterns that are as close ICU has the first one by the name of its skeleton in ASCII, and not by the order of the file. -/
def fieldsWithoutAPattern : Bool :=
  let chosen (request : String) : String :=
    let I := Implementation.ofRelease Syntax.latest release (Zones.Database.of { version := "", main := [], backzone := "", zoneTab := "" } { countryOf := fun _ => none }) "es" id { appendElse := "{0} ├{2}: {1}┤", nameOfFraction := some "F14" } true
    writePattern ((I.calendarData "es" "gregory").generator.best (readSkeleton request))
  both "es" "GME" == ["M ccc", "G' (Month': M)"] && both "es" "hsS" == ["h B' (Second': s.S)", "h a' (Second': s)"] && both "es" "hmsS" == ["h:mm:ss.S a", "h:mm:ss.S a"] &&
    both "es" "Bm" == ["m", "m' (AM/PM': B)"] && both "es" "HS" == ["HH", "HH' (Second': S)"] && ["Bm", "HS", "hsS"].map chosen == ["m' ├AM/PM': B┤", "HH' ├F14': S┤", "h a' (Second': s)"] &&
    both "es" "MMMdd" == ["dd MMM", "d' de 'MMM"]

/-- spec 017 FR12 (UTS #35 Part 4, `#Element_dayOfMonth`, and `#Date_Field_Symbol_Table`): a day as a word is no number, so a request for its number has the pattern with that, and the other way; and a year of a cycle without names is as wide as `y`. What else the text says of them is in its examples. -/
def daysAsWords : Bool :=
  let day (length : Nat) : Field := { letter := 'd', length }
  let two : List Available := [{ skeleton := [day 1], items := [.field (day 1)], isNamed := true }, { skeleton := [day 3], items := [.literal "- ", .field (day 3)], isNamed := true }]
  let found (length : Nat) : Option String := (bestOf [day length] two).map fun m => writePattern (adjust {} [day length] m.found)
  [1, 2, 3].map found == [some "d", some "dd", some "- ddd"] && [1, 2, 3].map (fun n => (day n).isNumber) == [true, true, false]

/-- spec 017 FR12 (UTS #35 Part 4, `#Date_Field_Symbol_Table`, hours, and `#Time_Data`): `j` asks for the hours of a region with their period, `J` for the same without it, and `C` for the first ones of those that are allowed there, with
their own period. An even number of letters asks for two digits, which a locale has only where whoever asks wants it, and more than two for a longer period. -/
def hoursOfARegion : Bool :=
  let ask (preferred : String) (allowed : List String) (requests : List String) : List String :=
    requests.map fun request => writePattern (((I false).calendarData "es" "gregory").generator.bestInRegion preferred allowed (readSkeleton request))
  ask "h" ["hB", "h", "H"] ["j", "jjm", "jjjm", "jjjjj", "J", "Jm", "C", "CCCm", "CCCCCC"] == ["h B", "h:mm B", "h:mm BBBB", "h BBBBB", "h", "h:mm", "h B", "h:mm BBBB", "h BBBBB"] &&
    ask "H" ["H", "hB"] ["j", "jm", "J", "C", "Cm", "jjjj"] == ["HH", "H:mm", "HH", "HH", "H:mm", "HH"] && ask "h" ["hb", "h"] ["C", "Cm", "j"] == ["h b", "h:mm b", "h B"] && ask "K" [] ["J"] == ["h"] && ask "h" [] ["d"] == ["d"]

/-- spec 017 FR13 (UTS #35 Part 2, `#locale_display_name_algorithm` and `#Nested_Bracket_Replacement`): brackets inside of the brackets of a name, and what has no name. By the text the name of the language itself has other brackets, too, where
the pattern has some, and a part without a name has its code; the engines leave the first as it is, and ECMA-402 has nothing for the second. -/
def namesWithBrackets : Bool :=
  let name (asIcu byCodes : Bool) (tag : String) : Option String := do
    let id ← Locale.Id.read (I asIcu).grammars.core tag
    ({ I := I asIcu, name := "es", alt := none } : Names.View).language? true id.language byCodes
  [name false false "hi-Latn", name true false "hi-Latn", name false false "hi-Latn-MM", name false false "es-MM", name true false "es-MM"] ==
      [some "hindi [latino]", some "hindi (latino)", some "hindi [latino] (Myanmar [Birmania])", some "español (Myanmar [Birmania])", some "español (Myanmar [Birmania])"] &&
    ["es-Cyrl-MM", "xx-MM", "es-fonipa", "und"].map (name false true) == [some "español (Cyrl, Myanmar [Birmania])", some "xx (Myanmar [Birmania])", some "español (fonipa)", some "und"] &&
    ["es-Cyrl-MM", "xx-MM", "es-fonipa"].all fun tag => (name false false tag).isNone && (name true false tag).isNone

/-- spec 017 FR13 (§12.3.3, `names-with-codes-inside`): in V8 a part without a name has its code in the name of the whole, with the code of all variants as one, and `und` is `root`; an engine without that has no name then. -/
def codesAndVariants : Bool :=
  let name (byCodes : Bool) (tag : String) : Option String := Answers.languageName? { I true with tags? := some { codes := {}, aliases := (I true).aliases, hasAliases := true } } "es" "dialect" "long" tag byCodes
  ["es-Cyrl-MM", "xx-MM", "es-fonipa", "es-1994-rozaj", "es-1994-rozaj-biske", "und", "und-MM", "es-MM"].map (name true) ==
      ["español (Cyrl, Myanmar [Birmania])", "xx (Myanmar [Birmania])", "español (FONIPA)", "español (1994_ROZAJ)", "español (1994_BISKE_ROZAJ)", "root", "root (Myanmar [Birmania])", "español (Myanmar [Birmania])"].map some &&
    ["es-Cyrl-MM", "xx-MM", "es-fonipa", "es-1994-rozaj", "und", "und-MM"].all fun tag => (name false tag).isNone

/-- spec 017 FR17 (UTS #35 Part 3, `#sci`): a scientific pattern can have text around its number, which is no part of the digits, and the mantissa no separators. -/
def scientificPatterns : Bool :=
  let read (s : String) : Option (List Numbers.Piece × String × Nat × Bool × List Numbers.Piece) := (Numbers.Scientific.read s).map fun p => (p.before, String.ofList p.mantissa, p.leastExponent, p.hasPlus, p.after)
  read "#E0" == some ([], "#", 1, false, []) && read "0.###E+00" == some ([], "0.###", 2, true, []) && read "[#E0]" == some ([.literal "["], "#", 1, false, [.literal "]"]) &&
    read "0.###E0 m/s" == some ([], "0.###", 1, false, [.literal " m/s"]) && ["#", "#,##0E0", "0.#E", "E0", "0E+"].all fun s => (read s).isNone

#guard closest
#guard periodsAndWidths
#guard joinedDates
#guard fieldsWithoutAPattern
#guard daysAsWords
#guard hoursOfARegion
#guard namesWithBrackets
#guard codesAndVariants
#guard scientificPatterns

end Intl.RequestsTest
