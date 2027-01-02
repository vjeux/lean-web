import Intl.Zones.Profiles

/-!
# Tests of the time zone database

The examples of the manual of `zic`, the compiler of the database, and the database itself: that every one of its lines can be read, and says nothing that the manual leaves open.
-/

namespace Intl.Zones

/-- A database of these lines. -/
def ofLines (lines : List String) : Database :=
  Database.of { version := "", main := ["\n".intercalate lines], backzone := "", zoneTab := "" } { countryOf := fun _ => none }

/-- The instant that is a time of a day in universal time. -/
def utc (year : Int) (month day : Nat) (hour minute second : Int := 0) : Int := daysFromCivil year month day * 86400 + hour * 3600 + minute * 60 + second

/-- The newest version, as ECMA-402 names its zones. -/
def newest : Database := .of Gen.V2026f.source { countryOf := Gen.V2026f.source.countries.of }

/-- The first changes of a zone that somebody can see: when, the offset, whether it is daylight saving time, and the name. -/
def changes (d : Database) (name : String) (count : Nat) : List (Option Int × Int × Bool × String) :=
  let all := ((d.find name).getD default).transitions.toList.map fun t => (t.start, t.offset, t.isDaylight, t.name)
  let rec visible : List (Option Int × Int × Bool × String) → List (Option Int × Int × Bool × String)
    | a :: b :: more => if a.2 == b.2 then visible (a :: more) else a :: visible (b :: more)
    | all => all
  termination_by all => all.length
  (visible all).take count

/-- spec 017 FR3 (`zic`, FILES): white space of every kind stands between fields, a remark goes from `#` on, and quotation marks keep both. -/
def lineFields : Bool :=
  fields "  Rule\tEU \x0c1977  # a remark" == ["Rule", "EU", "1977"] && fields "Zone \"Etc/A B#c\" 0" == ["Zone", "Etc/A B#c", "0"] && fields "   # nothing" == [] &&
  fields? "Zone \"Etc/A 0" == none && fields "a\"b c\"d" == ["ab cd"]

/-- spec 017 FR3 (`zic`, FILES): a keyword in any case, and cut off where only one begins so. -/
def keywords : Bool :=
  ["January", "JANU", "Ja", "ja"].map readMonth == [some 1, some 1, some 1, some 1] && readMonth "j" == none && readMonth "Ma" == none && readMonth "Mar" == some 3 &&
  readDay "Su>=8" == some (.onOrAfter 0 8) && readDay "lastsa" == some (.last 6) && readDay "lastSunday" == some (.last 0) && readDay "S>=8" == none && readDay "0" == none && readDay "32" == none

/-- spec 017 FR3 (`zic`, FILES): the forms of a time, and what the letter at its end says. -/
def times : Bool :=
  ["2", "2:00", "01:28:14", "00:19:32.13", "12:00", "24:00", "260:00", "-2:30", "-"].map readAmount ==
    [some 7200, some 7200, some 5294, some 1172, some 43200, some 86400, some 936000, some (-9000), some 0] &&
  ["0:00:45.5", "0:00:46.5", "0:00:46.51", "0:60", "1:2:61"].map readAmount == [some 46, some 46, some 47, none, none] &&
  ["2:00", "2:00w", "2:00s", "2:00u", "2:00g", "2:00z"].map (fun s => (readTime s).map (·.clock)) == [some .wall, some .wall, some .standard, some .universal, some .universal, some .universal] &&
  ["0", "1:00", "-1:00", "1:00s", "0d"].map readSave == [some (0, false), some (3600, true), some (-3600, true), some (3600, false), some (0, true)]

/-- spec 017 FR3 (`zic`, FILES): the day that a rule means, which can be in the month before or after. -/
def days : Bool :=
  let day (s : String) (year : Int) (month : Nat) : Option Int := (readDay s).map fun d => d.days year month
  day "5" 2026 12 == some (daysFromCivil 2026 12 5) && day "lastSun" 2026 10 == some (daysFromCivil 2026 10 25) && day "lastMon" 2026 8 == some (daysFromCivil 2026 8 31) &&
  day "Sun>=8" 2026 3 == some (daysFromCivil 2026 3 8) && day "Sun<=25" 2026 4 == some (daysFromCivil 2026 4 19) && day "Sun>=31" 2026 10 == some (daysFromCivil 2026 11 1) &&
  day "Sun<=1" 2026 12 == some (daysFromCivil 2026 11 29)

/-- spec 017 FR3 (`zic`, FILES): a line of each kind, which can be anywhere, and what is none of the three. -/
def lines : Bool :=
  let read (lines : List String) : Lines := ({} : Lines).add ("\n".intercalate lines)
  (read ["rule US 1967 1973 - Apr lastSun 2:00w 1:00d D", "R US 1967 max - Oct lastSun 2:00 0 S", "z Asia/Amman 2:00 US EE%sT 2017 Oct 27 01:00", "3:00 - +03", "l Asia/Amman A"]).isSound &&
  ["Rule 1US 1967 only - Apr 1 2:00 1:00 D", "Rule US 1967 1966 - Apr 1 2:00 1:00 D", "Zone A//B 0 - UTC", "Zone A/../B 0 - UTC", "Zone A 0 - UTC 2017 Oct 27 1:00 2", "Leap 2016 Dec 31 23:59:60 + S",
    "Line A B", "Rule US 1_967 only - Apr 1 2:00 1:00 D", "Rule US 1967 only - Apr 1_0 2:00 1:00 D", "Zone A 1_0 - UTC", "Zone A 0 - UTC 2_017"].all (fun line => (read [line]).refused == [line]) &&
  ["-5", "+5", "1967", "", "-", "+-5", "19 67"].map readYear == [some (-5), some 5, some 1967, none, none, none, none] &&
  !(read ["Zone A 0 - UTC 2017"]).isSound && !(read ["Link A B"]).isSound && !(read ["Link A B", "Link B A"]).isSound && !(read ["Zone A 0 - UTC", "Zone A 0 - GMT"]).isSound &&
  !(read ["Zone A 0 EU UTC"]).isSound && !(read ["Rule E 1977 only - Apr 1 0 1:00 S", "Rule E 1977 only - Apr 1 0 0 -", "Zone A 0 E CE%sT"]).isSound

/-- spec 017 FR3 (`zic`, FILES): the names of a FORMAT. -/
def formats : Bool :=
  nameOf "C%sT" "S" (-21600) false == "CST" && nameOf "GMT/IST" "" 0 false == "GMT" && nameOf "GMT/IST" "" 3600 true == "IST" &&
  [(19800 : Int), 3600, -18000, 1172, -1, 0].map (fun offset => nameOf "%z" "" offset false) == ["+0530", "+01", "-05", "+001932", "-000001", "+00"]

/-- spec 017 FR3 (`zic`, FILES): where a zone goes on with another offset at the same instant, there is one change and not two. -/
def oneChange : Bool :=
  let d := ofLines ["Rule US 1967 2006 - Oct lastSun 2:00 0 S", "Rule US 1967 1973 - Apr lastSun 2:00 1:00 D", "Zone America/Menominee -5:00 - EST 1973 Apr 29 2:00", "-6:00 US C%sT"]
  changes d "America/Menominee" 3 == [(none, -18000, false, "EST"), (some (utc 1973 4 29 7), -18000, true, "CDT"), (some (utc 1973 10 28 7), -21600, false, "CST")]

/-- What a zone with these lines shows at some instants; nothing where the lines are wrong. -/
def shows (lines : List String) (times : List Int) : Option (List (Int × String)) :=
  let d := ofLines lines
  if d.source.lines.isSound then times.mapM fun t => (d.at? "A" t).map fun x => (x.offset, x.name) else none

/-- spec 017 FR3 (`zic`, FILES, AT): rules take effect in the order of their instants, whatever clock their times are for and whatever year they are of. -/
def orderOfRules : Bool :=
  shows ["Rule R 1980 only - Jan 1 0 0 -", "Rule R 1990 only - Apr 1 20:00w 1:00 S", "Rule R 1990 only - Apr 1 14:00u 0 X", "Zone A 10:00 R W%sT"] [utc 1990 4 1 10, utc 1990 4 1 14] == some [(39600, "WST"), (36000, "WXT")] &&
  shows ["Rule R 1980 only - Jan 1 0 0 -", "Rule R 1990 only - Dec 31 20:00 1:00 S", "Rule R 1991 only - Jan 1 3:00u 0 X", "Zone A -10:00 R W%sT"] [utc 1991 1 1 3, utc 1991 1 1 6] == some [(-36000, "WXT"), (-32400, "WST")] &&
  -- Two rules at one instant are an error, by whatever clocks they say it.
  ["0u", "0s", "1:00"].all (fun time => shows ["Rule R 1980 only - Jan 1 0 0 -", "Rule R 1990 only - Apr 1 0 1:00 S", s!"Rule R 1990 only - Apr 1 {time} 2:00 T", "Zone A 0 R W%sT"] [0] == none)

/-- spec 017 FR3 (`zic`, FILES, FROM and UNTIL): years that no time has: a rule for them says nothing, and one that goes on so far goes on for ever. -/
def yearsWithoutTimes : Bool :=
  let far := "300000000000"
  let times := [utc 1995 7 1, utc 2400 7 1, utc 2400 12 1]
  shows [s!"Rule R 1980 {far} - Oct 1 0 0 -", s!"Rule R 1990 {far} - Apr 1 0 1:00 S", "Zone A 0 R W%sT"] times == some [(3600, "WST"), (3600, "WST"), (0, "WT")] &&
  shows [s!"Rule R -{far} max - Oct 1 0 0 -", s!"Rule R -{far} max - Apr 1 0 1:00 S", s!"Zone A 0 R W%sT {far}", "1:00 - B"] times == some [(3600, "WST"), (3600, "WST"), (0, "WT")] &&
  shows ["Rule R 1980 only - Jan 1 0 0 -", s!"Rule R {far} only - Jan 1 0 1:00 S", "Zone A 0 R W%sT"] times == some [(0, "WT"), (0, "WT"), (0, "WT")]

/-- spec 017 FR3 (`zic`, FILES, ON): no month has a day that it doesn't have in one of the years of the rule, but for the last Sunday until February 29. -/
def daysOfMonths : Bool :=
  let isRead (day : String) : Bool := (({} : Lines).addLine s!"Rule R {day} 0 1:00 S").refused.isEmpty
  ["2004 only - Feb 29", "2001 only - Feb Sun<=29", "2004 2008 - Feb Sun<=29", "2001 only - Jan 31"].all isRead &&
    ["2001 only - Feb 29", "2004 2005 - Feb 29", "2004 max - Feb Sun>=29", "2001 only - Apr 31", "2001 only - Feb Sun<=30", "2001 only - Jan 32"].all (!isRead ·) &&
    (readDay "Sun<=29").map (fun d => d.days 2026 2) == some (daysFromCivil 2026 2 22)

/-- spec 017 FR3 (`zic`, FILES, FORMAT): what comes before every rule has the letters of the earliest one for standard time, wherever the line ends, and a `%s` without letters is an error. -/
def lettersBeforeRules : Bool :=
  shows ["Rule R 1990 only - Apr 1 0 1:00 S", "Rule R 1995 max - Oct 1 0 0 X", "Zone A 0 R W%sT 1980", "1:00 - B"] [0] == some [(0, "WXT")] &&
    shows ["Rule R 1990 only - Apr 1 0 1:00 S", "Zone A 0 R W%sT"] [0] == none && shows ["Zone A 1:00 - W%sT"] [0] == none && shows ["Rule R 1990 only - Apr 1 0 1:00 S", "Zone A 0 R B/C"] [0] == some [(0, "B")]

/-- spec 017 FR3 (`zic`, FILES and NOTES): what takes effect until the end of a line by the offset of the next one does so at that end, and an end in universal time is the same one by each offset. -/
def endsOfLines : Bool :=
  let rules (time : String) := ["Rule US 1967 2006 - Oct lastSun 2:00 0 S", s!"Rule US 1967 1973 - Apr lastSun {time} 1:00 D"]
  let times := [utc 1973 4 29 6 59 59, utc 1973 4 29 7, utc 1973 4 29 8]
  shows (rules "1:30" ++ ["Zone A -5:00 - EST 1973 Apr 29 2:00", "-6:00 US C%sT"]) times == some [(-18000, "EST"), (-18000, "CDT"), (-18000, "CDT")] &&
  shows (rules "2:00:01" ++ ["Zone A -5:00 - EST 1973 Apr 29 2:00", "-6:00 US C%sT"]) times == some [(-18000, "EST"), (-21600, "CST"), (-21600, "CST")] &&
  shows (rules "2:00" ++ ["Zone A -5:00 - EST 1973 Apr 29 7:00u", "-6:00 US C%sT"]) times == some [(-18000, "EST"), (-21600, "CST"), (-18000, "CDT")] &&
  -- A rule in January for a line of the year before, which ends on the first Sunday on or after December 31.
  shows ["Rule R 1980 only - Jan 1 0 0 -", "Rule R 1991 only - Jan 1 0 1:00 S", "Zone A 0 R W%sT 1990 Dec Sun>=31", "2:00 - C"] [utc 1991 1 3, utc 1991 1 6] == some [(3600, "WST"), (7200, "C")]

/-- spec 017 FR3 (`zic`, FILES, RULES): rules can have the name of a letter that an amount can end with, and words without letters are none. -/
def namesOfRules : Bool :=
  shows ["Rule s 1980 only - Jan 1 0 0 -", "Rule s 1990 only - Apr 1 0 1:00 S", "Zone A 0 s W%sT"] [utc 1990 7 1] == some [(3600, "WST")] &&
    ["Rule R \"\" only - Jan 1 0 1:00 S", "Rule R 1990 \"\" - Jan 1 0 1:00 S", "Rule R 1990 only even Jan 1 0 1:00 S", "Rule R 1990 only - \"\" 1 0 1:00 S", "\"\" A 0 - B"].all fun line => !(({} : Lines).addLine line).refused.isEmpty

/-- spec 017 FR3 (`zic`, FILES): a chain of links can have any length. -/
def longChain : Bool :=
  let links := (List.range 20).map fun i => s!"Link L{i} L{i + 1}"
  changes (ofLines ("Zone L0 0 - GMT" :: links)) "L20" 9 == [(none, 0, false, "GMT")]

/-- spec 017 FR3 (`zic`, FILES): links can lead to links, and stand before what they lead to. -/
def links : Bool :=
  let d := ofLines ["Link Greenwich G_M_T", "Link Etc/GMT Greenwich", "Zone Etc/GMT 0 - GMT"]
  ["G_M_T", "Greenwich", "Etc/GMT"].all fun name => changes d name 9 == [(none, 0, false, "GMT")]

/-- spec 017 FR3 (`zic`, EXTENDED EXAMPLE): Zurich and Vaduz. -/
def zurich : Bool :=
  let d := ofLines ["Rule Swiss 1941 1942 - May Mon>=1 1:00 1:00 S", "Rule Swiss 1941 1942 - Oct Mon>=1 2:00 0 -", "Rule EU 1977 1980 - Apr Sun>=1 1:00u 1:00 S", "Rule EU 1977 only - Sep lastSun 1:00u 0 -",
    "Rule EU 1978 only - Oct 1 1:00u 0 -", "Rule EU 1979 1995 - Sep lastSun 1:00u 0 -", "Rule EU 1981 max - Mar lastSun 1:00u 1:00 S", "Rule EU 1996 max - Oct lastSun 1:00u 0 -",
    "Zone Europe/Zurich 0:34:08 - LMT 1853 Jul 16", "0:29:45.50 - BMT 1894 Jun", "1:00 Swiss CE%sT 1981", "1:00 EU CE%sT", "Link Europe/Zurich Europe/Vaduz"]
  let begins : List (Option Int × Int × Bool × String) := [
    (none, 2048, false, "LMT"), (some (utc 1853 7 16 0 0 (-2048)), 1786, false, "BMT"), (some (utc 1894 6 1 0 0 (-1786)), 3600, false, "CET"), (some (utc 1941 5 5), 7200, true, "CEST"),
    (some (utc 1941 10 6), 3600, false, "CET"), (some (utc 1942 5 4), 7200, true, "CEST"), (some (utc 1942 10 5), 3600, false, "CET"), (some (utc 1981 3 29 1), 7200, true, "CEST"),
    (some (utc 1981 9 27 1), 3600, false, "CET")]
  let at_ (t : Int) : Int := (d.at? "Europe/Vaduz" t).elim 0 (·.offset)
  changes d "Europe/Zurich" 9 == begins && changes d "Europe/Vaduz" 9 == begins && at_ (utc 1995 9 24) == 7200 && at_ (utc 1995 9 25) == 3600 && at_ (utc 1996 10 26) == 7200 && at_ (utc 1996 10 28) == 3600 &&
    at_ (utc 2826 7 1) == 7200 && at_ (utc 2826 12 1) == 3600

/-- spec 017 FR3: every line of the database is of one of its three kinds, no name stands for two things, each link ends at a zone, and no two changes of a zone come together. -/
def database : Bool := [Gen.V2025c.source, Gen.V2026e.source, Gen.V2026f.source].all (·.lines.isSound)

/-- spec 017 FR3, spec 002 FR13: a database with a line that says nothing, or that has a name twice, gives no time zones, and not only fewer of them. -/
def soundOnly : Bool :=
  let zones (more : List String) := (zonesOf (fun _ => { Gen.V2026f.source with main := "Zone A/B 1 - C" :: more }) id).get.map (·.database.names)
  zones [] == some ["A/B"] && zones ["Zone A/C one - C"] == none && zones ["Link A/B A/B"] == none && zones ["Rule X 2000 only - Jan 1 0 1 S"] == some ["A/B"]

/-- spec 017 FR3 (`zic`, FILES, `maximum` and a year): rules for single years are over behind the last of them, and those that go on come again for ever. Palestine has rules for each
year until 2086, when Ramadan moves through the summer; from 2087 on its clocks go ahead in March and back in October, in every year. All three engines do so
(`tests/profiles/time-zone-offsets.js`). -/
def palestine : Bool :=
  let hours (year : Int) (month : Nat) : Int := ((newest.at? "Asia/Gaza" (utc year month 15)).map (·.offset / 3600)).getD 0
  [1, 5, 6, 7, 12].map (hours 2049) == [2, 3, 2, 3, 2] && [2087, 2449, 2450, 2486, 2849, 9450, 275759].all fun year => [1, 5, 6, 7, 12].map (hours year) == [2, 3, 3, 3, 2]

/-- spec 017 FR3: from the time on at which only rules that go on hold in a zone, its clocks do the same every 400 years: here in the middle of each month of ten years far from
now, held against the same months 400 years and 270,000 years later. -/
def comesAgain : Bool := newest.names.all fun name => match newest.find name with
  | none => false
  | some T => (List.range 120).all fun (i : Nat) =>
    let t := utc (2190 + (i / 12 : Nat)) (i % 12 + 1) 15
    let offset (cycles : Int) : Int := (transitionAt T (t + cycles * cycle)).offset
    offset 0 == offset 1 && offset 0 == offset 675

/-- spec 010 FR10 (Temporal, the operations for the next and the previous transition): each change is where the offset is another one than a second before, the way back finds the change that
the way there does, and behind the last instant that is worked out they go on in the same way. -/
def thereAndBack : Bool := newest.names.all fun name => match newest.find name with
  | none => false
  | some T => [utc (-271821) 4 20, utc 1900 1 1, utc 1970 1 1, utc 2026 6 1, utc 2089 1 1, utc 2489 6 1, utc 2500 1 1, utc 9999 1 1].all fun from_ =>
    match T.next? from_ with
    | none => T.next? (from_ + cycle) == none
    | some at_ => from_ < at_ && (transitionAt T at_).offset != (transitionAt T (at_ - 1)).offset && (transitionAt T from_).offset == (transitionAt T (at_ - 1)).offset &&
      T.last? at_ == some at_ && match T.last? (at_ - 1) with
        | none => true
        | some before => before ≤ from_ && T.next? before == some at_

/-- spec 017 FR3 (`zic`, FILES): a rule can hold for many years and still have an end, and one that goes on for ever can leave the clocks as they are. In the first zone the hour is
added until 2070 and no more, though no rule begins after 1990; in the second one the last change is that of 1990, however far one looks back from. -/
def rangesAndStandstill : Bool :=
  let d := ofLines ["Rule A 1990 2070 - Apr 1 0:00u 1:00 S", "Rule A 1990 max - Oct 1 0:00u 0 -", "Zone A 0 A X%sT", "Rule B 1990 only - Apr 1 0:00u 1:00 S", "Rule B 1990 max - Oct 1 0:00u 0 -", "Zone B 0 B X%sT"]
  let summers (name : String) (years : List Int) : List Int := years.map fun year => ((d.at? name (utc year 7 1)).map (·.offset)).getD (-1)
  let far := [utc 1991 1 1, utc 2300 1 1, utc 2395 1 1, utc 2500 1 1, utc 9999 1 1, utc 275760 9 13]
  let last (name : String) : List (Option Int) := far.map fun t => (d.find name).bind (·.last? t)
  summers "A" [1989, 1990, 2069, 2070, 2071, 2389, 2390, 2470, 2471, 2870] == [0, 3600, 3600, 3600, 0, 0, 0, 0, 0, 0] &&
    last "A" == some (utc 1990 10 1) :: List.replicate 5 (some (utc 2070 10 1)) && last "B" == List.replicate 6 (some (utc 1990 10 1)) &&
    ((d.find "B").map fun T => far.map T.next?) == some (List.replicate 6 none)

/-- spec 010 FR10 (§21.4.1.26, what comes before a jump): a time that the clocks jump over is found with the instant of the jump and the offset before it, from the first second that they leave out to
the last one, and no other time is, wherever a zone jumps between 1995 and 2030. In the 2190s only rules that go on hold, and there each jump comes again 8,000 years later. -/
def jumps : Bool := newest.names.all fun name => match newest.find name with
  | none => false
  | some T => (T.transitions.toList.zip (T.transitions.toList.drop 1)).all fun (before, now) => match now.start with
    | none => true
    | some at_ =>
      let isFar := utc 2190 1 1 ≤ at_ && at_ < utc 2200 1 1
      now.offset ≤ before.offset || !(isFar || utc 1995 1 1 ≤ at_ && at_ < utc 2030 1 1) || (if isFar then [0, 20] else [0]).all fun cycles =>
        let at_ := at_ + cycles * cycle
        let found (seconds : Int) : Option (Int × Int) := T.jumpOver? (at_ + seconds)
        found before.offset == some (at_, before.offset) && found (now.offset - 1) == some (at_, before.offset) && found (before.offset - 1) == none && found now.offset == none

/-- spec 010 FR10 (§21.4.1.21): around each change of a zone from 1995 to 2030, the instants at which its clocks show a time are those at which they do: none in the hour that they jump over, two in
the hour that comes again. Asked of the compiled program (`Run.LocalesTest.held`), for stock Lean would be 42 s about it. -/
def everyLocalTime (_ : Unit) : Bool := newest.names.all fun name => match newest.find name with
  | none => false
  | some T => T.transitions.toList.all fun change => match change.start with
    | none => true
    | some at_ => at_ < utc 1995 1 1 || utc 2030 1 1 < at_ ||
      -- Each instant with its offset, once for all the times below: from a day before the first of them to a day behind the last.
      let around := (List.range 109).map fun (k : Nat) =>
        let t := at_ + change.offset + (k * 1800 - 97200 : Int)
        (t, (transitionAt T t).offset)
      (List.range 13).all fun (i : Nat) =>
        let clock := at_ + change.offset + (i * 1800 - 10800 : Int)
        let near := (around.drop i).take 97
        let shown := near.filter fun (t, offset) => t + offset == clock
        -- Only zones whose offsets are whole half hours are looked through in half hours.
        near.any (fun (_, offset) => offset % 1800 != 0) || shown.map (·.1) == instantsOf T clock

/-- spec 017 FR3 (ECMA-402 §6.5.1): the countries that the primary names need are in the files of the database: a link that `zone.tab` does not have is in the country of the zone that `backzone` has
for it, and any other one in that of its zone. -/
def countries : Bool :=
  ["Europe/Paris", "Africa/Timbuktu", "America/Coral_Harbour", "Pacific/Yap", "Atlantic/Jan_Mayen", "Iceland", "US/Pacific", "Etc/GMT+5"].map Gen.V2026f.source.countries.of ==
    [some "FR", some "ML", some "CA", some "FM", some "SJ", some "IS", some "US", none] &&
  ["Asia/Calcutta", "Africa/Timbuktu", "America/Coral_Harbour", "Pacific/Yap", "Atlantic/Jan_Mayen", "Iceland", "Europe/Oslo", "GMT", "Etc/GMT+0", "EST5EDT", "EST"].map newest.primary ==
    ([some "Asia/Kolkata", some "Africa/Bamako", some "America/Atikokan", some "Pacific/Chuuk", some "Arctic/Longyearbyen", some "Atlantic/Reykjavik", some "Europe/Oslo", some "UTC", some "UTC",
      some "EST5EDT", some "America/Panama"] : List (Option String))

/-- spec 017 FR3, spec 010 FR10: the change of an offset before an instant and the one after it. A change of the name alone is none, as in London in 1968 and 1971, a zone that has not changed since is asked back to
its last one from any instant, and the rules that go on do so for ever: 400 years later the clocks change on the same day. Before a zone's first change there is none, and `Etc/UTC` has none at all. -/
def neighbours : Bool :=
  let next (zone : String) (t : Int) : Option Int := (newest.find zone).bind (·.next? t)
  let last (zone : String) (t : Int) : Option Int := (newest.find zone).bind (·.last? t)
  next "Europe/London" (utc 1968 2 18 1 59 59) == some (utc 1968 2 18 2) && next "Europe/London" (utc 1968 2 18 2) == some (utc 1971 10 31 2) &&
  last "Europe/London" (utc 1971 10 31 2) == some (utc 1971 10 31 2) && last "Europe/London" (utc 1971 10 31 1 59 59) == some (utc 1968 2 18 2) &&
  last "Asia/Tokyo" (utc 2026 1 1) == some (utc 1951 9 8 15) && next "Asia/Tokyo" (utc 1951 9 8 15) == none && last "Asia/Tokyo" (utc 275760 1 1) == some (utc 1951 9 8 15) &&
  next "Europe/Paris" (utc 2026 1 1) == some (utc 2026 3 29 1) && next "Europe/Paris" (utc 2026 1 1 + 700 * cycle) == some (utc 2026 3 29 1 + 700 * cycle) &&
  last "Europe/Paris" (utc 2026 1 1 + 700 * cycle) == some (utc 2025 10 26 1 + 700 * cycle) && last "Europe/Paris" (utc 1800 1 1) == none && next "Etc/UTC" 0 == none && last "Etc/UTC" 0 == none

#guard lineFields
#guard keywords
#guard times
#guard days
#guard lines
#guard formats
#guard oneChange
#guard orderOfRules
#guard yearsWithoutTimes
#guard daysOfMonths
#guard lettersBeforeRules
#guard endsOfLines
#guard namesOfRules
#guard longChain
#guard links
#guard zurich
#guard database
#guard soundOnly
#guard palestine
#guard comesAgain
#guard thereAndBack
#guard countries
#guard rangesAndStandstill
#guard jumps
#guard neighbours

end Intl.Zones
