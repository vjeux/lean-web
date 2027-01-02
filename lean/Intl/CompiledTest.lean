import Intl.Zones.Compiled

/-!
# Tests of compiled time zones

The files that RFC 9636 shows octet by octet in its Appendix B, and what it says of them; files that break one rule each; and the examples of `TZ` in the manual `tzset` of the time zone database's code.
-/

namespace Intl.Zones.Compiled

/-- The octets of a number in hexadecimal digits, whose first one is not 0. -/
def octetsOf (n : Nat) : List Nat :=
  let rec go : (fuel n : Nat) → List Nat → List Nat
    | 0, _, all => all
    | fuel + 1, n, all => if n == 0 then all else go fuel (n / 256) (n % 256 :: all)
  go 1000 n []

/-- B.1: UTC with leap seconds, version 1. -/
def utcWithLeaps : List Nat := octetsOf 0x545a69660000000000000000000000000000000000000001000000010000001b0000000000000001000000040000000000005554430004b258000000000105a4ec010000000207861f820000000309675303000000040b488684000000050d2b0b85000000060f0c3f060000000710ed72870000000812cea60800000009159fca890000000a1780fe0a0000000b1962318b0000000c1d25ea0c0000000d21dae50d0000000e259e9d8e0000000f277fd10f000000102a50f590000000112c322911000000122e135c920000001330e724130000001433b8489400000015368c10150000001643b71b9600000017495c0797000000184fef93180000001955932d990000001a5868469a0000001b0000

/-- B.2: Honolulu, version 2. -/
def honolulu : List Nat := octetsOf 0x545a69663200000000000000000000000000000000000006000000060000000000000007000000060000001480000000bb054348bb217158cb893dc8d223f470d2614938d58d734801020103040105ffff6c020000ffff6c580004ffff7a680108ffff7a68010cffff7a680110ffff736000044c4d540048535400484454004857540048505400000000000100000000000100545a696632000000000000000000000000000000000000060000000600000000000000070000000600000014ffffffff74e070beffffffffbb054348ffffffffbb217158ffffffffcb893dc8ffffffffd223f470ffffffffd2614938ffffffffd58d734801020103040105ffff6c020000ffff6c580004ffff7a680108ffff7a68010cffff7a680110ffff736000044c4d5400485354004844540048575400485054000000000001000000000001000a48535431300a

/-- B.3: Johnston, version 2, cut off where the atoll was left. -/
def johnston : List Nat := octetsOf 0x545a69663200000000000000000000000000000000000000000000000000000000000000000000010000000100000000000000545a696632000000000000000000000000000000000000000000000000000000000000080000000700000018ffffffff74e070beffffffffbb054348ffffffffbb217158ffffffffcb893dc8ffffffffd223f470ffffffffd2614938ffffffffd58d73480000000040cf8d800203020405020601ffff6c020004000000000000ffff6c580008ffff7a68010cffff7a680110ffff7a680114ffff736000082d3030004c4d5400485354004844540048575400485054000a0a

/-- B.4: Jerusalem from 2038 on, version 3. -/
def jerusalem : List Nat := octetsOf 0x545a69663300000000000000000000000000000000000000000000000000000000000000000000010000000100000000000000545a696633000000000000000000000000000000000000000000000000000000000000010000000200000008000000007fe817800100000000000000001c2000042d303000495354000a4953542d324944542c4d332e342e342f32362c4d31302e352e300a

/-- B.5: London from 2022 on, version 4, with a table of leap seconds that begins at the last one and ends. -/
def london : List Nat := octetsOf 0x545a69663400000000000000000000000000000000000000000000000000000000000000000000010000000100000000000000545a6966340000000000000000000000000000000000000000000000000000020000000100000002000000080000000061cf999b010000000000000000000000042d303000474d5400000000005868469a0000001b00000000667dfd1b0000001b0a474d54304253542c4d332e352e302f312c4d31302e352e300a

def utc (year : Int) (month day : Nat) (hour minute second : Int := 0) : Int := daysFromCivil year month day * 86400 + hour * 3600 + minute * 60 + second

/-- What a clock shows by a file at an instant: how far ahead it is, whether that is daylight saving time, and the name. `none` for no file, and for a time that it leaves open. -/
def shown (octets : List Nat) (t : Int) : Option (Int × Bool × String) := ((File.read octets).bind (·.at? t)).map fun type => (type.offset, type.isDaylight, type.name)

/-- spec 017 FR3 (RFC 9636 §3, B.1 to B.5): what the text says of its five files: the time in Honolulu on two days, where files that are cut off leave it open, and the rules behind the last transition. -/
def filesOfTheText : Bool :=
  shown utcWithLeaps 946684800 == some (0, false, "UTC") &&
  shown honolulu (-1156939200) == some (-34200, true, "HDT") && shown honolulu 1546300800 == some (-36000, false, "HST") && shown honolulu (utc 1890 1 1) == some (-37886, false, "LMT") &&
  shown honolulu (utc 1947 6 8 12 29 59) == some (-37800, false, "HST") && shown honolulu (utc 1947 6 8 12 30) == some (-36000, false, "HST") &&
  shown johnston (utc 2004 6 15 23 59 59) == some (-36000, false, "HST") && shown johnston (utc 2004 6 16) == none && shown johnston (utc 2030 1 1) == none &&
  shown jerusalem (utc 2037 12 31) == none && shown jerusalem (utc 2038 1 1) == some (7200, false, "IST") && shown jerusalem (utc 2038 3 25 23 59 59) == some (7200, false, "IST") &&
  shown jerusalem (utc 2038 3 26) == some (10800, true, "IDT") && shown jerusalem (utc 2038 10 30 22 59 59) == some (10800, true, "IDT") && shown jerusalem (utc 2038 10 30 23) == some (7200, false, "IST") &&
  shown london (utc 2021 12 31 23 59 59) == none && shown london (utc 2022 1 1) == some (0, false, "GMT") && shown london (utc 2022 7 1) == some (3600, true, "BST")

/-- spec 017 FR3 (RFC 9636 §2, "UNIX leap time", and B.1): how the times of a file count leap seconds: the two examples of the definition, and the correction of 22 at the beginning of 2000. -/
def leapTimes : Bool :=
  let times (octets : List Nat) (all : List Int) : Option (List (Option Int)) := (File.read octets).map fun f => all.map f.block.leapTime
  times utcWithLeaps [78796799, 78796800, 94694399, 94694400, 946684800, 0] == some [some 78796799, some 78796801, some 94694400, some 94694402, some 946684822, some 0] && times honolulu [946684800] == some [some 946684800] &&
    times london [utc 2016 12 31, utc 2017 1 1, utc 2022 1 1] == some [none, some (utc 2017 1 1 + 27), some 1640995227]

/-- spec 017 FR3 (RFC 9636 §3.2, `corr`, and §6.1): a table that begins with the 27th leap second says nothing of the corrections before it, and so the file says nothing of the local time there, not even where it has a type for all earlier times. Whoever wants
some type all the same gets the one without corrections. One that begins with the first leap second has none before it, and a file without a table none at all. -/
def beforeTheTable : Bool :=
  let counted (octets : List Nat) (t : Int) : Option (Option Int) := (File.read octets).map (·.block.leapTime t)
  let first := utc 2017 1 1
  -- The record is for the second behind the leap second in the count of the file, so that second counts as the one before it.
  counted london (first - 1) == some none && counted london first == some (some (first + 27)) && counted utcWithLeaps 0 == some (some 0) && counted honolulu 0 == some (some 0) &&
    shown london (first - 1) == none && ((File.read london).bind (·.typeAt (first - 1))).isSome

/-- A file with another octet at a place. -/
def with_ (octets : List Nat) (place octet : Nat) : List Nat := octets.set place octet

/-- spec 017 FR3 (RFC 9636 §3, §4, "Readers SHOULD"): a file that ends too early, at whatever place, or too late is none, and neither is one that breaks one of the rules for what stands in it. Each line has the octet that is changed. -/
def brokenFiles : Bool :=
  let isNone (octets : List Nat) : Bool := (File.read octets).isNone
  [utcWithLeaps, honolulu, johnston, jerusalem, london].all (fun file => (File.read file).isSome && isNone (file ++ [10]) && (List.range file.length).all fun n => isNone (file.take n)) &&
    -- `TZif`, a version that there is not, two versions, and counts of no type and of no name.
    [(0, 0x55), (4, 0x35), (151, 0x33), (186, 0), (190, 0)].all (fun (place, octet) => isNone (with_ honolulu place octet)) &&
    -- Indicators for five of six types, a seventh type, daylight saving time that is 2, and a name that begins behind all names.
    [(170, 5), (174, 5), (247, 6), (270, 2), (271, 20)].all (fun (place, octet) => isNone (with_ honolulu place octet)) &&
    -- The last name without its end, a time that is universal and not standard, an indicator that is 2, two transitions in the wrong order, and an offset of -2^31.
    isNone (with_ honolulu 309 0x41) && isNone (with_ honolulu 314 0) && isNone (with_ honolulu 315 2) && isNone (with_ honolulu 203 0xc0) && isNone (((honolulu.set 266 0x80).set 267 0).set 268 0 |>.set 269 0) &&
    -- A rule that is another one than the last transition says, one with hours that only version 3 has, and a table that begins with the 27th leap second, which only version 4 has.
    isNone (with_ honolulu 326 0x32) && isNone ((jerusalem.set 4 0x32).set 55 0x32) && isNone ((london.set 4 0x33).set 55 0x33) &&
    -- Leap seconds: one that is two seconds more than the one before, and one that is at no end of a month.
    isNone (with_ utcWithLeaps 69 3) && isNone (with_ utcWithLeaps 65 0x02)

/-- spec 017 FR3 (the manual `tzset`, DESCRIPTION; RFC 9636 §3.3.1, §3.3.2, A): what a clock shows by a rule at some instants: its days and hours, daylight saving time for all of a year, and one that is behind standard time. -/
def rules : Bool :=
  let at_ (rule : String) (times : List Int) : Option (List (Int × String)) := (Rule.read true rule).map fun r => times.map fun t => ((r.at_ t).offset, (r.at_ t).name)
  at_ "EST5" [0] == some [(-18000, "EST")] &&
  -- Fiji: the first Sunday of November at 2, and the second Monday of January at 147 o'clock, which is a Sunday at 3.
  at_ "<+12>-12<+13>,M11.1.0,M1.2.1/147" [utc 2020 10 31 13 59 59, utc 2020 10 31 14, utc 2021 1 16 13 59 59, utc 2021 1 16 14] == some [(43200, "+12"), (46800, "+13"), (46800, "+13"), (43200, "+12")] &&
  at_ "<-03>3<-02>,M3.5.0/-2,M10.5.0/-1" [utc 2026 3 29 0 59 59, utc 2026 3 29 1, utc 2026 10 25 0 59 59, utc 2026 10 25 1] == some [(-10800, "-03"), (-7200, "-02"), (-7200, "-02"), (-10800, "-03")] &&
  (["<-04>4<-03>,J1/0,J365/25", "XXX3EDT4,0/0,J365/23", "EST5EDT,0/0,J365/25"].zip ["-03", "EDT", "EDT"]).all (fun (rule, name) =>
    [utc 2023 12 31 23, utc 2024 1 1 2 59 59, utc 2024 1 1 3, utc 2024 1 1 4, utc 2024 1 1 5, utc 2024 7 1, utc 2025 1 1 4].all fun t => ((Rule.read true rule).map fun r => ((r.at_ t).name, (r.at_ t).isDaylight)) == some (name, true)) &&
  at_ "IST-1GMT0,M10.5.0,M3.5.0/1" [utc 2026 1 1, utc 2026 7 1] == some [(0, "GMT"), (3600, "IST")] && at_ "AAA-1:30BBB,J1,J365" [utc 2026 7 1] == some [(9000, "BBB")] &&
  ([YearDay.julian 59, .julian 60, .zeroBased 59, .weekday 2 5 0, .weekday 2 4 4].map fun d => (d.days 2023, d.days 2024)) ==
    [(daysFromCivil 2023 2 28, daysFromCivil 2024 2 28), (daysFromCivil 2023 3 1, daysFromCivil 2024 3 1), (daysFromCivil 2023 3 1, daysFromCivil 2024 2 29), (daysFromCivil 2023 2 26, daysFromCivil 2024 2 25),
      (daysFromCivil 2023 2 23, daysFromCivil 2024 2 22)] &&
  ["", "AB5", "EST", "5", "EST25", "EST5:60", "EST5:00:60", "EST5:00:00:00", "<EST5", "<ES>5", "ES:", ":EST5", "EST5EDT,M3.2.0", "EST5EDT,M13.1.0,M1.1.0", "EST5EDT,M3.6.0,M1.1.0", "EST5EDT,M3.0.0,M1.1.0", "EST5EDT,M3.1.7,M1.1.0",
    "EST5EDT,J0,J1", "EST5EDT,J366,J1", "EST5EDT,366,1", "EST5EDT,J1/168,J2", "EST5EDT,J1/,J2", "EST5EDT,J1,J2,J3", "EST5EDT4J1,J2", "EST--5"].all fun rule => (Rule.read true rule).isNone

/-- spec 017 FR3 (the manual `tzset`, DESCRIPTION): its examples; names with any signs; the days of the United States where none are said; and a semicolon in front of the days. -/
def rulesOfTheManual : Bool :=
  let at_ (rule : String) (times : List Int) : Option (List (Int × String)) := (Rule.read true rule).map fun r => times.map fun t => ((r.at_ t).offset, (r.at_ t).name)
  -- Israel: the fourth Thursday of March at 26 o'clock, which is a Friday at 2, and the last Sunday of October at 2.
  at_ "IST-2IDT,M3.4.4/26,M10.5.0" [utc 2026 3 26 23 59 59, utc 2026 3 27, utc 2026 10 24 22 59 59, utc 2026 10 24 23] == some [(7200, "IST"), (10800, "IDT"), (10800, "IDT"), (7200, "IST")] &&
  at_ "EST5EDT" [utc 2026 3 8 6 59 59, utc 2026 3 8 7, utc 2026 11 1 5 59 59, utc 2026 11 1 6] == some [(-18000, "EST"), (-14400, "EDT"), (-14400, "EDT"), (-18000, "EST")] &&
  at_ "EST5EDT" [utc 2026 7 1] == at_ "EST5EDT4;M3.2.0/2,M11.1.0/2" [utc 2026 7 1] &&
  -- A name has three bytes or more, whatever characters they are.
  ["A_B-3", "É.C-3", "<A+1>-3", "< ,>-3", "ABC-003", "ÉA-3", "É-3", "<É>-3"].map (fun rule => at_ rule [0]) == [some "A_B", some "É.C", some "A+1", none, some "ABC", some "ÉA", none, none].map (·.map fun name => [(10800, name)])

/-- spec 017 FR3 (the manual `tzset`, DESCRIPTION): what `TZ` names: a file, below the directory of the zones or by its whole path, and else a rule; and the machine's own zone, or universal time. -/
def zoneOfTheMachine : Bool :=
  let files (path : String) : Option (List Nat) :=
    [("/etc/localtime", honolulu), ("/usr/share/zoneinfo/Asia/Jerusalem", jerusalem), ("/usr/share/zoneinfo/../out", jerusalem), ("/own/file", jerusalem), ("/usr/share/zoneinfo/Bad-3", [0]), ("/usr/share/zoneinfo/Johnston", johnston)].lookup path
  let shows (tz : Option String) : Int × String := let type := onMachine files tz (utc 2040 7 1); (type.offset, type.name)
  shows none == (-36000, "HST") && shows (some "") == (0, "UTC") && ["Asia/Jerusalem", ":Asia/Jerusalem", "/own/file", ":/own/file", "/usr/share/zoneinfo/Asia/Jerusalem"].all (fun name => shows (some name) == (10800, "IDT")) &&
    ["../out", "/usr/share/zoneinfo/../out", "Nowhere", ":Nowhere", ":Bad-3", ":EST5", "EST"].all (fun name => shows (some name) == (0, "UTC")) && shows (some "Bad-3") == (10800, "Bad") && shows (some "EST5") == (-18000, "EST") &&
    shows (some "Johnston") == (0, "-00")

/-- spec 017 FR3 (RFC 9636 §3.3.2): the hours of a version before the third one, which have no sign and go to 24. -/
def hoursOfVersionTwo : Bool :=
  ["A12-1", "AAA-1BBB,J1/25,J2", "AAA-1BBB,J1/-1,J2", "AAA-1BBB,J1/+1,J2"].all (fun rule => (Rule.read false rule).isNone) && (Rule.read false "AAA-1BBB,J1/24,J2/0:30").isSome

/-- spec 017 FR3 (RFC 9636 §4): a name with other signs than letters and digits, `-` and `+` is shown as the offset. -/
def shownNames : Bool := [("CEST", 7200), ("-03", -10800), ("A B", -36000), ("É", 19800)].map (fun (name, offset) => ({ offset, isDaylight := false, name } : LocalType).shownName) == ["CEST", "-03", "-10", "+0530"]

#guard filesOfTheText
#guard leapTimes
#guard beforeTheTable
#guard brokenFiles
#guard rules
#guard rulesOfTheManual
#guard zoneOfTheMachine
#guard hoursOfVersionTwo
#guard shownNames

end Intl.Zones.Compiled
