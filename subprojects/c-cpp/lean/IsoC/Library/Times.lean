import IsoC.Library.Multibyte

/-!
# <time.h>

C23 7.29. A calendar time is a number of seconds since the beginning of 1970 in UTC, without the seconds that are put in now and then (C23 7.29.2.5p2/2, 7.29.2.6p3/1). What time it is comes from outside, and the local time from the profile (`Calendar`).
-/

namespace IsoC.Library.Times

open Calendar (Broken Zone)

/-! ## Broken-down times in a program -/

/-- The members of `struct tm` (C23 7.29.1p5). -/
def names : List String := ["tm_sec", "tm_min", "tm_hour", "tm_mday", "tm_mon", "tm_year", "tm_wday", "tm_yday", "tm_isdst"]

/-- Some members of a broken-down time. The others are 0 here, since nobody asks for them, and may have no value in the program. -/
def readBroken (pointer : Pointer) (only : List String := names) : Lib Broken := do
  let values ← names.mapM fun name => do
    if !only.contains name then return 0
    let .integer n ← loadMember pointer "tm" name | unsupported "7.29.1" 6
    return n
  match values with
  | [sec, min, hour, mday, mon, year, wday, yday, isdst] => return { sec, min, hour, mday, mon, year, wday, yday, isdst }
  | _ => unsupported "7.29.1" 6

/-- A broken-down time goes into an object. -/
def writeBroken (pointer : Pointer) (own : Broken) : Lib Unit := do
  for (name, n) in names.zip [own.sec, own.min, own.hour, own.mday, own.mon, own.year, own.wday, own.yday, own.isdst] do
    storeMember pointer "tm" name (.integer n)

/-! ## The clock -/

/-- How often somebody has asked for the time is the only thing that it depends on here. -/
def asked : Lib Nat := do
  let count := (← data).asked
  modifyData fun data => { data with asked := count + 1 }
  return count

/-- C23 7.29.2.1. Where nobody knows the processor time it is −1, and where the type can't say it, it is anything (C23 7.29.2.1p2, 7.29.2.1p3/2 to 7.29.2.1p3/4). -/
def clock : Lib Int := do
  let count ← asked
  let profile ← profile
  let type := profile.integers.clocks
  let some nanoseconds := (← data).processor none count | return -1
  let ticks := nanoseconds * profile.library.clocksPerSecond / 1000000000
  if profile.integers.represents type ticks then return ticks
  return profile.integers.least type + (← ask "7.29.2.1" 3 (2 ^ profile.integers.width type))

/-- C23 7.29.2.2, 7.29.2.2p2, 7.29.2.2p3 -/
def difftime (time1 time0 : Int) : Lib Floating.Number := do
  let (x, flags) := Floating.ofInteger (← profile).floating.double (← modeFor false) (time1 - time0)
  raise flags
  return x

/-- C23 7.29.2.5. A time that nobody knows, or that the type can't say, is −1 (C23 7.29.2.5p2/1, 7.29.2.5p3/1 to 7.29.2.5p3/3, 7.29.2.5p2/2). -/
def time (timer : Pointer) : Lib Int := do
  let count ← asked
  let integers := (← profile).integers
  let data ← data
  let seconds := ((data.clock count).map fun own => (own + data.passed).fdiv 1000000000).getD (-1)
  let seconds := if integers.represents integers.times seconds then seconds else -1
  if !(← isNull timer) then store timer (.integer integers.times) (.integer seconds)
  return seconds

/-- The value of TIME_THREAD_ACTIVE, which is another one for each thread, and the same one each time for the same thread (C23 7.29.1p3/4). -/
def threadBase : Lib Int := do
  let current := (← get).current
  match (← profile).library.timeBases.lookup "TIME_THREAD_ACTIVE" with
  | some (number, _) => return number + current
  | none => unsupported "7.29.1" 3

/-- The time base with a number, and its resolution. That for the time of a thread can only be used by this (C23 7.29.1p3/4). -/
def baseOf (base : Int) : Lib (Option (String × Nat)) := do
  let all := (← profile).library.timeBases
  let (current, count) := ((← get).current, (← get).threads.size)
  for (name, number, resolution) in all do
    if name = "TIME_THREAD_ACTIVE" then
      if number ≤ base && base < number + count then
        if base ≠ number + current then undefined "7.29.1" 3
        return some (name, resolution)
    else if (number : Int) = base then return some (name, resolution)
  return none

/-- C23 7.29.2.6, 7.29.2.6p2, 7.29.2.6p4, 7.29.2.6p3/1 -/
def timespec_get (ts : Pointer) (base : Int) : Lib Int := do
  let some (name, resolution) ← baseOf base | return 0
  let count ← asked
  let (data, current) := (← data, (← get).current)
  let time := match name with
    | "TIME_MONOTONIC" => (data.monotonic count).map (· + data.passed)
    | "TIME_ACTIVE" => data.processor none count
    | "TIME_THREAD_ACTIVE" => data.processor (some current) count
    | _ => (data.clock count).map (· + data.passed)
  let some time := time | return 0
  let time := time.fdiv resolution * resolution
  -- C23 7.29.2.6p3/3
  let time := if name = "TIME_MONOTONIC" then (data.latest.map (max time ·)).getD time else time
  let integers := (← profile).integers
  if !integers.represents integers.times (time.fdiv 1000000000) then return 0
  if name = "TIME_MONOTONIC" then modifyData fun data => { data with latest := some time }
  storeMember ts "timespec" "tv_sec" (.integer (time.fdiv 1000000000))
  storeMember ts "timespec" "tv_nsec" (.integer (time.fmod 1000000000))
  return base

/-- C23 7.29.2.7, 7.29.2.7p2/1, 7.29.2.7p2/2, 7.29.2.7p3 -/
def timespec_getres (ts : Pointer) (base : Int) : Lib Int := do
  let some (_, resolution) ← baseOf base | return 0
  if !(← isNull ts) then
    storeMember ts "timespec" "tv_sec" (.integer (resolution / 1000000000))
    storeMember ts "timespec" "tv_nsec" (.integer (resolution % 1000000000))
  return base

/-! ## Conversions -/

/-- The calendar time that a structure says, which is one of these, and what it says then. A time that has no value of its type, or whose year has none, is −1, and the structure stays as it is (C23 7.29.2.3p3/2, 7.29.2.4p3/2, 7.29.2.3p2/5,
7.29.2.4p2/3). -/
def timeFrom (timeptr : Pointer) (times : List Int) (brokenOf : Int → Broken) : Lib Int := do
  let integers := (← profile).integers
  let time := times.getD (← ask "7.29.2.3" 2 times.length) 0
  let new := brokenOf time
  if !integers.represents .int new.year || !integers.represents integers.times time then return -1
  writeBroken timeptr new
  return time

/-- The members that say which time it is. -/
def saying : List String := ["tm_sec", "tm_min", "tm_hour", "tm_mday", "tm_mon", "tm_year"]

/-- C23 7.29.2.3: by the local time. In the hour that is left out or comes twice when the clocks are changed nobody knows what it finds out (C23 7.29.2.3p2/4, 7.29.2.3p2/1, 7.29.2.3p3/1). -/
def mktime (timeptr : Pointer) : Lib Int := do
  let zone := (← profile).library.zone
  timeFrom timeptr (zone.timesOf (← readBroken timeptr ("tm_isdst" :: saying))) zone.brokenOf

/-- C23 7.29.2.4, 7.29.2.4p2/1, 7.29.2.4p3/1: by UTC, which has no Daylight Saving Time. -/
def timegm (timeptr : Pointer) : Lib Int := do timeFrom timeptr [Calendar.secondsOf (← readBroken timeptr saying)] Calendar.brokenOf

/-- C23 7.29.3.1p1/1, 7.29.3.4 and 7.29.3.5, 7.29.3.4p3, 7.29.3.4p2: a calendar time as a broken-down one in a zone. -/
def brokenIn (zone : Zone) (timer buf : Pointer) : Lib (Option Pointer) := do
  let integers := (← profile).integers
  let .integer seconds ← load timer (.integer integers.times) | unsupported "7.29.3.4" 2
  let own := zone.brokenOf seconds
  if !integers.represents .int own.year then fail "EOVERFLOW"; return none
  writeBroken buf own
  return some buf

/-- C23 K.3.8.3.4p4/1 -/
def gmtime_r : Pointer → Pointer → Lib (Option Pointer) := brokenIn {}
/-- C23 7.29.3.5p2, K.3.8.3.5p4/1 -/
def localtime_r (timer buf : Pointer) : Lib (Option Pointer) := do brokenIn (← profile).library.zone timer buf

/-- An object of ours for a broken-down time. There are one or two of them (C23 7.29.3.1p2/2), and each call writes over what the one before has left there (C23 7.29.3.1p2/4). -/
def ownBroken (name : String) : Lib Pointer := do
  -- C23 7.29.3.1p2/5
  alone "tm" "7.29.3.1" 2
  let types ← types
  let some number := types.tags.records.findIdx? fun own => own.tag = some "tm" && own.members.isSome | unsupported "7.29.3.1" 2
  let type : Ty := .record number
  let own ← match (← data).own[name]? with
    | some storage => inMemory (Memory.start storage)
    | none => ownObject name type (List.replicate (types.size type) (.value 0))
  -- C23 7.29.3.1p2/6
  untilEnd own "7.29.3.1" 2
  return own

/-- C23 7.29.3.1p2/1 -/
def gmtime (timer : Pointer) : Lib (Option Pointer) := do gmtime_r timer (← ownBroken "gmtime")
def localtime (timer : Pointer) : Lib (Option Pointer) := do localtime_r timer (← ownBroken (if (← profile).library.localHasOwn then "localtime" else "gmtime"))

/-- A number with two digits. -/
def two (n : Int) : String := (if 0 ≤ n && n < 10 then "0" else "") ++ toString n

/-- A time as `asctime` writes it (C23 7.29.3.2p3/1 to 7.29.3.2p3/4, K.3.8.3.2p4/1 to K.3.8.3.2p4/18); a year has four places at least. -/
def textOf (own : Broken) : String :=
  let names := Locale.english
  let day := ((names.days[own.wday.toNat]?).map (·.1)).getD ""
  let month := ((names.months[own.mon.toNat]?).map (·.1)).getD ""
  let year := toString (own.year + 1900)
  s!"{day} {month} {if own.mday < 10 then " " else ""}{own.mday} {two own.hour}:{two own.min}:{two own.sec} {"".pushn ' ' (4 - year.length)}{year}\n"

/-- C23 7.29.3.2. All members have to be in their ranges (C23 7.29.3.2p4/1, 7.29.3.2p4/2, 7.29.3.1p2/3, 7.29.3.2p5). -/
def asctime (timeptr : Pointer) : Lib Pointer := do
  alone "tm" "7.29.3.1" 2
  let own ← readBroken timeptr
  if !own.isNormal || own.year + 1900 < 1000 || 9999 < own.year + 1900 then undefined "7.29.3.2" 4
  let text := textOf own
  let result ← match (← data).own["asctime"]? with
    | some storage =>
      let own ← inMemory (Memory.start storage)
      writeCharacters own (bytesOfText text ++ [0])
      pure own
    | none => ownString "asctime" (bytesOfText text)
  untilEnd result "7.29.3.1" 2
  return result

/-- C23 7.29.3.3. Where there is no local time, `asctime` gets a null pointer (C23 7.29.3.3p3/1 to 7.29.3.3p3/3, 7.29.3.3p4). -/
def ctime (timer : Pointer) : Lib Pointer := do
  let some own ← localtime timer | undefined "7.1.4" 1
  asctime own

/-! ## Formats -/

/-- A part of a format: a character that is copied (C23 7.29.3.6p2/5), or a conversion specifier with its modifier (C23 7.29.3.6p2/4). -/
inductive Part where
  /-- C23 7.29.3.6p2/5 -/
  | copied (code : Nat)
  | specifier (modifier : Option Char) (letter : Char)
deriving Repr, Inhabited

/-- The parts of a format (C23 7.29.3.6p2/3); none where one is no conversion specifier of the text (C23 7.29.3.6p6). Which of them can have a modifier, C23 7.29.3.6p4/3 to 7.29.3.6p4/23, 7.29.3.6p2/4 say. -/
def partsOf : List Nat → Option (List Part)
  | [] => some []
  | 37 :: 69 :: c :: rest => if "cCxXyY".contains (Char.ofNat c) then (partsOf rest).map (.specifier (some 'E') (Char.ofNat c) :: ·) else none
  | 37 :: 79 :: c :: rest => if "bBdeHImMSuUVwWy".contains (Char.ofNat c) then (partsOf rest).map (.specifier (some 'O') (Char.ofNat c) :: ·) else none
  | 37 :: c :: rest => if "aAbBcCdDeFgGhHIjmMnprRStTuUVwWxXyYzZ%".contains (Char.ofNat c) then (partsOf rest).map (.specifier none (Char.ofNat c) :: ·) else none
  | [37] => none
  | c :: rest => (partsOf rest).map (.copied c :: ·)

/-- The parts of a format that we wrote. -/
def partsOfText (format : String) : List Part := (partsOf (format.toList.map Char.toNat)).getD []

/-- The members that say what a conversion specifier is replaced by. What needs all of them in another locale is a format in the one named `"C"`, and needs what is in that (C23 7.29.3.6p7/6, 7.29.3.6p7/9, 7.29.3.6p7/10, 7.29.3.6p3/5,
7.29.3.6p3/7, 7.29.3.6p3/9, 7.29.3.6p3/11, 7.29.3.6p3/13, 7.29.3.6p3/15, 7.29.3.6p3/17, 7.29.3.6p3/19, 7.29.3.6p3/21, 7.29.3.6p3/23, 7.29.3.6p3/25, 7.29.3.6p3/27, 7.29.3.6p3/29, 7.29.3.6p3/31, 7.29.3.6p3/33, 7.29.3.6p3/35, 7.29.3.6p3/37,
7.29.3.6p3/39, 7.29.3.6p3/42, 7.29.3.6p3/44, 7.29.3.6p3/46, 7.29.3.6p3/48, 7.29.3.6p3/51, 7.29.3.6p3/53, 7.29.3.6p3/55, 7.29.3.6p3/57, 7.29.3.6p3/59, 7.29.3.6p3/61, 7.29.3.6p3/63, 7.29.3.6p3/65, 7.29.3.6p3/67, 7.29.3.6p3/69, 7.29.3.6p3/71,
7.29.3.6p3/73). -/
def membersOf (locale : Locale) (modifier : Option Char) (letter : Char) : List String :=
  let simple (letter : Char) : List String :=
    match letter with
    | 'a' | 'A' | 'u' | 'w' => ["tm_wday"]
    | 'b' | 'B' | 'h' | 'm' => ["tm_mon"]
    | 'C' | 'y' | 'Y' => ["tm_year"]
    | 'd' | 'e' => ["tm_mday"]
    | 'D' | 'F' => ["tm_year", "tm_mon", "tm_mday"]
    | 'g' | 'G' | 'U' | 'V' | 'W' => ["tm_year", "tm_wday", "tm_yday"]
    | 'H' | 'I' | 'p' => ["tm_hour"]
    | 'j' => ["tm_yday"]
    | 'M' => ["tm_min"]
    | 'r' | 'T' => ["tm_hour", "tm_min", "tm_sec"]
    | 'R' => ["tm_hour", "tm_min"]
    | 'S' => ["tm_sec"]
    | 'z' | 'Z' => ["tm_isdst"]
    | _ => []
  let inFormat (format : String) : List String := (partsOfText format).flatMap fun part => match part with | .specifier _ letter => simple letter | _ => []
  if !"cxX".contains letter then (if modifier = some 'E' && locale.name ≠ "C" then names else simple letter)
  else if locale.name ≠ "C" then names
  else inFormat (match letter with | 'c' => locale.time.both | 'x' => locale.time.date | _ => locale.time.time)

/-- The days from a Monday to a day of the week, from 0 on. -/
def sinceMonday (wday : Int) : Int := (wday + 6).fmod 7

/-- The week of a day and the year that this belongs to (C23 7.29.3.6p5/1 to 7.29.3.6p5/5). -/
def isoWeek (year wday yday : Int) : Int × Int :=
  let length (year : Int) : Int := if Calendar.isLeap year then 366 else 365
  -- The Thursday of its week says the year.
  let thursday := yday - sinceMonday wday + 3
  if thursday < 0 then (year - 1, (thursday + length (year - 1)) / 7 + 1)
  else if length year ≤ thursday then (year + 1, (thursday - length year) / 7 + 1)
  else (year, thursday / 7 + 1)

/-- What a conversion specifier is replaced by (C23 7.29.3.6p3/4, 7.29.3.6p3/6, 7.29.3.6p3/8, 7.29.3.6p3/10, 7.29.3.6p3/12, 7.29.3.6p3/14, 7.29.3.6p3/16, 7.29.3.6p3/18, 7.29.3.6p3/20, 7.29.3.6p3/22, 7.29.3.6p3/24, 7.29.3.6p3/26,
7.29.3.6p3/28, 7.29.3.6p3/30, 7.29.3.6p3/32, 7.29.3.6p3/34, 7.29.3.6p3/36, 7.29.3.6p3/38, 7.29.3.6p3/40, 7.29.3.6p3/41, 7.29.3.6p3/43, 7.29.3.6p3/45, 7.29.3.6p3/47, 7.29.3.6p3/49, 7.29.3.6p3/50, 7.29.3.6p3/52, 7.29.3.6p3/54, 7.29.3.6p3/56,
7.29.3.6p3/58, 7.29.3.6p3/60, 7.29.3.6p3/62, 7.29.3.6p3/64, 7.29.3.6p3/66, 7.29.3.6p3/68, 7.29.3.6p3/72, 7.29.3.6p3/74). With a modifier it is another form, where the locale has one (C23 7.29.3.6p4/1, 7.29.3.6p4/2). -/
def replaced (names : TimeNames) (zone : Zone) (own : Broken) : (fuel : Nat) → (modifier : Option Char) → (letter : Char) → String
  | 0, _, _ => ""
  | fuel + 1, modifier, letter =>
    let again (format : String) : String := String.join ((partsOfText format).map fun part => match part with
      | .copied c => String.singleton (Char.ofNat c)
      | .specifier modifier letter => replaced names zone own fuel modifier letter)
    let year := own.year + 1900
    let pad (width : Nat) (fill : Char) (n : Int) : String := let text := toString n; "".pushn fill (width - text.length) ++ text
    let name (all : List (String × String)) (n : Int) : String × String := (if n < 0 then none else all[n.toNat]?).getD ("?", "?")
    let lastTwo (year : Int) : String := two (year.natAbs % 100)
    let week := isoWeek year own.wday own.yday
    match modifier.bind fun modifier => names.alternative modifier letter own with
    | some text => text
    | none => match letter with
      | 'a' => (name names.days own.wday).1
      | 'A' => (name names.days own.wday).2
      | 'b' | 'h' => (name names.months own.mon).1
      | 'B' => (name names.months own.mon).2
      | 'c' => again names.both
      | 'C' => pad 2 '0' (year.tdiv 100)
      | 'd' => two own.mday
      | 'D' => again "%m/%d/%y"
      | 'e' => pad 2 ' ' own.mday
      | 'F' => again "%Y-%m-%d"
      | 'g' => lastTwo week.1
      | 'G' => toString week.1
      | 'H' => two own.hour
      | 'I' => two (if own.hour % 12 = 0 then 12 else own.hour % 12)
      | 'j' => pad 3 '0' (own.yday + 1)
      | 'm' => two (own.mon + 1)
      | 'M' => two own.min
      | 'n' => "\n"
      | 'p' => if own.hour < 12 then names.morning else names.afternoon
      | 'r' => again names.twelve
      | 'R' => again "%H:%M"
      | 'S' => two own.sec
      | 't' => "\t"
      | 'T' => again "%H:%M:%S"
      | 'u' => toString (sinceMonday own.wday + 1)
      | 'U' => two ((own.yday + 7 - own.wday).fdiv 7)
      | 'V' => two week.2
      | 'w' => toString own.wday
      | 'W' => two ((own.yday + 7 - sinceMonday own.wday).fdiv 7)
      | 'x' => again names.date
      | 'X' => again names.time
      | 'y' => lastTwo year
      | 'Y' => toString year
      -- Where the member says that nobody knows it, no time zone is determinable (C23 7.29.1p6/4).
      | 'z' => if own.isdst < 0 then "" else Calendar.offsetText (zone.during (0 < own.isdst)).1
      | 'Z' => if own.isdst < 0 then "" else (zone.during (0 < own.isdst)).2
      | _ => "%"

/-- A piece of the result: a character that is copied, a text, or so many characters that nobody knows, because a member was outside of its range (C23 7.29.3.6p3/3). -/
inductive Piece where
  | code (own : Nat)
  | text (own : String)
  | unknown (count : Nat)
deriving Repr, Inhabited

/-- The result for a format, for which only those members are looked at that its specifiers name (C23 7.29.3.6p3/1, 7.29.3.6p3/2). -/
def formatted (format : List Nat) (timeptr : Pointer) : Lib (List Piece) := do
  let locale ← localeOf .time
  let zone := (← profile).library.zone
  let some parts := partsOf format | undefined "7.29.3.6" 6
  let own ← readBroken timeptr (parts.flatMap fun part => match part with | .specifier modifier letter => membersOf locale modifier letter | _ => [])
  return parts.map fun part => match part with
    | .copied c => .code c
    | .specifier modifier letter =>
      let text := replaced locale.time zone own 8 modifier letter
      if own.isNormalIn (membersOf locale modifier letter) then .text text else .unknown text.length

/-- C23 7.29.3.6, 7.29.3.6p8/1, 7.29.3.6p2/1, 7.29.3.6p2/2, 7.29.3.6p2/6, 7.29.3.6p2/7 -/
def strftime (s : Pointer) (maxsize : Nat) (format timeptr : Pointer) : Lib Nat := do
  let text ← stringAt format
  if (decodeAll (← localeOf .ctype) text).isNone then undefined "7.29.3.6" 2
  let result : List (Option UInt8) := (← formatted (text.map (·.toNat)) timeptr).flatMap fun piece => match piece with
    | .code c => [some (UInt8.ofNat c)]
    | .text own => (bytesOfText own).map some
    | .unknown count => List.replicate count none
  -- C23 7.29.3.6p8/2
  if maxsize < result.length + 1 then
    writeArray s (List.replicate maxsize .indeterminate)
    return 0
  if overlap s format (result.length + 1) (text.length + 1) then undefined "7.29.3.6" 2
  -- C23 7.29.3.6p3/3
  let bytes ← result.mapM fun c => match c with | some c => pure c | none => UInt8.ofNat <$> ask "7.29.3.6" 3 256
  writeCharacters s (bytes ++ [0])
  return result.length

/-- C23 7.31.5.1, 7.31.5.1p2/2 to 7.31.5.1p2/5, 7.31.5.1p3/1 -/
def wcsftime (s : Pointer) (maxsize : Nat) (format timeptr : Pointer) : Lib Nat := do
  let text := (← wideStringAt format).map codeOf
  let locale ← localeOf .ctype
  -- C23 7.31.1p6/2
  if text.any fun c => 128 ≤ c && (locale.encode c).isNone then
    if (← ask "7.31.1" 6 2) = 1 then fail "EILSEQ"; return 0
  let result : List (Option Nat) := (← formatted text timeptr).flatMap fun piece => match piece with
    | .code c => [some c]
    | .text own => own.toList.map fun c => some c.toNat
    | .unknown count => List.replicate count none
  let size := (← types).size (← wideType)
  -- C23 7.31.5.1p3/2
  if maxsize < result.length + 1 then
    writeArray s (List.replicate (maxsize * size) .indeterminate)
    return 0
  -- C23 7.31.1p7
  if overlap s format ((result.length + 1) * size) ((text.length + 1) * size) then undefined "7.31.1" 7
  for (c, place) in (result ++ [some 0]).zipIdx do
    let here ← inMemory (Memory.move s (place * size))
    match c with
    | some c => store here (← wideType) (.integer c)
    -- As for `strftime` (C23 7.31.5.1p2/1).
    | none => store here (← wideType) (.integer (← ask "7.31.5.1" 2 128))
  return result.length

/-- The functions of <time.h> by their names (C23 7.29). -/
def entries : List Entry :=
  [entry "clock" clock, entry "difftime" difftime, entry "mktime" mktime, entry "timegm" timegm, entry "time" time, entry "timespec_get" timespec_get, entry "timespec_getres" timespec_getres, entry "asctime" asctime,
    entry "ctime" ctime, entry "gmtime" gmtime, entry "gmtime_r" gmtime_r, entry "localtime" localtime, entry "localtime_r" localtime_r, entry "strftime" strftime, entry "wcsftime" wcsftime, entry "__iso_thread_base" threadBase]

end IsoC.Library.Times
