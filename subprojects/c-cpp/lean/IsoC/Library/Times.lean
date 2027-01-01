import IsoC.Library.Multibyte

/-!
# <time.h>

C23 7.29. A calendar time is a number of seconds since the beginning of 1970 in UTC, without the seconds that are put in now and then, and the local time is UTC (C23 7.29.1p1/4). What time it is comes from outside.
-/

namespace IsoC.Library.Times

/-! ## The calendar -/

/-- Days from the first day of 1970 to the first one of March of a year, by the Gregorian rule for leap years (C23 7.29.1p1/2). -/
def daysToMarch (year : Int) : Int := 365 * year + year.fdiv 4 - year.fdiv 100 + year.fdiv 400 - 719468

/-- Days since the beginning of 1970 for a year, a month from 0 on, which can be any number, and a day. -/
def daysOf (year month day : Int) : Int :=
  let year := year + month.fdiv 12
  let month := month.fmod 12
  -- Counted from March on, so that the day that is put in is the last one of its year.
  let (year, month) := if month < 2 then (year - 1, month + 10) else (year, month - 2)
  daysToMarch year + (153 * month + 2) / 5 + day - 1

def isLeap (year : Int) : Bool := year.fmod 4 = 0 && (year.fmod 100 ≠ 0 || year.fmod 400 = 0)

/-- The year, the month from 0 on and the day of a number of days since the beginning of 1970. -/
def dateOf (days : Int) : Int × Int × Int :=
  let days := days + 719468
  let (era, rest) := (days.fdiv 146097, days.fmod 146097)
  let year := (rest - rest / 1460 + rest / 36524 - rest / 146096) / 365
  let inYear := rest - (365 * year + year / 4 - year / 100)
  let month := (5 * inYear + 2) / 153
  let day := inYear - (153 * month + 2) / 5 + 1
  let (month, more) := if month < 10 then (month + 2, 0) else (month - 10, 1)
  (year + era * 400 + more, month, day)

/-- A broken-down time (C23 7.29.1p6). -/
structure Broken where
  sec : Int
  min : Int
  hour : Int
  mday : Int
  mon : Int
  year : Int
  wday : Int
  yday : Int
  isdst : Int
deriving DecidableEq, Repr, Inhabited

/-- C23 7.29.3.4p2 -/
def brokenOf (time : Int) : Broken :=
  let (days, rest) := (time.fdiv 86400, time.fmod 86400)
  let (year, month, day) := dateOf days
  { sec := rest % 60, min := rest / 60 % 60, hour := rest / 3600, mday := day, mon := month, year := year - 1900, wday := (days + 4).fmod 7, yday := days - daysOf year 0 1, isdst := 0 }

/-- The seconds of a broken-down time whose members can have any values (C23 7.29.2.3p2/2). -/
def secondsOf (own : Broken) : Int := daysOf (own.year + 1900) own.mon own.mday * 86400 + own.hour * 3600 + own.min * 60 + own.sec

def names : List String := ["tm_sec", "tm_min", "tm_hour", "tm_mday", "tm_mon", "tm_year", "tm_wday", "tm_yday", "tm_isdst"]

def readBroken (pointer : Pointer) (without : List String := []) : Lib Broken := do
  let values ← names.mapM fun name => do
    if without.contains name then return 0
    let .integer n ← loadMember pointer "tm" name | unsupported "7.29.1" 6
    return n
  match values with
  | [sec, min, hour, mday, mon, year, wday, yday, isdst] => return { sec, min, hour, mday, mon, year, wday, yday, isdst }
  | _ => unsupported "7.29.1" 6

def writeBroken (pointer : Pointer) (own : Broken) : Lib Unit := do
  for (name, n) in names.zip [own.sec, own.min, own.hour, own.mday, own.mon, own.year, own.wday, own.yday, own.isdst] do
    storeMember pointer "tm" name (.integer n)

def fitsInt (n : Int) : Bool := -(2 ^ 31) ≤ n && n < 2 ^ 31

/-! ## The clock -/

/-- How often somebody has asked for the time is the only thing that it depends on here. -/
def asked : Lib Nat := do
  let count := (← data).asked
  modifyData fun data => { data with asked := count + 1 }
  return count

/-- C23 7.29.2.1 -/
def clock : Lib Int := do
  let count ← asked
  return ((← data).processor count * (← profile).library.clocksPerSecond) / 1000000000

/-- C23 7.29.2.2 -/
def difftime (time1 time0 : Int) : Lib Floating.Number := do
  let (x, flags) := Floating.ofInteger (← profile).floating.double (← modeFor false) (time1 - time0)
  raise flags
  return x

/-- C23 7.29.2.5 -/
def time (timer : Pointer) : Lib Int := do
  let count ← asked
  let seconds := ((← data).clock count + (← data).passed) / 1000000000
  if !(← isNull timer) then store timer (.integer .long) (.integer seconds)
  return seconds

/-- C23 7.29.2.6 -/
def timespec_get (ts : Pointer) (base : Int) : Lib Int := do
  let some (name, _, _) := (← profile).library.timeBases.find? fun (_, number, _) => (number : Int) = base | return 0
  let count ← asked
  let data ← data
  let nanoseconds := if name = "TIME_ACTIVE" || name = "TIME_THREAD_ACTIVE" then data.processor count else data.clock count + data.passed
  storeMember ts "timespec" "tv_sec" (.integer (nanoseconds.fdiv 1000000000))
  storeMember ts "timespec" "tv_nsec" (.integer (nanoseconds.fmod 1000000000))
  return base

/-- C23 7.29.2.7 -/
def timespec_getres (ts : Pointer) (base : Int) : Lib Int := do
  let some (_, _, resolution) := (← profile).library.timeBases.find? fun (_, number, _) => (number : Int) = base | return 0
  if !(← isNull ts) then
    storeMember ts "timespec" "tv_sec" (.integer 0)
    storeMember ts "timespec" "tv_nsec" (.integer resolution)
  return base

/-! ## Conversions -/

/-- C23 7.29.2.3 and 7.29.2.4, which are the same where the local time is UTC. -/
def mktime (timeptr : Pointer) : Lib Int := do
  let own ← readBroken timeptr ["tm_wday", "tm_yday"]
  let seconds := secondsOf own
  let new := brokenOf seconds
  -- C23 7.29.2.3p3/2, 7.29.2.4p3/2
  if !fitsInt new.year || seconds < -(2 ^ 63) || 2 ^ 63 ≤ seconds then return -1
  writeBroken timeptr new
  return seconds

/-- An object of ours for a broken-down time (C23 7.29.3.1p2/2). -/
def ownBroken : Lib Pointer := do
  alone "tm" "7.29.3.1" 2
  let types ← types
  let some number := types.tags.records.findIdx? fun own => own.tag = some "tm" && own.members.isSome | unsupported "7.29.3.1" 2
  let type : Ty := .record number
  match (← data).own["tm"]? with
  | some storage => inMemory (Memory.start storage)
  | none => ownObject "tm" type (List.replicate (types.size type) (.value 0))

/-- C23 7.29.3.4 and 7.29.3.5 -/
def gmtime_r (timer buf : Pointer) : Lib (Option Pointer) := do
  let .integer seconds ← load timer (.integer .long) | unsupported "7.29.3.4" 2
  let own := brokenOf seconds
  if !fitsInt own.year then fail "EOVERFLOW"; return none
  writeBroken buf own
  return some buf

def gmtime (timer : Pointer) : Lib (Option Pointer) := do gmtime_r timer (← ownBroken)

def two (n : Int) : String := (if 0 ≤ n && n < 10 then "0" else "") ++ toString n

/-- A time as `asctime` writes it (C23 7.29.3.2p2, K.3.8.3.2p4); a year has four places at least. -/
def textOf (own : Broken) : String :=
  let names := Locale.english
  let day := ((names.days[own.wday.toNat]?).map (·.1)).getD ""
  let month := ((names.months[own.mon.toNat]?).map (·.1)).getD ""
  let year := toString (own.year + 1900)
  s!"{day} {month} {if own.mday < 10 then " " else ""}{own.mday} {two own.hour}:{two own.min}:{two own.sec} {"".pushn ' ' (4 - year.length)}{year}\n"

/-- C23 7.29.3.2, which is undefined where its algorithm would go wrong (C23 7.29.3.2p4). -/
def asctime (timeptr : Pointer) : Lib Pointer := do
  alone "tm" "7.29.3.1" 2
  let own ← readBroken timeptr
  let inRange (n low high : Int) : Bool := low ≤ n && n ≤ high
  if !(inRange own.sec 0 60 && inRange own.min 0 59 && inRange own.hour 0 23 && inRange own.mday 1 31 && inRange own.mon 0 11 && inRange own.wday 0 6 && inRange own.yday 0 365) then undefined "7.29.3.2" 4
  if !inRange (own.year + 1900) 1000 9999 then undefined "7.29.3.2" 4
  let text := textOf own
  match (← data).own["asctime"]? with
  | some storage =>
    let own ← inMemory (Memory.start storage)
    writeCharacters own (bytesOfText text ++ [0])
    return own
  | none => ownString "asctime" (bytesOfText text)

/-- C23 7.29.3.3 -/
def ctime (timer : Pointer) : Lib (Option Pointer) := do
  match ← gmtime timer with
  | some own => return some (← asctime own)
  | none => return none

/-! ## Formats -/

/-- The days from a Monday to a day of the week, from 0 on. -/
def sinceMonday (wday : Int) : Int := (wday + 6).fmod 7

/-- The week of a day and the year that this belongs to (C23 7.29.3.6p5). -/
def isoWeek (year wday yday : Int) : Int × Int :=
  let length (year : Int) : Int := if isLeap year then 366 else 365
  -- The Thursday of its week says the year.
  let thursday := yday - sinceMonday wday + 3
  if thursday < 0 then (year - 1, (thursday + length (year - 1)) / 7 + 1)
  else if length year ≤ thursday then (year + 1, (thursday - length year) / 7 + 1)
  else (year, thursday / 7 + 1)

/-- A piece of the result: characters, or so many that nobody knows, because a member was outside of its range (C23 7.29.3.6p3/3). -/
inductive Piece where
  | text (own : String)
  | unknown (count : Nat)
deriving Repr, Inhabited

/-- What a conversion specifier is replaced by (C23 7.29.3.6p3 to 7.29.3.6p7). In each locale here the modifiers `E` and `O` have no other form to ask for. -/
def piecesOf (locale : Locale) (zone : String) (own : Broken) : (fuel : Nat) → (format : List Nat) → Option (List Piece)
  | 0, _ => none
  | _, [] => some []
  | fuel + 1, 37 :: rest => do
    let (modifier, rest) := match rest with
      | 69 :: rest => (some 'E', rest)
      | 79 :: rest => (some 'O', rest)
      | rest => (none, rest)
    let letter :: rest := rest | none
    let letter := Char.ofNat letter
    -- C23 7.29.3.6p4, 7.29.3.6p6
    match modifier with
    | some 'E' => guard ("cCxXyY".contains letter)
    | some _ => guard ("bBdeHImMSuUVwWy".contains letter)
    | none => pure ()
    let among (low high n : Int) (text : String) : List Piece := [if low ≤ n && n ≤ high then .text text else .unknown text.length]
    let year := own.year + 1900
    let pad (width : Nat) (fill : Char) (n : Int) : String := let text := toString n; "".pushn fill (width - text.length) ++ text
    let known := 0 ≤ own.wday && own.wday ≤ 6 && 0 ≤ own.yday && own.yday ≤ 365
    let week (text : String) : List Piece := [if known then .text text else .unknown text.length]
    let again (format : String) : Option (List Piece) := piecesOf locale zone own fuel (format.toList.map Char.toNat)
    let name (all : List (String × String)) (n : Int) (isShort : Bool) : List Piece :=
      match if n < 0 then none else all[n.toNat]? with
      | some (short, whole) => [.text (if isShort then short else whole)]
      | none => [.unknown 1]
    let front : List Piece ← match letter with
      | 'a' => name locale.time.days own.wday true
      | 'A' => name locale.time.days own.wday false
      | 'b' | 'h' => name locale.time.months own.mon true
      | 'B' => name locale.time.months own.mon false
      | 'c' => again locale.time.both
      | 'C' => pure [.text (pad 2 '0' (year.fdiv 100))]
      | 'd' => among 1 31 own.mday (two own.mday)
      | 'D' => again "%m/%d/%y"
      | 'e' => among 1 31 own.mday (pad 2 ' ' own.mday)
      | 'F' => again "%Y-%m-%d"
      | 'g' => week (two ((isoWeek year own.wday own.yday).1.fmod 100))
      | 'G' => week (toString (isoWeek year own.wday own.yday).1)
      | 'H' => among 0 23 own.hour (two own.hour)
      | 'I' => among 0 23 own.hour (two (if own.hour % 12 = 0 then 12 else own.hour % 12))
      | 'j' => among 0 365 own.yday (pad 3 '0' (own.yday + 1))
      | 'm' => among 0 11 own.mon (two (own.mon + 1))
      | 'M' => among 0 59 own.min (two own.min)
      | 'n' => pure [.text "\n"]
      | 'p' => among 0 23 own.hour (if own.hour < 12 then locale.time.morning else locale.time.afternoon)
      | 'r' => again locale.time.twelve
      | 'R' => again "%H:%M"
      | 'S' => among 0 60 own.sec (two own.sec)
      | 't' => pure [.text "\t"]
      | 'T' => again "%H:%M:%S"
      | 'u' => among 0 6 own.wday (toString (sinceMonday own.wday + 1))
      | 'U' => week (two ((own.yday + 7 - own.wday) / 7))
      | 'V' => week (two (isoWeek year own.wday own.yday).2)
      | 'w' => among 0 6 own.wday (toString own.wday)
      | 'W' => week (two ((own.yday + 7 - sinceMonday own.wday) / 7))
      | 'x' => again locale.time.date
      | 'X' => again locale.time.time
      | 'y' => pure [.text (two (year.fmod 100))]
      | 'Y' => pure [.text (toString year)]
      | 'z' => pure [.text (if own.isdst < 0 then "" else "+0000")]
      | 'Z' => pure [.text (if own.isdst < 0 then "" else zone)]
      | '%' => pure [.text "%"]
      | _ => none
    return front ++ (← piecesOf locale zone own fuel rest)
  | fuel + 1, c :: rest => do
    let more ← piecesOf locale zone own fuel rest
    return .text (String.singleton (Char.ofNat c)) :: more

/-- The result for a format, as characters that are known or not. -/
def formatted (format : List Nat) (timeptr : Pointer) : Lib (List (Option Nat)) := do
  let own ← readBroken timeptr
  let some pieces := piecesOf (← localeOf .time) (← profile).library.zone own (format.length + 20) format | undefined "7.29.3.6" 6
  return pieces.flatMap fun piece => match piece with
    | .text text => text.toList.map fun c => some c.toNat
    | .unknown count => List.replicate count none

/-- C23 7.29.3.6 -/
def strftime (s : Pointer) (maxsize : Nat) (format timeptr : Pointer) : Lib Nat := do
  let text ← stringAt format
  -- Other bytes than those of a specifier are copied as they are.
  let result ← formatted (text.map (·.toNat)) timeptr
  if maxsize < result.length + 1 then
    writeArray s (List.replicate maxsize .indeterminate)
    return 0
  if overlap s format (result.length + 1) (text.length + 1) then undefined "7.29.3.6" 2
  writeArray s (result.map (fun c => match c with | some c => .value (UInt8.ofNat c) | none => .indeterminate) ++ [.value 0])
  return result.length

/-- C23 7.31.5.1 -/
def wcsftime (s : Pointer) (maxsize : Nat) (format timeptr : Pointer) : Lib Nat := do
  let result ← formatted ((← wideStringAt format).map codeOf) timeptr
  let size := (← types).size (← wideType)
  if maxsize < result.length + 1 then
    writeArray s (List.replicate (maxsize * size) .indeterminate)
    return 0
  for (c, place) in (result ++ [some 0]).zipIdx do
    let here ← inMemory (Memory.move s (place * size))
    match c with
    | some c => store here (← wideType) (.integer c)
    | none => writeArray here (List.replicate size .indeterminate)
  return result.length

def entries : List Entry :=
  [entry "clock" clock, entry "difftime" difftime, entry "mktime" mktime, entry "timegm" mktime, entry "time" time, entry "timespec_get" timespec_get, entry "timespec_getres" timespec_getres, entry "asctime" asctime,
    entry "ctime" ctime, entry "gmtime" gmtime, entry "gmtime_r" gmtime_r, entry "localtime" gmtime, entry "localtime_r" gmtime_r, entry "strftime" strftime, entry "wcsftime" wcsftime]

end IsoC.Library.Times
