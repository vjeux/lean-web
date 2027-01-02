import Std.Data.HashMap
import Intl.Text

/-!
# The source files of the time zone database

The lines of the IANA Time Zone Database (`Rule`, `Zone` and `Link`) as Lean values, as the manual of its compiler `zic` describes them (section FILES). What they say of an instant is for
`Intl.Zones.Transitions`.
-/

namespace Intl.Zones

/-- The files of a version, each as its lines without remarks. -/
structure Source where
  version : String
  /-- The regions, `etcetera`, `factory` and `backward`. -/
  main : List String
  backzone : String
  zoneTab : String

/-! ## Fields and keywords -/

/-- What stands between fields: space, form feed, carriage return, newline, tab and vertical tab. [zic(8): FILES/7] -/
def isSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c'

/-- The fields of a line that has quotation marks, from the characters that are left: `field` is the one that has begun, its last character first. White space and `#` in quotation marks are of the field.
Marks that nothing closes make a line that nobody can read. -/
def quotedFields : (cs : List Char) → (field : Option (List Char)) → (isQuoted : Bool) → Option (List String)
  | [], field, isQuoted => if isQuoted then none else some (field.map fun cs => String.ofList cs.reverse).toList
  | c :: cs, field, isQuoted =>
    -- [zic(8): FILES/10]
    if c == '"' then quotedFields cs (some (field.getD [])) (!isQuoted)
    -- [zic(8): FILES/10]
    else if isQuoted then quotedFields cs (some (c :: field.getD [])) true
    -- [zic(8): FILES/9]
    else if c == '#' then some (field.map fun cs => String.ofList cs.reverse).toList
    else if isSpace c then (quotedFields cs none false).map ((field.map fun cs => String.ofList cs.reverse).toList ++ ·)
    else quotedFields cs (some (c :: field.getD [])) false

/-- The fields of a line, without a remark; `none` when a quotation mark is alone. -/
def fields? (line : String) : Option (List String) :=
  if line.toList.contains '"' then quotedFields line.toList none false
  -- [zic(8): FILES/5, 6, 8, 9]
  else some ((((line.splitOn "#").headD "").splitToList isSpace).filter (· != ""))

def fields (line : String) : List String := (fields? line).getD []

/-- Which word of a table a field is. A beginning of a word does for it where no other has the same, and case has no meaning: `Ja` is January, and `j` is nothing, nor is a field without letters. -/
def keyword (table : List String) (word : String) : Option Nat :=
  -- [zic(8): FILES/13]
  let word := word.toLower
  if word == "" then none
  -- [zic(8): FILES/16]
  else match table.idxOf? word with
  | some i => some i
  -- [zic(8): FILES/16]
  | none => match table.zipIdx.filter fun (own, _) => own.startsWith word with
    -- [zic(8): FILES/16]
    | [(_, i)] => some i
    -- [zic(8): FILES/16]
    | _ => none

/-- [zic(8): FILES/15] -/
def weekdays : List String := ["sunday", "monday", "tuesday", "wednesday", "thursday", "friday", "saturday"]
def months : List String :=
  -- [zic(8): FILES/15]
  ["january", "february", "march", "april", "may", "june", "july", "august", "september", "october", "november", "december"]

/-! ## Times and days -/

/-- Whose clock a time of a line is on. -/
inductive Clock where
  /-- What clocks show: with daylight saving time. -/
  | wall
  | standard
  | universal
deriving DecidableEq, Repr, Inhabited

/-- A time of a day in seconds, on some clock. -/
structure Time where
  seconds : Int
  clock : Clock
deriving DecidableEq, Repr, Inhabited

/-- A year, which can have a sign in front. -/
def readYear (s : String) : Option Int := match s.toList with
  | '-' :: digits => (readNumber (String.ofList digits)).map fun n => -(Int.ofNat n)
  | '+' :: digits => (readNumber (String.ofList digits)).map Int.ofNat
  | _ => (readNumber s).map Int.ofNat

/-- Seconds with a fraction, `45.50`, to the nearest second, and to the even one in the middle between two. -/
def readSeconds (s : String) : Option Nat :=
  match s.splitOn "." with
  | [whole] => readNumber whole
  | [whole, fraction] => do
    let (n, part, unit) := (← readNumber whole, ← readNumber fraction, 10 ^ fraction.length)
    -- [zic(8): FILES/43, 44]
    some (if unit < 2 * part || (2 * part == unit && n % 2 == 1) then n + 1 else n)
  | _ => none

/-- An amount of time such as `2`, `-1:30` or `0:29:45.50`, in seconds; `-` is none. Hours can be more than 24, and minutes and seconds go up to 59, or 60 for a second. -/
def readAmount (s : String) : Option Int :=
  -- [zic(8): FILES/42]
  if s == "-" then some 0
  else
    let isNegative := s.startsWith "-"
    let seconds := match (if isNegative then (s.drop 1).toString else s).splitOn ":" with
      -- [zic(8): FILES/42]
      | [h] => (readNumber h).map (· * 3600)
      -- [zic(8): FILES/42]
      | [h, m] => do let m ← readNumber m; if m < 60 then some ((← readNumber h) * 3600 + m * 60) else none
      -- [zic(8): FILES/42]
      | [h, m, s] => do let (m, s) := (← readNumber m, ← readSeconds s); if m < 60 && s ≤ 60 then some ((← readNumber h) * 3600 + m * 60 + s) else none
      | _ => none
    -- [zic(8): FILES/42, 51]
    seconds.map fun n => if isNegative then -(Int.ofNat n) else Int.ofNat n

/-- An AT field: a time with the letter of its clock, such as `2:00s`. Without one it is what clocks show. [zic(8): FILES/40] -/
def readTime (s : String) : Option Time :=
  let (amount, clock) := match s.toList.getLast?.map Char.toLower with
    -- [zic(8): FILES/45]
    | some 'w' => ((s.dropEnd 1).toString, Clock.wall)
    -- [zic(8): FILES/45]
    | some 's' => ((s.dropEnd 1).toString, .standard)
    -- [zic(8): FILES/45]
    | some 'u' | some 'g' | some 'z' => ((s.dropEnd 1).toString, .universal)
    -- [zic(8): FILES/45]
    | _ => (s, .wall)
  (readAmount amount).map fun seconds => { seconds, clock }

/-- A SAVE field: how far the clocks are ahead of standard time, and whether that is daylight saving time. A letter `s` or `d` says it, and without one it is whenever the amount is not 0. -/
def readSave (s : String) : Option (Int × Bool) :=
  match s.toList.getLast? with
  -- [zic(8): FILES/49]
  | some 's' => (readAmount (s.dropEnd 1).toString).map (·, false)
  -- [zic(8): FILES/49]
  | some 'd' => (readAmount (s.dropEnd 1).toString).map (·, true)
  -- [zic(8): FILES/49, 50]
  | _ => (readAmount s).map fun seconds => (seconds, seconds != 0)

/-- Which day of a month: a number, the last Sunday, the first Sunday on or after a day, or the last one on or before it. -/
inductive Day where
  | number (n : Nat)
  | last (weekday : Nat)
  | onOrAfter (weekday n : Nat)
  | onOrBefore (weekday n : Nat)
deriving DecidableEq, Repr, Inhabited

/-- An ON field. -/
def readDay (s : String) : Option Day :=
  -- [zic(8): FILES/34]
  let number (s : String) : Option Nat := (readNumber s).filter fun n => 1 ≤ n && n ≤ 31
  -- [zic(8): FILES/36, 37]
  if s.toLower.startsWith "last" then (keyword weekdays (s.drop 4).toString).map .last
  else match s.splitOn ">=", s.splitOn "<=" with
    -- [zic(8): FILES/36, 37]
    | [day, n], _ => do some (.onOrAfter (← keyword weekdays day) (← number n))
    -- [zic(8): FILES/36, 37]
    | _, [day, n] => do some (.onOrBefore (← keyword weekdays day) (← number n))
    -- [zic(8): FILES/36, 38]
    | _, _ => (number s).map .number

/-- An IN field: the number of a month, from 1. [zic(8): FILES/32, 33] -/
def readMonth (s : String) : Option Nat := (keyword months s).map (· + 1)

def isLeap (year : Int) : Bool := year.emod 4 == 0 && (year.emod 100 != 0 || year.emod 400 == 0)

def daysInMonth (year : Int) (month : Nat) : Nat :=
  if month == 2 then (if isLeap year then 29 else 28) else if [4, 6, 9, 11].contains month then 30 else 31

/-- Whether a month has the day that a field names, in each year from one to another. February 29 is in leap years alone, and no two of them come one behind the other. `Sun<=29` is the last Sunday of February in any year, as
`zic.c` has it (`rpytime`). -/
def Day.isIn (d : Day) (month : Nat) (first : Int) (last : Option Int) : Bool :=
  let most := daysInMonth (if last == some first then first else first + 1 - first.emod 4) month
  match d with
  | .last _ => true
  | .onOrBefore _ n => n ≤ daysInMonth 2000 month
  | .number n | .onOrAfter _ n => n ≤ most

/-! ## Lines -/

/-- `Rule NAME FROM TO - IN ON AT SAVE LETTER/S`: when the clocks of the zones with these rules change, and by how much they are ahead then. -/
structure Rule where
  first : Int
  /-- `none` for a rule that goes on. -/
  last : Option Int
  month : Nat
  day : Day
  time : Time
  save : Int
  /-- Whether the time is daylight saving time then. -/
  isDaylight : Bool
  letters : String
deriving DecidableEq, Repr, Inhabited

/-- What a line of a zone says of daylight saving time. -/
inductive Saving where
  | none
  | fixed (seconds : Int) (isDaylight : Bool)
  | rules (name : String)
deriving DecidableEq, Repr, Inhabited

/-- Until when a line of a zone holds. -/
structure Until where
  year : Int
  month : Nat
  day : Day
  time : Time
deriving Repr, Inhabited

/-- A line of a zone: `STDOFF RULES FORMAT [UNTIL]`. -/
structure Era where
  offset : Int
  saving : Saving
  format : String
  ends : Option Until
deriving Repr, Inhabited

structure Zone where
  name : String
  eras : List Era
deriving Repr, Inhabited

/-- A name of rules begins with neither a digit nor a sign: `RULES` of a zone can have an amount in its place. [zic(8): FILES/23] -/
def isRuleName (name : String) : Bool := name.toList.head?.any fun c => !(c.isDigit || c == '-' || c == '+')

/-- A name of a zone has no part that is empty, `.` or `..`: it is the path of a file. [zic(8): FILES/62] -/
def isZoneName (name : String) : Bool := (name.splitOn "/").all fun part => part != "" && part != "." && part != ".."

/-- The first year of a rule. ICU's file has the word `minimum` there, which the manual no longer names: it is treated as the year 1900, as the file `NEWS` of the database's code says (Release 2024a, "Changes to code"). It was first seen in
`zic.c`. -/
def readFirstYear (s : String) : Option Int := if keyword ["minimum"] s == some 0 then some 1900 else readYear s

/-- The fields of a rule behind the word `Rule`. -/
def readRule : List String → Option (String × Rule)
  -- [zic(8): FILES/17, 18, 20, 30]
  | [name, first, last, "-", month, day, time, save, letters] => do
    -- [zic(8): FILES/25]
    let first ← readFirstYear first
    -- [zic(8): FILES/15, 28]
    let last ← match keyword ["maximum", "only"] last with
      -- [zic(8): FILES/29]
      | some 0 => some none
      -- [zic(8): FILES/29]
      | some _ => some (some first)
      -- [zic(8): FILES/20]
      | none => (readYear last).map some
    -- [zic(8): FILES/48]
    let (save, isDaylight) ← readSave save
    -- [zic(8): FILES/20]
    let (month, day) := (← readMonth month, ← readDay day)
    if !isRuleName name || last.any (· < first) || !day.isIn month first last then none
    -- [zic(8): FILES/20, 53, 54]
    else some (name, { first, last, month, day, time := ← readTime time, save, isDaylight, letters := if letters == "-" then "" else letters })
  | _ => none

/-- An UNTIL field, which has up to four: what is missing at its end is the earliest that it can be. -/
def readUntil : List String → Option (Option Until)
  | [] => some none
  -- [zic(8): FILES/78]
  | year :: rest => do
    let month ← match rest with
      -- [zic(8): FILES/78, 80]
      | month :: _ => readMonth month
      -- [zic(8): FILES/80]
      | [] => some 1
    let day ← match rest with
      -- [zic(8): FILES/78, 80]
      | _ :: day :: _ => readDay day
      -- [zic(8): FILES/80]
      | _ => some (.number 1)
    let time ← match rest with
      -- [zic(8): FILES/78, 80]
      | [_, _, time] => readTime time
      | _ :: _ :: _ :: _ => none
      -- [zic(8): FILES/80]
      | _ => some { seconds := 0, clock := .wall }
    let year ← readYear year
    if day.isIn month year (some year) then some (some { year, month, day, time }) else none

/-- The fields of a line of a zone behind its name, or of the line that goes on with it. -/
def readEra : List String → Option Era
  -- [zic(8): FILES/56]
  | offset :: saving :: format :: ends => do
    -- No name of rules begins as an amount does.
    -- [zic(8): FILES/68]
    let saving ← if saving == "-" then some Saving.none else if isRuleName saving then some (.rules saving) else (readSave saving).map fun (seconds, isDaylight) => .fixed seconds isDaylight
    -- [zic(8): FILES/66, 67, 77]
    some { offset := ← readAmount offset, saving, format, ends := ← readUntil ends }
  | _ => none

/-- What some files say, all together. -/
structure Lines where
  rules : Std.HashMap String (List Rule) := ∅
  zones : List Zone := []
  /-- The name of a link and what it links to. -/
  links : List (String × String) := []
  /-- Whether the next line goes on with the last zone, for that has an end. -/
  isOpen : Bool := false
  /-- The lines that are none of these three. -/
  refused : List String := []

/-- Read a line behind others. The lines of a zone after the first have no name of their own, and a line without fields says nothing. -/
def Lines.addLine (all : Lines) (line : String) : Lines :=
  let refused : Lines := { all with refused := line :: all.refused }
  match fields? line with
  | none => refused
  -- [zic(8): FILES/11]
  | some [] => all
  | some (word :: rest) =>
    -- [zic(8): FILES/81]
    if all.isOpen then match readEra (word :: rest), all.zones with
      -- [zic(8): FILES/81, 82]
      | some era, zone :: zones => { all with zones := { zone with eras := zone.eras ++ [era] } :: zones, isOpen := era.ends.isSome }
      | _, _ => refused
    -- [zic(8): FILES/12, 14]
    else match keyword ["rule", "zone", "link"] word, rest with
      | some 0, rest => match readRule rest with
        -- [zic(8): FILES/22]
        | some (name, rule) => { all with rules := all.rules.insert name (rule :: (all.rules[name]?.getD [])) }
        | none => refused
      -- [zic(8): FILES/55, 58, 60]
      | some 1, name :: rest => match readEra rest with
        -- [zic(8): FILES/58, 60 to 62]
        | some era => if isZoneName name then { all with zones := { name, eras := [era] } :: all.zones, isOpen := era.ends.isSome } else refused
        | none => refused
      -- [zic(8): FILES/91 to 93, 95, 97, 101]
      | some 2, [target, name] => if isZoneName name then { all with links := (name, target) :: all.links } else refused
      -- [zic(8): FILES/12]
      | _, _ => refused

/-- Read a file behind others: its lines can be in any order but for those that go on with a zone. [zic(8): FILES/99, 103] -/
def Lines.add (all : Lines) (file : String) : Lines := (file.splitOn "\n").foldl Lines.addLine all

/-- The zones, links and rules of the main files. -/
def Source.lines (s : Source) : Lines := s.main.foldl Lines.add {}

end Intl.Zones
