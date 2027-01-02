import Intl.Zones.Transitions

/-!
# Compiled time zones

The files that `zic` makes of the lines of the time zone database (RFC 9636, the Time Zone Information Format). A browser has its own data about zones. The C library of the machine reads these files, and from it
Node and SpiderMonkey have the offset of a zone without a name that they know, such as that of `TZ=:/some/file`, and Node the local time in the name and the head of a report. Our own reading of the lines can be held to them as well.

What a file says is here as the text has it. The C library of GNU, 2.39, takes the first type of a file without transitions, where the text goes by the rule in the footer (§3.2): seen in Node's reports.

Octets are numbers. The times of a file can count leap seconds, and a program asks with times that do not: so a file with them is asked with the "UNIX leap time" of §2.
-/

namespace Intl.Zones.Compiled

/-! ## Octets (§3) -/

/-- An unsigned integer: the high-order octet comes first. [RFC 9636: 3/8] -/
def number (octets : List Nat) : Nat := octets.foldl (fun n octet => 256 * n + octet) 0

/-- A signed one, in two's complement. -/
def signed (octets : List Nat) : Int :=
  let n := number octets
  -- [RFC 9636: 3/9]
  if 2 * n < 256 ^ octets.length then n else (n : Int) - 256 ^ octets.length

/-- The next octets, and those behind them; `none` where the file ends before. [RFC 9636: 4/19; 7/3] -/
def next (count : Nat) (octets : List Nat) : Option (List Nat × List Nat) := if count ≤ octets.length then some (octets.splitAt count) else none

/-- A series of items of one size. -/
def series (size : Nat) : (count : Nat) → List Nat → Option (List (List Nat) × List Nat)
  | 0, octets => some ([], octets)
  | count + 1, octets => do
    let (item, octets) ← next size octets
    let (items, octets) ← series size count octets
    some (item :: items, octets)

def isAscending : List Int → Bool
  | a :: b :: more => a < b && isAscending (b :: more)
  | _ => true

/-! ## Header and data block (§3.1, §3.2) -/

/-- How many items a data block has of each kind. -/
structure Counts where
  universal : Nat
  standard : Nat
  leaps : Nat
  times : Nat
  types : Nat
  names : Nat

/-- What a header says: the octet of the version, and the counts. Indicators are there for no type or for each, and a type and a name have to be there. -/
def header (octets : List Nat) : Option (Nat × Counts × List Nat) := do
  let (magic, octets) ← next 4 octets
  let (version, octets) ← next 1 octets
  let (_, octets) ← next 15 octets
  -- [RFC 9636: 3.1/2]
  let (counts, octets) ← series 4 6 octets
  match counts.map number with
  -- [RFC 9636: 3.1/2, 17, 18]
  | [universal, standard, leaps, times, types, names] =>
    -- [RFC 9636: 3.1/5, 15, 16, 19, 21]
    if magic == "TZif".toList.map Char.toNat && types != 0 && names != 0 && [0, types].contains universal && [0, types].contains standard then
      some (number version, { universal, standard, leaps, times, types, names }, octets)
    else none
  | _ => none

/-- A local time type: how far a clock is ahead of universal time, whether that is daylight saving time, and what the time is called. -/
structure LocalType where
  offset : Int
  isDaylight : Bool
  name : String
deriving DecidableEq, Repr, Inhabited

/-- The name that begins at a place among the names: all up to the next NUL, which has to be there. -/
def nameAt (names : List Nat) (place : Nat) : Option String :=
  -- [RFC 9636: 3.2/33, 39]
  let rest := names.drop place
  -- [RFC 9636: 3.1/22; 3.2/32 to 35, 37]
  if rest.contains 0 then some (String.ofList ((rest.takeWhile (· != 0)).map Char.ofNat)) else none

/-- A record of six octets. [RFC 9636: 3.2/20] -/
def localType (names : List Nat) (record : List Nat) : Option LocalType := do
  -- [RFC 9636: 3.2/23]
  let (offset, rest) := record.splitAt 4
  match rest with
  -- [RFC 9636: 3.2/23 to 25, 28 to 31]
  | [isDaylight, place] => if signed offset != -2 ^ 31 && isDaylight ≤ 1 then some { offset := signed offset, isDaylight := isDaylight == 1, name := ← nameAt names place } else none
  | _ => none

/-- What a data block says: from which instant on which type holds, all types, and from when on which correction for leap seconds holds. -/
structure Block where
  /-- [RFC 9636: 2/26] -/
  transitions : List (Int × Nat)
  types : List LocalType
  leaps : List (Int × Int)

/-- The correction that the record in front of a table would have. That is 0, or something else where the table begins later than 1972: one less than the first one where that is positive, which says that its second was inserted, and else one more (§6.1). -/
def before (leaps : List (Int × Int)) : Int := match leaps with
  -- [RFC 9636: 3.2/50]
  | [] => 0
  -- [RFC 9636: 3.2/52; 6.1/7]
  | (_, correction) :: _ => if 0 < correction then correction - 1 else correction + 1

/-- Whether a day is the first of a month. [RFC 9636: 2/10] -/
def beginsMonth (day : Int) : Bool := (List.range 12).any fun month => daysFromCivil (yearOfDay day) (month + 1) 1 == day

/-- Whether records of leap seconds are as §3.2 has them: each at the end of a month and a second away from the one before. Only version 4 has a table that begins later than the first leap second, or whose last record says with the
same correction until when the table holds. -/
def areLeaps (isLatest : Bool) (leaps : List (Int × Int)) : Bool :=
  let rec go : (previous : Int) → List (Int × Int) → Bool
    | _, [] => true
    | previous, (at_, correction) :: more =>
      -- [RFC 9636: 3.1/12, 14; 4/12]
      let isEnd := isLatest && more.isEmpty && correction == previous
      let day := (at_ - previous + (if correction < previous then 1 else 0)).fdiv 86400
      -- [RFC 9636: 2/10; 3.2/48]
      let isMonth := (at_ - previous + (if correction < previous then 1 else 0)).emod 86400 == 0 && beginsMonth day
      -- [RFC 9636: 3.2/53; 4/12]
      (isEnd || ((correction == previous + 1 || correction == previous - 1) && isMonth)) && go correction more
  -- [RFC 9636: 3.1/12, 14; 3.2/42, 48]
  isAscending (leaps.map (·.1)) && leaps.head?.all (0 ≤ ·.1) && (isLatest || before leaps == 0) && go (before leaps) leaps

/-- A data block with times of `size` octets. Its indicators say how a time was written in the source, which is asked for by nobody who reads a time: they are only held to what they may be. [RFC 9636: 3.2/1, 2] -/
def dataBlock (isLatest : Bool) (size : Nat) (counts : Counts) (octets : List Nat) : Option (Block × List Nat) := do
  -- [RFC 9636: 3.2/8, 13]
  let (times, octets) ← series size counts.times octets
  -- [RFC 9636: 3.2/8, 16, 18]
  let (kinds, octets) ← next counts.times octets
  -- [RFC 9636: 3.2/8, 21]
  let (records, octets) ← series 6 counts.types octets
  -- [RFC 9636: 3.2/8, 38]
  let (names, octets) ← next counts.names octets
  -- [RFC 9636: 3.2/8, 41, 43]
  let (leaps, octets) ← series (size + 4) counts.leaps octets
  -- [RFC 9636: 3.2/8, 62]
  let (standard, octets) ← next counts.standard octets
  -- [RFC 9636: 3.2/8, 68]
  let (universal, octets) ← next counts.universal octets
  let types ← records.mapM (localType names)
  -- [RFC 9636: 3.2/5, 6, 11]
  let times := times.map signed
  -- [RFC 9636: 3.2/45, 46]
  let leaps := leaps.map fun record => (signed (record.take size), signed (record.drop size))
  -- [RFC 9636: 3.2/11, 19, 58, 65]
  let isSound := isAscending times && kinds.all (· < counts.types) && areLeaps isLatest leaps && (standard ++ universal).all (· ≤ 1) &&
    -- [RFC 9636: 3.2/60, 66, 76]
    (universal.zip (standard ++ List.replicate counts.types 0)).all fun (u, s) => u ≤ s
  if isSound then some ({ transitions := times.zip kinds, types, leaps }, octets) else none

/-- §2, "UNIX leap time": a time with all corrections for the leap seconds before it, as the times of a file count them. In front of a table that begins later than 1972 a file says nothing of it (§3.2). -/
def Block.leapTime (b : Block) (t : Int) : Option Int :=
  -- [RFC 9636: 2/11, 12, 33 to 36; 3.2/47, 49, 51]
  b.leaps.foldl (fun now (at_, correction) => if at_ ≤ now.getD (t + before b.leaps) then some (t + correction) else now) (if before b.leaps == 0 then some t else none)

/-- How many octets a data block has whose times have four: whoever reads a file of version 2 or later only passes over this one (§4). [RFC 9636: 3.2/3, 4] -/
def Counts.length (counts : Counts) : Nat := counts.times * 5 + counts.types * 6 + counts.names + counts.leaps * 8 + counts.standard + counts.universal

/-! ## The rule behind the last transition (§3.3, and POSIX's `TZ`) -/

/-- The day of a year on which clocks change: `J60`, which counts no 29th of February, `59`, which counts from 0 and with it, or `M3.5.0`, the last Sunday in March. -/
inductive YearDay where
  | julian (n : Nat)
  | zeroBased (n : Nat)
  | weekday (month week day : Nat)
deriving DecidableEq, Repr

/-- The day that it is in a year. -/
def YearDay.days (d : YearDay) (year : Int) : Int := match d with
  -- [zic(8): tzset-DESCRIPTION/38]
  | .julian n => daysFromCivil year 1 1 + (if isLeap year && 60 ≤ n then n else n - 1 : Nat)
  -- [zic(8): tzset-DESCRIPTION/41]
  | .zeroBased n => daysFromCivil year 1 1 + n
  -- [zic(8): tzset-DESCRIPTION/42]
  | .weekday month 5 day => (Day.last day).days year month
  -- [zic(8): tzset-DESCRIPTION/42 to 44]
  | .weekday month week day => (Day.onOrAfter day (7 * week - 6)).days year month

/-- `CET-1CEST,M3.5.0,M10.5.0/3`: standard time, and daylight saving time with the day and the time on a clock at which it begins and ends. -/
structure Rule where
  standard : LocalType
  daylight : Option (LocalType × (YearDay × Int) × (YearDay × Int))
deriving DecidableEq, Repr

/-- A name of three letters or more, which can have any sign but digits, `,`, `-`, `+` and NUL and does not begin with `:`; or any signs between `<` and `>`. And what stands behind it. -/
def ruleName (cs : List Char) : Option (String × List Char) :=
  -- [RFC 9636: 3.3/11; zic(8): tzset-DESCRIPTION/15]
  let ofLength (name rest : List Char) : Option (String × List Char) := if 3 ≤ (String.ofList name).utf8ByteSize && !name.contains '\x00' then some (String.ofList name, rest) else none
  match cs with
  -- [zic(8): tzset-DESCRIPTION/19]
  | '<' :: cs =>
    -- [zic(8): tzset-DESCRIPTION/19]
    let (name, rest) := cs.span (· != '>')
    match rest with
    -- [zic(8): tzset-DESCRIPTION/19]
    | '>' :: rest => ofLength name rest
    | _ => none
  -- [RFC 9636: 3.3/11; zic(8): tzset-DESCRIPTION/18]
  | ':' :: _ => none
  | cs =>
    -- [zic(8): tzset-DESCRIPTION/17, 18]
    let (name, rest) := cs.span fun c => !c.isDigit && c != ',' && c != '-' && c != '+'
    ofLength name rest

/-- `-5:30`, in seconds, with hours up to `most`; and what stands behind it. -/
def ruleTime (most : Nat) (cs : List Char) : Option (Int × List Char) :=
  let (time, rest) := cs.span fun c => c.isDigit || c == ':' || c == '+' || c == '-'
  let (sign, digits) : Int × List Char := match time with
    -- [zic(8): tzset-DESCRIPTION/29]
    | '-' :: digits => (-1, digits)
    -- [zic(8): tzset-DESCRIPTION/29]
    | '+' :: digits => (1, digits)
    -- [zic(8): tzset-DESCRIPTION/29]
    | digits => (1, digits)
  -- [zic(8): tzset-DESCRIPTION/22, 27]
  match ((String.ofList digits).splitOn ":").mapM readNumber with
  | some (h :: more) => match more with
    -- [zic(8): tzset-DESCRIPTION/22 to 24, 28]
    | [] => if h ≤ most then some (sign * (h * 3600 : Nat), rest) else none
    -- [zic(8): tzset-DESCRIPTION/22, 23, 28]
    | [m] => if h ≤ most && m < 60 then some (sign * (h * 3600 + m * 60 : Nat), rest) else none
    -- [zic(8): tzset-DESCRIPTION/22, 28]
    | [m, s] => if h ≤ most && m < 60 && s < 60 then some (sign * (h * 3600 + m * 60 + s : Nat), rest) else none
    | _ => none
  | _ => none

/-- The day of a change and its time, 2 o'clock where none stands there. In a file of version 3 and later the hours can go from -167 to 167 (§3.3.2); before that they are POSIX's, from 0 to 24. [RFC 9636: 3.3.2/2] -/
def ruleDay (isExtended : Bool) (text : String) : Option (YearDay × Int) := do
  let (day, time) ← match text.splitOn "/" with
    -- [zic(8): tzset-DESCRIPTION/46]
    | [day] => some (day, 7200)
    -- [RFC 9636: 3.1/13; 3.3.2/1, 3; zic(8): tzset-DESCRIPTION/32, 45]
    | [day, time] => match ruleTime (if isExtended then 167 else 24) time.toList with
      -- [RFC 9636: 3.1/11; 3.3.2/6]
      | some (seconds, []) => if isExtended || (time.toList.head?.any Char.isDigit) then some (day, seconds) else none
      | _ => none
    | _ => none
  let day ← match day.toList with
    -- [zic(8): tzset-DESCRIPTION/37]
    | 'J' :: digits => (readNumber (String.ofList digits)).bind fun n => if 1 ≤ n && n ≤ 365 then some (.julian n) else none
    | 'M' :: rest => match ((String.ofList rest).splitOn ".").mapM readNumber with
      -- [zic(8): tzset-DESCRIPTION/42]
      | some [month, week, day] => if 1 ≤ month && month ≤ 12 && 1 ≤ week && week ≤ 5 && day ≤ 6 then some (.weekday month week day) else none
      | _ => none
    -- [zic(8): tzset-DESCRIPTION/40]
    | digits => (readNumber (String.ofList digits)).bind fun n => if n ≤ 365 then some (.zeroBased n) else none
  some (day, time)

/-- A rule as `TZ` has it (the manual `tzset`). An offset is what has to be added to a clock to have universal time, and daylight saving time is an hour ahead where none is said. Where no days stand there, they are those of the
United States since 2007, as the library of the time zone database and that of GNU have it. [RFC 9636: 3.3/7] -/
def Rule.read (isExtended : Bool) (text : String) : Option Rule := do
  -- [zic(8): tzset-DESCRIPTION/13]
  let (name, rest) ← ruleName text.toList
  -- [zic(8): tzset-DESCRIPTION/13, 25]
  let (behind, rest) ← ruleTime 24 rest
  -- [zic(8): tzset-DESCRIPTION/20]
  let standard : LocalType := { offset := -behind, isDaylight := false, name }
  -- [zic(8): tzset-DESCRIPTION/13, 16]
  if rest.isEmpty then some { standard, daylight := none }
  else
    -- [zic(8): tzset-DESCRIPTION/13]
    let (name, rest) ← ruleName rest
    -- [zic(8): tzset-DESCRIPTION/58]
    let isEnd : Bool := rest.head?.all fun c => c == ',' || c == ';'
    -- [zic(8): tzset-DESCRIPTION/13, 26]
    let (offset, rest) ← if isEnd then some (standard.offset + 3600, rest) else (ruleTime 24 rest).map fun (behind, rest) => (-behind, rest)
    let days ← match rest with
      -- [zic(8): tzset-DESCRIPTION/56]
      | [] => some "M3.2.0,M11.1.0"
      -- [zic(8): tzset-DESCRIPTION/13, 58]
      | ',' :: days | ';' :: days => some (String.ofList days)
      | _ => none
    match days.splitOn "," with
    -- [zic(8): tzset-DESCRIPTION/32]
    | [begins, ends] => some { standard, daylight := some ({ offset, isDaylight := true, name }, ← ruleDay isExtended begins, ← ruleDay isExtended ends) }
    | _ => none

/-- What a clock shows by a rule: what the last change made of it. Where daylight saving time ends at the instant at which it begins again it goes on, and is there all year (§3.3.1). [RFC 9636: 3.3/6] -/
def Rule.at_ (rule : Rule) (t : Int) : LocalType := match rule.daylight with
  -- [zic(8): tzset-DESCRIPTION/48]
  | none => rule.standard
  | some (daylight, (first, begins), (last, ends)) =>
    let year := yearOfDay (t.fdiv 86400)
    let changes := [year - 1, year, year + 1].flatMap fun (y : Int) =>
      -- [RFC 9636: 3.3.1/1; 3.3.2/4, 5; zic(8): tzset-DESCRIPTION/30, 33, 34, 49 to 51, 54, 55]
      [(last.days y * 86400 + ends - daylight.offset, rule.standard), (first.days y * 86400 + begins - rule.standard.offset, daylight)]
    let past := changes.filter (·.1 ≤ t)
    -- [RFC 9636: 3.3.1/1, 3, 4; zic(8): tzset-DESCRIPTION/35, 52, 53]
    (past.foldl (fun (best : Int × LocalType) own => if best.1 < own.1 || (best.1 == own.1 && own.2.isDaylight) then own else best) ((past.head?).getD (t, rule.standard))).2

/-! ## A file (§3) -/

/-- A file of any version: its transitions with the types, and the rule behind the last of them, if there is one. -/
structure File where
  block : Block
  rule : Option Rule

/-- §3.3: the rule gives at the last transition the type that this has. A file that says otherwise says two things of one instant. -/
def File.isConsistent (f : File) : Bool := match f.rule, f.block.transitions.getLast? with
  | some rule, some (last, kind) =>
    let correction := (f.block.leaps.filter (·.1 < last)).getLast?.elim (before f.block.leaps) (·.2)
    -- [RFC 9636: 3.3/9, 10]
    f.block.types[kind]? == some (rule.at_ (last - correction))
  | _, _ => true

/-- §3: a file of version 1 has a header and a data block, and a later one the same twice, the second with times of eight octets, and a footer between two ends of a line. Whoever reads the second block passes over the first
one (§4). [RFC 9636: 3/10] -/
def File.read (octets : List Nat) : Option File := do
  -- [RFC 9636: 3/1; 3.1/6]
  let (version, counts, octets) ← header octets
  -- [RFC 9636: 3.1/7; 3.3/12]
  if version == 0 then
    -- [RFC 9636: 3/3; 3.1/8; 3.2/5]
    let (block, rest) ← dataBlock false 4 counts octets
    -- [RFC 9636: 3/5; 3.1/9; 3.3/12]
    if rest.isEmpty then some { block, rule := none } else none
  -- [RFC 9636: 3.1/7]
  else if [0x32, 0x33, 0x34].contains version then
    -- [RFC 9636: 3.1/10; 4/17]
    let (_, octets) ← next counts.length octets
    -- [RFC 9636: 3.1/10]
    let (second, counts, octets) ← header octets
    -- [RFC 9636: 3/6; 3.1/10; 3.2/6]
    let (block, octets) ← dataBlock (version == 0x34) 8 counts octets
    match second == version, octets with
    -- [RFC 9636: 3/6; 3.1/10; 3.3/2, 5]
    | true, 10 :: footer =>
      let (text, rest) := footer.span (· != 10)
      -- [RFC 9636: 3.3/2]
      if rest != [10] || text.any (127 < ·) then none
      else if text.isEmpty then some { block, rule := none }
      else
        -- [RFC 9636: 3.1/13; 3.3.2/6]
        let f : File := { block, rule := some (← Rule.read (version != 0x32) (String.ofList (text.map Char.ofNat))) }
        if f.isConsistent then some f else none
    | _, _ => none
  else none

/-- The local time in the whole range of instants that a file has a type for (§3.2): the first type before the first transition, that of the last transition that is not later, and from the last one on what the rule says. Without
transitions the rule is for all instants, or the first type is. Behind the last transition of a file without a rule its type goes on, as the C library takes it. Instants are seconds without leap seconds, as a program counts them. -/
def File.typeAt (f : File) (t : Int) : Option LocalType :=
  -- Where a file says nothing of leap seconds there are none for it (`localtime.c` of the tz code, `leapcorr`).
  let now := (f.block.leapTime t).getD t
  let ofRule := f.rule.map (·.at_ t)
  match f.block.transitions.getLast? with
  -- [RFC 9636: 3.2/73]
  | none => ofRule <|> f.block.types.head?
  | some (last, kind) =>
    -- [RFC 9636: 3.2/72]
    if last ≤ now then ofRule <|> f.block.types[kind]?
    -- [RFC 9636: 3.2/12, 70]
    else match (f.block.transitions.takeWhile (·.1 ≤ now)).getLast? with
      -- [RFC 9636: 3.2/71; 6.1/4]
      | none => f.block.types.head?
      -- [RFC 9636: 3.2/17; 6.1/4]
      | some (_, kind) => f.block.types[kind]?

/-- What a file says of the local time at an instant. `none` where it leaves that open: behind the last transition without a rule (§3.3), where the time is called `-00` (§3.2), and where it doesn't say how it counts this instant. -/
def File.at? (f : File) (t : Int) : Option LocalType := do
  let now ← f.block.leapTime t
  -- [RFC 9636: 3.2/72; 3.3/8; 6.1/2, 9, 12]
  let isBehind := f.rule.isNone && f.block.transitions.getLast?.any (·.1 ≤ now)
  -- [RFC 9636: 3.2/36, 74]
  (f.typeAt t).filter fun type => !isBehind && type.name != "-00"

/-- §4: a name with other signs than letters and digits of ASCII, `-` and `+` counts as the offset in digits. -/
def LocalType.shownName (type : LocalType) : String :=
  -- [RFC 9636: 4/16]
  if type.name.toList.all fun c => c.isAlphanum || c == '-' || c == '+' then type.name else nameOf "%z" "" type.offset type.isDaylight

/-! ## The zone of a machine

What the C library makes of `TZ` for whoever asks it for the local time (the manual `tzset`), as Node does for a report. -/

/-- Where the files of the zones are, and the one of the machine's own zone. [zic(8): tzset-FILES/1] -/
def directory : String := "/usr/share/zoneinfo"
/-- [zic(8): tzset-FILES/1] -/
def ownZone : String := "/etc/localtime"

/-- Universal time. -/
def universal : LocalType := { offset := 0, isDaylight := false, name := "UTC" }

/-- The file that a value of `TZ` names, and the rule that it is where there is no such file: none behind a `:`. -/
def asked : Option String → String × Option String
  -- [zic(8): tzset-DESCRIPTION/2]
  | none => (ownZone, none)
  | some text =>
    -- [zic(8): tzset-DESCRIPTION/7]
    let path (name : List Char) : String := if name.head? == some '/' then String.ofList name else s!"{directory}/{String.ofList name}"
    match text.toList with
    -- [zic(8): tzset-DESCRIPTION/5]
    | ':' :: name => (path name, none)
    -- [zic(8): tzset-DESCRIPTION/6]
    | name => (path name, some text)

/-- What a clock of the machine shows at an instant. `file` gives the octets of a file that can be read. Without `TZ` it is the machine's own zone, and universal time by an empty one and by one that says nothing. A name inside of the
directory of the zones has no `..`. [zic(8): tzset-DESCRIPTION/1] -/
def onMachine (file : String → Option (List Nat)) (tz : Option String) (t : Int) : LocalType :=
  -- [zic(8): tzset-DESCRIPTION/3]
  if tz == some "" then universal
  else
    let (path, rule) := asked tz
    -- [zic(8): tzset-DESCRIPTION/10]
    let isOutside := !path.startsWith s!"{directory}/" && path != ownZone
    -- [zic(8): tzset-DESCRIPTION/6, 9, 11]
    let f := if isOutside || !(path.splitOn "/").contains ".." then (file path).bind File.read else none
    -- [zic(8): tzset-DESCRIPTION/6]
    (f.bind (·.typeAt t)) <|> ((rule.bind (Rule.read true)).map (·.at_ t)) |>.getD universal

end Intl.Zones.Compiled
