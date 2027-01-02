import Intl.Zones.Source
import Std.Data.HashSet

/-!
# The offsets of a time zone

What a clock in a zone shows at an instant: the transitions that the lines of the time zone database make, as its compiler `zic` works them out. All
instants are in seconds from the epoch.
-/

namespace Intl.Zones

/-! ## Days -/

/-- The number of days from the epoch to a day of the proleptic Gregorian calendar. -/
def daysFromCivil (year : Int) (month day : Nat) : Int :=
  -- Years that begin in March have their leap day at the end.
  -- [zic(8): FILES/26]
  let y := if month ≤ 2 then year - 1 else year
  let era := y.fdiv 400
  let yearOfEra := y - era * 400
  -- [zic(8): FILES/26]
  let dayOfYear : Int := (153 * ((month + 9) % 12) + 2) / 5 + (day : Int) - 1
  -- [zic(8): FILES/26]
  era * 146097 + (yearOfEra * 365 + yearOfEra / 4 - yearOfEra / 100 + dayOfYear) - 719468

/-- The year of a day. -/
def yearOfDay (days : Int) : Int :=
  let guess := (days * 400).fdiv 146097 + 1970
  if daysFromCivil (guess + 1) 1 1 ≤ days then guess + 1 else if days < daysFromCivil guess 1 1 then guess - 1 else guess

/-- The day of the week of a day, from 0 for Sunday. -/
def weekdayOf (days : Int) : Nat := ((days + 4).emod 7).toNat

/-- The day that a rule means in a month of a year. It can be one of the month before or after. -/
def Day.days (d : Day) (year : Int) (month : Nat) : Int :=
  match d with
  | .number n => daysFromCivil year month n
  | .last weekday =>
    let last := daysFromCivil year month (daysInMonth year month)
    -- [zic(8): EXTENDED-EXAMPLE/12]
    last - ((weekdayOf last + 7 - weekday) % 7 : Nat)
  | .onOrAfter weekday n =>
    let first := daysFromCivil year month n
    -- [zic(8): EXTENDED-EXAMPLE/10; FILES/39]
    first + ((weekday + 7 - weekdayOf first) % 7 : Nat)
  | .onOrBefore weekday n =>
    let last := daysFromCivil year month (min n (daysInMonth year month))
    -- [zic(8): FILES/39]
    last - ((weekdayOf last + 7 - weekday) % 7 : Nat)

/-- The instant that a day and a time are, where the standard offset is `offset` and the clocks are `save` ahead of it. -/
def instant (days : Int) (time : Time) (offset save : Int) : Int :=
  -- [zic(8): FILES/46]
  let clock := days * 86400 + time.seconds
  match time.clock with
  -- [zic(8): EXTENDED-EXAMPLE/10; FILES/47]
  | .wall => clock - offset - save
  -- [zic(8): FILES/47]
  | .standard => clock - offset
  -- [zic(8): EXTENDED-EXAMPLE/12; FILES/47]
  | .universal => clock

/-! ## Transitions -/

/-- From an instant on: how far the clocks are ahead of universal time, by how much they differ from standard time and whether that is daylight saving time, and what the time is called. -/
structure Transition where
  /-- `none` for the first one, which holds from the beginning. -/
  start : Option Int
  offset : Int
  save : Int
  isDaylight : Bool
  name : String
deriving Repr, Inhabited

def twoDigits (n : Nat) : String := (if n < 10 then "0" else "") ++ toString n

/-- A text with another part in the place of one, wherever it stands. -/
def putFor (part other text : String) : String := other.intercalate (text.splitOn part)

/-- What a FORMAT gives: letters for `%s`, the offset for `%z` in the shortest form that has all of it, and one of two names around a `/`. [zic(8): FILES/71] -/
def nameOf (format letters : String) (offset : Int) (isDaylight : Bool) : String :=
  match format.splitOn "/" with
  -- [zic(8): FILES/74]
  | [standard, daylight] => if isDaylight then daylight else standard
  | _ =>
    let n := offset.natAbs
    -- [zic(8): FILES/73]
    let digits := twoDigits (n / 3600) ++ (if n % 3600 == 0 then "" else twoDigits (n / 60 % 60) ++ if n % 60 == 0 then "" else twoDigits (n % 60))
    -- [zic(8): EXTENDED-EXAMPLE/15; FILES/72, 73]
    putFor "%z" ((if offset < 0 then "-" else "+") ++ digits) (putFor "%s" letters format)

/-- The first and the last year of the times that ECMAScript has, and one more on each side. A rule can have any year, and what it says of other times is ignored (`zic`, FILES). -/
def firstYear : Int := yearOfDay (-100000000) - 1
def lastYear : Int := yearOfDay 100000000 + 1

/-- What a rule says of these times: nothing where all its years are others, and one that ends behind them goes on for ever. -/
def Rule.inTime? (r : Rule) : Option Rule :=
  -- [zic(8): FILES/27]
  if lastYear < r.first || r.last.any (· < firstYear) then none else some { r with first := max firstYear r.first, last := r.last.filter (· ≤ lastYear) }

/-- The lines of a zone that hold at these times: behind one without an end in them there is none. -/
def erasInTime : List Era → List Era
  | [] => []
  -- [zic(8): FILES/27]
  | era :: more => if era.ends.any (·.year ≤ lastYear) then era :: erasInTime more else [{ era with ends := none }]

/-- The first year from which on only rules that go on for ever hold, each of them from there on. -/
def settled (rules : List Rule) : Int :=
  rules.foldl (fun year r => max year ((r.last.map (· + 1)).getD r.first)) ((rules.head?.map (·.first)).getD 1970)

/-- For how many years from there on these rules are worked out: the 400 after which the calendar repeats itself, and with it the rules, and some at both ends, so that
whoever looks for the change before an instant or behind it finds it. -/
def workedOut : Int := 404

/-- A rule that takes effect: when, and by how much the clocks are ahead of standard time before it. -/
structure Effect where
  at_ : Int
  before : Int
  rule : Rule

/-- Rules in the order in which they take effect. Each comes with its instant for a clock that shows standard time: those that go by what clocks show, and the others, both in the order of these instants. What clocks show depends
on the rule before, so the next rule is the first one of either list. One whose time the clocks jump over comes when they do. -/
def inOrder (shown others : List (Int × Rule)) (before : Int) (done : List Effect := []) : List Effect :=
  let add (at_ : Int) (rule : Rule) : List Effect := { at_ := done.head?.elim at_ fun last => max last.at_ at_, before, rule } :: done
  match shown, others with
  | [], [] => done.reverse
  | (a, r) :: shown, [] => inOrder shown [] r.save (add (a - before) r)
  | [], (b, s) :: others => inOrder [] others s.save (add b s)
  | (a, r) :: shown, (b, s) :: others =>
    if a - before ≤ b then inOrder shown ((b, s) :: others) r.save (add (a - before) r) else inOrder ((a, r) :: shown) others s.save (add b s)
  termination_by shown.length + others.length

/-- When an era ends, with the clocks as they are then. [zic(8): FILES/79] -/
def Until.instant (u : Until) (offset save : Int) : Int := Zones.instant (u.day.days u.year u.month) u.time offset save

/-- What a line of a zone says, worked out. -/
structure Course where
  /-- The first one is what the line begins with. -/
  transitions : List Transition
  /-- When the line ends. -/
  ends : Option Int
  /-- Whether rules that go on for ever hold at its end. -/
  goesOn : Bool := false
  /-- Whether the line says one thing of each instant: no two rules take effect together, and for each `%s` there are letters. -/
  isSound : Bool

/-- Work out a line that begins when the line before it ends, which is an instant and what that line says of it; or a first line, which has no beginning. -/
def Era.course (era : Era) (rules : String → List Rule) (start : Option (Int × Until)) : Course :=
  let begins := start.map (·.1)
  let needsLetters := 1 < (era.format.splitOn "%s").length
  let from_ (start : Option Int) (save : Int) (isDaylight : Bool) (letters : String) : Transition :=
    -- [zic(8): EXTENDED-EXAMPLE/14, 15; FILES/52, 70]
    { start, offset := era.offset + save, save, isDaylight, name := nameOf era.format letters (era.offset + save) isDaylight }
  let fixed (save : Int) (isDaylight : Bool) : Course :=
    { transitions := [from_ begins save isDaylight ""], ends := era.ends.map (·.instant era.offset save), isSound := !needsLetters }
  match era.saving with
  -- [zic(8): FILES/69]
  | .none => fixed 0 false
  -- [zic(8): FILES/70]
  | .fixed save isDaylight => fixed save isDaylight
  | .rules name =>
    let own := rules name
    let last := match era.ends with
      -- A day such as `Sun>=31` can be in the next year.
      | some u => u.year + 1
      | none => max (settled own) (begins.elim (settled own) fun t => yearOfDay (t.fdiv 86400)) + workedOut
    -- A rule that holds two years before the line begins has taken effect by then. One that stopped earlier did so for the last time in its last year.
    let first := begins.elim firstYear fun t => min (yearOfDay (t.fdiv 86400) - 2) last
    let years (r : Rule) : List Int :=
      -- [zic(8): EXTENDED-EXAMPLE/13]
      let (from_, to) := (max first r.first, min last (r.last.getD last))
      if r.last.any (· < first) then r.last.toList else (List.range (to + 1 - from_).toNat).map fun (i : Nat) => from_ + (i : Int)
    let standardAt (r : Rule) (year : Int) : Int × Rule := (instant (r.day.days year r.month) r.time era.offset 0, r)
    -- What comes before the earliest rule is as the earliest one for standard time says.
    -- [zic(8): FILES/69, 72, 84]
    let usual := (own.filter (!·.isDaylight)).foldl (init := (none : Option (Int × Rule))) fun best r =>
      let it := standardAt r r.first
      if best.all (it.1 < ·.1) then some it else best
    let saved (held : Option Rule) : Int := ((held <|> usual.map (·.2)).map (·.save)).getD 0
    let (shown, others) := ((own.flatMap fun r => (years r).map (standardAt r)).mergeSort fun a b => a.1 ≤ b.1).partition (·.2.time.clock == .wall)
    -- [zic(8): FILES/79, 83]
    let effects := (inOrder shown others (saved none)).takeWhile fun x => !era.ends.any (·.instant era.offset x.before ≤ x.at_)
    -- [zic(8): EXTENDED-EXAMPLE/11]
    let (past, behind) := effects.span fun x => begins.any (x.at_ ≤ ·)
    let held := past.getLast?.map (·.rule)
    -- By the offset of this line the end of the one before can be later. What takes effect until then does so when the line begins.
    -- [zic(8): FILES/86, 88 to 90; NOTES/2, 3]
    let (together, behind) := behind.span fun x => start.any fun (_, ends) => x.at_ ≤ ends.instant era.offset (saved held)
    -- [zic(8): FILES/69, 84]
    let opening := (together.getLast?.map (·.rule)) <|> held <|> usual.map (·.2)
    -- [zic(8): FILES/90]
    { transitions := from_ begins ((opening.map (·.save)).getD 0) (opening.any (·.isDaylight)) ((opening.map (·.letters)).getD "") :: behind.map fun x => from_ (some x.at_) x.rule.save x.rule.isDaylight x.rule.letters
      -- [zic(8): EXTENDED-EXAMPLE/7, 8; FILES/79]
      ends := era.ends.map (·.instant era.offset (saved (effects.getLast?.map (·.rule))))
      -- [zic(8): EXTENDED-EXAMPLE/9]
      goesOn := era.ends.isNone && own.any (·.last.isNone)
      -- [zic(8): FILES/72, 85]
      isSound := (!needsLetters || opening.isSome) && (effects.zip (effects.drop 1)).all fun (one, next) => one.at_ < next.at_ }

/-- What the lines of a zone say, one behind the other. -/
def Zone.courses (z : Zone) (rules : String → List Rule) : List Course :=
  let rules (name : String) : List Rule := (rules name).filterMap Rule.inTime?
  let (all, _) := (erasInTime z.eras).foldl (init := (([] : List Course), (none : Option (Int × Until)))) fun (all, start) era =>
    -- [zic(8): EXTENDED-EXAMPLE/2, 3, 8]
    let own := era.course rules start
    (own :: all, own.ends.bind fun t => era.ends.map fun u => (t, u))
  all.reverse

/-! ## Asking for an instant -/

/-- Seconds in 400 years of the Gregorian calendar. -/
def cycle : Int := 146097 * 86400

/-- When the clocks of a zone change: what is worked out of it, in its order, and whether the 400 years at its end come again and again, for rules that go on. -/
structure Timeline where
  transitions : Array Transition
  goesOn : Bool
deriving Inhabited

def Zone.timeline (z : Zone) (rules : String → List Rule) : Timeline :=
  let all := z.courses rules
  { transitions := (all.flatMap (·.transitions)).toArray, goesOn := all.getLast?.any (·.goesOn) }

/-- More than a year, in seconds: rules that go on take effect once in every year. -/
def yearAndMore : Int := 400 * 86400

/-- By how many cycles an instant is moved back, so that all of a year behind it is worked out: none where it is. -/
def Timeline.cyclesBehind (T : Timeline) (t : Int) : Int :=
  match T.goesOn, T.transitions.back?.bind (·.start) with
  | true, some last => if last - yearAndMore ≤ t then (t - (last - yearAndMore)) / cycle + 1 else 0
  | _, _ => 0

/-- An instant that the transitions speak of: later ones are moved back by whole cycles. -/
def moveBack (T : Timeline) (t : Int) : Int := t - T.cyclesBehind t * cycle

/-- The place of the last transition that is not after an instant, among those that are worked out. -/
def Timeline.place (T : Timeline) (t : Int) : Nat :=
  let rec search : (fuel low high : Nat) → Nat
    | 0, low, _ => low
    | fuel + 1, low, high =>
      if high ≤ low + 1 then low
      else
        let middle := (low + high) / 2
        if (T.transitions[middle]?.bind (·.start)).all (· ≤ t) then search fuel middle high else search fuel low middle
  search 32 0 T.transitions.size

/-- The place of the transition that holds at an instant. -/
def indexAt (T : Timeline) (t : Int) : Nat := T.place (moveBack T t)

/-- What holds when nobody says anything. -/
def universal : Transition := { start := none, offset := 0, save := 0, isDaylight := false, name := "UTC" }

def transitionAt (T : Timeline) (t : Int) : Transition := (T.transitions[indexAt T t]?).getD universal

/-- The transitions that hold at some time between two instants, less than a cycle apart: each moved back as the second instant is. -/
def Timeline.between (T : Timeline) (first last : Int) : List Transition :=
  let back := T.cyclesBehind last * cycle
  (T.transitions.extract (T.place (first - back)) (T.place (last - back) + 1)).toList

/-- The instants at which a clock shows a local time, given in seconds as if it were universal time: none where the clocks jump over it, and two where they go
back. No clock is a day away from universal time, so each of them is less than a day away from the instant that the local time would be there. -/
def instantsOf (T : Timeline) (clock : Int) : List Int :=
  let offsets := ((T.between (clock - 86400) (clock + 86400)).map (·.offset)).eraseDups
  ((offsets.map (clock - ·)).filter fun t => t + (transitionAt T t).offset == clock).mergeSort (· ≤ ·)

/-- The instant at which a clock shows a local time, the last one where it does so twice, and where it never does, the one with the offset from before the gap: what holds then is the last change whose own time it is not before. -/
def Timeline.lastInstantOf (T : Timeline) (clock : Int) : Int :=
  let back := T.cyclesBehind (clock + 86400) * cycle
  let held := (T.between (clock - 86400) (clock + 86400)).filter fun x => x.start.all fun start => start + back + x.offset ≤ clock
  clock - ((held.getLast?).map (·.offset)).getD 0

/-- Whether the offset is another one from the transition at a place on than before it. -/
def Timeline.isChange (T : Timeline) (i : Nat) : Bool := match i with
  | 0 => false
  | before + 1 => (T.transitions[before]?).map (·.offset) != (T.transitions[before + 1]?).map (·.offset)

/-- The first instant behind another one at which the offset of the zone changes, in seconds; `none` when it never does. -/
def Timeline.next? (T : Timeline) (t : Int) : Option Int :=
  let i := indexAt T t
  let behind := (List.range (T.transitions.size - i)).map (i + 1 + ·)
  (behind.find? T.isChange).bind fun i => (T.transitions[i]?.bind (·.start)).map (· + T.cyclesBehind t * cycle)

/-- The last instant that is not behind another one and at which the offset of the zone changes. -/
def Timeline.last? (T : Timeline) (t : Int) : Option Int :=
  let i := indexAt T t
  let before := (List.range (i + 1)).map (i - ·)
  (before.find? T.isChange).bind fun i => (T.transitions[i]?.bind (·.start)).map fun start =>
    -- A change that is no work of the rules that go on does not come again.
    if moveBack T t - start ≤ yearAndMore then start + T.cyclesBehind t * cycle else start

/-- When the clocks jump over a local time: the instant at which they do, and the offset before it. -/
def Timeline.jumpOver? (T : Timeline) (clock : Int) : Option (Int × Int) :=
  let near := T.between (clock - 86400) (clock + 86400)
  let back := T.cyclesBehind (clock + 86400) * cycle
  (near.zip (near.drop 1)).findSome? fun (before, now) => now.start.bind fun start =>
    if start + back + before.offset ≤ clock && clock < start + back + now.offset then some (start + back, before.offset) else none


/-! ## What the lines may not say -/

/-- Whether a zone shows one thing at each instant: none of its lines says two (`Course.isSound`), and each of them ends after the one before. The manual calls it an error when two lines end together (FILES). -/
def Zone.isSound (z : Zone) (rules : String → List Rule) : Bool :=
  let all := z.courses rules
  let ends := all.filterMap (·.ends)
  -- [zic(8): FILES/85]
  all.all (·.isSound) && (ends.zip (ends.drop 1)).all fun (one, next) => one < next

/-- Whether lines say something for every name that they have, and nothing twice: each is of one of the three kinds, a name is that of one zone or link, a link leads to a zone at last, the rules of a
zone are there, and it shows one thing at each instant. What the manual leaves open or calls an error is one of these. -/
def Lines.isSound (l : Lines) : Bool :=
  let zones := l.zones.foldl (init := (∅ : Std.HashSet String)) fun all z => all.insert z.name
  let links := l.links.foldl (init := (∅ : Std.HashMap String String)) fun all (name, target) => all.insert name target
  let rec leadsToZone : (fuel : Nat) → String → Bool
    | 0, _ => false
    -- [zic(8): FILES/98]
    | fuel + 1, name => zones.contains name || (links[name]?).any (leadsToZone fuel)
  let rules (name : String) : List Rule := (l.rules[name]?).getD []
  -- [zic(8): FILES/96, 98, 104]
  l.refused.isEmpty && !l.isOpen && zones.size == l.zones.length && links.size == l.links.length && l.links.all (fun (name, _) => !zones.contains name && leadsToZone l.links.length.succ name) &&
    l.zones.all fun z => z.eras.all (fun era => match era.saving with | .rules name => l.rules.contains name | _ => true) && z.isSound rules
end Intl.Zones
