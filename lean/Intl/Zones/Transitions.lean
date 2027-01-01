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
  let y := if month ≤ 2 then year - 1 else year
  let era := y.fdiv 400
  let yearOfEra := y - era * 400
  let dayOfYear : Int := (153 * ((month + 9) % 12) + 2) / 5 + (day : Int) - 1
  era * 146097 + (yearOfEra * 365 + yearOfEra / 4 - yearOfEra / 100 + dayOfYear) - 719468

/-- The year of a day. -/
def yearOfDay (days : Int) : Int :=
  let guess := (days * 400).fdiv 146097 + 1970
  if daysFromCivil (guess + 1) 1 1 ≤ days then guess + 1 else if days < daysFromCivil guess 1 1 then guess - 1 else guess

/-- The day of the week of a day, from 0 for Sunday. -/
def weekdayOf (days : Int) : Nat := ((days + 4).emod 7).toNat

def isLeap (year : Int) : Bool := year.emod 4 == 0 && (year.emod 100 != 0 || year.emod 400 == 0)

def daysInMonth (year : Int) (month : Nat) : Nat :=
  if month == 2 then (if isLeap year then 29 else 28) else if [4, 6, 9, 11].contains month then 30 else 31

/-- The day that a rule means in a month of a year. It can be one of the month before or after. -/
def Day.days (d : Day) (year : Int) (month : Nat) : Int :=
  match d with
  | .number n => daysFromCivil year month n
  | .last weekday =>
    let last := daysFromCivil year month (daysInMonth year month)
    last - ((weekdayOf last + 7 - weekday) % 7 : Nat)
  | .onOrAfter weekday n =>
    let first := daysFromCivil year month n
    first + ((weekday + 7 - weekdayOf first) % 7 : Nat)
  | .onOrBefore weekday n =>
    let last := daysFromCivil year month n
    last - ((weekdayOf last + 7 - weekday) % 7 : Nat)

/-- The instant that a day and a time are, where the standard offset is `offset` and the clocks are `save` ahead of it. -/
def instant (days : Int) (time : Time) (offset save : Int) : Int :=
  let clock := days * 86400 + time.seconds
  match time.clock with
  | .wall => clock - offset - save
  | .standard => clock - offset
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

/-- What a FORMAT gives: letters for `%s`, the offset for `%z` in the shortest form that has all of it, and one of two names around a `/`. -/
def nameOf (format letters : String) (offset : Int) (isDaylight : Bool) : String :=
  match format.splitOn "/" with
  | [standard, daylight] => if isDaylight then daylight else standard
  | _ =>
    let n := offset.natAbs
    let digits := twoDigits (n / 3600) ++ (if n % 3600 == 0 then "" else twoDigits (n / 60 % 60) ++ if n % 60 == 0 then "" else twoDigits (n % 60))
    putFor "%z" ((if offset < 0 then "-" else "+") ++ digits) (putFor "%s" letters format)

/-- The first year from which on only rules that go on for ever hold, each of them from there on. -/
def settled (rules : List Rule) : Int :=
  rules.foldl (fun year r => max year ((r.last.map (· + 1)).getD r.first)) ((rules.head?.map (·.first)).getD 1970)

/-- For how many years from there on these rules are worked out: the 400 after which the calendar repeats itself, and with it the rules, and some at both ends, so that
whoever looks for the change before an instant or behind it finds it. -/
def workedOut : Int := 404

/-- The rules that hold in a year, each with the day it means there. -/
def rulesIn (rules : List Rule) (year : Int) : List (Int × Rule) :=
  rules.filterMap fun r => if r.first ≤ year && (r.last.all (year ≤ ·)) then some (r.day.days year r.month, r) else none

/-- What is known while the rules of an era are applied one after the other. -/
structure Applied where
  /-- By how much the clocks are ahead of standard time. -/
  save : Int := 0
  /-- What the era begins with, as soon as that is known. -/
  opening : Option (Int × Bool × String) := none
  transitions : List Transition := []
  /-- Whether the era has ended. -/
  isOver : Bool := false

/-- When an era ends, with the clocks as they are then. -/
def Until.instant (u : Until) (offset save : Int) : Int := Zones.instant (u.day.days u.year u.month) u.time offset save

/-- Apply a rule on the day that it means. A rule before the era begins only says how the clocks are when it does. -/
def apply (era : Era) (start : Option Int) (a : Applied) (day : Int) (r : Rule) : Applied :=
  if a.isOver then a
  else
    let at_ := instant day r.time era.offset a.save
    if era.ends.any fun u => u.instant era.offset a.save ≤ at_ then { a with isOver := true }
    else
      let name := nameOf era.format r.letters (era.offset + r.save) r.isDaylight
      if start.any (at_ < ·) then { a with save := r.save, opening := some (r.save, r.isDaylight, name) }
      else
        let isOpening := start == some at_
        { a with save := r.save, opening := if isOpening then some (r.save, r.isDaylight, name) else a.opening
                 transitions := if isOpening then a.transitions
                   else { start := some at_, offset := era.offset + r.save, save := r.save, isDaylight := r.isDaylight, name } :: a.transitions }

/-- The rules of a list of years, in the order in which they come. -/
def inOrder (rules : List Rule) (years : List Int) : List (Int × Rule) :=
  years.flatMap fun year => (rulesIn rules year).mergeSort fun a b => a.1 * 86400 + a.2.time.seconds ≤ b.1 * 86400 + b.2.time.seconds

/-- The transitions of an era that begins at `start`, and when it ends. -/
def Era.transitions (era : Era) (rules : String → List Rule) (start : Option Int) : List Transition × Option Int :=
  let fixed (save : Int) (isDaylight : Bool) : List Transition × Option Int :=
    ([{ start, offset := era.offset + save, save, isDaylight, name := nameOf era.format "" (era.offset + save) isDaylight }], era.ends.map (·.instant era.offset save))
  match era.saving with
  | .none => fixed 0 false
  | .fixed save isDaylight => fixed save isDaylight
  | .rules name =>
    let own := rules name
    let first := own.foldl (fun y r => min y r.first) (own.head?.map (·.first) |>.getD 1970)
    let last := match era.ends with
      | some u => u.year
      | none => max (settled own) (start.elim (settled own) fun t => yearOfDay (t.fdiv 86400)) + workedOut
    -- A rule that goes on has long begun when an era begins: what holds then is the last one before it.
    let from_ := match start with
      | some t => max first (min (yearOfDay (t.fdiv 86400) - 1) last)
      | none => first
    -- Rules that stopped before that are looked for as far back as they are.
    let years := (List.range ((last - from_).toNat + 1)).map fun (i : Nat) => from_ + (i : Int)
    let before := match start with
      | some _ => (own.filter fun (r : Rule) => r.last.any (· < from_)).filterMap fun (r : Rule) => r.last.map fun y => (r.day.days y r.month, r)
      | none => []
    let before := before.mergeSort fun a b => a.1 ≤ b.1
    let result := (before ++ inOrder own years).foldl (init := ({} : Applied)) fun a (day, r) => apply era start a day r
    -- Without a rule before it an era begins with standard time, as the first rule for that has it.
    let standard := ((inOrder own years).find? fun (_, r) => !r.isDaylight).map (·.2)
    let usual := (standard.map (·.save)).getD 0
    let (save, isDaylight, name) := result.opening.getD (usual, false, nameOf era.format ((standard.map (·.letters)).getD "") (era.offset + usual) false)
    ({ start, offset := era.offset + save, save, isDaylight, name } :: result.transitions.reverse, era.ends.map (·.instant era.offset result.save))

/-- A transition behind others, of which the last one is the first here. Where the clocks do not show a later time than they did at the last transition, the two are
one: a rule that comes at the midnight at which an era begins. -/
def addTransition (t : Transition) : List Transition → List Transition
  | last :: before :: more => match t.start, last.start with
    | some at_, some previous =>
      if at_ + last.offset ≤ previous + before.offset then { t with start := some previous } :: before :: more
      else t :: last :: before :: more
    | _, _ => t :: last :: before :: more
  | all => t :: all

/-- Whether the rules of a line of a zone go on for ever. -/
def Era.goesOn (era : Era) (rules : String → List Rule) : Bool := era.ends.isNone && match era.saving with
  | .rules name => (rules name).any (·.last.isNone)
  | _ => false

/-- All transitions of a zone that are worked out, in their order. -/
def Zone.transitions (z : Zone) (rules : String → List Rule) : List Transition :=
  let (all, _) := z.eras.foldl (init := (([] : List Transition), (none : Option Int))) fun (all, start) era =>
    let (own, ends) := era.transitions rules start
    (own.foldl (fun all t => addTransition t all) all, ends)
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
  { transitions := (z.transitions rules).toArray, goesOn := (z.eras.getLast?).any (·.goesOn rules) }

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

/-- The instants at which two rules of a line of a zone take effect together, and those at which two of its lines end. The manual calls both an error (FILES). -/
def Zone.clashes (z : Zone) (rules : String → List Rule) : List Int :=
  let twice (all : List Int) : List Int :=
    let all := all.mergeSort (· ≤ ·)
    ((all.zip (all.drop 1)).filter fun (one, next) => one == next).map (·.1)
  let (ofRules, ends, _) := z.eras.foldl (init := (([] : List Int), ([] : List Int), (none : Option Int))) fun (ofRules, ends, start) era =>
    let (own, last) := era.transitions rules start
    (ofRules ++ twice (own.filterMap (·.start)), ends ++ last.toList, last)
  ofRules ++ twice ends

/-- Whether lines say something for every name that they have, and nothing twice: each is of one of the three kinds, a name is that of one zone or link, a link leads to a zone at last, the rules of a
zone are there, and no two of its changes come together. What the manual leaves open or calls an error is one of these. -/
def Lines.isSound (l : Lines) : Bool :=
  let zones := l.zones.foldl (init := (∅ : Std.HashSet String)) fun all z => all.insert z.name
  let links := l.links.foldl (init := (∅ : Std.HashMap String String)) fun all (name, target) => all.insert name target
  let rec leadsToZone : (fuel : Nat) → String → Bool
    | 0, _ => false
    | fuel + 1, name => zones.contains name || (links[name]?).any (leadsToZone fuel)
  let rules (name : String) : List Rule := (l.rules[name]?).getD []
  l.refused.isEmpty && !l.isOpen && zones.size == l.zones.length && links.size == l.links.length && l.links.all (fun (name, _) => !zones.contains name && leadsToZone l.links.length.succ name) &&
    l.zones.all fun z => z.eras.all (fun era => match era.saving with | .rules name => l.rules.contains name | _ => true) && (z.clashes rules).isEmpty
end Intl.Zones
