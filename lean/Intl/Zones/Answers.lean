import Ecma.Notation.Program
import EcmaEngine.Answers
import Intl.Zones.ByIcu

/-!
# What an implementation with time zones answers

ECMA-262 leaves to an implementation which time zones there are, how far their clocks are from universal time and when that changes (§21.4.1.19 to §21.4.1.24; Temporal,
`sec-time-zone-identifiers` and the two operations for transitions). The steps that the texts have for these operations are those of an implementation that knows UTC alone, so a program
that has more leaves them out (`withZones`), and the model answers with the zones of the time zone database.
-/

namespace Intl.Zones

open Ecma EcmaEngine

/-- The time zones of an implementation, by the names that it knows. -/
structure Zoned where
  database : Database
  /-- What ICU's data say of zones with this version of the database, for an engine that has them. -/
  byIcu : Option (Thunk Directory) := none
  /-- The time zone of the environment. -/
  system : Utf16 := u%"UTC"

/-! ## Values -/

/-- A name of a time zone: these have characters of ASCII alone, and a text with any other one is none. -/
def nameOfUnits (units : List Nat) : Option String :=
  if units.all (· < 128) then some (String.ofList (units.map Char.ofNat)) else none

def nameIn : Val sorts → Option String
  | .str s => nameOfUnits s.units
  | _ => none

def textOf (name : String) : Val sorts := .str (Text.ofUnits (name.toList.map Char.toNat))

/-- Nanoseconds in a second. -/
def perSecond : Int := 1000000000

/-- A List of values, new in the store. -/
def listOf (vs : List (Val sorts)) (σ : Store) : Val sorts × Store :=
  match σ.alloc n%"List" [] with
  | (r, σ) => (.list r, σ.setElems r vs)

/-- The integers of these fields of a Record. -/
def integersOf (σ : Store) (r : Ref) (names : List Name) : Option (List Int) :=
  names.mapM fun f => match σ.field r f with
    | .math (.int n) => some n
    | _ => none

/-- The time on a clock, in nanoseconds from the epoch as if it were universal time: from the year, the month, the day and the six parts of the time. -/
def clockOf : List Int → Option Int
  | [year, month, day, hour, minute, second, ms, us, ns] =>
    some ((((((daysFromCivil year month.toNat day.toNat * 24 + hour) * 60 + minute) * 60 + second) * 1000 + ms) * 1000 + us) * 1000 + ns)
  | _ => none

/-- The time that arguments say: nine numbers (§21.4.1.21), or an ISO Date-Time Record, whose fields Temporal asks for instead. -/
def clockIn (σ : Store) : List (Val sorts) → Option Int
  | [.record r] => match σ.field r n%"ISODate", σ.field r n%"Time" with
    | .record date, .record time => do
      let date ← integersOf σ date [n%"Year", n%"Month", n%"Day"]
      let time ← integersOf σ time [n%"Hour", n%"Minute", n%"Second", n%"Millisecond", n%"Microsecond", n%"Nanosecond"]
      clockOf (date ++ time)
    | _, _ => none
  | args => do clockOf (← args.mapM fun | .math (.int n) => some n | _ => none)

/-! ## The operations -/

/-- The instants at which clocks show a time, in nanoseconds: whole seconds are the same for all of them. -/
def instantsAt (T : Timeline) (clock : Int) : List Int :=
  (instantsOf T (clock.fdiv perSecond)).map (· * perSecond + clock.fmod perSecond)

/-- The first instant behind another one at which the offset changes, or the last one before it, in nanoseconds, where time values reach (§21.4.1.1). -/
def changeNear (T : Timeline) (isNext : Bool) (ns : Int) : Option Int :=
  let found := if isNext then T.next? (ns.fdiv perSecond) else T.last? ((ns - 1).fdiv perSecond)
  (found.map (· * perSecond)).filter fun ns => ns.natAbs ≤ 8640000000000000000000

/-- An answer that gives a value and leaves the store as it is. -/
def value (v : Val sorts) (σ : Store) : Option (Except Name (Val sorts × Store)) := some (.ok (v, σ))

/-- The operations that ask about time zones. All else needs no database. -/
def isAsked (operation : Name) : Bool :=
  [n%"GetNamedTimeZoneOffsetNanoseconds", n%"GetNamedTimeZoneEpochNanoseconds", n%"GetNamedTimeZoneNextTransition", n%"GetNamedTimeZonePreviousTransition",
    n%"hasOnlyUtc", n%"timeZoneIdentifiers", n%"primaryTimeZone", n%"systemTimeZone", n%"instantsBefore", n%"timeZoneName"].any (Nat.beq operation)

/-- What an implementation with these zones answers to an operation, by its name. -/
def Zoned.answers (Z : Zoned) : Answers := fun operation args σ =>
  let zone (name : Val sorts) : Option Timeline := (nameIn name).bind Z.database.find
  if Nat.beq operation n%"GetNamedTimeZoneOffsetNanoseconds" then match args with
    | [name, .big ns] => (zone name).bind fun T => value (.math (.int ((transitionAt T (ns.fdiv perSecond)).offset * perSecond))) σ
    | _ => none
  else if Nat.beq operation n%"GetNamedTimeZoneEpochNanoseconds" then match args with
    | name :: time => (zone name).bind fun T => (clockIn σ time).bind fun clock => some (.ok (listOf ((instantsAt T clock).map .big) σ))
    | _ => none
  else if Nat.beq operation n%"GetNamedTimeZoneNextTransition" || Nat.beq operation n%"GetNamedTimeZonePreviousTransition" then match args with
    | [name, .big ns] => (zone name).bind fun T =>
      value (match changeNear T (Nat.beq operation n%"GetNamedTimeZoneNextTransition") ns with | some at_ => .big at_ | none => .null) σ
    | _ => none
  else if Nat.beq operation n%"hasOnlyUtc" then value (.bool false) σ
  else if Nat.beq operation n%"timeZoneIdentifiers" then some (.ok (listOf (Z.database.names.map textOf) σ))
  else if Nat.beq operation n%"primaryTimeZone" then match args with
    | [name] => ((nameIn name).bind Z.database.primary).bind fun primary => value (textOf primary) σ
    | _ => none
  else if Nat.beq operation n%"systemTimeZone" then value (.str (Text.ofLiteral Z.system)) σ
  -- What a zone is called in words is in no database: only UTC has a name here (`EcmaEngine.Profile.utcName`).
  else if Nat.beq operation n%"timeZoneName" then if Z.system == u%"UTC" then none else some (.error n%"timeZoneName")
  else if Nat.beq operation n%"instantsBefore" then match args with
    -- The last time that clocks show before they jump over `t` is that of the millisecond before the jump.
    | [name, .num t] => (zone name).bind fun T => match Binary64.toMath t with
      | some (.int ms) => (T.jumpOver? (ms.fdiv 1000)).bind fun (jump, _) => some (.ok (listOf [.big (jump * perSecond - 1000000)] σ))
      | _ => none
    | _ => none
  else none

/-- The operations that an implementation with time zones answers although the texts have steps for them. -/
def ofZones : List Name :=
  [n%"GetNamedTimeZoneOffsetNanoseconds", n%"GetNamedTimeZoneEpochNanoseconds", n%"GetNamedTimeZoneNextTransition", n%"GetNamedTimeZonePreviousTransition"]

/-- A program whose implementation has time zones. -/
def withZones (p : Notation.Program) : Notation.Program := p.leave ofZones

end Intl.Zones
