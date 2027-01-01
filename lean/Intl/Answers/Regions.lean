import Intl.Answers.Values
import Intl.Implementation

/-!
# Answers about regions

What a locale prefers, for the methods of Intl.Locale (§15.5.9 to §15.5.17). The steps of the text say which region is asked.
-/

namespace Intl.Answers

open Ecma Regions

variable {O : Ops}

/-- What a region has, asked by its code. -/
def ofRegion (operation : Name) (answer : String → Answer O) : Operation O
  | [region] => match textOf region with
    | some region => answer region
    | none => .missing operation
  | _ => .missing operation

/-- `CalendarPreferenceOf ( _region_ )`: those of its calendars that are available. V8 and JavaScriptCore give all that the locale data have, the older names of some and `islamic` among them. -/
def calendarsIn (I : Implementation) (region : String) : List String :=
  let all := (calendars? I region <|> calendars? I "001").getD []
  if I.choices.regionsAsData then all else all.filter calendarNames.contains

/-- `HourCyclePreferenceOf ( _locale_, _region_ )`: those of the language of the locale in that region, or else those of the region, or of the world (`#Time_Data`). V8 and JavaScriptCore give the first of them alone. -/
def hourCyclesIn (I : Implementation) : Operation O
  | [locale, region] => orMissing n%"HourCyclePreferenceOf" (do
    let id ← Locale.Id.read I.grammars.core (← textOf locale)
    let all := ((Data.regionChain I.aliases.likely id.language (some (← textOf region))).findSome? (cyclesIn? I.data)).getD []
    some (.texts (if I.choices.regionsAsData then all.take 1 else all)))
  | _ => .missing n%"HourCyclePreferenceOf"

/-- `LineOrderOf ( _script_ )` -/
def lineOrderOf (I : Implementation) : Operation O :=
  ofRegion n%"LineOrderOf" fun script => .pure (.enum (match isRightToLeft? I.data script with
    | some true => n%"right-to-left"
    | some false => n%"left-to-right"
    | none => n%"other"))

/-- `DirectionByIcu ( _locale_ )`: the direction of the script, and left to right for one that nobody knows; or that of the layout in the data of the locale, and left to right where it has none (`direction-of-a-locale`). -/
def directionByIcu (I : Implementation) : Operation O := ofRegion n%"DirectionByIcu" fun locale =>
  let id := ((Locale.Id.read I.grammars.core locale).map (·.language)).getD {}
  let isRightToLeft : Bool := match I.choices.hasDirectionOfLayout with
    | true => ((openedFor? I id).bind (orientation? I)).any (·.1 == .rightToLeft)
    | false => ((id.script <|> (Locale.addLikely I.aliases.likely id).bind (·.script)).bind fun script => isRightToLeft? I.data (Locale.titleCase script)).getD false
  .text (if isRightToLeft then "rtl" else "ltr")

/-- The first day of the week of a locale and the days of its weekend, from 1 for Monday. -/
def weekOf? (I : Implementation) (locale : String) : Option (Nat × List Nat) := do
  let id ← Locale.Id.read I.grammars.core locale
  some (← firstDayOf I id, ← weekend? I.data (regionOf I id))

/-- `WeekInfoOf ( _locale_ )` -/
def weekInfoOf (I : Implementation) : Operation O := ofRegion n%"WeekInfoOf" fun locale =>
  let number (n : Nat) : Answer O := .pure (.num (O.numOf (.int n)))
  match weekOf? I locale with
  | some (first, weekend) => .record n%"WeekInfo Record" [(n%"FirstDay", number first), (n%"Weekend", .listOf (weekend.map number))]
  | none => .missing n%"WeekInfoOf"

def ofRegions (I : Implementation) : List (Name × Operation O) :=
  [(n%"HasCalendarPreference", ofRegion n%"HasCalendarPreference" fun region => .bool (calendars? I region).isSome),
    (n%"CalendarPreferenceOf", ofRegion n%"CalendarPreferenceOf" fun region => .texts (calendarsIn I region)),
    (n%"HasTimeData", ofRegion n%"HasTimeData" fun region => .bool (cyclesIn? I.data region).isSome),
    (n%"HourCyclePreferenceOf", hourCyclesIn I),
    (n%"LineOrderOf", lineOrderOf I), (n%"DirectionByIcu", directionByIcu I), (n%"WeekInfoOf", weekInfoOf I)]

end Intl.Answers
