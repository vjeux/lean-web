import Intl.Answers.Values
import Intl.Implementation
import Intl.Numbers.Format
import Intl.Zones.Formatter
import Intl.Zones.NamesByIcu

/-!
# Answers about time zones

The time zones of an implementation (§6.5.1), their offsets, for the operations that ECMA-262 leaves to it too (§21.4.1), and what a locale calls them
(§11.5.5).
-/

namespace Intl.Answers

open Ecma Zones

variable {O : Ops}

/-- What has an answer for one name. -/
def ofName (operation : Name) (answer : String → Answer O) : Operation O
  | [name] => orMissing operation ((textOf name).map answer)
  | _ => .missing operation

/-- `AvailableNamedTimeZoneIdentifiers ( )`: what the steps of the text give, worked out once for each name. -/
def availableZones (I : Implementation) : Answer O :=
  .listOf (I.zones.names.map fun name => .record n%"Time Zone Identifier Record"
    [(n%"Identifier", .text name), (n%"PrimaryIdentifier", .text ((I.zones.primary name).getD name))])

/-- Seconds in the nanoseconds of the text. -/
def secondsOf (ns : Int) : Int := ns.fdiv 1000000000

/-- The integer that a value is, or that a BigInt stands for. -/
def wholeOf (v : Val O.toSorts) : Option Int :=
  match v with
  | .big b => some (O.bigInt b)
  | v => intOf v

/-- A named zone at an instant, as its name depends on it, by the text or as ICU has it. The text goes by the locale data alone; ICU knows what a name of the database is a link to, too. -/
def momentIn (I : Implementation) (zone : String) (seconds : Int) : Option Moment := do
  let d := I.directory.get
  let all ← I.zones.find zone
  some (if I.zoneChoices.asIcu then momentByIcu d (nameByIcu d I.zones zone) all seconds else momentOf d (d.canonicalName zone) all seconds)

/-- What a zone is called at an instant, in a form and long or short. -/
def calledAt (I : Implementation) (v : Zones.View) (moment : Moment) (seconds : Int) (isLong : Bool) (form : Form) : String :=
  if v.choices.asIcu then v.calledByIcu moment (agrees v.directory I.zones.find moment seconds) isLong form
  -- A name that the locale data don't know has the unknown zone for its zone, and that has no name and no place.
  else Dates.zoneText v moment "" (moment.zone != "Etc/Unknown") (if form == .generic then 'v' else 'z') (if isLong then 4 else 1)

/-- `IsInDaylightSavingTime ( _epochNs_, _calendar_, _timeZoneIdentifier_ )` -/
def isInDaylightSavingTime (I : Implementation) : Operation O
  | [ns, _, zone] => orMissing n%"IsInDaylightSavingTime" (do
    let seconds := secondsOf (← wholeOf ns)
    some (.bool ((momentIn I (← textOf zone) seconds).any (·.isDaylight))))
  | _ => .missing n%"IsInDaylightSavingTime"

/-- The offset that an identifier such as `+01:30` is, in seconds. -/
def offsetOf? (zone : String) : Option Int :=
  if zone.startsWith "+" then readAmount (zone.drop 1).toString else if zone.startsWith "-" then readAmount zone else none

/-- `TimeZoneInLocale ( _dateTimeFormat_, _timeZone_, _style_, _time_, _epochNanoseconds_ )` -/
def timeZoneInLocale (I : Implementation) : Operation O
  | [dtf, zone, style, _, ns] => fun σ => orMissing n%"TimeZoneInLocale" (do
    let tag ← textField σ dtf n%"Locale"
    let name ← nameOfTag I tag
    let digits := (((Numbers.digitSystems I.data).lookup (← textField σ dtf n%"NumberingSystem")).getD "0123456789").toList
    let withDigits (s : String) : String := s.map fun c => if c.isDigit then digits[c.toNat - '0'.toNat]?.getD c else c
    let region := ((Locale.Id.read I.grammars.core (withoutKeys tag)).map (countryOfLocale I.toLocales)).getD "001"
    let v : Zones.View := { I, directory := I.directory.get, name, region, withDigits, choices := I.zoneChoices }
    let (zone, style) := (← textOf zone, ← textOf style)
    let isLong := style.startsWith "long"
    -- All engines call an offset of 0 by the names of Greenwich Mean Time.
    let offset := offsetOf? zone
    let zone := if offset == some 0 then "Etc/GMT" else zone
    match offset.filter (· != 0) with
    | some offset => some (.text (v.offset isLong offset))
    | none =>
      let seconds := secondsOf (← wholeOf ns)
      let moment ← momentIn I zone seconds
      some (.text (if style.endsWith "Offset" then v.offset isLong moment.offset
        else calledAt I v moment seconds isLong (if style.endsWith "Generic" then .generic else if moment.isDaylight then .daylight else .standard)))) σ
  | _ => .missing n%"TimeZoneInLocale"

/-- `ZoneOfAFormatter ( _name_, _isOfAnObject_ )`: the name that a formatter keeps for its time zone, where the engine has it in another way than the text. -/
def zoneOfAFormatter (I : Implementation) : Operation O
  | [name, isOfAnObject] => match (textOf name).bind (keptName I.choices.zoneNames I.zones · (match isOfAnObject with | .bool b => b | _ => false)) with
    | some name => .text name
    | none => .pure (.enum n%"empty")
  | _ => .missing n%"ZoneOfAFormatter"

/-- `ShownNameOfZone ( _name_ )`: the name that a formatter gives for a zone that it has kept. -/
def shownNameOfZone (I : Implementation) : Operation O := ofName n%"ShownNameOfZone" fun name => .text (shownName I.choices.zoneNames I.directory.get I.zones name)

/-- `TimeZonesOfRegion ( _region_ )`: the primary names of the zones that `zone.tab` has for a region, or ICU's own names of those that it has there. -/
def zonesOfRegion (I : Implementation) (region : String) : List String :=
  if I.choices.zonesOfRegionByIcu then ownNamesIn I.directory.get I.zones region
  else
    let own := (I.zones.source.file "zone.tab").filterMap fun line => match tableFields line with
      | code :: _ :: zone :: _ => if code == region then some ((I.zones.primary zone).getD zone) else none
      | _ => none
    (own.mergeSort (· ≤ ·)).eraseReps

def ofZones (I : Implementation) : List (Name × Operation O) :=
  [(n%"AvailableNamedTimeZoneIdentifiers", fun _ => availableZones I), (n%"IsInDaylightSavingTime", isInDaylightSavingTime I), (n%"TimeZoneInLocale", timeZoneInLocale I),
    (n%"TimeZonesOfRegion", ofName n%"TimeZonesOfRegion" fun region => .texts (zonesOfRegion I region)), (n%"ZoneOfAFormatter", zoneOfAFormatter I),
    (n%"ShownNameOfZone", shownNameOfZone I), (n%"ZonesInRegions", fun _ => .texts (zonesInRegions I.directory.get I.zones)),
    -- What the steps of AvailableNamedTimeZoneIdentifiers ask.
    (n%"ZonesAndLinks", fun _ => .texts I.zones.names),
    (n%"IsLinkName", ofName n%"IsLinkName" fun name => .bool (I.zones.target name).isSome),
    (n%"ZoneOfLink", ofName n%"ZoneOfLink" fun name => orMissing n%"ZoneOfLink" ((I.zones.target name).map .text)),
    (n%"LinesOfTimeZoneFile", ofName n%"LinesOfTimeZoneFile" fun name => .texts (I.zones.source.file name)),
    (n%"CountryCodeOf", ofName n%"CountryCodeOf" fun name => .text ((I.zones.naming.countryOf name).getD "")),
    (n%"WaitsToReplace", ofName n%"WaitsToReplace" fun name => .bool (I.zones.naming.renamed.lookup name).isSome),
    (n%"RenamedIdentifierOf", ofName n%"RenamedIdentifierOf" fun name =>
      orMissing n%"RenamedIdentifierOf" ((I.zones.naming.renamed.lookup name).map .text))]

end Intl.Answers
