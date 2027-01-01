import EcmaEngine.LocaleChoices
import Intl.Zones.Names

/-!
# The time zone of a formatter

With Temporal a formatter keeps the name of a time zone that it was given, in the letters of the time zone database (`sec-createdatetimeformat` of the proposal). SpiderMonkey keeps the primary name, and V8 goes by ICU: that has some
names of its own, and calls a zone by the name that the locale data have for it, which never changes, `Asia/Calcutta` (`names-of-a-time-zone`).
-/

namespace Intl.Zones

/-- The names of Greenwich that V8 takes for `UTC` before it asks ICU. The others, `Etc/Greenwich` and `Etc/GMT0`, keep the words of Greenwich Mean Time. V8 was asked for each of them, and three of them were
seen in its `js-date-time-format.cc` on Jan 1 2027. -/
def takenForUtc : List String := ["GMT", "Etc/UTC", "Etc/GMT", "Etc/UCT", "GMT0", "GMT+0", "GMT-0"]

/-- The name that ICU has for a zone, by any name of it: that of its data for it, or for the zone that it is a link to, or else that zone. Seen in ICU's `zonemeta.cpp` on Jan 1 2027 and confirmed by asking: V8 gives it for each of the 639
names that the database and ICU have (`names-of-a-time-zone`). -/
def nameByIcu (d : Directory) (database : Database) (name : String) : String := match d.canonical[name]? with
  | some canonical => canonical
  | none => let zone := (database.target name).getD name; (d.canonical[zone]?).getD zone

/-- The names that are ICU's own ones for a zone, in the order of their code units. -/
def ownNames (d : Directory) (database : Database) : List String :=
  ((database.names ++ database.naming.hidden).filter fun name => nameByIcu d database name == name).mergeSort (· ≤ ·)

/-- ICU's own names of the zones in a region: the world, 001, has those that are nowhere. -/
def ownNamesIn (d : Directory) (database : Database) (region : String) : List String := (ownNames d database).filter fun name => (d.region[name]?).getD "001" == region

/-- Which name a formatter keeps for its time zone. `isOfAnObject` is for that of a Temporal object whose text it makes, which stays as it is in SpiderMonkey. -/
def keptName (names : EcmaEngine.ZoneNames) (database : Database) (name : String) (isOfAnObject : Bool) : Option String :=
  let own (names : List String) : Option String := names.find? fun own => own.toLower == name.toLower
  match names with
  | .given => own database.names
  | .primary => (own database.names).map fun name => if isOfAnObject then name else (database.primary name).getD name
  | .byIcu => (own (if isOfAnObject then database.names else database.names ++ database.naming.hidden)).map fun name => if takenForUtc.contains name then "UTC" else name

/-- Which name it gives for a zone that it has kept. -/
def shownName (names : EcmaEngine.ZoneNames) (d : Directory) (database : Database) (name : String) : String := match names with
  | .byIcu => if ["Etc/UTC", "Etc/GMT"].contains (nameByIcu d database name) then "UTC" else nameByIcu d database name
  | _ => name

/-- The zones that V8 gives for `Intl.supportedValuesOf("timeZone")`: ICU's own names of those that are in a region. -/
def zonesInRegions (d : Directory) (database : Database) : List String := (ownNames d database).filter d.region.contains

end Intl.Zones
