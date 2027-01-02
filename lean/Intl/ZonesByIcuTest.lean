import Intl.Zones.Formatter
import Intl.Zones.NamesByIcu
import Intl.Zones.Profiles

/-!
# Tests of ICU's time zones

What ICU's data say of zones beside the time zone database (`Intl.Zones.ByIcu`), and how each engine names the zone of a formatter with them. What the engines print is in `tests/profiles/names-of-a-time-zone.js`,
`zones-in-regions.js` and `zones-of-a-region.js`.
-/

namespace Intl.Zones

/-- The three updates of ICU's data, each with its version of the database. -/
def updates : List (Source × String × String) :=
  [(Gen.V2025c.source, Gen.Icu.V2025c.zones, Gen.Icu.V2025c.groups), (Gen.V2026e.source, Gen.Icu.V2026e.zones, Gen.Icu.V2026e.groups), (Gen.V2026f.source, Gen.Icu.V2026f.zones, Gen.Icu.V2026f.groups)]

/-- spec 017 FR12 (§11.5.5, `#Metazone_Names`): every line of ICU's data is read, each zone has standard offsets and a name of its own, each other name leads to one that has, and the zones of groups and regions are among them. -/
def linesOfIcu : Bool := updates.all fun (_, zones, groups) =>
  match (zones.splitOn "\n" ++ groups.splitOn "\n").foldlM Directory.addLine ({} : Directory) with
  | none => false
  | some d =>
    let isOwn (zone : String) : Bool := d.canonical[zone]? == some zone && d.standard.contains zone
    d.canonical.size > 590 && d.canonical.toList.all (fun (_, zone) => isOwn zone) && d.uses.toList.all (fun (zone, _) => isOwn zone) && d.preferred.toList.all (fun (_, zone) => isOwn zone) &&
      d.primary.length == 11 && d.primary.all isOwn && d.short.size == d.standard.size && d.iana.toList.all fun (zone, today) => isOwn zone && d.canonical[today]? == some zone

/-- spec 017 FR12 (§11.5.5): ICU has no time that is behind the standard one, as the database has for Ireland's winters and Morocco's Ramadan: at each change of each zone the clocks are ahead of ICU's standard offset or show it. The database alone
has such times in seven zones, by their names and links (`isBehindAlone`). -/
def neverBehind : Bool := updates.all fun (source, zones, groups) =>
  let (d, database) := (directoryByIcu zones groups, Database.of (source.with Gen.Icu.zones) { countryOf := fun _ => none })
  d.standard.toList.all fun (zone, _) => match database.find zone with
    | none => false
    | some T => T.transitions.toList.all fun x => match x.start with
      | none => true
      | some t => t > 2240000000 || match d.standardAt? zone t with
        | none => false
        | some standard => standard ≤ x.offset && x.offset - standard ≤ 3 * 3600

/-- spec 017 FR12 (§11.5.5): the zones of the database whose clocks are behind its own standard time at some time, which is what ICU has in another way. -/
def isBehindAlone : Bool := updates.all fun (source, _, _) =>
  let database := Database.of source { countryOf := fun _ => none }
  database.names.filter (fun name => (database.find name).any fun T => T.transitions.toList.any (·.save < 0)) ==
    ["Africa/Casablanca", "Africa/El_Aaiun", "Africa/Windhoek", "Eire", "Europe/Bratislava", "Europe/Dublin", "Europe/Prague"]

/-- What an engine has: its database and ICU's data. -/
def engine? (zoned : Thunk (Option Zoned)) : Option (Directory × Database) := zoned.get.bind fun z => z.byIcu.map fun d => (d.get, z.database)

/-- spec 017 FR12, FR8 (`names-of-a-time-zone`): which name a formatter of each engine has for a zone, and which one it gives: the given one in the letters of the database, the primary one, and that of ICU. -/
def zonesOfFormatters : Bool :=
  let names (names : EcmaEngine.ZoneNames) (zoned : Thunk (Option Zoned)) (asked : List String) : List String := match engine? zoned with
    | none => []
    | some (d, database) => asked.map fun name => ((keptName names database name false).map (shownName names d database)).getD "none"
  let asked := ["asia/calcutta", "Asia/Kolkata", "Etc/GMT", "gmt0", "Greenwich", "EST5EDT", "PST", "us/pacific-new", "Etc/Unknown", "Factory"]
  names .byIcu v8 asked == ["Asia/Calcutta", "Asia/Calcutta", "UTC", "UTC", "UTC", "EST5EDT", "America/Los_Angeles", "America/Los_Angeles", "none", "none"] &&
    names .primary spidermonkey asked == ["Asia/Kolkata", "Asia/Kolkata", "UTC", "UTC", "UTC", "America/New_York", "none", "none", "none", "none"] &&
    names .given javascriptcore asked == ["Asia/Calcutta", "Asia/Kolkata", "Etc/GMT", "GMT0", "Greenwich", "EST5EDT", "none", "US/Pacific-New", "none", "none"] &&
    -- For a Temporal object SpiderMonkey keeps its name, and V8 has none that Temporal doesn't have.
    (match engine? spidermonkey, engine? v8 with
      | some (_, database), some (_, other) => keptName .primary database "Asia/Calcutta" true == some "Asia/Calcutta" && keptName .byIcu other "PST" true == none && keptName .byIcu other "GMT" true == some "UTC"
      | _, _ => false)

/-- spec 017 FR8, FR16 (`zones-in-regions`, `zones-of-a-region`): the zones that V8 lists are those in a region, by their names in ICU's data, and those of a region have the same names; what is nowhere is in 001. -/
def zonesOfLists : Bool := match engine? v8, engine? javascriptcore with
  | some (d, database), some (e, other) =>
    let all := zonesInRegions d database
    all.length == 418 && all.contains "Asia/Calcutta" && !all.contains "Asia/Kolkata" && !all.contains "Etc/UTC" && !all.contains "PST" &&
      ownNamesIn d database "UA" == ["Europe/Kiev", "Europe/Simferopol"] && ownNamesIn e other "ER" == ["Africa/Asmera"] && ownNamesIn d database "ZZ" == [] &&
      (ownNamesIn d database "001").filter (·.endsWith "EST5EDT") == ["EST5EDT", "SystemV/EST5EDT"] && (ownNamesIn e other "001").filter (·.endsWith "EST5EDT") == ["SystemV/EST5EDT"] &&
      !(ownNamesIn d database "001").contains "Etc/Unknown" && ((ownNamesIn d database "001").length + all.length == (ownNames d database).length)
  | _, _ => false

/-- spec 017 FR12 (`#Time_Zone_Goals`, as ICU does): whether clocks show standard time for half a year before and behind an instant: in Brazil's islands not in a July between two summers, and in Winnipeg never again once it stays on summer time. -/
def steadyTimes : Bool := match engine? v8 with
  | none => false
  | some (d, database) =>
    let steady (zone : String) (t : Int) : Bool := (database.find zone).any fun T => isSteadyAt d zone T t
    let day (year : Int) (month day : Nat) : Int := daysFromCivil year month day * 86400
    steady "America/Noronha" (day 1999 7 9) == false && steady "America/Noronha" (day 2004 1 20) && steady "Asia/Tokyo" (day 2020 1 1) && !steady "Europe/Paris" (day 2020 1 1) && !steady "Europe/Paris" (day 2420 1 1) &&
      !steady "Europe/Dublin" (day 2020 1 1) && !steady "America/Winnipeg" (day 2026 1 20) && !steady "Africa/Casablanca" (day 2027 1 20) && steady "Africa/Casablanca" (day 2027 4 20)

#guard linesOfIcu
#guard neverBehind
#guard isBehindAlone
#guard zonesOfFormatters
#guard zonesOfLists
#guard steadyTimes

end Intl.Zones
