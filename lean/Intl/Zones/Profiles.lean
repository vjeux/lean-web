import Intl.Zones.Answers
import Intl.Zones.Gen.Icu
import Intl.Zones.Gen.Icu2025c
import Intl.Zones.Gen.Icu2026e
import Intl.Zones.Gen.Icu2026f
import Intl.Zones.Gen.V2025c
import Intl.Zones.Gen.V2026e
import Intl.Zones.Gen.V2026f

/-!
# The time zones of each profile

Every engine brings its own version of the time zone database (spec 012 FR8; `tests/profiles/time-zone-*.js` shows what each has), and none has the zone `Factory`, which stands for a
machine that nobody has set up.
-/

namespace Intl.Zones

open EcmaEngine

/-- Four zones for the federal rules of the United States, with the city whose name the engines use for each. They were links from 2024b to 2026c. -/
def federal : List (String × String) :=
  [("EST5EDT", "America/New_York"), ("CST6CDT", "America/Chicago"), ("MST7MDT", "America/Denver"), ("PST8PDT", "America/Los_Angeles")]

/-- The names that only ICU has. A formatter of V8 knows them, and Temporal doesn't there; JavaScriptCore has two of them everywhere, and the others in lists alone. -/
def namesOfIcu : List String :=
  let lines := (({} : Lines).add Gen.Icu.zones)
  (lines.zones.map (·.name) ++ lines.links.map (·.1)).filter (· != "Etc/Unknown")

/-- A version of the database with the lines of another file behind its own. -/
def Source.with (s : Source) (more : String) : Source := { s with main := s.main ++ [more] }

/-- The zones of a version of the database, read when somebody asks for the first time: none where a line says nothing, or nothing that the manual allows (`Lines.isSound`), for then
a name would be missing without a word. -/
def zonesOf (source : Unit → Source) (naming : Naming → Naming) (byIcu : Option (Unit → Directory) := none) : Thunk (Option Zoned) :=
  Thunk.mk fun _ =>
    let source := source ()
    if source.lines.isSound then some { database := .of source (naming { countryOf := source.countries.of }), byIcu := byIcu.map Thunk.mk } else none

/-- The newest version, as ECMA-402 names its zones. An engine with it has ICU's words for them. -/
def published : Thunk (Option Zoned) := zonesOf (fun _ => Gen.V2026f.source) id (some fun _ => directoryByIcu Gen.Icu.V2026f.zones Gen.Icu.V2026e.groups)

/-- V8 calls the four by the names of their cities, and has the clocks of the database for them. Only its formatters know ICU's own names. -/
def v8 : Thunk (Option Zoned) := zonesOf (fun _ => Gen.V2026e.source.with Gen.Icu.zones) ({ · with merged := federal, refused := ["Factory", "Etc/Unknown"], hidden := namesOfIcu }) (some fun _ => directoryByIcu Gen.Icu.V2026e.zones Gen.Icu.V2026e.groups)

/-- For SpiderMonkey the four are links. -/
def spidermonkey : Thunk (Option Zoned) := zonesOf (fun _ => Gen.V2026f.source) ({ · with linked := federal, refused := ["Factory"] }) (some fun _ => directoryByIcu Gen.Icu.V2026f.zones Gen.Icu.V2026e.groups)

/-- JavaScriptCore has the names of the database, and two of ICU's. -/
def javascriptcore : Thunk (Option Zoned) := zonesOf (fun _ => Gen.V2025c.source.with Gen.Icu.zones) ({ · with refused := ["Factory", "Etc/Unknown"], hidden := namesOfIcu.filter fun name => !["Canada/East-Saskatchewan", "US/Pacific-New"].contains name }) (some fun _ => directoryByIcu Gen.Icu.V2025c.zones Gen.Icu.V2025c.groups)

def ofProfile (p : Profile) : Option (Thunk (Option Zoned)) := match p.timeZones with
  | .utc => none
  | .published => some published
  | .v8 => some v8
  | .spidermonkey => some spidermonkey
  | .javascriptcore => some javascriptcore

/-- What a profile answers about time zones: nothing when it has UTC alone, and that it cannot when its database is not sound. -/
def answers (p : Profile) : Answers := fun operation args σ => match ofProfile p with
  | none => none
  | some zones =>
    if isAsked operation then match zones.get with
      | some zones => { zones with system := p.timeZone }.answers operation args σ
      | none => some (.error operation)
    else none

end Intl.Zones
