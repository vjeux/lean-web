import Intl.Model
import Intl.Syntax.Editions
import Intl.Zones.Profiles

/-!
# What a profile has of ECMA-402

The implementation that a profile runs with the locale data (spec 017 FR5): what the engines choose where UTS #35 and ECMA-402 leave a choice.
-/

namespace Run

open EcmaEngine (Profile)

/-- The implementation of ECMA-402 that a profile has, from the locale data. All engines have ordinary spaces in times where the data has narrow ones since CLDR 42, and find names and patterns as ICU does; so does the
profile of test262, which asks for `€` where the locale has no narrow symbol of its own. The time zones are those of the profile. There is no implementation where their database is not sound, and none for a version of the
locale data that nobody has looked at. -/
def implementation (p : Profile) (data : Intl.Data.Release) : Except String Intl.Implementation :=
  match (Intl.Zones.ofProfile p).bind Thunk.get, Intl.Syntax.textsOf? data.version with
  | none, _ => .error "the profile has no time zones"
  | _, none => .error s!"nothing says how the locale data {data.version} are read"
  | some zones, some texts =>
    .ok { Intl.Implementation.ofRelease texts data zones.database "en-US" (fun c => if c == '\u202F' || c == '\u2009' && !p.locales.hasThinSpaces then ' ' else c) p.locales (asIcu := true) with
      zoneChoices := { asIcu := true } }

/-- The same data as UTS #35 says that they are read, with no character of them changed and none of what an engine chooses: what the tests of the locale data themselves are about. The time zones are the newest ones. -/
def byTheText (data : Intl.Data.Release) : Except String Intl.Implementation :=
  match Intl.Zones.published.get, Intl.Syntax.textsOf? data.version with
  | none, _ => .error "the time zones are not sound"
  | _, none => .error s!"nothing says how the locale data {data.version} are read"
  | some zones, some texts => .ok (Intl.Implementation.ofRelease texts data zones.database "en-US")

/-- Read the file that `cldr data` writes. -/
def readLocales (file : String) : IO (Except String Intl.Data.Release) := do
  return (Intl.Data.Release.read (← IO.FS.readBinFile file)).mapError fun why => s!"{file}: {why}"

end Run
