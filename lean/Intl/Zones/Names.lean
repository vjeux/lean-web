import Intl.Dates.Pattern
import Intl.Regions.Preferences
import Intl.Zones.Database

/-!
# What a locale calls a time zone

The names of time zones by UTS #35 Part 4, `#Using_Time_Zone_Names`, written from its sentences on Jan 2 2027: what the data say of zones and metazones, the two offsets by which a zone is in standard or daylight saving time, and the six formats with what is taken where
one has no name. The numbers in brackets are those of the sentences that each definition does, as `spec-data/uts35/49/marks.txt` counts them. What ICU does otherwise, and with it every engine, is `Intl.Zones.NamesByIcu`.
-/

namespace Intl.Zones

open Data (Path Step Element)

/-! ## The data -/

/-- A metazone that a zone belongs to, and when. Where the time zone database has it otherwise, the data say which offset is standard time and which one daylight saving time. [Metazone_Names/requirement-1/1] -/
structure Use where
  metazone : String
  first : Option Int
  last : Option Int
  standard : Option Int
  daylight : Option Int
deriving Repr, Inhabited

/-- What the locale data say of time zones for all locales. A metazone is a group of zones that have one name at some time, as those of Central Europe. [Metazone_Names/prose-1/1, 2; Metazones/prose-1/1, 2, prose-2/1, 2] -/
structure Directory where
  /-- The name of a zone in the data by each name of it: the first one in the list, `Asia/Calcutta` for `Asia/Kolkata` too, which stays when the database has another one. [Time_Zone_Identifiers/prose-7/1, prose-9/1; Time_Zone_Names/prose-2/1, 2] -/
  canonical : Std.HashMap String String := ∅
  /-- The same by the short name that an identifier has behind `-u-tz-`: `inccu`. [Time_Zone_Identifiers/prose-1/1 to 3] -/
  short : Std.HashMap String String := ∅
  /-- What the time zone database calls a zone today, by its name in the data, where that is another one: `Asia/Kolkata`. [Time_Zone_Identifiers/prose-7/2, prose-9/2] -/
  iana : Std.HashMap String String := ∅
  /-- The region of a zone, by its name in the data. -/
  region : Std.HashMap String String := ∅
  /-- The metazones of a zone, each for its time. [Metazone_Names/prose-2/2 to 5] -/
  uses : Std.HashMap String (List Use) := ∅
  /-- The zone that stands for a metazone in a region. The one in 001 is the golden zone, which stands for it everywhere else. [Time_Zone_Format_Terminology/prose-43/1, 2, prose-45, prose-49, prose-51] -/
  preferred : Std.HashMap (String × String) String := ∅
  /-- The zones that are called by the name of their region although it has others, as Shanghai's is China's. [Primary_Zones/requirement-1/1 to 4] -/
  primary : List String := []
  /-- How many zones a region has. -/
  count : Std.HashMap String Nat := ∅
  /-- The standard offset of a zone and the instant from which on it holds, the last one first, by its name in the data. Only ICU's data have it. -/
  standard : Std.HashMap String (List (Option Int × Int)) := ∅

/-- An instant such as `1991-10-27 07:00`, which is in UTC, in seconds [Metazone_Names/prose-3]. A day without a time is its first moment where something begins, and its last one, midnight at its end, where something ends (`#Date_Ranges`). -/
def readInstant (s : String) (isEnd : Bool := false) : Option Int :=
  let day : Option Int := match ((s.splitOn " ").headD "").splitOn "-" with
    | [year, month, day] => do some (daysFromCivil (← year.toInt?) (← month.toNat?) (← day.toNat?) * 86400)
    | _ => none
  match (s.splitOn " ")[1]? with
  | some time => do some ((← day) + (← readAmount time))
  | none => day.map (· + if isEnd then 86400 else 0)

/-- The region that a short name of a zone says: its own attribute, as for `ancur`, which is in CW, or else its first two letters where it has five. [Time_Zone_Identifiers/prose-3/1 to 4] -/
def regionOfType (e : Element) (name : String) : Option String :=
  e.attribute? "region" <|> if name.length == 5 then some ((name.take 2).toString.map Char.toUpper) else none

/-- A zone of the list, with all its names. -/
def Directory.addZone (d : Directory) (e : Element) : Directory :=
  match e.attribute? "name", Locale.words ((e.attribute? "alias").getD "") with
  | some name, zone :: others =>
    let canonical := (zone :: others).foldl (fun all other => all.insert other zone) d.canonical
    let iana := match e.attribute? "iana" with
      | some today => d.iana.insert zone today
      | none => d.iana
    let d := { d with canonical, iana, short := d.short.insert name zone }
    match regionOfType e name with
    | some region => { d with region := d.region.insert zone region, count := d.count.alter region fun n => some (n.getD 0 + 1) }
    | none => d
  | _, _ => d

def readUse (e : Element) : Option Use :=
  -- An offset such as `-07` is written like an amount but for its sign.
  let offset (s : String) : Option Int := readAmount (if s.startsWith "+" then (s.drop 1).toString else s)
  (e.attribute? "mzone").map fun metazone =>
    { metazone, first := (e.attribute? "from").bind readInstant, last := (e.attribute? "to").bind (readInstant · true)
      standard := (e.attribute? "stdOffset").bind offset, daylight := (e.attribute? "dstOffset").bind offset }

def directoryOf (r : Data.Release) : Directory :=
  let zones := (((r.root "bcp47/timezone").path ["keyword", "key"]).filter fun e => e.attribute? "name" == some "tz").flatMap (·.all "type")
  let d := zones.foldl Directory.addZone {}
  let metazones := r.root "supplemental/metaZones"
  let uses := (metazones.path ["metaZones", "metazoneInfo", "timezone"]).foldl (init := d.uses) fun all e => match e.attribute? "type" with
    | some zone => all.insert zone ((e.all "usesMetazone").filterMap readUse)
    | none => all
  let preferred := (metazones.path ["metaZones", "mapTimezones", "mapZone"]).foldl (init := d.preferred) fun all e =>
    match e.attribute? "other", e.attribute? "territory", e.attribute? "type" with
    | some metazone, some region, some zone => all.insert (metazone, region) zone
    | _, _, _ => all
  { d with uses, preferred, primary := (metazones.path ["primaryZones", "primaryZone"]).map (·.text) }

/-- The use of a metazone that holds for a zone at an instant: Knox in Indiana has Eastern Time from 1991 to 2006, and Central Time before and after. [Metazone_Names/prose-2/2, 3, prose-5/1, 2] -/
def Directory.use? (d : Directory) (zone : String) (t : Int) : Option Use :=
  ((d.uses[zone]?).getD []).find? fun u => u.first.all (· ≤ t) && u.last.all (t < ·)

/-- The name that the data have for a zone, by any name of it, and the one of the unknown zone for a name that they don't have. What a zone is called begins with that, for every format, and it is the long name of the zone. [Time_Zone_Goals/1/item-1/1, 2; Time_Zone_Identifiers/prose-4/1, 2] -/
def Directory.canonicalName (d : Directory) (zone : String) : String := (d.canonical[zone]?).getD "Etc/Unknown"

/-! ## Standard and daylight saving time -/

/-- The time that the clocks of a zone show at an instant: how far they are ahead of universal time, how far standard time is, and whether it is daylight saving time. -/
structure Offsets where
  clocks : Int
  standard : Int
  isDaylight : Bool
deriving DecidableEq, Repr, Inhabited

/-- Which of its offsets is standard time and which one daylight saving time say the data for some zones, as for Ireland, whose winter is standard time there. For all others the time zone database says it. [Metazone_Names/requirement-1/1, 2] -/
def offsetsAt (d : Directory) (zone : String) (x : Transition) (t : Int) : Offsets :=
  let ofDatabase : Offsets := { clocks := x.offset, standard := x.offset - x.save, isDaylight := x.isDaylight }
  match d.use? zone t with
  | some { standard := some standard, daylight := some daylight, .. } =>
    if x.offset == daylight then { clocks := x.offset, standard, isDaylight := true } else if x.offset == standard then { clocks := x.offset, standard, isDaylight := false } else ofDatabase
  | _ => ofDatabase

/-- 184 days, in seconds: no six months have more. -/
def halfYear : Int := 184 * 86400

/-- Whether neither the offset of a zone nor that of its daylight saving time is another one within 184 days before and behind an instant. [Time_Zone_Goals/2/item-4] -/
def hasOneTime (d : Directory) (zone : String) (all : Timeline) (t : Int) : Bool :=
  let offsets (t : Int) : Offsets := offsetsAt d zone (transitionAt all t) t
  let (first, last) := (t - halfYear, t + halfYear)
  let shift := all.cyclesBehind last * cycle
  let ofClocks := (all.between first last).filterMap fun x => x.start.map (· + shift)
  let ofData := ((d.uses[zone]?).getD []).flatMap fun u => u.first.toList ++ u.last.toList
  (first :: (ofClocks ++ ofData).filter fun start => first < start && start ≤ last).all fun start => offsets start == offsets t

/-! ## Asking a locale -/

/-- Where implementations name time zones in another way than UTS #35 does. -/
structure Choices where
  /-- Whether names are found as ICU finds them, whose class for them the engines use (`Intl.Zones.NamesByIcu`). -/
  asIcu : Bool := false
  /-- Whether the cities have their names from the locale data, and not by the names of their zones alone. -/
  hasCities : Bool := true
deriving DecidableEq, Repr, Inhabited

/-- The country of a locale for the names of zones: its own region, or else the likely one of its language, or 001. A region that `-u-rg-` says is for other things alone (`#Region_Override`). [Time_Zone_Goals/1/item-12/1 to 3] -/
def countryOfLocale (I : Locales) (id : Locale.Id) : String := ((id.language.region <|> (Locale.addLikely I.aliases.likely id.language).bind (·.region)).getD "001").map Char.toUpper

/-- What the name of a zone depends on in its locale. -/
structure View where
  I : Locales
  directory : Directory
  /-- The name of the locale in the data. -/
  name : String
  /-- The country of the locale (`countryOfLocale`). -/
  region : String
  /-- A text with the digits of the locale. [Time_Zone_Goals/1/item-3/3, 4; Time_Zone_Format_Terminology/requirement-4/4] -/
  withDigits : String → String
  choices : Choices := {}

/-- An instant in a zone, as its name depends on it. -/
structure Moment where
  /-- The name of the zone in the locale data, `Etc/Unknown` for one that they don't have. -/
  zone : String
  /-- The offset of its clocks, in seconds. -/
  offset : Int
  isDaylight : Bool
  /-- Whether it has one time of the year: the same two offsets for 184 days before and behind. ICU looks for daylight saving time alone. -/
  isSteady : Bool
  metazone : Option String
deriving Repr, Inhabited, DecidableEq

/-- A zone at an instant, by the name that it has in the data. -/
def momentOf (d : Directory) (zone : String) (all : Timeline) (t : Int) : Moment :=
  let now := offsetsAt d zone (transitionAt all t) t
  { zone, offset := now.clocks, isDaylight := now.isDaylight, isSteady := hasOneTime d zone all t, metazone := (d.use? zone t).map (·.metazone) }

def names : Path := ["dates", "timeZoneNames"]

def View.text? (v : View) (path : Path) : Option String := v.I.text? v.name (names ++ path)

/-- Generic for the time that clocks show the whole year, and the two that hold for a part of it, at a fixed offset. [Time_Zone_Format_Terminology/prose-2/1, 2, requirement-2/1, 2] -/
inductive Form where
  | generic
  | standard
  | daylight
deriving DecidableEq, Repr

def Form.name : Form → String
  | .generic => "generic"
  | .standard => "standard"
  | .daylight => "daylight"

/-- The name in a form, or in another one that stands for it. Without a name for daylight saving time all three forms have the generic name, or else the standard one. Otherwise only a generic name that isn't there has another one, the standard one, where the zone has one time of the year.
[Time_Zone_Goals/2/item-1/1, 2, item-2, item-3, item-4] -/
def withFallback (named : Form → Option String) (form : Form) (isSteady : Bool) : Option String :=
  named form <|>
    if (named .daylight).isNone then named .generic <|> named .standard
    else if form == .generic && isSteady then named .standard
    else none

/-- What a zone or a metazone is called itself, in exactly this form. -/
def View.exact? (v : View) (element type : String) (isLong : Bool) (form : Form) : Option String :=
  v.text? [.of element [("type", type)], .of (if isLong then "long" else "short") [], .of form.name []]

/-- What a zone or a metazone is called itself, in a form or in one that stands for it. [Time_Zone_Goals/1/item-6, item-7/1, 2, item-8, item-9] -/
def View.own? (v : View) (element type : String) (isLong : Bool) (form : Form) (isSteady : Bool) : Option String :=
  withFallback (v.exact? element type isLong) form isSteady

/-- The name of a region as `#Element_localeDisplayNames` has it. -/
def View.countryBy? (v : View) (key : List (String × String)) : Option String := v.I.text? v.name ["localeDisplayNames", "territories", .of "territory" key]

/-- The short name of a region if there is one, or its name, or its code: `CU` where a locale has no name for Cuba. [Time_Zone_Goals/1/item-20; Time_Zone_Goals/3/item-2] -/
def View.country (v : View) (region : String) : String := ((v.countryBy? [("alt", "short"), ("type", region)]) <|> v.countryBy? [("type", region)]).getD region

/-- What the data call the city of a zone. -/
def View.cityInData? (v : View) (zone : String) : Option String := if v.choices.hasCities then v.text? [.of "zone" [("type", zone)], "exemplarCity"] else none

/-- The last part of the name of a zone, with a space for `_`: `Los Angeles`. -/
def lastPart (zone : String) : String := ((zone.splitOn "/").getLastD zone).replace "_" " "

/-- The city that stands for a zone: its name in the data; or for a zone in a region the last part of its own name; or for one that is nowhere the name for the unknown zone. [Time_Zone_Goals/1/item-21, item-22, item-23; Time_Zone_Goals/3/item-3/1, 2; Time_Zone_Identifiers/prose-4/1, 2] -/
def View.city (v : View) (zone : String) : String :=
  (v.cityInData? zone <|> if v.directory.region.contains zone then some (lastPart zone) else v.cityInData? "Etc/Unknown").getD (lastPart zone)

/-- The country of a zone that is the only one there or the primary one. [Time_Zone_Goals/1/item-19, item-20; Primary_Zones/requirement-1/2, 3] -/
def View.countryAlone? (v : View) (zone : String) : Option String := do
  let region ← v.directory.region[zone]?
  if v.directory.count[region]? == some 1 || v.directory.primary.contains zone then some (v.country region) else none

/-- The place of a zone in the format for regions of its form, `Italy Time`, `Los Angeles Time`: for a zone that is somewhere alone, for one such as `Etc/GMT+5` has no place. [Time_Zone_Goals/1/item-17, item-18, item-24/1, 2; Time_Zone_Format_Terminology/prose-8/1 to 3, requirement-1/1 to 3,
prose-57; Time_Zone_Names/table-1/1, 2] -/
def View.location? (v : View) (zone : String) (form : Form) : Option String := do
  let _ ← v.directory.region[zone]?
  let format := v.text? [.of "regionFormat" (if form == .generic then [] else [("type", form.name)])]
  some ((format.getD "{0}").replace "{0}" ((v.countryAlone? zone).getD (v.city zone)))

/-- The offset of a zone in the pattern for hours, and that in the one for Greenwich Mean Time. The long format has two digits for hours and minutes, `GMT+03:30`; the short one has an hour without a zero in front of it, and minutes only where they aren't zero, `GMT+3:30`, `GMT-8`. Both have seconds
where there are some. [Time_Zone_Goals/1/item-3/1 to 4; Time_Zone_Format_Terminology/requirement-3/1, 2, requirement-4/1 to 4; Time_Zone_Names/table-1/1, 2] -/
def View.offset (v : View) (isLong : Bool) (seconds : Int) : String :=
  let format := (v.text? ["gmtFormat"]).getD "GMT{0}"
  let hours := ((v.text? ["hourFormat"]).getD "+HH:mm;-HH:mm").splitOn ";"
  let n := seconds.natAbs
  let (h, m, s) := (n / 3600, n / 60 % 60, n % 60)
  let items := Dates.readPattern (if seconds < 0 then hours[1]?.getD "-HH:mm" else hours.headD "+HH:mm")
  -- What stands between the hours and the minutes stands before the seconds too.
  let separator := match items.dropWhile fun i => !(match i with | .field f => f.isKind .hour | _ => false) with
    | _ :: .literal t :: _ => t
    | _ => ""
  let hours := items.takeWhile fun i => !(match i with | .field f => f.isKind .hour | _ => false)
  let before := String.join (hours.map fun | .literal t => t | .field _ => "")
  let behind := String.join ((items.drop (hours.length + 1)).map fun | .literal t => t | .field _ => twoDigits m ++ if s == 0 then "" else separator ++ twoDigits s)
  -- Without minutes there is nothing behind the hours, and no mark that stands behind the minutes either.
  let text := before ++ (if isLong then twoDigits h else toString h) ++ if isLong || m != 0 || s != 0 then behind else ""
  format.replace "{0}" (v.withDigits text)

/-! ## The non-location formats -/

/-- The zone that stands for a metazone in a region, or else in the world. [Time_Zone_Goals/1/item-13] -/
def Directory.referenceIn? (d : Directory) (metazone region : String) : Option String := d.preferred[(metazone, region)]? <|> d.preferred[(metazone, "001")]?

/-- The place behind the name of a metazone: the country of a zone that stands for it there, `Pacific Time (Canada)`, or else the city, `Mountain Time (Phoenix)`. Nothing stands behind it for a zone that is nowhere and has no name of a city either, such as `Etc/GMT`, as CLDR's own tests have it
(`docs/spec-issues/cldr-test-data.md`). [Time_Zone_Goals/1/item-15, item-16/1 to 3; Time_Zone_Goals/3/item-1; Time_Zone_Format_Terminology/prose-5, prose-56; Time_Zone_Names/table-1/1, 2] -/
def View.withPlace (v : View) (zone metazone name : String) : String :=
  let region := v.directory.region[zone]?
  let country := region.bind fun region => if v.directory.referenceIn? metazone region == some zone then some (v.country region) else none
  let city := if region.isSome || (v.cityInData? zone).isSome then some (v.city zone) else none
  let format := (v.text? ["fallbackFormat"]).getD "{1} ({0})"
  match country <|> city with
  | some place => filled format [place, name]
  | none => name

/-- The name of a zone at an instant, in a form and long or short: its own, or that of its metazone then, which is the second choice. Behind that, generic or specific, stands the place, unless the zone is the one that stands for the metazone in the country of the locale, as Vancouver does in Canada.
[Time_Zone_Goals/1/item-5, item-8, item-10, item-11, item-14/1, 2; Metazone_Names/prose-2/1; Time_Zone_Format_Terminology/prose-2/1, 2, requirement-2/1, 2] -/
def View.nameByText (v : View) (moment : Moment) (isLong : Bool) (form : Form) : Option String :=
  v.own? "zone" moment.zone isLong form moment.isSteady <|> moment.metazone.bind fun metazone =>
    (v.own? "metazone" metazone isLong form moment.isSteady).map fun name =>
      if (v.directory.referenceIn? metazone v.region).all (· == moment.zone) then name else v.withPlace moment.zone metazone name

end Intl.Zones
