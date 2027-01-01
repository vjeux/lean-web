import Intl.Dates.Pattern
import Intl.Regions.Preferences
import Intl.Zones.Database

/-!
# What a locale calls a time zone

The names of time zones by UTS #35 Part 4 (`#Using_Time_Zone_Names`): those of the zone itself, those of the metazone that it belongs to at an instant, the
place that it is in, and as the last resort its offset.
-/

namespace Intl.Zones

open Data (Path Step Element)

/-- A metazone that a zone belongs to, and when: a group of zones that share their names. -/
structure Use where
  metazone : String
  first : Option Int
  last : Option Int
  /-- The offsets that are the standard and the daylight saving time of the names, where the time zone database has it otherwise. -/
  standard : Option Int
  daylight : Option Int
deriving Repr, Inhabited

/-- What the locale data says of time zones for all locales. -/
structure Directory where
  /-- The name of a zone in the data, by each name of it (`#Time_Zone_Identifiers`): the first one of its names, which never changes. -/
  canonical : Std.HashMap String String := ∅
  /-- The name of a zone in the data by the short one that an identifier has behind `-u-tz-`: `inccu` for `Asia/Calcutta`. -/
  short : Std.HashMap String String := ∅
  /-- What the time zone database calls a zone today, by its name in the data, where that is another one: `Asia/Kolkata` for `Asia/Calcutta`. -/
  iana : Std.HashMap String String := ∅
  /-- The region of a zone, by its name in the data. -/
  region : Std.HashMap String String := ∅
  uses : Std.HashMap String (List Use) := ∅
  /-- The zone that stands for a metazone in a region; that of `001` stands for it everywhere else. -/
  preferred : Std.HashMap (String × String) String := ∅
  /-- The zones that are called by the name of their region although it has others. -/
  primary : List String := []
  /-- How many zones a region has. -/
  count : Std.HashMap String Nat := ∅
  /-- The standard offset of a zone and the instant from which on it holds, the last one first, by its name in the data, where these say it: ICU's do, and the locale data themselves don't. -/
  standard : Std.HashMap String (List (Option Int × Int)) := ∅

/-- An instant such as `1991-10-27 07:00`, in seconds (`#Date_Ranges`). A day without a time is its first moment where something begins, and its last one, midnight at its end, where something ends. -/
def readInstant (s : String) (isEnd : Bool := false) : Option Int :=
  let day : Option Int := match ((s.splitOn " ").headD "").splitOn "-" with
    | [year, month, day] => do some (daysFromCivil (← year.toInt?) (← month.toNat?) (← day.toNat?) * 86400)
    | _ => none
  match (s.splitOn " ")[1]? with
  | some time => do some ((← day) + (← readAmount time))
  | none => day.map (· + if isEnd then 86400 else 0)

/-- The region that a short identifier of a zone says: its own attribute, or its first two letters where it has five. -/
def regionOfType (e : Element) (name : String) : Option String :=
  e.attribute? "region" <|> if name.length == 5 then some ((name.take 2).toString.map Char.toUpper) else none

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

/-- The use of a metazone that holds for a zone at an instant. -/
def Directory.use? (d : Directory) (zone : String) (t : Int) : Option Use :=
  ((d.uses[zone]?).getD []).find? fun u => u.first.all (· ≤ t) && u.last.all (t < ·)

/-! ## Asking a locale -/

/-- Where implementations name time zones in another way than UTS #35 does. -/
structure Choices where
  /-- Whether names are found as ICU finds them, whose class for them the engines use: a name for daylight saving time stands for no other, the name of a metazone has a place behind it only where the
  clocks of the zone show something else than those of the zone that stands for it, the standard name is taken where a zone has no daylight saving time, and countries have their full names. -/
  asIcu : Bool := false
  /-- Whether the cities have their names from the locale data, and not by the names of their zones alone. -/
  hasCities : Bool := true
deriving DecidableEq, Repr, Inhabited

/-- What the name of a zone depends on in its locale. -/
structure View where
  I : Locales
  directory : Directory
  /-- The name of the locale in the data. -/
  name : String
  /-- The region of the locale. -/
  region : String
  /-- A text with the digits of a numbering system. -/
  withDigits : String → String
  choices : Choices := {}

/-- An instant in a zone, as its name depends on it. -/
structure Moment where
  /-- The name of the zone in the locale data. -/
  zone : String
  /-- The offset of its clocks, in seconds. -/
  offset : Int
  isDaylight : Bool
  /-- Whether there is no daylight saving time for half a year before and after. -/
  isSteady : Bool
  metazone : Option String
  /-- Whether the clocks of another zone show the same then. -/
  agreesWith : String → Bool

def names : Path := ["dates", "timeZoneNames"]

def View.text? (v : View) (path : Path) : Option String := v.I.text? v.name (names ++ path)

/-- Generic for the time that clocks show the whole year, and the two that hold for a part of it. -/
inductive Form where
  | generic
  | standard
  | daylight
deriving DecidableEq, Repr

def Form.name : Form → String
  | .generic => "generic"
  | .standard => "standard"
  | .daylight => "daylight"

/-- The name in a form, or in another one that stands for it (`#Type_Fallback`). -/
def withFallback (named : Form → Option String) (form : Form) (isSteady : Bool) : Option String :=
  named form <|>
    if (named .daylight).isNone then named .generic <|> named .standard
    else if form == .generic && isSteady then named .standard
    else none

/-- What a zone or a metazone is called itself, in exactly this form. -/
def View.exact? (v : View) (element type : String) (isLong : Bool) (form : Form) : Option String :=
  v.text? [.of element [("type", type)], .of (if isLong then "long" else "short") [], .of form.name []]

/-- What a zone or a metazone is called itself. -/
def View.own? (v : View) (element type : String) (isLong : Bool) (form : Form) (isSteady : Bool) : Option String :=
  withFallback (v.exact? element type isLong) form isSteady

/-- The name of a region, a short one if there is one, or its code. -/
def View.country (v : View) (region : String) : String :=
  let named (key : List (String × String)) : Option String := v.I.text? v.name ["localeDisplayNames", "territories", .of "territory" key]
  ((if v.choices.asIcu then none else named [("alt", "short"), ("type", region)]) <|> named [("type", region)]).getD region

/-- The city that stands for a zone. A zone in a region has the last part of its name if there is no other, and one that is nowhere has none. -/
def View.city? (v : View) (zone : String) : Option String :=
  let named := if v.choices.hasCities then v.text? [.of "zone" [("type", zone)], "exemplarCity"] else none
  named <|> if v.directory.region.contains zone then (zone.splitOn "/").getLast?.map (·.replace "_" " ") else none

/-- The same where a city has to be named: that of the unknown zone for one that is nowhere. -/
def View.city (v : View) (zone : String) : String := ((v.city? zone) <|> v.city? "Etc/Unknown").getD zone

/-- The country of a zone that is the only one there or the primary one. -/
def View.countryAlone? (v : View) (zone : String) : Option String := do
  let region ← v.directory.region[zone]?
  if v.directory.count[region]? == some 1 || v.directory.primary.contains zone then some (v.country region) else none

/-- The generic location format, for a zone that is somewhere. -/
def View.location? (v : View) (zone : String) (form : Form) : Option String := do
  let _ ← v.directory.region[zone]?
  let format := v.text? [.of "regionFormat" (if form == .generic then [] else [("type", form.name)])]
  some ((format.getD "{0}").replace "{0}" ((v.countryAlone? zone).getD (v.city zone)))

/-- What a zone is called when nothing but its offset can be said (`#Time_Zone_Format_Terminology`, the localized GMT format). CLDR 48 still has a format for an offset of 0, `gmtZeroFormat`, which its own tests and the engines
do not use (`docs/spec-issues/cldr-test-data.md`). -/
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

/-- The zone that stands for a metazone in a region. -/
def Directory.referenceIn? (d : Directory) (metazone region : String) : Option String := d.preferred[(metazone, region)]? <|> d.preferred[(metazone, "001")]?

/-- The zone that stands for a metazone in the region of the locale. -/
def View.reference? (v : View) (metazone : String) : Option String := v.directory.referenceIn? metazone v.region

/-- The name of a metazone with the country of a zone behind it, where the zone stands for the metazone there, or else its city; and alone for a zone that is nowhere, such as `Etc/GMT`. -/
def View.withPlace (v : View) (zone metazone name : String) : String :=
  let country := (v.directory.region[zone]?).bind fun region =>
    if v.directory.referenceIn? metazone region == some zone then some (v.country region) else none
  let format := (v.text? ["fallbackFormat"]).getD "{1} ({0})"
  match country <|> v.city? zone with
  | some place => filled format [place, name]
  | none => name

/-- The name of a zone at an instant, in a form and long or short (`#Using_Time_Zone_Names`). Only a generic name has a place behind it: the clocks of a metazone
show the same where it is standard time, or daylight saving time. -/
def View.nameByText (v : View) (moment : Moment) (isLong : Bool) (form : Form) : Option String :=
  v.own? "zone" moment.zone isLong form moment.isSteady <|> moment.metazone.bind fun metazone =>
    (v.own? "metazone" metazone isLong form moment.isSteady).map fun name =>
      if form != .generic || (v.reference? metazone).all (· == moment.zone) then name else v.withPlace moment.zone metazone name

/-- The same as ICU finds it (`Choices.asIcu`). -/
def View.nameByIcu (v : View) (moment : Moment) (isLong : Bool) (form : Form) : Option String :=
  let ofMetazone (form : Form) : Option String := moment.metazone.bind fun metazone => v.exact? "metazone" metazone isLong form
  if form != .generic then v.exact? "zone" moment.zone isLong form <|> ofMetazone form
  else v.exact? "zone" moment.zone isLong .generic <|> moment.metazone.bind fun metazone =>
    let generic := ofMetazone .generic
    let standard := if !moment.isDaylight && moment.isSteady then v.exact? "zone" moment.zone isLong .standard <|> ofMetazone .standard else none
    let ownName := standard.filter fun name => (generic.map String.toLower) != some name.toLower
    ownName <|> generic.map fun name =>
      if (v.reference? metazone).all fun zone => zone == moment.zone || moment.agreesWith zone then name else v.withPlace moment.zone metazone name

/-- The name of a zone, by what can be said of it: a name of its own, its place, or its offset. -/
def View.nameOf (v : View) (moment : Moment) (isLong : Bool) (form : Form) : String :=
  let own := if v.choices.asIcu then v.nameByIcu moment isLong form else v.nameByText moment isLong form
  let ofPlace := if form == .generic then v.location? moment.zone form else none
  (own <|> ofPlace).getD (v.offset isLong moment.offset)

/-- The standard offset of a zone at an instant, where the data say it. -/
def Directory.standardAt? (d : Directory) (zone : String) (t : Int) : Option Int :=
  (d.standard[zone]?).bind fun steps => (steps.find? fun (start, _) => start.all (· ≤ t)).map (·.2)

/-- Whether clocks that are this far ahead of universal time show daylight saving time in the sense of the names of a zone: another time than the standard one, or where the data do not say which offset is which, one that is ahead of the standard
time of the time zone database. -/
def isAhead (d : Directory) (zone : String) (x : Transition) (t : Int) : Bool := match d.standardAt? zone t with
  | some standard => x.offset != standard
  | none =>
    let use := d.use? zone t
    match use.bind (·.daylight), use.bind (·.standard) with
    | some ahead, some usual => if x.offset == ahead then true else if x.offset == usual then false else decide (x.save > 0)
    | _, _ => decide (x.save > 0)

/-- For how long before an instant and behind it there may be no daylight saving time where the standard name stands for the whole year: 184 days. -/
def halfYear : Int := 184 * 86400

/-- Whether clocks show standard time the whole year, at an instant at which they do: neither before the last change nor behind the next one is daylight saving time, if these are less than half a year away. What changes neither the
offset nor whether that is the standard one is no change. The 184 days are in UTS #35 Part 4, `#Time_Zone_Goals`, which doesn't say what a change is. That was written with ICU's `tzgnames.cpp` at hand on Jan 1 2027 and confirmed by asking:
if every step of the database is a change, 250 lines about ten locales are others in each of the three engines, and Monterrey and Montevideo are among their zones. -/
def isSteadyAt (d : Directory) (zone : String) (all : Timeline) (t : Int) : Bool :=
  let isAheadAt (t : Int) : Bool := isAhead d zone (transitionAt all t) t
  let isChange (t : Int) : Bool := (transitionAt all (t - 1)).offset != (transitionAt all t).offset || isAheadAt (t - 1) != isAheadAt t
  let shift := all.cyclesBehind (t + halfYear) * cycle
  let near := ((all.between (t - halfYear) (t + halfYear)).filterMap fun x => x.start.map (· + shift)) ++ ((d.standard[zone]?).getD []).filterMap (·.1)
  let before := near.filter fun start => start ≤ t && t - start < halfYear && isChange start
  let behind := near.filter fun start => t < start && start - t < halfYear && isChange start
  !(before.max?.any fun start => isAheadAt (start - 1)) && !(behind.min?.any isAheadAt)

/-- A zone at an instant. `find` has the timeline of every zone. Another zone agrees with it where its clocks are as far from universal time and from their standard time. ICU looks at it when they show the same time, which is the second
time where they do so twice. Seen in its `tzgnames.cpp` on Jan 1 2027 and confirmed by asking: of the generic names of every zone in ten locales at 80 times none is another one in the three engines, and 470 lines are
in each of them if the other zone is asked at the same instant. -/
def momentOf (d : Directory) (find : String → Option Timeline) (zone : String) (all : Timeline) (t : Int) : Moment :=
  let now := transitionAt all t
  let isDaylight := isAhead d zone now t
  let standard := d.standardAt? zone t
  { zone, offset := now.offset, isDaylight, isSteady := isSteadyAt d zone all t, metazone := (d.use? zone t).map (·.metazone)
    agreesWith := fun other => (find other).any fun all =>
      let at_ := if standard.isSome then all.lastInstantOf (t + now.offset) else t
      let x := transitionAt all at_
      x.offset == now.offset && isAhead d other x at_ == isDaylight && d.standardAt? other at_ == standard }

end Intl.Zones
