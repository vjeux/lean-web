import Intl.Zones.ByIcu

/-!
# What a time zone is called as ICU finds it

V8, SpiderMonkey and JavaScriptCore have the names of time zones from ICU, which finds them by other rules than UTS #35 Part 4, `#Using_Time_Zone_Names` (`docs/spec-issues/uts35-as-icu-finds-it.md`). Nothing here is from a sentence of the text, and no mark names it. Each definition names its
function and its lines in ICU 78.3, all of the directory `i18n`:

* https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/i18n/tzgnames.cpp
* https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/i18n/tzfmt.cpp
* https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/i18n/tznames.cpp
* https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/i18n/tznames_impl.cpp
* https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/i18n/olsontz.cpp
* https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/i18n/zonemeta.cpp
-/

namespace Intl.Zones

/-! ## Standard and daylight saving time -/

/-- The standard offset of a zone at an instant, which ICU's own data of time zones have. -/
def Directory.standardAt? (d : Directory) (zone : String) (t : Int) : Option Int :=
  (d.standard[zone]?).bind fun steps => (steps.find? fun (start, _) => start.all (· ≤ t)).map (·.2)

/-- Whether clocks that show some time are ahead of standard time (`OlsonTimeZone::inDaylightTime`, lines 604 to 608 of `olsontz.cpp`). -/
def isAhead (d : Directory) (zone : String) (x : Transition) (t : Int) : Bool := match d.standardAt? zone t with
  | some standard => x.offset != standard
  | none => x.save > 0

/-- Whether clocks show standard time the whole year, at an instant at which they do: neither before the last change nor behind the next one is daylight saving time, if these are less than 184 days away (`formatGenericNonLocationName`, lines 624 to 671 of `tzgnames.cpp`). What changes neither the
offset nor whether that is the standard one is no change (`getPreviousTransition`, lines 938 to 997 of `olsontz.cpp`). -/
def isSteadyAt (d : Directory) (zone : String) (all : Timeline) (t : Int) : Bool :=
  let isAheadAt (t : Int) : Bool := isAhead d zone (transitionAt all t) t
  let isChange (t : Int) : Bool := (transitionAt all (t - 1)).offset != (transitionAt all t).offset || isAheadAt (t - 1) != isAheadAt t
  let shift := all.cyclesBehind (t + halfYear) * cycle
  let near := ((all.between (t - halfYear) (t + halfYear)).filterMap fun x => x.start.map (· + shift)) ++ ((d.standard[zone]?).getD []).filterMap (·.1)
  let before := near.filter fun start => start ≤ t && t - start < halfYear && isChange start
  let behind := near.filter fun start => t < start && start - t < halfYear && isChange start
  !(before.max?.any fun start => isAheadAt (start - 1)) && !(behind.min?.any isAheadAt)

/-- A zone at an instant. -/
def momentByIcu (d : Directory) (zone : String) (all : Timeline) (t : Int) : Moment :=
  let now := transitionAt all t
  { zone, offset := now.offset, isDaylight := isAhead d zone now t, isSteady := isSteadyAt d zone all t, metazone := (d.use? zone t).map (·.metazone) }

/-- Whether the clocks of another zone are as far from universal time and from their standard time as those of this one, when they show the same time. Where they do so twice it is the second time (`formatGenericNonLocationName`, lines 697 to 722 of `tzgnames.cpp`). `find` has the timeline of every zone. -/
def agrees (d : Directory) (find : String → Option Timeline) (moment : Moment) (t : Int) (other : String) : Bool :=
  let standard := d.standardAt? moment.zone t
  (find other).any fun all =>
    let at_ := if standard.isSome then all.lastInstantOf (t + moment.offset) else t
    let x := transitionAt all at_
    x.offset == moment.offset && isAhead d other x at_ == moment.isDaylight && d.standardAt? other at_ == standard

/-! ## Names -/

/-- The name of a region, never a short one: `regionDisplayName` of the locale is asked for that of `getCanonicalCountry` (lines 444 to 545 of `zonemeta.cpp`), which also says whether the zone is the primary one there. -/
def View.countryByIcu (v : View) (region : String) : String := (v.countryBy? [("type", region)]).getD region

/-- The last part of the name of a zone for its city, unless it is one of `Etc` or `SystemV` or has one part alone (`getDefaultExemplarLocationName`, lines 1705 to 1722 of `tznames_impl.cpp`). -/
def View.cityByIcu? (v : View) (zone : String) : Option String :=
  v.cityInData? zone <|> if zone.startsWith "Etc/" || zone.startsWith "SystemV/" || !zone.contains '/' then none else some (lastPart zone)

/-- The name of a metazone with the place of a zone behind it: its country, if it stands for the metazone there, or else its city, or the whole name of the zone (`getPartialLocationName`, lines 759 to 835 of `tzgnames.cpp`). -/
def View.withPlaceByIcu (v : View) (zone metazone name : String) : String :=
  let country := (v.directory.region[zone]?).bind fun region => if v.directory.referenceIn? metazone region == some zone then some (v.countryByIcu region) else none
  filled ((v.text? ["fallbackFormat"]).getD "{1} ({0})") [(country <|> v.cityByIcu? zone).getD zone, name]

/-- The place of a zone in the format for regions: the country of the primary zone there, or else the city (`getGenericLocationName`, lines 505 to 587 of `tzgnames.cpp`). -/
def View.locationByIcu? (v : View) (zone : String) : Option String := do
  let region ← v.directory.region[zone]?
  let isPrimary := v.directory.count[region]? == some 1 || v.directory.primary.contains zone
  some (((v.text? ["regionFormat"]).getD "{0}").replace "{0}" (if isPrimary then v.countryByIcu region else (v.cityByIcu? zone).getD ""))

/-- The name of a zone at an instant. No form has another one in its place but the generic one, which is the standard one for a zone without daylight saving time, unless the metazone has the same word for both. A generic name has a place behind it where the clocks of the zone show something else than
those of the one that stands for its metazone (`formatSpecific`, lines 1348 to 1375 of `tzfmt.cpp`, with `getDisplayName`, lines 345 to 354 of `tznames.cpp`; `formatGenericNonLocationName`, lines 589 to 729 of `tzgnames.cpp`). -/
def View.nameByIcu (v : View) (moment : Moment) (agreesWith : String → Bool) (isLong : Bool) (form : Form) : Option String :=
  let ofMetazone (form : Form) : Option String := moment.metazone.bind fun metazone => v.exact? "metazone" metazone isLong form
  let own (form : Form) : Option String := v.exact? "zone" moment.zone isLong form
  if form != .generic then own form <|> ofMetazone form
  else own .generic <|> moment.metazone.bind fun metazone =>
    let generic := ofMetazone .generic
    let standard := if !moment.isDaylight && moment.isSteady then own .standard <|> ofMetazone .standard else none
    standard.filter (fun name => (generic.map String.toLower) != some name.toLower) <|> generic.map fun name =>
      if (v.directory.referenceIn? metazone v.region).all fun zone => zone == moment.zone || agreesWith zone then name else v.withPlaceByIcu moment.zone metazone name

/-- What a zone is called by ICU, by what can be said of it: a name of its own, its place, or its offset (`format`, lines 645 to 768 of `tzfmt.cpp`). -/
def View.calledByIcu (v : View) (moment : Moment) (agreesWith : String → Bool) (isLong : Bool) (form : Form) : String :=
  (v.nameByIcu moment agreesWith isLong form <|> if form == .generic then v.locationByIcu? moment.zone else none).getD (v.offset isLong moment.offset)

end Intl.Zones
