import Intl.Answers.Zones
import Intl.IdentifiersTest
import Intl.Syntax.Editions

/-!
# What time zones are called, by the sentences of UTS #35

Part 4, `#Using_Time_Zone_Names`, asked with the examples that stand beside its steps. CLDR's own tests have two zones alone, Adelaide and `Etc/GMT`. What ICU does otherwise is beside each check, and in `tests/profiles/locale-data-as-icu-reads-them.js` and `tests/profiles/groups-of-time-zones.js`.
-/

namespace Intl.ZoneNamesTest

open Zones

/-- The zones of the examples, some metazones of theirs, and the words of the text for English, with a few in other languages. -/
def release : Data.Release := IdentifiersTest.releaseOf [
  ("main/en", ["0|ldml", "1|localeDisplayNames", "2|territories", "3|territory|@type=CA|\"Canada", "3|territory|@type=CN|\"China", "3|territory|@type=IT|\"Italy", "3|territory|@type=US|\"United States", "3|territory|@alt=short|@type=US|\"US",
    "1|dates", "2|timeZoneNames", "3|hourFormat|\"+HH:mm;-HH:mm", "3|gmtFormat|\"GMT{0}", "3|regionFormat|\"{0} Time", "3|regionFormat|@type=daylight|\"{0} Daylight Time", "3|regionFormat|@type=standard|\"{0} Standard Time", "3|fallbackFormat|\"{1} ({0})",
    "3|zone|@type=Etc/Unknown", "4|exemplarCity|\"Unknown Location", "3|zone|@type=Europe/Dublin", "4|long", "5|daylight|\"Irish Standard Time",
    "3|metazone|@type=America_Mountain", "4|long", "5|generic|\"Mountain Time", "5|standard|\"Mountain Standard Time", "5|daylight|\"Mountain Daylight Time",
    "3|metazone|@type=America_Pacific", "4|long", "5|generic|\"Pacific Time", "5|standard|\"Pacific Standard Time", "5|daylight|\"Pacific Daylight Time",
    "3|metazone|@type=China", "4|long", "5|standard|\"China Standard Time", "5|daylight|\"China Daylight Time", "3|metazone|@type=GMT", "4|long", "5|standard|\"Greenwich Mean Time"]),
  ("main/de", ["0|ldml", "1|dates", "2|timeZoneNames", "3|hourFormat|\"+HH.mm;-HH.mm", "3|gmtFormat|\"HMG{0}"]), ("main/root", ["0|ldml"]),
  ("bcp47/timezone", ["0|ldmlBCP47", "1|keyword", "2|key|@name=tz", "3|type|%alias=America/Los_Angeles US/Pacific|@name=uslax", "3|type|%alias=America/Phoenix|@name=usphx", "3|type|%alias=America/Vancouver|@name=cavan", "3|type|%alias=America/Whitehorse|@name=cayxy",
    "3|type|%alias=Asia/Shanghai PRC|@name=cnsha", "3|type|%alias=Asia/Urumqi|@name=cnurc", "3|type|%alias=Europe/Rome|@name=itrom", "3|type|%alias=America/Havana|@name=cuhav", "3|type|%alias=Europe/Dublin|@name=iedub", "3|type|%alias=America/Curacao|@name=ancur|%region=CW",
    "3|type|@name=inccu|%iana=Asia/Kolkata|%deprecated=false|%alias=Asia/Calcutta Asia/Kolkata", "3|type|%alias=Etc/GMT GMT|@name=gmt", "3|type|%alias=Etc/GMT+5|@name=utcw05", "3|type|%alias=Etc/Unknown Factory|@name=unk"]),
  ("supplemental/metaZones", ["0|supplementalData", "1|metaZones", "2|metazoneInfo", "3|timezone|@type=America/Los_Angeles", "4|usesMetazone|%mzone=America_Pacific", "3|timezone|@type=America/Phoenix", "4|usesMetazone|%mzone=America_Mountain",
    "3|timezone|@type=America/Vancouver", "4|usesMetazone|%mzone=America_Pacific", "3|timezone|@type=America/Whitehorse", "4|usesMetazone|%mzone=America_Pacific|@to=2020-11-01 07:00", "3|timezone|@type=Asia/Shanghai", "4|usesMetazone|%mzone=China",
    "3|timezone|@type=Europe/Dublin", "4|usesMetazone|%mzone=GMT|%stdOffset=+00|%dstOffset=+01", "3|timezone|@type=Etc/GMT", "4|usesMetazone|%mzone=GMT",
    "2|mapTimezones", "3|mapZone|%type=America/Los_Angeles|@other=America_Pacific|@territory=001", "3|mapZone|%type=America/Vancouver|@other=America_Pacific|@territory=CA", "3|mapZone|%type=America/Denver|@other=America_Mountain|@territory=001",
    "3|mapZone|@other=China|@territory=001|%type=Asia/Shanghai", "3|mapZone|@other=GMT|@territory=001|%type=Atlantic/Reykjavik", "3|mapZone|@other=GMT|@territory=IE|%type=Europe/Dublin", "1|primaryZones", "2|primaryZone|@iso3166=CN|\"Asia/Shanghai"]),
  ("supplemental/likelySubtags", ["0|supplementalData", "1|likelySubtags", "2|likelySubtag|@from=en|%to=en_Latn_US", "2|likelySubtag|@from=de|%to=de_Latn_DE"]), ("supplemental/supplementalMetadata", ["0|supplementalData", "1|metadata", "2|alias"])]

/-- The clocks of these zones, with a zone that the locale data don't know, and one that has changed its offset for good in the June of 2020. -/
def database : Database := .of { version := "", backzone := "", zoneTab := "", main := ["\n".intercalate [
  "Rule US 2007 max - Mar Sun>=8 2:00 1:00 D", "Rule US 2007 max - Nov Sun>=1 2:00 0 S", "Rule EU 1981 max - Mar lastSun 1:00u 1:00 S", "Rule EU 1996 max - Oct lastSun 1:00u 0 -", "Rule Eire 1981 max - Mar lastSun 1:00u 0 -", "Rule Eire 1996 max - Oct lastSun 1:00u -1:00 -",
  "Zone America/Los_Angeles -8:00 US P%sT", "Zone America/Phoenix -7:00 - MST", "Zone America/Vancouver -8:00 US P%sT", "Zone America/Whitehorse -8:00 US P%sT 2020 Nov 1", "-7:00 - MST", "Zone Asia/Shanghai 8:00 - CST", "Zone Asia/Urumqi 6:00 - +06", "Zone Europe/Rome 1:00 EU CE%sT",
  "Zone America/Havana -5:00 - CST", "Zone Europe/Dublin 1:00 Eire IST/GMT", "Zone Etc/GMT 0 - GMT", "Zone Etc/GMT+5 -5 - -05", "Zone Australia/Ulladulla 10:00 - AEST", "Zone Asia/Calcutta 5:53:28 - MMT 2020 Jun 1", "5:30 - IST"]] } { countryOf := fun _ => none }

def I (asIcu : Bool) : Implementation := { Implementation.ofRelease Syntax.latest release database "en" id {} asIcu with zoneChoices := { asIcu } }

def january : Int := daysFromCivil 2020 1 15 * 86400
def july : Int := daysFromCivil 2020 7 15 * 86400

/-- What a zone is called by a letter of a pattern, in the locale `en` of a region. -/
def byLetter (zone : String) (letter : Char) (length : Nat) (time : Int := january) (region : String := "US") (locale : String := "en") : Option String :=
  let I := I false
  let v : Zones.View := { I, directory := I.directory.get, name := locale, region, withDigits := id }
  (Answers.momentIn I zone time).map fun moment => Dates.zoneText v moment ((v.directory.short.toList.find? (·.2 == moment.zone)).map (·.1) |>.getD "unk") (moment.zone != "Etc/Unknown") letter length

/-- spec 017 FR12 (UTS #35 Part 4, `#Time_Zone_Goals/1/item-1`, `item-2`; Part 1, `#Time_Zone_Identifiers/prose-3`, `prose-4`, `prose-7`): each name of a zone leads to the first one that the data have for it, which has its region, and what they don't know is the unknown zone: that is called by its offset. -/
def whichZone : Bool :=
  let d := (I false).directory.get
  ["US/Pacific", "Asia/Kolkata", "PRC", "Australia/Ulladulla", "Factory"].map d.canonicalName == ["America/Los_Angeles", "Asia/Calcutta", "Asia/Shanghai", "Etc/Unknown", "Etc/Unknown"] && ["America/Curacao", "America/Los_Angeles", "Etc/GMT+5", "Etc/GMT"].map (d.region[·]?) == [some "CW", some "US", none, none] &&
    d.iana["Asia/Calcutta"]? == some "Asia/Kolkata" && [('z', 4), ('v', 4), ('v', 1), ('V', 1), ('V', 2), ('V', 3), ('V', 4)].map (fun (c, n) => byLetter "Australia/Ulladulla" c n) == ["GMT+10:00", "GMT+10:00", "GMT+10", "unk", "Etc/Unknown", "Unknown Location", "GMT+10:00"].map some

/-- spec 017 FR12 (UTS #35 Part 4, `#Time_Zone_Goals/1/item-3`, `item-4`; `#Time_Zone_Format_Terminology/requirement-4`, `prose-33`, `prose-38`): offsets, in the words of a locale and in the forms of ISO 8601. -/
def offsets : Bool :=
  [byLetter "America/Los_Angeles" 'O' 4, byLetter "America/Los_Angeles" 'O' 4 july "DE" "de", byLetter "America/Los_Angeles" 'O' 1, byLetter "Asia/Calcutta" 'O' 1, byLetter "Asia/Calcutta" 'O' 4, byLetter "Asia/Calcutta" 'O' 1 july, byLetter "Etc/GMT" 'O' 1, byLetter "Etc/GMT" 'O' 4] ==
      ["GMT-08:00", "HMG-07.00", "GMT-8", "GMT+5:53:28", "GMT+05:53:28", "GMT+5:30", "GMT+0", "GMT+00:00"].map some &&
    [('X', 1), ('x', 1), ('Z', 1), ('X', 2), ('X', 4), ('x', 2), ('x', 4), ('Z', 5), ('X', 3), ('X', 5), ('x', 3), ('x', 5)].map (fun (c, n) => byLetter "America/Los_Angeles" c n) == ["-08", "-08", "-0800", "-0800", "-0800", "-0800", "-0800", "-08:00", "-08:00", "-08:00", "-08:00", "-08:00"].map some &&
    [('Z', 5), ('X', 1), ('X', 2), ('X', 3), ('X', 4), ('X', 5), ('x', 1), ('Z', 1), ('x', 2), ('x', 4), ('x', 3), ('x', 5)].map (fun (c, n) => byLetter "Etc/GMT" c n) == ["Z", "Z", "Z", "Z", "Z", "Z", "+00", "+0000", "+0000", "+0000", "+00:00", "+00:00"].map some &&
    [('X', 4), ('X', 5), ('X', 2)].map (fun (c, n) => byLetter "Asia/Calcutta" c n) == ["+055328", "+05:53:28", "+0553"].map some

/-- spec 017 FR12 (UTS #35 Part 4, `#Time_Zone_Goals/1/item-6` to `item-9`, `#Time_Zone_Goals/2`; `#Metazone_Names/requirement-1`): a name of the zone itself comes first, then that of its metazone at that time, and a form that is not there has another one. In Dublin the winter is standard time by the data, and the
summer by the time zone database. A metazone without a generic name has the standard one where the zone has one time all the year. -/
def formsOfNames : Bool :=
  [byLetter "America/Los_Angeles" 'z' 4, byLetter "America/Los_Angeles" 'z' 4 july, byLetter "America/Los_Angeles" 'v' 4, byLetter "Europe/Dublin" 'z' 4 january "IE", byLetter "Europe/Dublin" 'z' 4 july "IE", byLetter "Asia/Shanghai" 'v' 4, byLetter "Etc/GMT" 'v' 4, byLetter "America/Whitehorse" 'z' 4,
      byLetter "America/Whitehorse" 'z' 4 (january + 366 * 86400)] ==
    ["Pacific Standard Time", "Pacific Daylight Time", "Pacific Time", "Greenwich Mean Time", "Irish Standard Time", "China Standard Time", "Greenwich Mean Time", "Pacific Standard Time (Whitehorse)", "GMT-07:00"].map some

/-- spec 017 FR12 (UTS #35 Part 4, `#Time_Zone_Goals/2/item-4`): one time all the year is that the offset stays as it is for 184 days before and behind. A zone that has changed its offset for good has not had it half a year later, and daylight saving time has to be away for that long. ICU looks for daylight
saving time alone, and has both otherwise. -/
def oneTime : Bool :=
  let steady (asIcu : Bool) (zone : String) (time : Int) : Option Bool := (Answers.momentIn (I asIcu) zone time).map (·.isSteady)
  let changed := daysFromCivil 2020 6 1 * 86400
  [january, changed - 185 * 86400, changed + 183 * 86400, changed + 185 * 86400].map (steady false "Asia/Calcutta") == [false, true, false, true].map some && steady true "Asia/Calcutta" january == some true && steady false "America/Phoenix" january == some true && steady false "America/Los_Angeles" july == some false

/-- spec 017 FR12 (UTS #35 Part 4, `#Time_Zone_Goals/1/item-12` to `item-16`, `#Time_Zone_Goals/3`): the place behind the name of a metazone: none for the zone that stands for it in the country of the locale, the country of one that does so in its own, as Los Angeles by 001, and else the city. Specific names have a place, too. -/
def places : Bool :=
  let generic (zone region : String) : Option String := byLetter zone 'v' 4 january region
  [generic "America/Vancouver" "CA", generic "America/Los_Angeles" "US", generic "America/Vancouver" "MX", generic "America/Phoenix" "US", generic "America/Whitehorse" "CA", generic "America/Los_Angeles" "CA", byLetter "America/Phoenix" 'z' 4] ==
    ["Pacific Time", "Pacific Time", "Pacific Time (Canada)", "Mountain Time (Phoenix)", "Pacific Time (Whitehorse)", "Pacific Time (US)", "Mountain Standard Time (Phoenix)"].map some

/-- spec 017 FR12 (UTS #35 Part 4, `#Time_Zone_Goals/1/item-17` to `item-24`; `#Primary_Zones/requirement-1`; `#Time_Zone_Format_Terminology/requirement-1`): the place alone: the country of its only zone or of the primary one, or else the city; the code of a country without a name; and the offset for a zone that is
nowhere. -/
def locations : Bool :=
  ["Asia/Shanghai", "Asia/Urumqi", "Europe/Rome", "America/Havana", "America/Los_Angeles", "Etc/GMT+5", "Etc/GMT"].map (fun zone => byLetter zone 'V' 4) == ["China Time", "Urumqi Time", "Italy Time", "CU Time", "Los Angeles Time", "GMT-05:00", "GMT+00:00"].map some &&
    ["America/Los_Angeles", "Etc/GMT+5"].map (fun zone => byLetter zone 'V' 3) == [some "Los Angeles", some "Unknown Location"] && byLetter "Asia/Urumqi" 'v' 4 == some "Urumqi Time" &&
    (let I := I false; let v : Zones.View := { I, directory := I.directory.get, name := "en", region := "US", withDigits := id }; [Form.standard, .daylight].map (v.location? "Europe/Rome") == [some "Italy Standard Time", some "Italy Daylight Time"])

#guard whichZone
#guard offsets
#guard formsOfNames
#guard oneTime
#guard places
#guard locations

end Intl.ZoneNamesTest
