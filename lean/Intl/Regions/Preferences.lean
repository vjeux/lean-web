import Intl.Locales

/-!
# What is common in a region

Calendars, hour cycles, weeks and the direction of writing (UTS #35 Part 4, `#Supplemental_Calendar_Data`, and Part 1, `#Script_Metadata`).
-/

namespace Intl.Regions

open Data (Release)
open Locale (words)

def supplemental (r : Release) (names : List String) : List Data.Element := (r.root "supplemental/supplementalData").path names

/-- The first of some elements that has a region in an attribute, which is a list. -/
def withRegion (elements : List Data.Element) (attribute_ region : String) : Option Data.Element :=
  elements.find? fun e => (words ((e.attribute? attribute_).getD "")).contains region

/-- The calendars of a region by their names for `-u-ca-` (`#Calendar_Preference_Data`); `none` where nothing is said. [Calendar_Preference_Data/prose-1/1 to 4] -/
def calendars? (I : Locales) (region : String) : Option (List String) := do
  let e ← withRegion (supplemental I.data ["calendarPreferenceData", "calendarPreference"]) "territories" region
  let names := ((I.aliases.keys.find? fun k => k.key == "ca" && k.extension == "u").map (·.names)).getD []
  some ((words (← e.attribute? "ordering")).map fun s => (names.lookup s).getD s)

/-- The hour cycle that a letter of a pattern stands for (`#dfst-hour`). -/
def hourCycle (letter : Char) : Option String :=
  match letter with
  | 'h' => some "h12"
  | 'H' => some "h23"
  | 'K' => some "h11"
  | 'k' => some "h24"
  | _ => none

/-- The hour cycles of a region, a territory or a locale, in the order in which they are preferred (`#Time_Data`); `none` where nothing is said. [Time_Data/prose-2/1 to 3] -/
def hourCycles? (r : Release) (region : String) : Option (List String) := do
  let e ← withRegion (supplemental r ["timeData", "hours"]) "regions" region
  some (((words (← e.attribute? "allowed")).filterMap fun s => s.toList.head?.bind hourCycle).eraseDups)

/-- The hour cycle that is preferred in a region. [timeFormats/requirement-1/1 to 3; Time_Data/prose-1/1, 2; Time_Data/requirement-2/1, 2] -/
def preferredCycle? (r : Release) (region : String) : Option String := do
  let e ← withRegion (supplemental r ["timeData", "hours"]) "regions" region
  (← e.attribute? "preferred").toList.head?.bind hourCycle

/-- The region that a subdivision is in: its first two letters, or its first three digits. -/
def regionOfSubdivision (s : String) : String :=
  (String.ofList (s.toList.take (if (s.toList.head?.any (·.isDigit)) then 3 else 2))).map Char.toUpper

/-- The value of a key of `-u-`. [Time_Data/prose-5] -/
def keyOf (id : Locale.Id) (key : String) : Option String :=
  id.extensions.findSome? fun extension => match extension.meant with
    | .unicode _ fields => fields.lookup key
    | _ => none

/-- The region that a key of an identifier says, `rg` or `sd`, where its value is a subdivision that there is and that the key can have; `gbsct` is in GB. ICU takes the first two letters of any value of three to six
characters, as long as there is such a region. -/
def regionOfKey (I : Locales) (id : Locale.Id) (key : String) : Option String := do
  let value ← keyOf id key
  if I.asIcu then
    let region := ((value.take 2).toString).toUpper
    if 3 ≤ value.length && value.length ≤ 6 && I.hasRegion region then some region else none
  else if (← I.subdivision value).fits key then some (regionOfSubdivision value) else none

/-- The region of an identifier for what belongs to a region: `-u-rg-` first, then its own, that of `-u-sd-`, and the likely one (`#First_Day_Overrides`); the world, 001, for one that has none. -/
def regionOf (I : Locales) (id : Locale.Id) : String :=
  let own := regionOfKey I id "rg" <|> id.language.region <|> regionOfKey I id "sd" <|> (Locale.addLikely I.aliases.likely id.language).bind (·.region)
  (own.getD "001").map Char.toUpper

/-- The hour cycles that are common in a region, a territory or a locale, by preference. The preferred one comes first, for the list of all that are in use can begin with one that has periods of the day, as in
CD, `hB H`. -/
def cyclesIn? (r : Release) (region : String) : Option (List String) :=
  (hourCycles? r region).map fun all => ((preferredCycle? r region).toList ++ all).eraseDups

/-- The hour cycles that are common for a locale, by preference (`#Time_Data`): those of its language in its region, `fr_CA`, or else those of the region, or of the world. -/
def cyclesOf (I : Locales) (id : Locale.Id) : List String :=
  ((Data.regionChain I.aliases.likely id.language (some (regionOf I id))).findSome? (cyclesIn? I.data)).getD []

/-- The days of a week in the order of ISO 8601. -/
def days : List String := ["mon", "tue", "wed", "thu", "fri", "sat", "sun"]

/-- The number of a day, from 1 for Monday to 7 for Sunday. [Date_Patterns_Week_Elements/requirement-1/2, 3] -/
def dayNumber? (day : String) : Option Nat := (days.idxOf? day).map (· + 1)

/-- A value of `#Week_Data` for a region, or that for the world. [Week_Data/prose-1/1, 2] -/
def weekValue? (r : Release) (element attribute_ region : String) : Option String :=
  let own := supplemental r ["weekData", element]
  ((withRegion own "territories" region) <|> withRegion own "territories" "001").bind (·.attribute? attribute_)

/-- The first day of a week in a region. [Date_Patterns_Week_Elements/requirement-1/1] -/
def firstDay? (r : Release) (region : String) : Option Nat := (weekValue? r "firstDay" "day" region).bind dayNumber?

theorem dayNumber_mem {day : String} {n : Nat} (h : dayNumber? day = some n) : n ∈ List.range' 1 7 := by
  unfold dayNumber? at h
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hl, -⟩ := List.idxOf?_eq_some_iff.1 hi
  have : i < 7 := hl
  rw [List.mem_range'_1]
  omega

/-- The days from one to another one, by the calendar of ISO 8601. -/
def daysFrom (first last : Nat) : List Nat := (List.range' 1 7).filter fun day => (day + 7 - first) % 7 ≤ (last + 7 - first) % 7

theorem mem_daysFrom {first last : Nat} (h : first ∈ List.range' 1 7) : first ∈ daysFrom first last := by
  unfold daysFrom
  refine List.mem_filter.2 ⟨h, ?_⟩
  have : first + 7 - first = 7 := by omega
  simp [this]

/-- The days of a weekend in a region: from the one where it begins to the one where it ends, which are Saturday and Sunday where the data say nothing. [Week_Data/requirement-4/1, 2, 4; Date_Patterns_Week_Elements/prose-4/1, 2; Week_Data/requirement-3/2; Week_Data/requirement-4/3, 5] -/
def weekend? (r : Release) (region : String) : Option (List Nat) := do
  let day (element otherwise : String) : Option Nat := dayNumber? ((weekValue? r element "day" region).getD otherwise)
  some (daysFrom (← day "weekendStart" "sat") (← day "weekendEnd" "sun"))

/-- How many days of a new year or a new month its first week has at least. [Date_Patterns_Week_Elements/requirement-2/1 to 3] -/
def minDays (r : Release) (region : String) : Nat := (((weekValue? r "minDays" "count" region).bind (·.toNat?))).getD 1

/-- The number of the week in which a day is, in a year or in a month (`#Week_Data`, `#Date_Patterns_Week_Of_Year`): `dayOf` is the number of the day there from 1, `weekday` its day of the week, 1 for Monday, and
`first` and `least` are the values of the region. 0 is a week that belongs to the time before. [Week_Data/requirement-1; Date_Patterns_Week_Of_Year/requirement-1/2, 3; Date_Patterns_Week_Of_Year/prose-1] -/
def weekNumber (first least dayOf weekday : Nat) : Nat :=
  -- How many days of this first week are before the year or the month.
  let start := (weekday + 7 * 60 - (dayOf - 1)) % 7
  let before := (start + 7 - first % 7) % 7
  (dayOf - 1 + before) / 7 + if least ≤ 7 - before then 1 else 0

/-- spec 017 FR4 (ECMA-402 §15.5.17): a weekend has a day or more, in the order of ISO 8601, whatever the data say. -/
theorem weekend_ne_nil {r : Release} {region : String} {days : List Nat} (h : weekend? r region = some days) : days ≠ [] := by
  simp only [weekend?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨first, hf, last, _, rfl⟩ := h
  exact List.ne_nil_of_mem (mem_daysFrom (dayNumber_mem hf))

/-- spec 017 FR4 (ECMA-402 §15.5.17): and its days stand in that order. -/
theorem weekend_sublist {r : Release} {region : String} {days : List Nat} (h : weekend? r region = some days) : days.Sublist (List.range' 1 7) := by
  simp only [weekend?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨first, _, last, _, rfl⟩ := h
  exact List.filter_sublist

/-- The size of paper in a region (`#Measurement_System_Data`): the first entry that has it, or that of the world. -/
def paperSize? (r : Release) (region : String) : Option String :=
  let own := supplemental r ["measurementData", "paperSize"]
  ((withRegion own "territories" region) <|> withRegion own "territories" "001").bind (·.attribute? "type")

/-- The first day of a week for a locale (`#First_Day_Overrides`): what the key `fw` says, then that of the region of `rg`, then Monday for the calendar of ISO 8601, and then that of the region
that the identifier has, or its subdivision, or that is likely. [Week_Data/requirement-3/1, 4; First_Day_Overrides/1/intro/1, 2; First_Day_Overrides/1/item-1; First_Day_Overrides/1/item-2; First_Day_Overrides/1/item-3/1, 2; First_Day_Overrides/1/item-4; First_Day_Overrides/1/item-5; First_Day_Overrides/1/item-6; First_Day_Overrides/1/item-7; First_Day_Overrides/table-1] -/
def firstDayOf (I : Locales) (id : Locale.Id) : Option Nat :=
  (keyOf id "fw").bind dayNumber? <|>
    if (regionOfKey I id "rg").isNone && keyOf id "ca" == some "iso8601" then some 1 else firstDay? I.data (regionOf I id)

/-- spec 017 FR4 (ECMA-402 §15.5.17): a week begins on one of its days. -/
theorem firstDayOf_mem {I : Locales} {id : Locale.Id} {day : Nat} (h : firstDayOf I id = some day) : day ∈ List.range' 1 7 := by
  unfold firstDayOf at h
  cases e : (keyOf id "fw").bind dayNumber? with
  | some first =>
    obtain ⟨_, _, hd⟩ := Option.bind_eq_some_iff.1 e
    rw [e] at h
    cases h
    exact dayNumber_mem hd
  | none =>
    rw [e] at h
    change (if _ then some 1 else firstDay? I.data (regionOf I id)) = some day at h
    split at h
    · cases h
      decide
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      exact dayNumber_mem h

/-- Whether a script is written from right to left (`scriptMetadata.txt`, field 6); `none` for a script that is not there, or of which the file does not know it, as `Zyyy`, the one of what many scripts share. -/
def isRightToLeft? (r : Release) (script : String) : Option Bool :=
  match (((r.root "properties/scriptMetadata").all "entry").find? fun e => e.attribute? "0" == some script).bind (·.attribute? "6") with
  | some "YES" => some true
  | some "NO" => some false
  | _ => none

/-- How the characters of a line follow each other, or the lines of a page (`#Layout_Elements`). -/
inductive Direction where
  | topToBottom
  | bottomToTop
  | leftToRight
  | rightToLeft
deriving DecidableEq, Repr, Inhabited

def Direction.read : String → Option Direction
  | "top-to-bottom" => some .topToBottom
  | "bottom-to-top" => some .bottomToTop
  | "left-to-right" => some .leftToRight
  | "right-to-left" => some .rightToLeft
  | _ => none

/-- The document of the data that ICU opens for an identifier, whether that is an available locale or not: its own one, and else those of less narrow identifiers, with the script that goes with the region where no script is given; `none` where
it has none, and takes the one of the default locale. -/
def openedFor? (I : Locales) (id : Locale.LanguageId) : Option String :=
  let scriptOf (region : Option String) : Option String := (Locale.addLikely I.aliases.likely { language := id.language, region }).bind (·.script)
  let script := id.script <|> id.region.bind fun region => scriptOf (some region)
  let own : Locale.LanguageId := { id with variants := [] }
  let less := (if script == scriptOf id.region then [{ own with script := none }] else []) ++ [{ own with script, region := none }] ++ if script.isNone || script == scriptOf none then [{ language := id.language }] else []
  -- Its list has other names, too: `ars` for `ar_SA`, and `iw` for `he`, but not `ji` for `yi`.
  let another (id : Locale.LanguageId) : Option String := I.taken.bind fun taken =>
    let name := Data.fileName id
    taken.aliases.lookup name <|> if taken.locales.contains name then (Locale.canonicalLanguage I.aliases Locale.fuel id).bind fun id => I.nameOf id.toString else none
  (own :: less).findSome? fun id => I.nameOf id.toString <|> another id

/-- How the characters and the lines of a locale go. -/
def orientation? (I : Locales) (name : String) : Option (Direction × Direction) := do
  let order (which : String) : Option Direction := (I.text? name ["layout", "orientation", (which : String)]).bind Direction.read
  some (← order "characterOrder", ← order "lineOrder")

end Intl.Regions
