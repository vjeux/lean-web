import Intl.Dates.Choices
import Intl.Implementation
import Intl.Lists
import Intl.Names.Display
import Intl.Numbers.Layout
import Intl.Numbers.Rbnf
import Intl.Numbers.Samples
import Intl.Answers.Dates
import Protocol.Json
import Run.LocaleNumbers

/-!
# What the locale data's own tests ask

CLDR has tests of its data, `common/testData/`, for whoever reads them by UTS #35: names and canonical forms of identifiers, numbers by rules and by patterns, the pattern for a skeleton, and dates as a style or a skeleton has them. Here is what an
implementation with these data says to them, and to the samples that the plural rules have themselves. ECMA-402 asks for most of this in another way: one field of a date after the other, and no number in scientific notation by a pattern.

`answer?` is asked by `lean-web-locales` (`Run.Locales`). Its requests have an `"ask"`, and a `"locale"` by its name in the data, `en_GB`:

* `canonical`, with an `"id"`: `{"id": …}`, the identifier in canonical form, or null;
* `likely`, with an `"id"`: `{"most", "script", "region"}`, with its likely subtags, and without those that are likely, where the script or the region is rather kept; null where the data have none;
* `name`, with an `"id"` and a `"display"`, `standard` or `dialect`: `{"name": …}`, or null;
* `words`, with a `"kind"` of rules, `SpelloutRules`, a `"set"`, and `"numbers"` as texts: `{"texts": […]}`;
* `number`, with a `"style"`, `decimal`, `percent` or `scientific`, a `"compact"` length or none, `"most"` digits of a fraction, and `"numbers"`: `{"texts": […]}`;
* `pattern`, with a `"calendar"` and `"skeletons"`: `{"patterns": […]}`;
* `date`, with a `"calendar"`, a local `"time"`, `2000-01-01 00:00`, with the nanoseconds of its second as `"fraction"`, its `"offset"` and its `"zone"`, and with `"date"` and `"time style"`, `"joined"` as `standard` or `atTime`, or with a `"skeleton"` or a `"pattern"`: `{"text": …}`;
* `list`, with a `"type"`, `standard-short`, `or` or `unit`, and `"elements"`: `{"text": …}`, or null;
* `lists of`: `{"wrong": […], "lists": n}`, what is wrong with the patterns that the locale has for lists, and how many types it has;
* `clusters`, with a `"text"`: `{"pieces": […]}`;
* `samples`, with an `"ordinal"` flag: `{"wrong": […], "samples": n}`, each sample of the locale's plural rules that has another category than its rule;
* `request`, as `pattern`, but by what the text says of an interface for that, and not by what the tests have: a date and a time are `"joined"` as `atTime`, or as it says there, the patterns of the styles count, and only those of `"hour"`,
  `"minute"` and `"second"` that `"widths"` names are as wide as in the request;
* `region`, with a `"tag"`: what is common where the locale is, with what the keys of its tag say: `{"first day"}`, `{"weekend"}`, `{"least days"}`, `{"calendars"}`, `{"cycles"}` or `{"preferred cycle"}`, whichever it is asked `"of"`;
* `era`, with a `"calendar"` and a `"date"` of the Gregorian one: `{"code", "aliases"}` of the era that the day is in, or null;
* what the sentences about numbers need is in `Run.LocaleNumbers`;
* `field`, with a `"field"`, and with an `"offset"`, or with a `"count"`, a category of plurals, and whether it is `"past"`: `{"text": …}`, its name, that of an instance near the one of today, or the pattern for so many of them.
-/

namespace Run.LocaleData

open Intl
open Protocol (Json)

/-- The text, or null. -/
def orNull : Option String → Json
  | some s => .str s
  | none => .null

def readId (I : Implementation) (id : String) : Option Locale.Id := Locale.Id.read I.grammars.core (Locale.normal id)

/-! ## Identifiers -/

/-- An identifier in canonical form. What the locale data call `posix` is a key there. -/
def canonical (I : Implementation) (id : String) : Option String :=
  ((readId I id).bind fun id => Locale.canonical I.aliases Locale.fuel (Locale.withoutPosix id)).map (·.toString)

/-- The likely subtags of an identifier, and what is left of it without those, by which of the two is kept. -/
def likely (I : Implementation) (id : String) : Json :=
  let id := ((readId I id).bind (Locale.canonical I.aliases Locale.fuel)).map (·.language)
  let text (found : Option Locale.LanguageId) : Json := orNull (found.map (·.toString))
  .obj [("most", text (id.bind (Locale.addLikely I.aliases.likely))), ("script", text (id.bind (Locale.removeLikely I.aliases.likely .script))), ("region", text (id.bind (Locale.removeLikely I.aliases.likely .region)))]

/-- The name of a language identifier in a locale. -/
def name (I : Implementation) (locale display id : String) : Option String := do
  let id ← Locale.canonical I.aliases Locale.fuel (← readId I id)
  let v : Names.View := { I, name := locale, alt := none }
  v.language? (display == "dialect") id.language true

/-! ## Numbers -/

/-- A number as a text has it, `-1.5E-7`: its digits and how many of them are behind the point, and its sign. -/
def readDecimal (s : String) : Option Numbers.Rbnf.Number :=
  let (isNegative, s) := if s.startsWith "-" then (true, (s.drop 1).toString) else (false, s)
  if s == "Infinity" then some { digits := 0, isNegative, isInfinite := true }
  else if s == "NaN" then some { digits := 0, isNaN := true }
  else match s.splitOn "E" with
    | [mantissa] => (Numbers.Written.read mantissa).map fun w => { digits := w.digits, scale := w.scale, isNegative }
    | [mantissa, exponent] => do
      let w ← Numbers.Written.read mantissa
      let e ← exponent.toInt?
      -- The exponent moves the point.
      let (digits, scale) := ({ w with exponent := e } : Numbers.Written).shifted
      some { digits, scale, isNegative }
    | _ => none

/-- A decimal without the zeros at the end of its fraction. -/
def withoutZeros (digits scale : Nat) : Nat × Nat := let zeros := Numbers.zerosAtEnd scale digits; (digits / Numbers.tenTo zeros, scale - zeros)

/-- The digits and the separators of a numbering system in a locale. -/
def signsOf (v : Numbers.View) : Numbers.DigitSigns :=
  let own := (((Numbers.digitSystems v.I.data).lookup v.system).getD "0123456789").toList
  { digit := fun d => ((own[d]?).map Char.toString).getD "", decimal := (v.symbol? "decimal").getD ".", group := (v.symbol? "group").getD "," }

/-- One side of a pattern as a text: signs and symbols are those of the locale, with the marks of direction that they have. -/
def sideOf (v : Numbers.View) (pieces : List Numbers.Piece) : String := String.join (pieces.map fun
  | .literal t => t
  | .minus => (v.symbol? "minusSign").getD "-"
  | .plus => (v.symbol? "plusSign").getD "+"
  | .percent => v.percentSign
  | _ => "")

/-- A number by a pattern, with the digits that the pattern asks for unless `digits` says others, and with separators where so many digits stand before the first one. -/
def byPattern (v : Numbers.View) (p : Numbers.Pattern) (n : Numbers.Rbnf.Number) (digits : Option Numbers.Digits := none) (least : Nat := 1) : String :=
  let side := if n.isNegative then p.negative else p.positive
  let least := max least (((v.text? ["numbers", "minimumGroupingDigits"]).bind (·.toNat?)).getD 1)
  sideOf v side.before ++ (digits.getD p.positive.digits).write (signsOf v) least n.digits n.scale ++ sideOf v side.after

/-- A number in scientific notation (`#sci`): the mantissa has as many significant digits as its pattern says, or `most` behind the point where it says nothing, and the exponent has the sign of the locale. -/
def scientific (v : Numbers.View) (pattern : String) (most : Option Nat) (n : Numbers.Rbnf.Number) : Option String := do
  let p ← Numbers.Scientific.read pattern
  let (digits, scale) := withoutZeros n.digits n.scale
  -- Where there is a limit, the number has its first digits alone, rounded half to even, which can make it longer by one.
  let count := (Nat.toDigits 10 digits).length
  let (digits, scale) := match p.mostSignificant <|> most.map (· + 1) with
    | some most => if most < count then
        let places := count - most
        let (q, r, unit) := (digits / Numbers.tenTo places, digits % Numbers.tenTo places, Numbers.tenTo places)
        let q := if 2 * r < unit then q else if unit < 2 * r then q + 1 else if q % 2 == 0 then q else q + 1
        if places ≤ scale then withoutZeros q (scale - places) else (q * Numbers.tenTo (places - scale), 0)
      else (digits, scale)
    | none => (digits, scale)
  let magnitude : Int := if digits == 0 then 0 else (Nat.toDigits 10 digits).length - 1 - (scale : Int)
  let exponent := if digits == 0 then 0 else p.exponentFor magnitude
  let w := (({ digits, scale } : Numbers.Written).takeOut exponent)
  let signs := signsOf v
  let integer := p.mantissa.takeWhile (· != '.')
  let fraction := (p.mantissa.dropWhile (· != '.')).drop 1
  let form : Numbers.Digits := { leastInteger := max 1 (Numbers.countOf '0' integer), leastFraction := Numbers.countOf '0' fraction, mostFraction := w.scale }
  let minus := (v.symbol? "minusSign").getD "-"
  let sign := if exponent < 0 then minus else if p.hasPlus then (v.symbol? "plusSign").getD "+" else ""
  some ((if n.isNegative then minus else "") ++ sideOf v p.before ++ form.write signs 1 w.digits w.scale ++ (v.symbol? "exponential").getD "E" ++ sign ++ String.join ((Numbers.digitsWith p.leastExponent exponent.natAbs).map signs.digit) ++ sideOf v p.after)

/-- A number in its compact form (`#Compact_Number_Formats`): two digits that count, or all of its integer where that has more, without a fraction then. The tests have been made by `min2` of ECMA-402, with a separator
only where two digits stand before it. -/
def compact (v : Numbers.View) (length : String) (n : Numbers.Rbnf.Number) : Option String := do
  let c : Numbers.Compact := { length }
  -- The number of a magnitude, rounded: its digits and the power of ten that is taken out.
  let rounded (exponent : Nat) : Nat × Nat :=
    let (digits, scale) := (n.digits, n.scale + exponent)
    let places := (Nat.toDigits 10 digits).length
    -- How many digits stand behind the point, so that two count.
    let most := if scale < places then (if places - scale == 1 then 1 else 0) else scale - places + 2
    let (digits, scale) := Numbers.roundTo most digits scale
    withoutZeros digits scale
  let magnitude : Int := if n.digits == 0 then 0 else (Nat.toDigits 10 n.digits).length - 1 - (n.scale : Int)
  let exponent := v.exponentOf c magnitude.toNat
  let (digits, scale) := rounded exponent
  -- What is rounded to the next power of ten has the pattern of that.
  let next := (Nat.toDigits 10 digits).length - 1 - (scale : Int) + exponent
  let exponent := if magnitude < next && 0 ≤ next then v.exponentOf c next.toNat else exponent
  let (digits, scale) := rounded exponent
  let shown : Numbers.Shown := { written := some { digits, scale }, exponent, isNegative := n.isNegative }
  let plain ← v.pattern? "decimal"
  let form : Numbers.Digits := { plain.positive.digits with leastFraction := 0, mostFraction := scale }
  let pattern := if exponent == 0 then plain else ((v.compactTextFor? c shown).map Numbers.Pattern.read).getD plain
  some (byPattern v pattern { digits, scale, isNegative := n.isNegative } (some form) 2)

/-- A number in a style, or in a compact form. `most` is how many digits stand behind the point at most, where that is not for the pattern to say. -/
def number (I : Implementation) (locale style : String) (length : Option String) (most : Option Nat) (n : Numbers.Rbnf.Number) : Option String := do
  let v := I.numbers locale
  match style, length with
  | "decimal", some length => compact v length n
  | "decimal", none =>
    let p ← v.pattern? "decimal"
    some (byPattern v p n (most.map fun most => { p.positive.digits with mostFraction := most }))
  | "percent", _ =>
    let p ← v.pattern? "percent"
    let n := { n with digits := n.digits * 100 }
    some (byPattern v p n (most.map fun most => { p.positive.digits with mostFraction := most }))
  | "scientific", _ =>
    let path : Data.Path := ["numbers", .of "scientificFormats" [("numberSystem", v.system)], "scientificFormatLength", .of "scientificFormat" [("type", "standard")], .of "pattern" [("type", "standard")]]
    scientific v (← v.text? path) most n
  | _, _ => none

/-! ## Dates -/

/-- The letters that a request can have for the hours of a region (`#Time_Data`): the preferred one, and those that are allowed, by preference. -/
def hoursOf (I : Implementation) (locale : String) : String × List String :=
  let id := ((readId I locale).map (·.language)).getD {}
  let own := (Data.regionChain I.aliases.likely id none).findSome? fun region => do
    let e ← Regions.withRegion (Regions.supplemental I.data ["timeData", "hours"]) "regions" region
    some ((← e.attribute? "preferred"), Locale.words (← e.attribute? "allowed"))
  own.getD ("H", ["H"])

/-- The pattern of a locale for a skeleton (`#availableFormats_appendItems`). The tests have been made with the patterns alone that stand there with a skeleton, with the widths of a time as they are asked for, but for hours by `j`, `J` and `C`, and with the
standard pattern between a date and a time, which the text offers for the current time. -/
def itemsFor (I : Implementation) (locale calendar skeleton : String) : List Dates.Item :=
  let (preferred, allowed) := hoursOf I locale
  let request := Dates.readSkeleton skeleton
  ((I.calendarData locale calendar).view.generator false .standard).bestInRegion preferred allowed request { hours := !request.any fun f => "jJC".toList.contains f.letter, minutes := true, seconds := true }

/-- A moment as the fields of a pattern need it, by the local time of a zone. -/
def fieldsAt (I : Implementation) (calendar : String) (local_ : Int) : Option Dates.Fields := do
  let day := local_.fdiv 86400
  let C := Dates.ruleFor I.choices calendar day (← ruleOf? calendar)
  let p := C.partsOf day
  let (era, year, _) := Answers.eraOf (I.eras calendar) C day p.year
  -- An era without a beginning counts backwards, as that before Christ does: its first year is the one before the next era. ECMA-402 has that in its own steps.
  let year := if era.any (·.start.isNone) && year ≤ 0 then 1 - year else year
  let second := (local_.emod 86400).toNat
  some { era := (era.map (·.number)).getD 0, eraOf := era.bind (·.inheritedFrom), year, extendedYear := p.year, relatedYear := p.year, cycle := if Answers.hasCycle calendar then some (Answers.cyclicYear p.year) else none
         month := Answers.monthNumber calendar p.named.number p.named.isLeap, isLeapMonth := p.named.isLeap && Answers.hasCycle calendar, hasLeapName := Answers.hasLeapName calendar p.isInLeapYear p.named.number p.named.isLeap, day := p.day, dayOfYear := p.dayOfYear.toNat
         weekday := p.dayOfWeek.toNat, julianDay := day + 2440588, hour := second / 3600, minute := second / 60 % 60, second := second % 60 }

/-- A moment in a locale by a pattern, with the zone by its name. -/
def written (I : Implementation) (locale calendar zone : String) (time : Int) (nanosecond : Nat) (items : List Dates.Item) : Option String := do
  -- No database has the zone that nobody knows, whose clock is that of UTC.
  let moment ← if zone == "Etc/Unknown" then (Answers.momentIn I "UTC" time).map ({ · with zone }) else Answers.momentIn I zone time
  let fields := { ← fieldsAt I calendar (time + moment.offset) with nanosecond }
  let id ← readId I locale
  let region := Regions.regionOf I id
  let v := I.numbers locale
  let own := (((Numbers.digitSystems I.data).lookup v.system).getD "").toList
  let digits (s : String) : String := s.map fun c => if c.isDigit then (own[c.toNat - 48]?).getD c else c
  let zones : Zones.View := { I, directory := I.directory.get, name := locale, region := Zones.countryOfLocale I.toLocales id, withDigits := digits, choices := I.zoneChoices }
  let short := ((I.directory.get.short.toList.find? fun (_, name) => name == moment.zone).map (·.1)).getD "unk"
  let C ← ruleOf? calendar
  let writer : Dates.Writer := {
    view := (I.calendarData locale calendar).view
    manner := { digits, firstDay := (Regions.firstDay? I.data region).getD 1, minDays := Regions.minDays I.data region, period := Dates.periodOf I locale }
    daysIn := fun year => (C.first (year + 1) - C.first year).toNat
    zone := Dates.zoneText zones moment short (moment.zone != "Etc/Unknown")
    decimal := (v.symbol? "decimal").getD "." }
  some (writer.write fields items)

/-- The items of a date with the numbers that its style asks for in another numbering system (`#dateFormats`) written already, as the steps of ECMA-402 have them written by `NumeralInLocale`. -/
def withNumerals (I : Implementation) (calendar numbers : String) (fields : Dates.Fields) (items : List Dates.Item) : List Dates.Item :=
  items.map fun
    | .field f =>
      let value : Option Int := match f.letter with
        | 'y' => some fields.year
        | 'r' => some fields.relatedYear
        | 'M' => some fields.month
        | 'd' => some fields.day
        | _ => none
      ((value.filter fun _ => f.isNumber).bind fun value => Dates.numeral? (I.calendarData "root" calendar).view.I numbers f.letter value (f.length == 2)).elim (.field f) .literal
    | literal => literal

/-- The pattern of a date of one style with a time of another one, joined for a certain time or for any other use (`#dateTimeFormat`). -/
def styled (I : Implementation) (locale calendar : String) (date time : Option String) (joined : Dates.Joined) : Option (List Dates.Item) := do
  let view := (I.calendarData locale calendar).view
  match date, time with
  | some date, none => some (Dates.readPattern (← view.style? "date" date))
  | none, some time => some (Dates.readPattern (← view.style? "time" time))
  | some date, some time => some (Dates.fillPlaces (view.joining date joined) [('0', Dates.readPattern (← view.style? "time" time)), ('1', Dates.readPattern (← view.style? "date" date))])
  | none, none => none

/-! ## Plural rules -/

/-- Each sample of the plural rules of a locale that has another category than its rule (`#Samples`), and how many samples there are. -/
def samples (texts : Syntax.Texts) (rules : Data.Element) : List String × Nat :=
  let all := (rules.all "pluralRule").map fun rule => (Numbers.samplesOf texts rule.text).map fun (integers, decimals) => (integers.toList ++ decimals.toList).flatMap (·.numbers)
  ((Numbers.wrongSamples texts rules).map fun (category, w, found) => s!"{w.digits} with {w.scale} behind the point and the exponent {w.exponent} is {found}, and a sample of {category}", ((all.map fun numbers => (numbers.getD []).length)).sum)

/-! ## The answers -/

def texts (all : List (Option String)) : Json := .arr (all.map orNull)

/-- The texts of a request under a name. -/
def textsAt (name : String) (request : Json) : Except String (List String) := do
  (← request.get name Json.arr?).mapM fun s => s.str?.elim (.error s!"something in {name} is no text") .ok

/-- A text that a request can have. -/
def text? (name : String) (request : Json) : Option String := (request.field? name).bind (·.str?)

/-- The grapheme clusters of a text by the rules of a locale (UTS #35 Part 2, `#Segmentations`). -/
def clusters (I : Implementation) (locale text : String) : List String :=
  let all := text.toList
  let ends := ((I.segments locale "GraphemeClusterBreak").boundaries (all.map (·.toNat)).toArray)
  (ends.zip (ends.drop 1)).map fun (first, last) => String.ofList ((all.take last).drop first)

/-- A list of a type in a locale (`#ListPatterns`), `standard-short` or `or`, put together from the back: with the word that stands before its last element. -/
def list (I : Implementation) (locale type : String) (elements : List String) : Option String :=
  (Lists.patternsOf? I locale type).map fun p => Lists.format ((elements.getLast?).elim p (p.before I.asIcu locale type ·)) elements

/-- What is wrong with the patterns for the lists of a locale: with each type whose patterns have something where they may have nothing, and with each that gives another list from the front than from the back. -/
def wrongInLists (I : Implementation) (locale : String) : List String × Nat :=
  let own := (["standard", "or", "unit"].flatMap fun type => [type, type ++ "-short", type ++ "-narrow"]).filterMap fun type => (Lists.patternsOf? I locale type).map (type, ·)
  (own.flatMap fun (type, p) =>
    let (start, middle, last) := (Lists.Around.read p.start, Lists.Around.read p.middle, Lists.Around.read p.last)
    (if Lists.isShaped start middle last then [] else [s!"{type} has something in front of its first place or behind its second one"]) ++
      if Lists.fromFront start middle last "a" ["b", "c", "d", "e"] == Lists.fromBack start middle last "a" ["b", "c", "d", "e"] then [] else [s!"{type} gives another list from the front"], own.length)

/-- spec 017 FR15 (UTS #35 Part 2, `#ListPatterns`): where nothing is wrong with a locale, every list that it has is the same from the front as from the back. -/
theorem lists_both_ways {I : Implementation} {locale type : String} {p : Lists.Patterns} (h : (wrongInLists I locale).1 = [])
    (ht : type ∈ ["standard", "or", "unit"].flatMap fun type => [type, type ++ "-short", type ++ "-narrow"]) (hp : Lists.patternsOf? I.toLocales locale type = some p) (first : String) (rest : List String) :
    Lists.fromFront (.read p.start) (.read p.middle) (.read p.last) first rest = Lists.fromBack (.read p.start) (.read p.middle) (.read p.last) first rest := by
  apply Lists.fromFront_eq_fromBack
  have h := List.flatMap_eq_nil_iff.1 h (type, p) (List.mem_filterMap.2 ⟨type, ht, by rw [hp]; rfl⟩)
  simp only [List.append_eq_nil_iff] at h
  cases e : Lists.isShaped (.read p.start) (.read p.middle) (.read p.last)
  · simp [e] at h
  · rfl

/-- What is common in the region of a locale, whose tag can have keys for it (`#Week_Data`, `#Time_Data`, `#Calendar_Preference_Data`): one thing of these, by its name. -/
def regionOf (I : Implementation) (tag of : String) : Except String Json := do
  let some id := Locale.Id.read I.grammars.core tag | .error s!"`{tag}` is no locale"
  let region := Regions.regionOf I id
  let day (n : Nat) : Json := ((Regions.days[n - 1]?).map Json.str).getD .null
  let own : Json ← match of with
    | "first day" => .ok (((Regions.firstDayOf I id).map day).getD .null)
    | "weekend" => .ok (.arr (((Regions.weekend? I.data region).getD []).map day))
    | "least days" => .ok (.num (Regions.minDays I.data region))
    | "calendars" => .ok (.arr (((Regions.calendars? I region).getD []).map .str))
    | "cycles" => .ok (.arr ((Regions.cyclesOf I id).map .str))
    | "preferred cycle" => .ok (orNull (Regions.keyOf id "hc" <|> (Regions.cyclesOf I id).head?))
    | other => .error s!"nothing of a region is called `{other}`"
  return .obj [(of, own)]

/-- The pattern for a request as the text has it for an interface: a date and a time joined for a certain time if nothing else is said, and the widths of a time those of the data but for the fields that are named. -/
def requested (I : Implementation) (locale calendar : String) (joined : Option String) (widths : List String) (skeleton : String) : List Dates.Item :=
  let (preferred, allowed) := hoursOf I locale
  let joined : Dates.Joined := match joined with
    | some "standard" => .standard
    | some "relative" => .relative
    | _ => .atTime
  ((I.calendarData locale calendar).view.generator true joined).bestInRegion preferred allowed (Dates.readSkeleton skeleton)
    { hours := widths.contains "hour", minutes := widths.contains "minute", seconds := widths.contains "second" }

/-- The name of a field, of an instance of it that is so many away, or the pattern for a number of them (`#Calendar_Fields`). -/
def field (I : Implementation) (locale : String) (request : Json) : Except String (Option String) := do
  let name ← request.get "field" Json.str?
  match (request.field? "offset").bind (·.int?), text? "count" request with
  | some offset, _ => return Dates.relativeName? I locale name offset
  | none, some category => return Dates.relativePattern? I locale name ((request.field? "past").bind (·.bool?) == some true) category
  | none, none => return I.text? locale (Dates.fieldPath name ++ (["displayName"] : Data.Path))

/-- The answer to a request; `none` for one of another kind. -/
def answer? (I : Implementation) (grammars : Option Syntax.Texts) (request : Json) : Except String (Option Json) := do
  let ask ← request.get "ask" Json.str?
  let locale := (text? "locale" request).getD "root"
  -- The tests can have a calendar by an older name.
  let calendar := Locale.canonicalValue I.aliases "u" "ca" ((text? "calendar" request).getD "gregory")
  match ask with
  | "canonical" => return some (.obj [("id", orNull (canonical I (← request.get "id" Json.str?)))])
  | "likely" => return some (likely I (← request.get "id" Json.str?))
  | "name" => return some (.obj [("name", orNull (name I locale (← request.get "display" Json.str?) (← request.get "id" Json.str?)))])
  | "words" =>
    let (kind, set) := (← request.get "kind" Json.str?, text? "set" request)
    return some (.obj [("texts", texts ((← textsAt "numbers" request).map fun n => (readDecimal n).bind (Numbers.Rbnf.format I locale kind set)))])
  | "number" =>
    let style ← request.get "style" Json.str?
    let most := (request.field? "most").bind (·.nat?)
    return some (.obj [("texts", texts ((← textsAt "numbers" request).map fun n => (readDecimal n).bind (number I locale style (text? "compact" request) most)))])
  | "pattern" => return some (.obj [("patterns", texts ((← textsAt "skeletons" request).map fun s => some (Dates.writePattern (itemsFor I locale calendar s))))])
  | "date" =>
    let joined : Dates.Joined := if text? "joined" request == some "standard" then .standard else .atTime
    let items := match text? "skeleton" request, text? "pattern" request with
      | some skeleton, _ => some (itemsFor I locale calendar skeleton)
      | none, some pattern => some (Dates.readPattern pattern)
      | none, none => styled I locale calendar (text? "date" request) (text? "time style" request) joined
    let some local_ := Zones.readInstant (← request.get "time" Json.str?) | .error "a time that nobody can read"
    let some offset := Zones.readAmount ((← request.get "offset" Json.str?).dropPrefix "+").toString | .error "an offset that nobody can read"
    let numbers := (text? "date" request).bind ((I.calendarData locale calendar).view.numbersOfStyle? "date")
    let items := match numbers, fieldsAt I calendar local_ with
      | some numbers, some fields => items.map (withNumerals I calendar numbers fields)
      | _, _ => items
    return some (.obj [("text", orNull (items.bind (written I locale calendar (← request.get "zone" Json.str?) (local_ - offset) (((request.field? "fraction").bind (·.nat?)).getD 0))))])
  | "list" => return some (.obj [("text", orNull (list I locale (← request.get "type" Json.str?) (← textsAt "elements" request)))])
  | "lists of" => let (wrong, count) := wrongInLists I locale; return some (.obj [("wrong", .arr (wrong.map .str)), ("lists", .num count)])
  | "clusters" => return some (.obj [("pieces", .arr ((clusters I locale (← request.get "text" Json.str?)).map .str))])
  | "request" =>
    let widths ← if (request.field? "widths").isSome then textsAt "widths" request else .ok []
    let pattern (s : String) : Option String := some (Dates.writePattern (requested I locale calendar (text? "joined" request) widths s))
    return some (.obj [("patterns", texts ((← textsAt "skeletons" request).map pattern))])
  | "region" => return some (← regionOf I (← request.get "tag" Json.str?) (← request.get "of" Json.str?))
  | "era" =>
    let some day := Dates.readDay (← request.get "date" Json.str?) | .error "a date that nobody can read"
    -- The eras are told by the name that the data have for a calendar.
    let named := (calendar :: I.oldNames calendar).map (Dates.erasOf I.data 4)
    let era := Dates.eraAt ((named.find? (!·.isEmpty)).getD []) day
    return some ((era.map fun e => Json.obj [("code", .str e.code), ("aliases", .arr (e.aliases.map .str))]).getD .null)
  | "field" => return some (.obj [("text", orNull (← field I locale request))])
  | "samples" =>
    let some grammars := grammars | .error s!"nothing says how the locale data {I.data.version} are read"
    let (file, type) := if (request.field? "ordinal").bind (·.bool?) == some true then ("supplemental/ordinals", "ordinal") else ("supplemental/plurals", "cardinal")
    let rules := (((I.data.root file).all "plurals").filter fun e => e.attribute? "type" == some type).flatMap (·.all "pluralRules")
    let some own := rules.find? fun e => (Locale.words ((e.attribute? "locales").getD "")).contains locale | .error s!"no plural rules are for {locale}"
    let (wrong, count) := samples grammars own
    return some (.obj [("wrong", .arr (wrong.map .str)), ("samples", .num count)])
  | _ => Run.LocaleNumbers.answer? I grammars locale request

end Run.LocaleData
