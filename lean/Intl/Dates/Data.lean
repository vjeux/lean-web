import Intl.Dates.GeneratorByIcu
import Intl.Regions.Preferences

/-!
# Dates and times of a locale

What the locale data has for a calendar in a locale (UTS #35 Part 4): its patterns, the patterns for intervals, and the names of its months, days, eras and
periods of a day.
-/

namespace Intl.Dates

open Data (Path Step Element)

/-- A locale by its name in the data, a calendar by its name for `-u-ca-`, and by its name in the data. -/
structure View where
  I : Locales
  name : String
  calendar : String
  type : String

/-- The other names of a calendar, which the data can have it by. -/
def _root_.Intl.Locales.oldNames (I : Locales) (calendar : String) : List String :=
  ((I.aliases.keys.find? fun k => k.key == "ca" && k.extension == "u").map fun k => (k.names.filter fun (_, to) => to == calendar).map (·.1)).getD []

def _root_.Intl.Locales.dates (I : Locales) (name calendar : String) : View :=
  -- The data has a calendar by its name for `-u-ca-` or by an older one.
  let has (type : String) : Bool := ((I.data.root "main/root").path ["dates", "calendars", "calendar"]).any fun e => e.attribute? "type" == some type
  { I, name, calendar, type := ((calendar :: I.oldNames calendar).find? has).getD calendar }

def View.path (v : View) (rest : Path) : Path := (["dates", "calendars", .of "calendar" [("type", v.type)]] : Path) ++ rest

def View.text? (v : View) (path : Path) : Option String := v.I.text? v.name (v.path path)

/-- The elements in the one at a path, those of the locale in front of those of its parents; `sorted` puts those of one document into another order than the data have. -/
def View.children (v : View) (path : Path) (sorted : List Element → List Element := id) (withRoot : Bool := true) : List Element := v.I.source.children v.name 16 (v.path path) sorted withRoot

/-- `standard` is the type of a pattern that has no other. -/
def pattern : Step := .of "pattern" [("type", "standard")]

/-- The pattern of a length as the data has it: of `dateFormats`, `timeFormats` or `dateTimeFormats`, by what `sort` names. -/
def stylePath (sort length : String) (type : String := "standard") : Path :=
  [.of (sort ++ "Formats") [], .of (sort ++ "FormatLength") [("type", length)], .of (sort ++ "Format") [("type", type)], pattern]

/-- The locale and its parents, without `root`. -/
def View.locales (v : View) : List String := (Data.chain v.I.source.parents v.I.source.likely 16 v.name).filter (· != "root")

/-- Where ICU has the patterns of a calendar for a locale. A calendar has its times, its dates and what joins them in one entry there, and a locale without any of them has the entry of a parent, or of the calendar that `root` sends to: its
times are not those of its own Gregorian calendar then, as they are by the aliases of the data. `fuel` bounds how many calendars one leads to. -/
def View.withStyles (v : View) : (fuel : Nat) → View
  | 0 => v
  | fuel + 1 =>
    let paths := ["date", "time", "dateTime"].flatMap fun sort => ["full", "long", "medium", "short"].map fun length => v.path (stylePath sort length)
    match v.locales.find? fun name => paths.any fun path => (Data.firstIn v.I.source path [name]).isSome with
    | some name => { v with name }
    | none => match (v.I.source.document "main/root").bind fun root => Data.aliased root [] (v.path ["dateFormats"]) with
      | some path => match path.findSome? fun step => if step.name == "calendar" then step.key.lookup "type" else none with
        | some type => View.withStyles { v with type } fuel
        | none => v
      | none => { v with name := "root" }

/-- The pattern of a `date` or a `time` of a length, `full` to `short`. [dateFormats/prose-2] -/
def View.style? (v : View) (sort length : String) : Option String := (if v.I.asIcu then v.withStyles 4 else v).text? (stylePath sort length)

/-- The numbering systems that such a pattern asks for, `hebr` or `d=hanidays`, beside the one of the locale (`#Date_Format_Patterns`). -/
def View.numbersOfStyle? (v : View) (sort length : String) : Option String :=
  let v := if v.I.asIcu then v.withStyles 4 else v
  (v.I.source.element? v.name 16 (v.path (stylePath sort length))).bind (·.attribute? "numbers")

/-- The pattern that joins a date and a time, for a date of a length: the one for a certain time of a day (`#dateTimeFormat`), or for an interval the standard one. ICU has the first one from the calendar or from the Gregorian one,
by the locale and its parents but not by `root`; and there the four lengths of a calendar are one entry, so that a locale that has a pattern for a certain time for one of them has its standard ones for the others. -/
def View.glue (v : View) (length : String) (isInterval : Bool := false) : String :=
  let ofTime (v : View) : Option String := do
    let text (type length : String) (locales : List String) : Option String := (Data.firstIn v.I.source (v.path (stylePath "dateTime" length type)) locales).map (·.text)
    let own := v.locales.dropWhile fun name => ["full", "long", "medium", "short"].all fun length => (text "atTime" length [name]).isNone
    if own.isEmpty then none else text "atTime" length own <|> text "standard" length own
  let certain := if v.I.asIcu then [v, { v with type := "gregorian" }].findSome? ofTime else v.text? (stylePath "dateTime" length "atTime")
  ((if isInterval then none else certain) <|> v.text? (stylePath "dateTime" length)).getD "{1} {0}"

/-- An element without the attributes that make it another form of one. -/
def isPlain (e : Element) (element : String) : Bool := e.name == element && e.key.length == 1

/-! ## A date with a time -/

/-- What a date and a time are joined for: a certain time of a day, a time of a day that is named relative to today, or anything else, such as an interval. -/
inductive Joined where
  | atTime
  | relative
  | standard
deriving DecidableEq, Repr, Inhabited

/-- The pattern that joins a date of a length with a time. Without one of its own for a certain time or a relative day, the standard one is taken. [dateTimeFormat/prose-2/1, 2; dateTimeFormat/table-1; dateTimeFormat/prose-6/1, 2; dateTimeFormat/prose-7/1, 2; dateTimeFormat/prose-8] -/
def View.joining (v : View) (length : String) (joined : Joined) : String :=
  let get (type : String) : Option String := v.text? (stylePath "dateTime" length type)
  let own := match joined with
    | .atTime => get "atTime"
    | .relative => get "relative"
    | .standard => none
  (own <|> get "standard").getD "{1} {0}"

/-- How the patterns for a date and for a time are joined in the answer to a request (`#Missing_Skeleton_Fields`, step 3): a time zone alone and a day of the week alone have patterns of their own in `appendItems`, where a
version has them, and all else is joined by the length of the date. [Missing_Skeleton_Fields/1/item-3/1 to 6] -/
def View.join (v : View) (joined : Joined) (date time : Skeleton) (ofDate ofTime : List Item) : List Item :=
  let append (request : String) : Option String := v.text? ["dateTimeFormats", "appendItems", .of "appendItem" [("request", request)]]
  let isOnly (s : Skeleton) (k : Kind) : Bool := !s.isEmpty && s.all (·.isKind k)
  let ofZone := if isOnly time .zone then append "Date-Timezone" else none
  let ofDay := if isOnly date .weekday then append "Time-Day-Of-Week" else none
  match ofZone, ofDay with
  | some pattern, _ => fillPlaces pattern [('0', ofDate), ('1', ofTime)]
  | none, some pattern => fillPlaces pattern [('0', ofTime), ('1', ofDate)]
  | none, none => fillPlaces (v.joining (glueLength date) joined) [('0', ofTime), ('1', ofDate)]

/-- The patterns by which a request is answered: `availableFormats` with those of the locale's parents, and the times and dates of each length, whose skeletons are their own fields. Of two with the same skeleton the first one counts, and one that the data have a skeleton for before a style. Those with a day as a
word count only where the locale has such words, so that else the one with its number is taken. [Element_dayOfMonth/prose-6; Element_dayOfMonth/prose-7]
[availableFormats_appendItems/requirement-1/2, prose-13] -/
def View.available (v : View) (hasStyles : Bool := true) : List Available :=
  -- ICU has the entries of a table by their names in ASCII, and of two patterns that are as close to a request the first one counts.
  let sorted (all : List Element) : List Element := if v.I.asIcu then all.mergeSort fun a b => decide (((a.attribute? "id").getD "") ≤ (b.attribute? "id").getD "") else all
  let named := (v.children ["dateTimeFormats", "availableFormats"] sorted).filterMap fun e =>
    if isPlain e "dateFormatItem" && e.text != Data.noValue then
      (e.attribute? "id").map fun id => { skeleton := readSkeleton id, items := readPattern e.text, isNamed := true : Available }
    else none
  let styles := if !hasStyles then [] else ["time", "date"].flatMap fun sort => ["full", "long", "medium", "short"].filterMap fun length =>
    (v.style? sort length).map fun p => let items := readPattern p; { skeleton := fieldsOf items, items : Available }
  let hasDays := (v.I.source.element? v.name 16 (v.path ["dayOfMonths"])).isSome
  if v.I.asIcu then inOrderOfIcu styles named
  else ((named ++ styles).filter fun a => hasDays || !a.skeleton.any fun f => f.isKind .day && !f.isNumber).foldl (init := []) fun all a =>
    let a := { a with skeleton := a.skeleton.whole }
    if all.any fun b => b.skeleton == a.skeleton then all else all ++ [a]

/-- What the data calls the fields of a date. -/
def fieldType : Kind → String
  | .era => "era"
  | .year => "year"
  | .quarter => "quarter"
  | .month => "month"
  | .week => "week"
  | .day => "day"
  | .weekday => "weekday"
  | .period => "dayperiod"
  | .hour => "hour"
  | .minute => "minute"
  | .second | .fraction => "second"
  | .zone => "zone"

def View.generator (v : View) (hasStyles : Bool := true) (joined : Joined := .atTime) : Generator := {
  asIcu := v.I.asIcu
  available := v.available hasStyles
  append := fun request => v.text? ["dateTimeFormats", "appendItems", .of "appendItem" [("request", request)]]
  nameOf := fun k => (v.I.text? v.name ["dates", "fields", .of "field" [("type", fieldType k)], "displayName"]).getD ""
  join := if v.I.asIcu then fun date _ ofDate ofTime => fillPlaces (v.glue (glueLength date)) [('0', ofTime), ('1', ofDate)] else v.join joined
  decimal := (v.I.text? v.name ["numbers", .of "symbols" [("numberSystem", (v.I.text? v.name ["numbers", "defaultNumberingSystem"]).getD "latn")],
    "decimal"]).getD "." }

/-! ## Names -/

/-- What the data calls a width of §11.5.5, for months, days and periods of a day. -/
def widthName (width : String) : String :=
  match width with
  | "narrow" => "narrow"
  | "short" => "abbreviated"
  | _ => "wide"

/-- The names of months, days and periods have two forms: for a date with a day (`format`), and for one word alone. -/
def contextName (isAlone : Bool) : String := if isAlone then "stand-alone" else "format"

/-- The pattern for a leap month around the name of a month; `width` is `none` around a number. [months_days_quarters_eras/requirement-5/2; months_days_quarters_eras/prose-3; months_days_quarters_eras/prose-4; monthPatterns_cyclicNameSets/requirement-1/1, 2; monthPatterns_cyclicNameSets/prose-2/2] -/
def View.leapPattern? (v : View) (width : Option String) (isAlone : Bool := false) : Option String :=
  let context := if width.isNone then "numeric" else contextName isAlone
  v.text? ["monthPatterns", .of "monthPatternContext" [("type", context)], .of "monthPatternWidth" [("type", (width.map widthName).getD "all")],
    .of "monthPattern" [("type", "leap")]]

/-- The name of a year in a cycle of names, by its number (`#monthPatterns_cyclicNameSets`). [monthPatterns_cyclicNameSets/prose-4/1 to 5] -/
def View.yearName? (v : View) (number : String) : Option String :=
  v.text? ["cyclicNameSets", .of "cyclicNameSet" [("type", "years")], .of "cyclicNameContext" [("type", "format")],
    .of "cyclicNameWidth" [("type", "abbreviated")], .of "cyclicName" [("type", number)]]

/-- The name of an era by its number in the data. [Calendar_Data/prose-10/1 to 4] -/
def View.era? (v : View) (number : Nat) (width : String) : Option String :=
  let element := match width with
    | "narrow" => "eraNarrow"
    | "short" => "eraAbbr"
    | _ => "eraNames"
  v.text? ["eras", (element : String), .of "era" [("type", toString number)]]

/-! ## Periods of a day (`#Day_Period_Rule_Sets`) -/

/-- The minutes from midnight that a time such as `06:00` is. -/
def minutesOf (time : String) : Option Nat :=
  match time.splitOn ":" with
  | [h, m] => do some ((← h.toNat?) * 60 + (← m.toNat?))
  | _ => none

/-- The period of a day that a time is in, by the rules of a locale for times; `am` and `pm` where it has none. Noon and midnight are one minute long.
`saysMidnight` is whether 0:00 is midnight: UTS #35 lets a program say it, as midnight can be the end of a day too (`#Fixed_periods`). [dayPeriods/requirement-1/2, 4; Day_Period_Rule_Sets/prose-1; Day_Period_Rule_Sets/prose-3/1, 2; Variable_periods/1/item-1/1 to 3; Variable_periods/1/item-2/1, 2; Variable_periods/1/item-3/1, 2; Variable_periods/1/item-4/1, 2; Variable_periods/1/item-8/1 to 3] -/
def periodOf (I : Locales) (locale : String) (minutes : Nat) (saysMidnight : Bool := false) : String :=
  let sets := ((I.data.root "supplemental/dayPeriods").all "dayPeriodRuleSet").filter fun e => (e.attribute? "type").isNone
  let all := sets.flatMap (·.all "dayPeriodRules")
  let own (name : String) : Option Element := all.find? fun (e : Element) => (Locale.words ((e.attribute? "locales").getD "")).contains name
  -- The rules are those of a language, whatever its script is.
  let rules := match firstOfChain { given := fun _ => none, byScript := false } I.aliases.likely own locale with
    | some e => e.all "dayPeriodRule"
    | none => []
  let at_ := rules.find? fun e => (e.attribute? "at").bind minutesOf == some minutes && (saysMidnight || minutes != 0)
  let within := rules.find? fun e => match (e.attribute? "from").bind minutesOf, (e.attribute? "before").bind minutesOf with
    | some first, some last => if first < last then first ≤ minutes && minutes < last else first ≤ minutes || minutes < last
    | _, _ => false
  match (at_ <|> within).bind (·.attribute? "type") with
  | some type => type
  | none => if minutes < 720 then "am" else "pm"

end Intl.Dates
