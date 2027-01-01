import Intl.Answers.Numbers
import Intl.Dates.Joined
import Intl.Lists
import Intl.Names.Display

/-!
# Answers about names, lists and relative times

The locale data of DisplayNames, ListFormat, RelativeTimeFormat and DurationFormat (§12.2.3, §13.2.3, §14.2.3, §18.2.3), and which pattern joins two parts of a list (§14.5.2).
-/

namespace Intl.Answers

open Ecma Names
open Data (Path Step)

variable {O : Ops}

/-! ## DisplayNames -/

/-- Where the names stand that Intl.DisplayNames gives: in a sentence, or alone. -/
def contextOf (I : Implementation) : Numbers.Context := if I.choices.namesStandAlone then .alone else .middle

/-- The name that Intl.DisplayNames has for a currency. V8 gives the whole name whatever is asked for, and the two others the code where the locale data have the currency without what is asked for. It is written as it stands in the
data in every engine, also where the others stand alone. -/
def currencyName? (I : Implementation) (name style code : String) : Option String :=
  let path := Numbers.currencyPath code
  let long : Option String := I.text? name (path ++ (["displayName"] : Data.Path))
  -- A locale without a narrow symbol has the ordinary one, and ICU asks its parents for a narrow one first, as beside a number.
  let ordinary := I.text? name (path ++ (["symbol"] : Data.Path))
  let narrow : Data.Path := path ++ [.of "symbol" [("alt", "narrow")]]
  let own := match style with
    | "long" => long
    | "narrow" => (if I.asIcu then I.source.exactText? name narrow else none) <|> I.text? name narrow
    | _ => ordinary
  match I.choices.currencyNames with
  | .symbols => own
  | .names => long
  | .orCode inRoot =>
    -- What stands beside a number, by its category, is apart from the names and the symbols, and so is every other form of a symbol.
    let isName (e : Data.Element) : Bool := (e.name == "symbol" || e.name == "displayName") && e.key.isEmpty
    let has (name : String) : Bool := (I.source.document s!"main/{name}").any fun root => (root.find? path).any fun e => e.children.any isName
    own <|> if ((Data.chain I.source.parents I.source.likely 16 name).filter fun name => inRoot || name != "root").any has then some code else none

/-- The name of a region. That of a code that is not in use any more is the name of the region that has taken its place, in an engine that knows it; those that go by a list have the long one in every style. -/
def regionName? (I : Implementation) (v : Names.View) (code : String) : Option String :=
  match v.region? code with
  | some name => some name
  | none =>
    if I.choices.oldRegions.has code then (I.aliases.region? code).bind (if I.choices.oldRegions == .listed then { v with alt := none } else v).region?
    else none

/-- The identifier whose name is looked for: ICU has the name of `root` for a language that nobody knows, which few locales have. An old region without a name has that of the one in its place, as alone; and `posix` is a variant in ICU. -/
def askedFor (I : Implementation) (v : Names.View) (id : Locale.Id) : Locale.LanguageId :=
  let id := (if I.tags?.isSome then Locale.withPosix id else id).language
  let region (code : String) : String := if (v.region? code).isNone && I.choices.oldRegions.has code then (I.aliases.region? code).getD code else code
  { id with language := if I.asIcu && id.language.getD "und" == "und" then some "root" else id.language, region := id.region.map fun code => region (code.map Char.toUpper) }

/-- The name of a code, of a type and in a style of §12.2.3; `none` where the data has none. -/
def displayName? (I : Implementation) (name type display style code : String) : Option String :=
  let v : Names.View := { I, name, alt := if style == "long" then none else some "short", hasFixedBrackets := I.choices.hasFixedBrackets }
  let asItStands (usage : String) : Option String → Option String := Option.map (Numbers.inContext I name usage (contextOf I))
  match type with
  | "language" => asItStands "languages" ((Locale.Id.read I.grammars.core code).bind fun id => v.language? (display == "dialect") (askedFor I v id))
  | "region" => asItStands "territory" (regionName? I v code)
  | "script" => asItStands "script" (match I.choices.scriptNames with
    | .alone => v.scriptAlone? code
    | .longAlone => if style == "long" then v.scriptAlone? code else v.script? code
    | .beside => v.script? code)
  | "currency" => currencyName? I name style code
  | "calendar" => asItStands "keyValue" (v.value? "u" "ca" code)
  | "dateTimeField" => v.field? code (if style == "long" then "" else "-" ++ style)
  | _ => none

/-- The [[LocaleData]] of DisplayNames below the field of a locale. -/
def displayNamesField (I : Implementation) (locale name : String) (path : List String) : Answer O :=
  let asked (path : List String) : Answer O := .asked "%Intl.DisplayNames%" ("LocaleData" :: locale :: path)
  let styles (path : List String) : Answer O := .record n%"Record" [(n%"narrow", asked (path ++ ["narrow"])), (n%"short", asked (path ++ ["short"])),
    (n%"long", asked (path ++ ["long"]))]
  match path with
  | [] => .record n%"Record" [(n%"types", .record n%"Record" [
      (n%"language", .record n%"Record" [(n%"dialect", styles ["language", "dialect"]), (n%"standard", styles ["language", "standard"])]),
      (n%"region", styles ["region", ""]), (n%"script", styles ["script", ""]), (n%"currency", styles ["currency", ""]),
      (n%"calendar", styles ["calendar", ""]), (n%"dateTimeField", styles ["dateTimeField", ""])])]
  | [type, display, style, code] => match displayName? I name type display style code with
    | some text => .text text
    | none => .absent
  | _ => .absent

/-! ## ListFormat -/

def patternsRecord (p : Lists.Patterns) : Answer O :=
  .record n%"Record" [(n%"Pair", .text p.two), (n%"Start", .text p.start), (n%"Middle", .text p.middle), (n%"End", .text p.last)]

/-- What the data calls the lists of a [[Type]] and a [[Style]]. -/
def listType (type style : String) : String :=
  let base := match type with
    | "conjunction" => "standard"
    | "disjunction" => "or"
    | _ => "unit"
  if style == "long" then base else base ++ "-" ++ style

/-- The [[LocaleData]] of ListFormat for a locale: the patterns, and the same with a word that changes before some texts. -/
def listFormatField (I : Implementation) (name : String) (path : List String) : Answer O :=
  let set (type style : String) : Answer O :=
    let type := listType type style
    orMissing n%"listPatterns" ((Lists.patternsOf? I name type).map fun p => .listOf ((p :: ((Lists.changeOf? I.asIcu name type).map (·.apply p)).toList).map patternsRecord))
  let styles (type : String) : Answer O :=
    .record n%"Record" ([(n%"long", "long"), (n%"short", "short"), (n%"narrow", "narrow")].map fun (field, style) => (field, set type style))
  match path with
  | [] => .record n%"Record" [(n%"conjunction", styles "conjunction"), (n%"disjunction", styles "disjunction"), (n%"unit", styles "unit")]
  | _ => .absent

/-- `TemplateIndex ( _listFormat_, _first_, _second_ )`: the second one is a String, or the List of parts that the rest of the list has become. It can have half of a surrogate pair in it, which is a letter of no language. -/
def templateIndex (I : Implementation) : Operation O
  | [format, _, second] => fun σ => orMissing n%"TemplateIndex" (do
    let name ← nameOfTag I (← textField σ format n%"Locale")
    let text ← match elementsOf σ second with
      | some parts => (parts.head?).bind fun part => (fieldOf σ part n%"Value").bind readableText
      | none => readableText second
    let change := Lists.changeOf? I.asIcu name (listType (← textField σ format n%"Type") (← textField σ format n%"Style"))
    some (.pure (.math (.int (if change.any (·.holds text) then 1 else 0))))) σ
  | _ => .missing n%"TemplateIndex"

/-! ## RelativeTimeFormat -/

def units : List String := ["second", "minute", "hour", "day", "week", "month", "quarter", "year"]

/-- The [[LocaleData]] of RelativeTimeFormat below the field of a locale (`#Calendar_Fields`). -/
def relativeTimeField (I : Implementation) (locale name : String) (path : List String) : Answer O :=
  match path with
  | [] =>
    let widths := units ++ units.map (· ++ "-short") ++ units.map (· ++ "-narrow")
    .record n%"Record" ((n%"nu", .texts (systemsOf I name)) ::
      widths.map fun unit => (nameOf unit, .asked "%Intl.RelativeTimeFormat%" ["LocaleData", locale, unit]))
  | [unit, field] =>
    if field == "past" || field == "future" then
      .record n%"Record" ((I.pluralRules false name).categories.map fun category =>
        (nameOf category, orMissing n%"relativeTimePattern" ((Dates.relativePattern? I name unit (field == "past") category).map .text)))
    else match (readInteger field).bind (Dates.relativeName? I name unit) with
      | some text => .text text
      | none => .absent
  | _ => .absent

/-! ## DurationFormat -/

/-- The [[LocaleData]] of DurationFormat below the field of a locale: how a time of hours, minutes and seconds is written. What stands between them belongs to a numbering system (`#Number_Symbols`, `timeSeparator`), as in the
engines, and whether hours have two digits to the pattern of a duration (`#durationUnit`). They have in no locale of an engine, whatever that pattern says (`docs/spec-issues/uts35-as-icu-finds-it.md`). -/
def durationFormatField (I : Implementation) (locale name : String) (path : List String) : Answer O :=
  match path with
  | [] => .record n%"Record" [(n%"nu", .texts (systemsOf I name)), (n%"DigitalFormat", .asked "%Intl.DurationFormat%" ["LocaleData", locale, "DigitalFormat"])]
  | ["DigitalFormat", system] =>
    let separator : Answer O := orMissing n%"timeSeparator" (((I.numbers name system).symbol? "timeSeparator").map .text)
    .record n%"Record" [(n%"HourMinuteSeparator", separator), (n%"MinuteSecondSeparator", separator),
      (n%"TwoDigitHours", .bool (!I.asIcu && (((Numbers.durationPattern? I name "hms").getD "").toLower.splitOn "hh").length > 1))]
  | _ => .absent

def ofTexts (I : Implementation) : List (Name × Operation O) := [(n%"TemplateIndex", templateIndex I)]

end Intl.Answers
