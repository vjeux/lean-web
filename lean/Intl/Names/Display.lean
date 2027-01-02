import Intl.Numbers.Format

/-!
# Names of languages, regions, scripts and the like

The name of an identifier in the language of a locale (UTS #35 Part 2, `#Display_Name_Elements`), with the algorithm that composes the name of a
language with a script, a region or variants (`#Locale_Display_Name_Algorithm`).
-/

namespace Intl.Names

open Data (Path Step)
open Locale (LanguageId)

/-- A locale of the data by its name, and the length that is preferred for names, such as `short`, if one is. -/
structure View where
  I : Locales
  name : String
  alt : Option String
  /-- Whether brackets inside of brackets get their other form by the rule of the engines, and not by the locale data. -/
  hasFixedBrackets : Bool := false

/-- The text at a path whose last step has a `type`, in the preferred form if there is one. A locale that has only the ordinary form has that one (`#Lateral_Inheritance`); ICU asks its parents for the preferred form first. -/
def View.named? (v : View) (path : Path) (element type : String) (alt : Option String := v.alt) : Option String :=
  let key := [("type", type)] ++ match alt with
    | some alt => [("alt", alt)]
    | none => []
  let path := path ++ [Step.of element (key.mergeSort fun a b => a.1 ≤ b.1)]
  (if v.I.asIcu && alt.isSome then v.I.source.exactText? v.name path else none) <|> v.I.text? v.name path

def names : Path := ["localeDisplayNames"]

def View.region? (v : View) (code : String) : Option String := v.named? (names ++ (["territories"] : Path)) "territory" code
def View.variant? (v : View) (code : String) : Option String := v.named? (names ++ (["variants"] : Path)) "variant" (code.map Char.toUpper)

/-- The name of a script beside that of a language. -/
def View.script? (v : View) (code : String) : Option String := v.named? (names ++ (["scripts"] : Path)) "script" code

/-- The name of a script on its own. -/
def View.scriptAlone? (v : View) (code : String) : Option String := v.named? (names ++ (["scripts"] : Path)) "script" code (some "stand-alone")

/-! ## Languages -/

/-- The name of a language with nothing behind it. ICU looks for that of its canonical form, too, which can have a region: an engine that keeps old codes (`old-codes-of-icu`) has "Dari" for `prs`, by `fa_AF`. -/
def View.languageAlone? (v : View) (code : String) : Option String :=
  let named (name : String) : Option String := v.named? (names ++ (["languages"] : Path)) "language" name
  named code <|> if v.I.asIcu then (Locale.canonicalLanguage v.I.aliases Locale.fuel { language := some code }).bind fun id => named (Data.fileName id) else none

/-- Every way to take some of a list, those with the most first, and among those as many the ones that keep what is first. -/
def choices {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => let rest := choices xs; rest.map (x :: ·) ++ rest

/-- The parts of a language identifier that are not its language: how each is written in the data. -/
def furtherSubtags (id : LanguageId) : List String :=
  (id.script.map Locale.titleCase).toList ++ (id.region.map (·.map Char.toUpper)).toList ++ id.variants.map (·.map Char.toUpper)

/-- The name for the longest part of an identifier that has one, and which of its further subtags it covers. Without `combined`, only the language
itself is looked for. ICU looks for one with the script or with the region where only one of them is there, and else for the name of the language alone; and `und` has no name there. -/
def View.longest? (v : View) (combined : Bool) (id : LanguageId) : Option (String × List String) :=
  let language := id.language.getD "und"
  let further := if combined then (choices (furtherSubtags id)).mergeSort (fun a b => b.length ≤ a.length) else [[]]
  let isOne := id.script.isNone || id.region.isNone
  let further := if v.I.asIcu then further.filter fun subtags => if subtags.isEmpty then language != "und" else isOne && subtags.length == 1 else further
  further.findSome? fun subtags =>
    (if subtags.isEmpty then v.languageAlone? language else v.named? (names ++ (["languages"] : Path)) "language" ("_".intercalate (language :: subtags))).map (·, subtags)

/-- Brackets inside of brackets (`#Nested_Bracket_Replacement`), where the pattern for the whole name has some, too. The engines do not ask the data for them: brackets of the kind that the pattern has become square ones, and others stay. -/
def View.withInnerBrackets (v : View) (s : String) : String :=
  let isBracket (c : Char) : Bool := Unicode.reference.bidiPairedBracketType c.toNat != .None
  let pattern := ((v.I.text? v.name ["localeDisplayNames", "localeDisplayPattern", "localePattern"]).getD "{0} ({1})").toList
  if v.hasFixedBrackets then
    let square := if pattern.contains '（' then [('（', '［'), ('）', '］')] else [('(', '['), (')', ']')]
    String.ofList (s.toList.map fun c => (square.lookup c).getD c)
  else if pattern.any isBracket then
    -- Versions without these data have square brackets for round ones of the same width (revision 76).
    let square := [('(', '['), (')', ']'), ('（', '［'), ('）', '］')]
    String.join (s.toList.map fun c =>
      if isBracket c then (v.I.text? v.name ["characters", .of "nestedBracketReplacement" [("bracket", c.toString)]]).getD ((square.lookup c).getD c).toString else c.toString)
  else s

/-- Fill a pattern with two places. -/
def fill (pattern a b : String) : String := filled pattern [a, b]

/-- The name of a language identifier; `none` where a part of it has none, for ECMA-402 has the code of the whole then, or nothing (§12.5.2). With `byCodes` such a part has its code, as the text says. Brackets in the name of the language are as those
in the others, but ICU and the engines leave these. -/
def View.language? (v : View) (combined : Bool) (id : LanguageId) (byCodes : Bool := false) (region? : String → Option String := v.region?) : Option String := do
  let or (code : String) (name : Option String) : Option String := name <|> if byCodes then some code else none
  let (own, covered) ← v.longest? combined id <|> if byCodes then some (id.language.getD "und", []) else none
  let own := if v.I.asIcu then own else v.withInnerBrackets own
  let isLeft (subtag : String) : Bool := !covered.contains subtag
  let scripts ← ((id.script.map Locale.titleCase).toList.filter isLeft).mapM fun code => or code (v.script? code)
  let regions ← ((id.region.map (·.map Char.toUpper)).toList.filter isLeft).mapM fun code => or code (region? code)
  -- For ICU all variants are one, with a code such as `1994_ROZAJ`, which has no name. The engines were asked first, and its `locdspnm.cpp`, seen on Jan 1 2027, says why.
  let variants ← if v.I.asIcu then (if id.variants.isEmpty then [] else ["_".intercalate (id.variants.map (·.map Char.toUpper))]).mapM fun code => or code (v.variant? code)
    else ((id.variants.map (·.map Char.toUpper)).filter isLeft).mapM fun code => or code.toLower (v.variant? code)
  let qualifying := (scripts ++ regions ++ variants).map v.withInnerBrackets
  let pattern (which : String) : Option String := v.I.text? v.name ["localeDisplayNames", "localeDisplayPattern", (which : String)]
  match qualifying with
  | [] => some own
  | first :: more =>
    let separator ← pattern "localeSeparator"
    some (fill (← pattern "localePattern") own (more.foldl (fill separator) first))

/-! ## Values of keys -/

/-- What the data has for a key by its name behind `-u-` or `-t-`. -/
def View.keyData? (v : View) (extension key : String) : Option Locale.KeyAliases :=
  v.I.aliases.keys.find? fun k => k.key == key && k.extension == extension

/-- The names that the data can have a value by: its own, and the older ones. -/
def View.namesOf (v : View) (extension key value : String) : List String :=
  value :: (((v.keyData? extension key).map fun k => (k.names.filter fun (_, to) => to == value).map (·.1)).getD [])

/-- The names that the data can have a key by. -/
def View.namesOfKey (v : View) (extension key : String) : List String := key :: ((v.keyData? extension key).bind (·.dataName)).toList

/-- The name of a value of a key, as of a calendar; the data can have both by other names. -/
def View.value? (v : View) (extension key value : String) : Option String :=
  (v.namesOf extension key value).findSome? fun value => (v.namesOfKey extension key).findSome? fun key =>
    v.I.text? v.name ["localeDisplayNames", "types", Step.of "type" [("key", key), ("type", value)]]

/-- What the data calls the fields of §12.5.2. -/
def fieldNames : List (String × String) :=
  [("era", "era"), ("year", "year"), ("quarter", "quarter"), ("month", "month"), ("weekOfYear", "week"), ("weekday", "weekday"), ("day", "day"),
    ("dayPeriod", "dayperiod"), ("hour", "hour"), ("minute", "minute"), ("second", "second"), ("timeZoneName", "zone")]

/-- The name of a field of a date; `width` is `""`, `-short` or `-narrow`. [Calendar_Fields/requirement-2/1 to 3] -/
def View.field? (v : View) (code width : String) : Option String := do
  v.I.text? v.name ["dates", "fields", .of "field" [("type", (← fieldNames.lookup code) ++ width)], "displayName"]

end Intl.Names
