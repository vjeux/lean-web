import Intl.Numbers.Plural
import Intl.Numbers.Format
import Intl.Syntax.Texts

/-!
# The samples of plural rules

Each rule of the data has numbers that it is for (UTS #35 Part 3, `#Samples`): with and without a fraction, one by one and in ranges, and with a `…` where these are not all. They are a test of the rules
themselves, which `Intl.Run` makes: every sample has the category of its rule.
-/

namespace Intl.Numbers

open Ecma (Name)
open Syntax (Tree Texts)

/-- The samples of a rule of one kind. -/
structure Samples where
  numbers : List Written
  /-- Whether there are more than these. -/
  isInfinite : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- A sample as it is written, `1.20` or `1.2c6`. -/
def readSample (t : Tree) : Option Written := Written.read (t.text.replace "e" "c")

/-- The numbers of a range `1.3~1.5`: those with as many digits behind the point, one after the other. [Samples/requirement-2/1 to 3; Samples/table-1] -/
def expandRange (first last : Written) : List Written :=
  if first.scale == last.scale && first.exponent == last.exponent then (List.range (last.digits + 1 - first.digits)).map fun i => { first with digits := first.digits + i } else []

/-- [Samples/requirement-3/1 to 3; Samples/table-1] -/
def readSamples (list : Tree) : Samples :=
  { numbers := (list.all n%"sampleRange").flatMap fun range => match (range.all n%"sampleValue").filterMap readSample with
      | [one] => [one]
      | [first, last] => expandRange first last
      | _ => []
    isInfinite := list.own.contains 0x2026 || list.text.endsWith "..." }

/-- The samples of a rule: the integers, and the numbers with a fraction. One of the two is missing where no such number has this category. [Samples/prose-1/1, 2; Samples/requirement-1/1 to 3; Plural_rules_syntax/requirement-4/1 to 5] -/
def samplesOf (texts : Texts) (rule : String) : Option (Option Samples × Option Samples) := do
  -- The white space between words means nothing.
  let samples := "@".intercalate (("" :: (rule.splitOn "@").drop 1).map fun s => String.ofList (s.toList.filter fun c => !c.isWhitespace))
  let t ← texts.numbers.parse? n%"samples" (Syntax.pointsOf samples)
  let of (kind : String) : Option Samples :=
    -- `@integer` and `@decimal` stand in front of their lists.
    let lists := t.all n%"sampleList"
    match (samples.splitOn "@").drop 1 with
    | [one] => if one.startsWith kind then lists.head?.map readSamples else none
    | [first, _] => (if first.startsWith kind then lists.head? else lists[1]?).map readSamples
    | _ => none
  some (of "integer", of "decimal")

/-- Every sample of a set of rules that has another category than its rule, with the one that it has. -/
def wrongSamples (texts : Texts) (rules : Data.Element) : List (String × Written × String) :=
  let own := readRules texts.numbers rules
  (rules.all "pluralRule").flatMap fun rule =>
    let category := (rule.attribute? "count").getD ""
    let all := match samplesOf texts rule.text with
      | some (integers, decimals) => (integers.toList ++ decimals.toList).flatMap Samples.numbers
      | none => []
    all.filterMap fun w => let found := own.select w; if found == category then none else some (category, w, found)

/-! ## Numbering systems by what they are for (`#otherNumberingSystems`) -/

/-- The numbering system that a locale asks for: its default one, one by its name, or what the locale has for `native`, `traditio` and `finance`. Without one for traditional numbers the native digits are taken, and without one
for amounts of money the default. [otherNumberingSystems/prose-3/1 to 3; otherNumberingSystems/requirement-1/1 to 3; otherNumberingSystems/requirement-2/1 to 4; otherNumberingSystems/prose-7/1; otherNumberingSystems/prose-8/1; otherNumberingSystems/prose-9/1; otherNumberingSystems/prose-10/1] -/
def systemFor (I : Locales) (name : String) (asked : Option String) : String :=
  let other (which : String) : Option String := I.text? name ["numbers", "otherNumberingSystems", .of which []]
  let default_ := I.defaultSystem name
  match asked with
  | none => default_
  | some "native" => (other "native").getD default_
  | some "traditio" => (other "traditional" <|> other "native").getD default_
  | some "finance" => (other "finance").getD default_
  | some system => system

end Intl.Numbers
