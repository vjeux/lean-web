import Intl.Dates.Fields
import Intl.Numbers.Rbnf

/-!
# Days by their names, names of fields, and numerals of a pattern

How a locale says "tomorrow" and "in three days" (UTS #35 Part 4, `#Calendar_Fields`), and which numbering system a pattern has for one of its fields (`#Date_Format_Patterns`). How a date and a time are joined is in `Data`.
-/

namespace Intl.Dates

open Data (Path Step Element)

/-! ## The numbering systems of a pattern -/

/-- The systems that the attribute `numbers` of a pattern has: one for all of its numbers, `hebr`, or one for certain fields, `d=hanidays;y=hanidec`. [dateFormats/prose-3/1; Date_Format_Patterns/prose-6/2 to 4] -/
def readNumbers (s : String) : List (Option Char × String) :=
  ((s.splitOn ";").filter (· != "")).map fun one => match one.splitOn "=" with
    | [letter, system] => (letter.toList.head?, system)
    | _ => (none, one)

/-- The numbering system for a field: that for its letter, or that for all fields of the pattern. Without either it is the one of the locale. [dateFormats/prose-3/2; Date_Format_Patterns/prose-6/1] -/
def systemOf? (numbers : List (Option Char × String)) (letter : Char) : Option String := numbers.lookup (some letter) <|> numbers.lookup none

/-- The year that ICU writes in Hebrew letters: without the thousands in the sixth millennium, `תשפ״ז` for 5787, as people do. UTS #35 says nothing of that, and its rules for these letters write a year with them. -/
def hebrewYear (year : Int) : Int := if 5000 < year && year < 6000 then year - 5000 else year

/-- A number of a date in a system that its pattern asks for: by the rules of the system, which know no width, or by its digits, of which a field for two has two. -/
def numeral? (I : Locales) (numbers : String) (letter : Char) (value : Int) (isTwo : Bool) : Option String := do
  let system ← systemOf? (readNumbers numbers) letter
  match (Numbers.digitSystems I.data).lookup system with
  | some digits =>
    let own := Numbers.digitsWith (if isTwo then 2 else 1) value.natAbs
    let own := if isTwo then own.drop (own.length - 2) else if own.isEmpty then [0] else own
    some ((if value < 0 then "-" else "") ++ String.join (own.map fun digit => (digits.toList[digit]?.map Char.toString).getD ""))
  | none =>
    let value := if I.asIcu && numbers == "hebr" && letter == 'y' then hebrewYear value else value
    Numbers.Rbnf.inSystem? I system { digits := value.natAbs, isNegative := value < 0 }

/-! ## Names of fields and of days near today -/

/-- The element of a field, `day` or `sun`, or one of its shorter forms, `day-short`. [Calendar_Fields/requirement-1/1, 2] -/
def fieldPath (field : String) : Path := ["dates", "fields", .of "field" [("type", field)]]

/-- The word for an instance of a field that is so many away: "yesterday" for the day -1. [Calendar_Fields/prose-1/1, 2] -/
def relativeName? (I : Locales) (name field : String) (offset : Int) : Option String :=
  I.text? name (fieldPath field ++ ([.of "relative" [("type", toString offset)]] : Path))

/-- The pattern for so many units ago, or from now on: "in {0} days". [Calendar_Fields/prose-2/1, 2] -/
def relativePattern? (I : Locales) (name field : String) (isPast : Bool) (category : String) : Option String :=
  I.text? name (fieldPath field ++ ([.of "relativeTime" [("type", if isPast then "past" else "future")], .of "relativeTimePattern" [("count", category)]] : Path))

end Intl.Dates
