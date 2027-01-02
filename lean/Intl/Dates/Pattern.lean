import Intl.Numbers.Pattern

/-!
# Patterns of dates and times

The patterns of UTS #35 Part 4 (`#Date_Format_Patterns`): the letters that stand for the fields of a date or a time, how wide each field is, and the
skeletons that patterns are found by (`#availableFormats_appendItems`).
-/

namespace Intl.Dates

/-- The fields of a date and a time, from the largest to the smallest; the weekday is before the day, as ICU has it. -/
inductive Kind where
  | era
  | year
  | quarter
  | month
  | week
  | weekday
  | day
  | period
  | hour
  | minute
  | second
  | fraction
  | zone
deriving DecidableEq, Repr, Inhabited

def Kind.all : List Kind :=
  [.era, .year, .quarter, .month, .week, .weekday, .day, .period, .hour, .minute, .second, .fraction, .zone]

/-- The place of a kind in that order. -/
def Kind.index (k : Kind) : Nat := Kind.all.idxOf k

/-- The kinds that belong to a date and not to a time (`#Missing_Skeleton_Fields`). -/
def Kind.isOfDate (k : Kind) : Bool := [.era, .year, .quarter, .month, .week, .day, .weekday].contains k

/-- What a letter of a pattern stands for. -/
def kindOf (letter : Char) : Option Kind :=
  match letter with
  | 'G' => some .era
  | 'y' | 'Y' | 'u' | 'U' | 'r' => some .year
  | 'Q' | 'q' => some .quarter
  | 'M' | 'L' => some .month
  | 'w' | 'W' => some .week
  | 'd' | 'D' | 'F' | 'g' => some .day
  | 'E' | 'e' | 'c' => some .weekday
  | 'a' | 'b' | 'B' => some .period
  | 'h' | 'H' | 'K' | 'k' | 'j' | 'J' | 'C' => some .hour
  | 'm' => some .minute
  | 's' | 'A' => some .second
  | 'S' => some .fraction
  | 'z' | 'Z' | 'O' | 'v' | 'V' | 'X' | 'x' => some .zone
  | _ => none

/-- A field: a letter, so many times. -/
structure Field where
  letter : Char
  length : Nat
deriving DecidableEq, Repr, Inhabited

def Field.kind (f : Field) : Option Kind := kindOf f.letter

def Field.isKind (f : Field) (k : Kind) : Bool := f.kind == some k

/-- Whether a field is a number, and not a word. -/
def Field.isNumber (f : Field) : Bool :=
  if "MLQqec".toList.contains f.letter then f.length ≤ 2 else !"GUEabBzZOvVXx".toList.contains f.letter

/-- A part of a pattern: a field, or a text that stands for itself. -/
inductive Item where
  | field (f : Field)
  | literal (text : String)
deriving DecidableEq, Repr, Inhabited

/-- A part in front of others: the same letter again makes a field longer, and texts next to each other are one. -/
def addItem (c : Char) (isQuoted : Bool) : List Item → List Item
  | .field f :: items =>
    if !isQuoted && f.letter == c then .field { f with length := f.length + 1 } :: items
    else if !isQuoted && c.isAlpha then .field { letter := c, length := 1 } :: .field f :: items
    else .literal c.toString :: .field f :: items
  | .literal t :: items =>
    if !isQuoted && c.isAlpha then .field { letter := c, length := 1 } :: .literal t :: items
    else .literal (c.toString ++ t) :: items
  | [] => if !isQuoted && c.isAlpha then [.field { letter := c, length := 1 }] else [.literal c.toString]

/-- A pattern, with the quotation marks that numbers have too. Every other letter of ASCII stands for a field. -/
def readPattern (s : String) : List Item :=
  (Numbers.readQuotes false s.toList).foldr (fun (c, isQuoted) items => addItem c isQuoted items) []

def fieldsOf (items : List Item) : List Field := items.filterMap fun
  | .field f => some f
  | .literal _ => none

/-- A skeleton: the fields that are asked for or that a pattern is there for. -/
abbrev Skeleton := List Field

def readSkeleton (s : String) : Skeleton := fieldsOf (readPattern s)

def Skeleton.find (s : Skeleton) (k : Kind) : Option Field := List.find? (·.isKind k) s

/-- The field with `length` letters, one letter for each. -/
def Field.toString (f : Field) : String := String.ofList (List.replicate f.length f.letter)

/-- The items as a pattern again. -/
def writePattern (items : List Item) : String := String.join (items.map fun
  | .field f => f.toString
  | .literal t => if t.toList.any fun c => c.isAlpha || c == '\'' then "'" ++ replaceAll t "'" "''" ++ "'" else t)

/-! ## How far two fields are from each other -/

/-- How wide a word is, from the narrowest. -/
def widthOfWord (length : Nat) : Nat :=
  match length with
  | 5 => 1
  | 6 => 2
  | 4 => 4
  | _ => 3

/-- How far two fields of one kind are from each other, as UTS #35 has it (`#Matching_Skeletons`): another width and another letter are small differences, a number in the place of a word is a larger one, and
what means something else, such as the day of a year for that of a month, the largest. The text has no numbers for them. Here a step of a word's width is more than all of a number's, as CLDR's own tests have it, and
`b` and `B` are each nearer to `a` than to each other (`#availableFormats_appendItems`). -/
def distance (a b : Field) : Nat :=
  -- All names of a year in a cycle have one width.
  let hasLetters (f : Field) : Bool := f.isNumber || f.isKind .year
  let width (f : Field) : Nat := if hasLetters f then f.length else widthOfWord f.length
  let steps := max (width a) (width b) - min (width a) (width b)
  let isOfItsOwn (c : Char) : Bool := "DFgWA".toList.contains c
  let other :=
    if a.letter == b.letter then 0 else if isOfItsOwn a.letter || isOfItsOwn b.letter then 4096
    else if a.letter != 'a' && b.letter != 'a' && a.isKind .period then 2 else 1
  other + (if hasLetters a && hasLetters b then steps else 16 * steps) + if a.isNumber == b.isNumber then 0 else 256

/-- The letters of one kind by how much they differ from the first in ICU, in steps of 16. Hours up to 12 and up to 24 differ the most.

After the table `dtTypes` of `dtptngen.cpp` in ICU 78.3:
https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/i18n/dtptngen.cpp#L147-L260 -/
def variant (letter : Char) : Nat :=
  if "YqLebKgAZOVXx".toList.contains letter then 1
  else if "ucv".toList.contains letter then 2
  else if "rB".toList.contains letter then 3
  else if letter == 'H' then 10
  else if letter == 'k' then 11
  else 0

/-- How wide a word is in the same table, where the letters for zones that aren't names have widths of their own. -/
def widthByIcu (f : Field) : Nat :=
  match f.letter with
  | 'Z' => if f.length < 4 then 1 else if f.length == 4 then 4 else 3
  | 'V' => if f.length == 1 then 3 else f.length + 2
  | 'X' | 'x' => if f.length == 1 then 1 else if f.length < 4 then 3 else 4
  | _ => widthOfWord f.length

/-- The place of a field on ICU's scale, on which close ones can take each other's place: numbers above 0 and words below. 256 and 16 are `DT_NUMERIC` and `DT_DELTA` of `dtptngen_impl.h` in ICU 78.3, and `DateTimeMatcher::set` adds the length of a number:
https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/i18n/dtptngen_impl.h#L95-L100 -/
def Field.scale (f : Field) : Int :=
  if f.isNumber then 256 + f.length + 16 * variant f.letter else -(256 + widthByIcu f + 16 * variant f.letter : Int)

/-- How far two fields are from each other in ICU, and so in every engine: letter and width are one number there, so that `zzzz` is nearer to `v` than to `vvvv` (`docs/spec-issues/uts35-as-icu-finds-it.md`).

After `DateTimeMatcher::getDistance`, in lines 2436 to 2462 of the same `dtptngen.cpp`. Asking shows that the two numbers are large enough, and not what they are: with any step from 5 and any number from 3 in the place of 256 no request in our lists of CLDR 48.2 has another pattern.
Of the requests that have one with a smaller step or other widths, 3,435 were asked on Jan 1 2027, and V8 and JavaScriptCore had the pattern by these numbers for each. -/
def distanceByIcu (a b : Field) : Nat := (a.scale - b.scale).natAbs

end Intl.Dates
