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

/-- What a letter of a pattern or of a skeleton stands for, by the table of `#Date_Field_Symbol_Table`. [availableFormats_appendItems/prose-2] -/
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

/-- Whether a field is a number, and not a word. `ddd` is the form of a day that is more than digits. [Element_dayOfMonth/prose-5/1, 2] -/
def Field.isNumber (f : Field) : Bool :=
  if "MLQqecd".toList.contains f.letter then f.length ≤ 2 else !"GUEabBzZOvVXx".toList.contains f.letter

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

/-- A pattern, with the quotation marks that numbers have too. Every other letter of ASCII stands for a field. [Date_Format_Patterns/prose-2/1, 3, 4; Date_Format_Patterns/requirement-1/1, 2; Date_Format_Patterns/prose-3; Date_Format_Patterns/requirement-2; Date_Format_Patterns/prose-4] -/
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
`b` and `B` are each nearer to `a` than to each other (`#availableFormats_appendItems`). [Matching_Skeletons/1/item-2; Matching_Skeletons/1/item-3/1, 2; Matching_Skeletons/1/item-4/1 to 3; Matching_Skeletons/1/item-5/1, 2; Matching_Skeletons/1/item-6/1, 2] -/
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

end Intl.Dates
