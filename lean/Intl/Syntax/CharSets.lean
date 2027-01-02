import Intl.Syntax.Tree
import Intl.Text
import Unicode.Normalization.Forms

/-!
# Sets of characters

The notation `[a-z{ch}\p{Lu}]` for sets of code points and strings (UTS #35 Part 1, `#Unicode_Sets`), which the rules of collation, of segmentation and of the spacing
around currencies are written in. A text is read by the grammar of `#UnicodeSet_syntax` into a tree, and the tree is a set: which code points are in it, and which
strings of more than one.
-/

namespace Intl.Syntax

open Ecma (Name)

/-- A set of code points and strings. A string of one code point is that code point. [UTS #18: 0.1.1/requirement-1/1 to 4] -/
structure CharSet where
  has : Nat → Bool
  strings : List (List Nat) := []

namespace CharSet

def empty : CharSet := { has := fun _ => false }

def ofPoint (c : Nat) : CharSet := { has := fun d => c == d }

/-- A string as a set: a code point by itself, or a string of none or of more. -/
def ofString : List Nat → CharSet
  | [c] => ofPoint c
  | s => { empty with strings := [s] }

def contains (s : CharSet) : List Nat → Bool
  | [c] => s.has c
  | text => s.strings.contains text

/-- [UTS #18: 1.3/table-1] -/
def union (a b : CharSet) : CharSet := { has := fun c => a.has c || b.has c, strings := a.strings ++ b.strings }
/-- [UTS #18: 1.3/table-1] -/
def inter (a b : CharSet) : CharSet := { has := fun c => a.has c && b.has c, strings := a.strings.filter b.strings.contains }
/-- [UTS #18: 1.3/table-1; 1.3/table-3; annex-d/prose-14; annex-d/prose-15/1, 2] -/
def diff (a b : CharSet) : CharSet := { has := fun c => a.has c && !b.has c, strings := a.strings.filter (!b.strings.contains ·) }

/-- All code points that are not in a set. Strings are in no such set. [UTS #18: 0.1/prose-3/1, 2; 0.1.1/prose-3/1 to 4; 1.3/table-3; 1.3/prose-7/1, 2; annex-d/prose-12/1, 2; annex-d/prose-13; annex-d/prose-14; annex-d/prose-15/1, 2] -/
def complement (a : CharSet) : CharSet := { has := fun c => c ≤ 0x10FFFF && !a.has c }

theorem contains_union (a b : CharSet) (t : List Nat) : (a.union b).contains t = (a.contains t || b.contains t) := by
  match t with
  | [] => simp [contains, union]
  | [_] => rfl
  | _ :: _ :: _ => simp [contains, union]

theorem contains_inter (a b : CharSet) (t : List Nat) : (a.inter b).contains t = (a.contains t && b.contains t) := by
  match t with
  | [] => rw [Bool.eq_iff_iff]; simp [contains, inter]
  | [_] => rfl
  | _ :: _ :: _ => rw [Bool.eq_iff_iff]; simp [contains, inter]

theorem contains_diff (a b : CharSet) (t : List Nat) : (a.diff b).contains t = (a.contains t && !b.contains t) := by
  match t with
  | [] => rw [Bool.eq_iff_iff]; simp [contains, diff]
  | [_] => rfl
  | _ :: _ :: _ => rw [Bool.eq_iff_iff]; simp [contains, diff]

end CharSet

/-- What a name in a set stands for (`#Variables_in_UnicodeSets`): a set, or a string of one code point or more. -/
inductive Meaning where
  | set (s : CharSet)
  | string (s : List Nat)
  /-- One escape with several code points, each of which is an element by itself. It is no end of a range. -/
  | several (points : List Nat)

/-- What a set has that is the only thing between brackets. -/
def Meaning.toSet : Meaning → CharSet
  | .set s => s
  | .string s => .ofString s
  | .several points => points.foldl (fun s c => s.union (.ofPoint c)) .empty

/-- What a set is read with: the properties of a version of Unicode, and what variables stand for, by their names without the `$`. Two names are the same variable when they are the same in Normalization Form C, so
`variables` is asked for a name in this form. `named` finds a character by its name. [UTS #18: 1.2.4/requirement-5/1 to 3] -/
structure Reading where
  database : Unicode.Database
  variables : String → Option Meaning := fun _ => none
  named : String → Option Nat := fun _ => none

/-- What the variable of a name stands for. -/
def Reading.variable? (r : Reading) (name : List Nat) : Option Meaning :=
  r.variables (String.ofList ((r.database.normalize .nfc name).map Char.ofNat))

/-! ## Escapes (`#Backslash_Escapes`) -/

def hexDigit (c : Nat) : Nat := if c ≤ 57 then c - 48 else if c ≤ 70 then c - 55 else c - 87

def hexNumber (digits : List Nat) : Nat := digits.foldl (fun n c => n * 16 + hexDigit c) 0

/-- The code point that a letter behind a `\` stands for: a control character, or itself. -/
def escaped (c : Nat) : Nat :=
  match Char.ofNat c with
  | 'a' => 7
  | 'b' => 8
  | 't' => 9
  | 'n' => 10
  | 'v' => 11
  | 'f' => 12
  | 'r' => 13
  | _ => c

/-- The code points that an escape stands for: several numbers in braces are as many. `none` for a name that no character has, and for a number that is no code point. [UTS #18: 0.1.1/table-2; 1.1/table-1; 1.1/requirement-2/1 to 3; 1.1/table-2; 1.1/table-3] -/
def escapedPoints (reading : Reading) (quoted : Tree) : Option (List Nat) :=
  let whole (numbers : List Nat) : Option (List Nat) := if numbers.all (· ≤ 0x10FFFF) then some numbers else none
  match quoted.deep n%"bracketedHex" with
  | inside :: _ => whole ((inside.deep n%"hexCodePoint").map fun t => hexNumber t.units)
  | [] => match quoted.all n%"charName" with
    | name :: _ => (reading.named name.text).map ([·])
    | [] => match quoted.units with
      | [c] => some [escaped c]
      | _ :: digits => whole [hexNumber digits]
      | [] => none

/-- The code points of `char` and `charInString`: one that stands for itself, or an escape. -/
def pointsOfChar (reading : Reading) (t : Tree) : Option (List Nat) :=
  match t.all n%"quoted" with
  | quoted :: _ => escapedPoints reading quoted
  | [] => some t.units

/-! ## Properties (`#Unicode_Properties`) -/

/-- The categories of a group, by its short name: those that begin with its letter, and the three of letters that have case for `LC` (UAX #44 §5.7.1). [UTS #18: 1.2.5/table-1] -/
def ofGroup (db : Unicode.Database) (group : String) (c : Nat) : Bool :=
  let own := db.generalCategory c
  if group == "LC" then own = .Lu || own = .Ll || own = .Lt else ((Unicode.Named.names own).headD "").startsWith group

/-- Which code points have a category, whose group can be named too. [UTS #18: 1.2.5/table-1] -/
def ofCategory (db : Unicode.Database) (value : String) : Option (Nat → Bool) :=
  (Unicode.Named.ofLooseName? Unicode.GeneralCategory value).map fun category => ofGroup db ((Unicode.Named.names category).headD "")

/-- A number as the files of the database write one, `7`, `-0.5` or `1/2`. Those with one value are the same (UAX #44 §5.9.1, UAX44-LM1). [UAX #44: 5.9.1/prose-2/1, 2, prose-3, prose-4; UTS #18: 1.2.5/requirement-1/3] -/
def readRational (s : String) : Option Rat := do
  let (sign, s) : Int × String := if s.startsWith "-" then (-1, (s.drop 1).toString) else (1, s)
  match s.splitOn "/", s.splitOn "." with
  | [n, d], _ => some (mkRat (sign * Int.ofNat (← readNumber n)) (← readNumber d))
  | _, [n] => some (sign * Int.ofNat (← readNumber n) : Int)
  | _, [n, part] => some (mkRat (sign * Int.ofNat (← readNumber (n ++ part))) (10 ^ part.length))
  | _, _ => none

/-- The code points with a property that has a value. An age stands for all characters that a version has, those of earlier versions too (UTS #18 §1.2.7). [UTS #18: 1.2.2/requirement-1/1, 2; 1.2.3/prose-3; 1.2.3/requirement-1/1 to 5; 1.2.4/prose-3/1, 2; 1.2.4/table-3; 1.2.4/requirement-5/1; 1.2.6/requirement-1/1 to 3; 1.2.6/prose-1/1 to 3; 1.2.6/prose-2/1, 2; 1.2.6/prose-4; 1.2.6/prose-5/1 to 4; 1.2.7/prose-2/1 to 5; 1.2.8/requirement-1/1 to 3] -/
def ofValue (db : Unicode.Database) (name value : String) : Option (Nat → Bool) := do
  let p ← Unicode.propertyByLooseName? name
  if p.names.contains "General_Category" then ofCategory db value
  else if p.names.contains "Numeric_Value" then (readRational value).map fun n c => p.value db c == .number (some n)
  else
    let i ← p.values.findIdx? (·.any fun own => Unicode.looseName own = Unicode.looseName value)
    let isAge := p.names.contains "Age" && i + 1 < p.values.length
    some fun c => match p.value db c with
      | .binary b => b == (i == 1)
      | .named n => if isAge then n ≤ i else n == i
      | .set all => all.contains i
      | _ => false

/-- The names that POSIX has for sets of characters, as UTS #18 recommends them for Unicode (Annex C, the column "Standard"). The other names there are names of the database, too: `alpha`, `lower`, `upper`, `punct`, `digit`,
`cntrl` and `space`. ICU has all of them but `word`. [UTS #18: 1.2.4/table-3; annex-c/requirement-1/1 to 5; annex-c/table-1] -/
def ofCompatibleName (db : Unicode.Database) (name : String) : Option (Nat → Bool) :=
  let is (own : String) : Bool := Unicode.looseName name = Unicode.looseName own
  let has (c : Nat) (categories : List Unicode.GeneralCategory) : Bool := categories.contains (db.generalCategory c)
  let blank (c : Nat) : Bool := has c [.Zs] || c == 9
  let graph (c : Nat) : Bool := !db.isWhiteSpace c && !has c [.Cc, .Cs, .Cn]
  if is "xdigit" then some fun c => has c [.Nd] || db.isHexDigit c
  else if is "alnum" then some fun c => db.isAlphabetic c || has c [.Nd]
  else if is "blank" then some blank
  else if is "graph" then some graph
  else if is "print" then some fun c => (graph c || blank c) && !has c [.Cc]
  else if is "word" then some fun c => db.isAlphabetic c || has c [.Mn, .Mc, .Me, .Nd, .Pc] || db.isJoinControl c
  else none

/-- What a name without a value stands for: a category of characters, a script, or a property that a code point has or has not. Three such properties are not in the database: `Any`, `Assigned` and `ASCII`
(UTS #18, "General Category Property"), and neither are some of POSIX's names. [UTS #18: 1.2.4/requirement-3/1 to 3; 1.2.4/prose-3/2; 1.2.4/requirement-4/1 to 3; 1.2.4/table-3; heading-20/table-1; 1.2.8/requirement-1/3; annex-c/table-1] -/
def ofBareName (db : Unicode.Database) (name : String) : Option (Nat → Bool) :=
  let is (own : String) : Bool := Unicode.looseName name = Unicode.looseName own
  if is "Any" then some fun _ => true
  else if is "Assigned" then some fun c => db.generalCategory c != .Cn
  else if is "ASCII" then some (· ≤ 0x7F)
  else ofCategory db name <|> ofValue db "Script" name <|> ofValue db name "Yes" <|> ofCompatibleName db name

/-- `[:gc=L:]`, `\p{gc=L}` and their negations by `^`, by `\P` and by `≠`. [UTS #18: 1.2.4/table-1] -/
def propertySet (reading : Reading) (t : Tree) : Option CharSet := do
  let text (n : Name) : String := String.join ((t.all n).map (·.text))
  let name := (← (t.all n%"propName").head?).text
  let value := text n%"pValuePerl" ++ text n%"pValuePosix"
  let own := t.own
  -- `^`, `P` and `≠`: each of them turns the property around.
  let negations := (own.filter fun c => c == 94 || c == 80 || c == 8800).length
  let has ← if own.contains 61 || own.contains 8800 then ofValue reading.database name value.trimAscii.toString else ofBareName reading.database name
  let set : CharSet := { has }
  some (if negations % 2 == 1 then set.complement else set)

/-! ## Sets (`#Boolean_Operations`) -/

mutual

/-- What an element, a variable or a set in brackets stands for. [UTS #18: 0.1.1/prose-3/1, 2; 1.1/table-3] -/
def meaningOf (reading : Reading) : Tree → Option Meaning
  | .unit _ => none
  | .node n parts =>
    if n == n%"var" then reading.variable? (unitsAfterDollar parts)
    else if n == n%"char" then (pointsOfChar reading (.node n parts)).map fun
      | [c] => .string [c]
      | points => .several points
    else if n == n%"string" then (((Tree.node n parts).all n%"charInString").mapM (pointsOfChar reading)).map fun all => .string all.flatten
    else if n == n%"element" then meaningOfFirst reading parts
    else if n == n%"prop" then (propertySet reading (.node n parts)).map .set
    else if n == n%"unicodeSet" then
      if (Tree.node n parts).own.head? == some 91 then
        -- What begins with `[:` is a property, and this is none; only `[:]` is a set with a colon.
        let units := (Tree.node n parts).units
        if units.take 2 == [91, 58] && units != [91, 58, 93] then none
        -- `[`: what stands in it, and `^` behind it. `$` at the end stands for the end of a text, U+FFFF.
        else match setOfAll reading .empty parts with
        | none => none
        | some inside =>
          let own := (Tree.node n parts).own.drop 1
          let last := (own.filter fun c => c == 36 || c == 45).foldl (fun s c => s.union (.ofPoint (if c == 36 then 0xFFFF else c))) inside
          some (.set (if own.head? == some 94 then last.complement else last))
      else meaningOfFirst reading parts
    else none

/-- What the first part that is no character means. -/
def meaningOfFirst (reading : Reading) : List Tree → Option Meaning
  | [] => none
  | .unit _ :: ts => meaningOfFirst reading ts
  | .node n parts :: ts => if n == n%"s" then meaningOfFirst reading ts else meaningOf reading (.node n parts)

/-- The union of what stands one after the other, from left to right; `&` and `-` between two sets are for all that is there already. -/
def setOfAll (reading : Reading) (soFar : CharSet) : List Tree → Option CharSet
  | [] => some soFar
  | .unit _ :: ts => setOfAll reading soFar ts
  | .node n parts :: ts =>
    if n == n%"seq" then match setOfSeq reading soFar none parts with
      | some s => setOfAll reading s ts
      | none => none
    else setOfAll reading soFar ts

/-- One `seq` with the sets that `operator`, `&` or `-`, joins to what is there. [UTS #18: 0.1.1/table-2; 1.3/table-1] -/
def setOfSeq (reading : Reading) (soFar : CharSet) (operator : Option Nat) : List Tree → Option CharSet
  | [] => some soFar
  | .unit c :: ts => setOfSeq reading soFar (some c) ts
  | .node n parts :: ts =>
    if n == n%"range" then match setOfRange reading none parts with
      | some s => setOfSeq reading (soFar.union s) none ts
      | none => none
    else if n == n%"unicodeSet" then match meaningOf reading (.node n parts) with
      | none => none
      | some meaning =>
        let s := meaning.toSet
        let joined : CharSet := match operator with
          | some 38 => soFar.inter s
          | some 45 => soFar.diff s
          | _ => soFar.union s
        setOfSeq reading joined none ts
    else setOfSeq reading soFar operator ts

/-- `a-z`: both ends are strings of one code point, the first one no greater than the second. One element alone is itself. Two variables for sets with a `-` between them
are the difference of these. [UTS #18: 0.1.1/table-2; 1.1/table-3] -/
def setOfRange (reading : Reading) (first : Option Meaning) : List Tree → Option CharSet
  | [] => first.map Meaning.toSet
  | .unit _ :: ts => setOfRange reading first ts
  | .node n parts :: ts =>
    if n == n%"s" then setOfRange reading first ts
    else match first, meaningOf reading (.node n parts) with
      | none, some own => setOfRange reading (some own) ts
      | some (.string [a]), some (.string [b]) => if a ≤ b then some { has := fun c => decide (a ≤ c) && decide (c ≤ b) } else none
      | some (.set a), some (.set b) => some (a.diff b)
      | _, _ => none

/-- The characters of a variable behind its `$`. -/
def unitsAfterDollar : List Tree → List Nat
  | [] => []
  | t :: ts => (t.units.filter (· != 36)) ++ unitsAfterDollar ts

end

/-- The set that a text is, by the grammar of a version of UTS #35. `none` for a text that is no set, or that has a variable or a property that is not known. -/
def readSet (sets : Grammar) (reading : Reading) (text : List Nat) : Option CharSet := do
  (← meaningOf reading (← sets.parse? n%"unicodeSet" text)).toSet

end Intl.Syntax
