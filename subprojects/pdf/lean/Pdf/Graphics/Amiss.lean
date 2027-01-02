import Pdf.Fault
import Pdf.Graphics.Order
import Pdf.Number
import Pdf.Profile

/-!
# What the viewers of browsers do with an operator that is wrong (spec 070 FR4)

ISO 32000-2 says how many operands each operator has and where it can stand, and nothing of what a viewer does with others. Chromium's viewer and Firefox's both go on. Each has a way of its
own, found by its answers to the examples of 9.2 to 9.4 and then read in its source:

- PDFium 8154, [`cpdf_streamcontentparser.cpp`](https://pdfium.googlesource.com/pdfium/+/0e1e2a6f7b72d979f6771d922c61c3c52323632a/core/fpdfapi/page/cpdf_streamcontentparser.cpp): `GetNumber`,
  `GetString` and `GetObject` count from the last operand, and one that is not there or of another kind is 0 or nothing. Some operators ask how many there are, and do nothing for another number.
- pdf.js 7.0.182, [`evaluator.js`](https://github.com/mozilla/pdf.js/blob/fc0822a07/src/core/evaluator.js), `EvaluatorPreprocessor.read`: what there is too much of in front is kept, and an
  operator with too few operands gets the last of that; one that still has too few is left out.
-/

namespace Pdf

namespace Amiss

/-- How many operands an operator has by its table, or nothing for `SC`, `sc`, `SCN` and `scn`, whose color space says it (tables 33, 56 to 60, 73, 76, 86, 103, 105 to 107, 111 and 352). -/
def count? (operator : String) : Option Nat :=
  let all := Gen.compatibilityOperators ++ Gen.graphicsStateOperators ++ Gen.pathConstructionOperators ++ Gen.pathPaintingOperators ++ Gen.clippingPathOperators ++ Gen.colorOperators
    ++ Gen.shadingOperators ++ Gen.xobjectOperators ++ Gen.textStateOperators ++ Gen.textObjectOperators ++ Gen.textPositioningOperators ++ Gen.textShowingOperators ++ Gen.type3Operators
    ++ Gen.markedContentOperators
  match (all.find? (·.name == operator)).map (·.operands) with
  | some [operands] => if operands.any (·.endsWith "…") then none else some operands.length
  | _ => none

/-- A whole number as both viewers take one, without what stands behind the point; and 0 for what is no number. -/
def whole (object : Object) : Int := (object.number?.map fun x => Int.tdiv x.num x.den).getD 0

/-- What `TJ` shows or moves by; anything else in its array says nothing in either viewer. -/
def shown (items : List Object) : List Object := items.filter fun item => match item with | .string _ => true | _ => item.number?.isSome

/-- The number that a string spells, if it does. -/
def numeral? (text : ByteArray) : Option Object := (integer? text.toList).map Object.integer <|> (real? text.toList).map Object.real

/-- Operands as Firefox's viewer gives them to an operator, or nothing where it leaves the operator out; and what it keeps of them, the last one at the end. `null` is no operand for it. -/
def inFirefox (kept operands : List Object) (operator : String) : Option (List Object) × List Object := let operands := operands.filter (· != .null); match count? operator with
  | none => (if operands.isEmpty then none else some operands, kept)
  | some count =>
    if count ≤ operands.length then (meant (operands.drop (operands.length - count)), kept ++ operands.take (operands.length - count))
    else
      let missing := count - operands.length
      if missing ≤ kept.length then (meant (kept.drop (kept.length - missing) ++ operands), kept.take (kept.length - missing)) else (none, [])
where
  /-- Anything else than a string shows nothing. -/
  string (object : Object) : Object := match object with | .string _ => object | _ => .string .empty
  /-- A place whose number is written as a string has that number all the same. -/
  place (object : Object) : Object := match object with | .string text => (numeral? text).getD object | _ => object
  /-- A mode for text is taken by its last three bits, and a string in place of an array is one with it alone. What is no string and no number in such an array says nothing, and a space
  between words that is no number is none. Dashes that are no array, or that begin at no number, are left out. -/
  meant (operands : List Object) : Option (List Object) := match operator, operands with
    | "Tr", [mode] => some [.integer (whole mode % 8)]
    | "TJ", [.array items] => some [.array (shown items)]
    | "TJ", [.string string] => some [.array [.string string]]
    | "Tj", [own] => some [string own]
    | "'", [own] => some [string own]
    | "\"", [word, character, own] => some [if word.number?.isSome then word else .integer 0, character, string own]
    | "d", [.array dashes, phase] => if phase.number?.isSome then some [.array (dashes.filter (·.number?.isSome)), phase] else none
    | "d", _ => none
    | "Tm", _ | "Td", _ | "TD", _ | "cm", _ => some (operands.map place)
    | _, _ => some operands

/-- Whether Firefox's viewer shows nothing more of a content stream: behind an array with something in it where a string has to be. -/
def isLastInFirefox (kept operands : List Object) (operator : String) : Bool :=
  ["Tj", "'", "\""].contains operator && match (operands.filter (· != .null)).getLast? <|> kept.getLast? with
    | some (.array (_ :: _)) => true
    | _ => false

/-- A number as Chromium's viewer takes one from an operand: what is none is 0. -/
def number (object : Object) : Object := if object.number?.isSome then object else .integer 0

/-- And a string: a name is its characters, `true` and `false` are these words, and anything else is none. -/
def string (object : Object) : ByteArray := match object with
  | .string string => string
  | .name name => name.toUTF8
  | .boolean value => (if value then "true" else "false").toUTF8
  | _ => .empty

/-- Operands as Chromium's viewer gives them to an operator, or nothing where it leaves the operator out. -/
def inChromium (operands : List Object) (operator : String) : Option (List Object) :=
  let last (count : Nat) : List Object := List.replicate (count - operands.length) .null ++ operands.drop (operands.length - count)
  match count? operator, operator with
  | none, _ => if operands.isEmpty then none else some operands
  | some 0, _ => some []
  -- These ask how many operands there are.
  | some count, "m" | some count, "l" | some count, "rg" | some count, "RG" | some count, "k" | some count, "K" | some count, "Tz" =>
    if operands.length = count then some (operands.map number) else none
  -- A string that isn't there shows nothing, and that is all that this operator does.
  | some _, "Tj" => if operands.all (· = .null) then none else some ((last 1).map fun own => .string (string own))
  | some _, "'" => some ((last 1).map fun own => .string (string own))
  | some _, "\"" => match last 3 with
    | [word, character, own] => some [number word, number character, .string (string own)]
    | _ => none
  | some _, "TJ" => match last 1 with
    | [.array items] => some [.array (shown items)]
    | _ => none
  -- A mode that there isn't leaves the one before it.
  | some _, "Tr" => let mode := whole ((last 1).headD .null)
    if 0 ≤ mode && mode ≤ 7 then some [.integer mode] else none
  | some count, "gs" | some count, "Do" | some count, "sh" | some count, "cs" | some count, "CS" | some count, "ri" | some count, "MP" | some count, "DP" | some count, "BMC"
  | some count, "BDC" => if count ≤ operands.length then some (last count) else none
  | some _, "Tf" => match last 2 with
    | [font, size] => some [font, number size]
    | _ => none
  | some _, "d" => match last 2 with
    | [.array dashes, phase] => some [.array (dashes.map number), number phase]
    | _ => none
  | some count, _ => some ((last count).map number)

/-- As many numbers as a color space has components. Both viewers leave out what there is too much of, at the end, and where some are missing Firefox's takes 0 for them (`sc` and the like). -/
def components (profile : Profile) (size : Nat) (numbers : List Rat) : List Rat := match profile with
  | .firefox => numbers.take size ++ List.replicate (size - numbers.length) 0
  | _ => numbers.take size

/-- What a viewer makes of the operands of an operator, or nothing where it leaves the operator out; and for the standards profile also what the other viewer makes of them, where that is
something else (spec 070 FR4, DEC-12). `waiting` stand in front of a word that is no operator, and only Firefox's viewer has them for the next one. The last list is what that viewer keeps. -/
def operands (profile : Profile) (kept waiting operands : List Object) (operator : String) : Option (List Object) × Option (Option (List Object)) × List Object :=
  let (firefox, left) := inFirefox kept (waiting ++ operands) operator
  let chromium := inChromium operands operator
  match profile with
  | .chromium => (chromium, none, kept)
  | .firefox => (firefox, none, left)
  | .standard => (firefox, if chromium = firefox then none else some chromium, left)

/-- What is wrong with an operator alone, its operands, its place or a name that nothing has: both viewers leave such an operator out, and go on. What is wrong in what it leads to, an image for
instance, is not among it. With too few numbers for a color Chromium's viewer leaves it out, and Firefox's doesn't (`components`). -/
def isLeftOut (profile : Profile) : Wrong → Bool
  | .operands _ | .misplaced _ | .resource _ | .operator _ => true
  | .fewNumbers _ => profile = .chromium
  | _ => false

/-- The font that both viewers take where the resources have none with a name, or no dictionary at it: one of the system, for which Helvetica stands here. -/
def standIn : Object := .dictionary [("Type", .name "Font"), ("Subtype", .name "Type1"), ("BaseFont", .name "Helvetica")]

/-- spec 070 FR4: the standards profile has one reading of the operands where both viewers have the same one, and otherwise that of each. -/
theorem operands_of_both (kept waiting own : List Object) (operator : String) :
    (operands .standard kept waiting own operator).1 = (operands .firefox kept waiting own operator).1
      ∧ ((operands .standard kept waiting own operator).2.1.getD (operands .standard kept waiting own operator).1) = (operands .chromium kept waiting own operator).1 := by
  simp only [operands, true_and]
  split
  · rename_i same
    exact same.symm
  · rfl

end Amiss

end Pdf
