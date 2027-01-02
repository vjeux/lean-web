import Pdf.File

/-!
# Cases of the syntax (ISO 32000-2, 7.2 to 7.5)

Each says what a few bytes are, or what is wrong with them and where.
-/

namespace Pdf.SyntaxTest

/-- Whether a text has these objects, and this behind them. -/
def reads (text : String) (objects : List Object) (ending : Ending := .dataEnd) (hasReferences : Bool := true) : Bool :=
  match objectsAt text.toUTF8 0 hasReferences with
  | .ok (found, _) => found = (objects, ending)
  | .error _ => false

/-- Whether this is wrong with a text, at this place. -/
def fails (text : String) (place : Nat) (wrong : Wrong) : Bool :=
  match objectsAt text.toUTF8 0 with
  | .error (.wrong fault) => fault = ⟨place, wrong⟩
  | _ => false

def string (text : String) : Object := .string text.toUTF8

/-- spec 070 FR1: numbers with and without a sign and a point (7.3.3). -/
theorem numbers_are_read :
    reads "7 +8 -9 007 1.5 -.25 +3. 0.0"
      [.integer 7, .integer 8, .integer (-9), .integer 7, .real (3 / 2), .real (-1 / 4), .real 3, .real 0] := by
  decide +kernel

/-- spec 070 FR1: what is no number of PDF is a word: with two points, with an exponent, with another base, a sign or a point alone. -/
theorem others_are_no_numbers :
    ∀ text ∈ ["1.2.3", "1e3", "16#ff", "+", ".", "--1", "1-2"], reads text [] (.word text) := by decide +kernel

/-- spec 070 FR1: literal strings with parentheses, escapes, numbers of characters, and lines of every kind (7.3.4.2). An end of a line behind `\` is no part of the string, and any other one
stays as it is written. -/
theorem literal_strings_are_read :
    reads "(a(b)c)(\\)\\(\\\\)(\\101\\60\\0608\\501)(\\n\\r\\t\\b\\f\\x)"
        [string "a(b)c", string ")(\\", string "A008A", .string ⟨#[10, 13, 9, 8, 12, 120]⟩]
      ∧ reads "(a\\\r\nb\\\nc\rd\r\ne\nf)" [string "abc\rd\r\ne\nf"] := by decide +kernel

/-- spec 070 FR1: hexadecimal strings, with white space and with a digit too few (7.3.4.3). -/
theorem hexadecimal_strings_are_read :
    reads "<414 2\n4> <> <4F4b>" [string "AB@", string "", string "OK"] := by decide +kernel

/-- spec 070 FR1: names, with characters by their numbers; the shortest has none (7.3.5). -/
theorem names_are_read :
    reads "/Ab/c.d-1 /#41b#20c/ /x%y" [.name "Ab", .name "c.d-1", .name "Ab c", .name "", .name "x"] := by decide +kernel

/-- spec 070 FR1: arrays, dictionaries, references and comments, one in the other (7.2.4, 7.3.6, 7.3.7, 7.3.10). -/
theorem objects_are_in_each_other :
    reads "[1[2]<</A[3 0 R]/B<<>>/C null>>]% ]\n 4 5 6 0 R true"
      [.array [.integer 1, .array [.integer 2], .dictionary [("A", .array [.reference 3 0]), ("B", .dictionary [])]],
        .integer 4, .integer 5, .reference 6 0, .boolean true] := by decide +kernel

/-- spec 070 FR1: what is wrong has a name and a place. -/
theorem what_is_wrong_is_said :
    fails "1 (a(b)" 2 .openString ∧ fails "1 )" 2 .parenthesis ∧ fails "<4g>" 2 .hexadecimal ∧ fails "/a#4" 2 .nameEscape
      ∧ fails "/a#00" 2 .nullInName ∧ fails "[1 2" 0 .openArray ∧ fails "<</A [1]" 0 .openDictionary ∧ fails "[1>>" 2 .bracket
      ∧ fails "]" 0 .bracket ∧ fails "<</A>>" 0 .key ∧ fails "<<1 2>>" 0 .key ∧ fails "<</A 1/A 2>>" 0 (.keyTwice "A")
      ∧ fails "[1 x]" 3 (.word "x") ∧ fails ">" 0 .angle := by decide +kernel

/-- spec 070 FR1: a number with zeros before it is none of an object, and in a content stream there are no references at all. -/
theorem references_have_plain_numbers :
    reads "[] 01 0 R" [.array [], .integer 1, .integer 0] (.word "R")
      ∧ reads "1 00 2 0 R" [.integer 1, .integer 0, .reference 2 0]
      ∧ reads "1 0 R" [.integer 1, .integer 0] (.word "R") (hasReferences := false) := by decide +kernel

/-- spec 070 FR15: so many arrays and dictionaries can be in each other, and one more can't. -/
theorem what_is_in_each_other_has_a_limit :
    let depth (atMost : Nat) := objectsAt "[<<\n/A[]>>][[[]]]".toUTF8 0 (atMost := atMost)
    (depth 3).isOk ∧ depth 2 matches .error (.limit _) := by decide +kernel

end Pdf.SyntaxTest
