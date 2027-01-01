import EcmaEngine.KernelTest
import EcmaParse.Es2026.Parser
import Run.Texts

/-!
# The texts of a small run

spec 004 FR13: a run has its parser read a text by ParseText, and asks it of a code point whether a production matches it. Both are written down, each once, and the run is the one that there is without (`Texts.listening_is_the_parser`).
-/

namespace Run.TextsTest

open Ecma Ecma.Machine Ecma.Notation

abbrev M : Model := EcmaEngine.model .v8

def parseScript : Expr := .prim .parse [.lit (.string u%"a1"), .lit (.nonterminal n%"Script")]

/-- "Let _t_ be ParseText(`"a1"`, |Script|). Let _u_ be ParseText(`"a1"`, |Script|). If U+0061 is matched by |IdentifierStartChar|, then return 1. Return 0." -/
def standard : Notation.Program where
  algs := .ofEntries [(n%"Main", { id := n%"Main", clause := n%"sec-main", body := .steps [
    .let_ 0x01 n%"t" parseScript,
    .let_ 0x02 n%"u" parseScript,
    .if_ 0x03 (.pred .isMatchedBy [.lit (.codePoint 0x61), .lit (.nonterminal n%"IdentifierStartChar")]) [.return_ 0x0300 (.lit (.math 1 1))] [],
    .return_ 0x04 (.lit (.math 0 1))] })]

def own : ParserOps := EcmaParse.Es2026.edition.ops

/-- What a run of Main returns with a parser. -/
def returned (parser : ParserOps) : Option Nat :=
  let P := lower standard parser
  match Machine.start (M := M) P EcmaEngine.KernelTest.host n%"Main" [] () with
  | .error _ => none
  | .ok c => match Machine.run 100 P EcmaEngine.KernelTest.host c [] with
    | .done (.math (.int (.ofNat n))) _ _ => some n
    | _ => none

def script : Texts.Asked := { goal := n%"Script", args := 0, strict := false, source := [0x61, 0x31] }
def letter : Texts.Asked := { goal := n%"IdentifierStartChar", args := 0, strict := false, source := [0x61] }

/-- What is written down while `f` runs. -/
def askedBy (f : Unit → Option Nat) : IO (Option Nat × List Texts.Asked) := do
  Texts.asked.set {}
  let answer := f ()
  return (answer, (← Texts.asked.get).toList.mergeSort fun a b => a.source.length ≤ b.source.length)

#eval show IO Unit from do
  unless (← askedBy fun _ => returned (Texts.listening own)) == (some 1, [letter, script]) do throw (IO.userError "a text is missing, or one too many is there")
  unless (← askedBy fun _ => returned own) == (some 1, []) do throw (IO.userError "a parser that doesn't listen has written something down")

/-! A text is the same when it comes back from its file, with a code unit beyond the first 256 and an unpaired surrogate; and the name of the file says its goal symbol. -/

def odd : Texts.Asked := { goal := n%"Pattern", args := 5, strict := true, source := [0x0A, 0x20, 0x2028, 0xD83D] }

#guard Texts.read (Texts.bytesOf odd) == some odd
#guard Texts.read ((Texts.bytesOf odd).push 0) == none
#guard Texts.goalOf (Texts.nameOf odd) == n%"Pattern"

/-! A word stands in a text where all of its code units do, in two for a code point beyond U+FFFF. -/

#guard Texts.hasWord [0x61, 0x62, 0x62, 0x63] [0x62, 0x63] && !Texts.hasWord [0x61, 0x62, 0x62] [0x62, 0x63]
#guard Texts.hasWord [0x61, 0xD83D, 0xDE00] [0x1F600] && Texts.hasWord [] []

/-! A parser that refuses every text reads both otherwise, and one that gives no tree for a text that has none anyway does not. -/

def refusing : ParserOps := { parse := fun _ _ _ _ => .error (.syntaxError 7) }

#guard Texts.tells own refusing script
#guard Texts.tells own refusing letter
#guard !Texts.tells own refusing { script with source := [0x31, 0x61] }
#guard !Texts.tells own own script

end Run.TextsTest
