import Ecma.Machine.Prim.Text
import Ecma.ParseNode
import Std.Data.HashSet

/-!
# What a run has its parser read

A change that the parser makes, such as a production without one of its restrictions, is in no step of an algorithm, and every run has the parser read something. What counts is whether one of its texts has another
tree with the change: a parser that gives the same tree for each of them gives the same run. So a run is asked for its texts (spec 004 FR13), each with its goal symbol, and the changed parser for those that it reads
otherwise (`tells`).

The machine asks its parser in many places: for ParseText, for "_cp_ is matched by |N|", for the longest prefix of a String that is a |StrDecimalLiteral|, for the name in a function's text. So it's the parser that
writes down what it was asked for (`listening`), and not the steps.
-/

namespace Run.Texts

open Ecma

/-- A text that the parser was asked for: the goal symbol with its parameters, whether the text is in strict mode code, and its code units. -/
structure Asked where
  goal : Nat
  args : Nat
  strict : Bool
  source : List Nat
deriving BEq, Hashable, Repr

/-- The texts that the parser of this process was asked for, when it is one that listens: `lean-web-run` has none. An observer (`docs/compiled-overrides.md`). -/
initialize asked : IO.Ref (Std.HashSet Asked) ← IO.mkRef {}

private unsafe def parseUnsafe (parser : ParserOps) (goal args : Nat) (strict : Bool) (source : List Nat) : Except ParseFailure ParseNode :=
  unsafeBaseIO do
    asked.modify (·.insert { goal, args, strict, source })
    return parser.parse goal args strict source

/-- What a parser says. When compiled code asks it, `asked` has the text. -/
@[implemented_by parseUnsafe]
def parse (parser : ParserOps) (goal args : Nat) (strict : Bool) (source : List Nat) : Except ParseFailure ParseNode := parser.parse goal args strict source

/-- A parser that writes down what it was asked for. -/
def listening (parser : ParserOps) : ParserOps := { parse := parse parser }

/-- spec 004 FR13, spec 005 FR5: it is the same parser. -/
theorem listening_is_the_parser (parser : ParserOps) : listening parser = parser := rfl

/-- Whether two answers of a parser say something else. Where a text goes wrong no run can see. -/
def differ : Except ParseFailure ParseNode → Except ParseFailure ParseNode → Bool
  | .ok a, .ok b => !ParseNode.beq a b
  | .error (.syntaxError _), .error (.syntaxError _) => false
  | .error a, .error b => a != b
  | _, _ => true

/-- Whether another parser reads a text otherwise. -/
def tells (own changed : ParserOps) : Asked → Bool
  | ⟨goal, args, strict, source⟩ => differ (own.parse goal args strict source) (changed.parse goal args strict source)

/-- Whether these code points stand in a text, one after the other. -/
def hasWord (source word : List Nat) : Bool := match word with
  | [] => true
  | _ => go (Machine.Prim.encode word) source
where
  go (word : List Nat) : List Nat → Bool
    | [] => false
    | u :: us => word.isPrefixOf (u :: us) || go word us

/-! ## As files -/

/-- A line about the goal symbol, and two bytes for each code unit. -/
def bytesOf (text : Asked) : ByteArray :=
  text.source.foldl (fun bytes u => (bytes.push (u / 256).toUInt8).push (u % 256).toUInt8) s!"{text.goal} {text.args} {text.strict}\n".toUTF8

/-- The text of a file. -/
def read (bytes : ByteArray) : Option Asked := do
  let n ← bytes.findIdx? (· == 10)
  let [goal, args, strict] := ((← String.fromUTF8? (bytes.extract 0 n)).splitOn " ") | none
  return { goal := ← goal.toNat?, args := ← args.toNat?, strict := strict == "true", source := ← units (bytes.extract (n + 1) bytes.size).toList [] }
where
  units : List UInt8 → List Nat → Option (List Nat)
    | [], done => some done.reverse
    | a :: b :: rest, done => units rest ((a.toNat * 256 + b.toNat) :: done)
    | [_], _ => none

/-- The name of a text's file: its goal symbol, so that nobody has to open it for that, and two numbers. -/
def nameOf (text : Asked) : String := s!"{Name.toString text.goal}.{hash text}.{text.source.length}"

/-- The goal symbol that the name of a file says. -/
def goalOf (name : String) : Name := Name.ofString ((name.splitOn ".").headD "")

/-- Write the texts of this run to a directory, and the names of their files to one file, a line for each. Many processes have the same text: each writes it to a file of its own, which gets the name when it is whole. -/
def keep (directory names : System.FilePath) : IO Unit := do
  let mut all := ""
  for text in ← asked.get do
    let name := nameOf text
    let path := directory / name
    unless ← path.pathExists do
      let own := directory / s!".{name}.{← IO.Process.getPID}"
      IO.FS.writeBinFile own (bytesOf text)
      IO.FS.rename own path
    all := all ++ name ++ "\n"
  IO.FS.withFile names .append fun h => h.putStr all

end Run.Texts
