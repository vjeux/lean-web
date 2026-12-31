import Fonts.Interpreter.Points

/-!
# Functions of old fonts that ClearType knows

`cleartype` names some functions that tools wrote into many fonts, by the first instructions that they have, and says what the interpreter does with each
in the mode for old fonts. Which function it is, is decided here from the bytes of its definition, and what is done with it are changes of the machine
before the function runs.
-/

namespace Fonts.TrueType

/-- One element of a signature: an instruction with its flags, or numbers that are pushed, whatever instruction pushes them. -/
inductive Mark where
  | does (i : Instruction) (flags : Nat := 0)
  | pushes (numbers : List Nat)
deriving Repr, DecidableEq

/-- What each begins with, and the numbers that the function can have (`cleartype#typeman-talk-dstroke-and-istroke`, `cleartype#spacing-functions`,
`cleartype#diagonal-stroke-function`, `cleartype#typeman-talk-vacuformround`). The page has two more, for functions with exceptions that `SHPIX` does. They change
nothing: a rasterizer takes every `SHPIX` for one of such a function (`isDeltaKept`). -/
def signatures : List (Known × List Nat × List Mark) := [
  (.stroke, [64, 65, 66], [.pushes [22], .does .RS, .does .IF]),
  (.spacing, [0, 1, 2, 4, 7, 8], [.does .SVTCA 1, .pushes [24], .does .RS, .does .IF]),
  (.spacing, [0, 1, 2, 4, 7, 8], [.does .SVTCA 1, .does .RTG, .pushes [24], .does .RS, .does .IF]),
  (.diagonal, [58], [.does .DUP, .does .DUP, .pushes [1], .does .ADD, .does .GC, .pushes [64], .does .SWAP, .does .WS]),
  (.vacuform, [0], [.does .RCVT, .does .SWAP, .does .GC, .does .ADD, .does .DUP, .pushes [38]])]

/-- Whether the code from a place on has a signature. -/
def matches_ (b : Bytes) : (offset : Nat) → List Mark → Bool
  | _, [] => true
  | offset, m :: rest => match b.u8 offset with
    | .error _ => false
    | .ok opcode => match m, Instruction.of? opcode with
      | .does i flags, some (own, k) => own = i && k = flags && matches_ b (offset + 1) rest
      | .pushes numbers, some (own, k) =>
        let count? : Option (Nat × Nat) := match own with
          | .PUSHB => some (k + 1, offset + 1)
          | .NPUSHB => (b.u8 (offset + 1)).toOption.map (·, offset + 2)
          | _ => none
        count?.any fun (n, start) => n = numbers.length && ((List.range n).all fun j => (b.u8 (start + j)).toOption = numbers[j]?) && matches_ b (start + n) rest
      | _, none => false

/-- Which of them a function is. -/
def known? (number : Nat) (body : Cursor) : Option Known :=
  (signatures.find? fun (_, numbers, marks) => (numbers.isEmpty || numbers.contains number) && matches_ body.code body.offset marks).map (·.1)

/-- What an old font gets before such a function runs. The places 22 and 24 of the storage say that the size is not one for strokes and for spacing, and
place 8 that nothing is to be rounded to a vacuum form; that one counts only once both interpolations have run. The diagonal stroke gets another cut-in while it runs
(`controlValueCutIn`). -/
def Known.prepare (k : Known) (m : Machine) : Machine :=
  let store (place : Nat) : Machine := if place < m.storage.size then { m with storage := m.storage.set! place (some 0) } else m
  match k with
  | .stroke => store 22
  | .spacing => store 24
  | .diagonal => m
  | .vacuform => store 8

end Fonts.TrueType
