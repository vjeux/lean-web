import Fonts.Interpreter.Points

/-!
# Functions of old fonts that ClearType knows

`cleartype` names some functions that tools wrote into many fonts, by the first instructions that they have, and says what the interpreter does with each
in the mode for old fonts. Which function it is, is decided here from the bytes of its definition, and what is done with it are changes of the machine
before the function runs.
-/

namespace Fonts.TrueType

/-- One element of a signature: an instruction with its flags, or a number that is pushed, whatever instruction pushes it. -/
inductive Mark where
  | does (i : Instruction) (flags : Nat := 0)
  | pushes (number : Nat)
deriving Repr, DecidableEq

/-- What each begins with, and the numbers that the function can have (`cleartype#typeman-talk-dstroke-and-istroke`, `cleartype#spacing-functions`,
`cleartype#diagonal-stroke-function`, `cleartype#typeman-talk-vacuformround`). The page has two more, for functions with exceptions that `SHPIX` does. They change
nothing: a rasterizer takes every `SHPIX` for one of such a function (`isDeltaKept`).
[`cleartype#deltap-and-shpix/20-23`, `cleartype#diagonal-stroke-function/3-5`, `cleartype#spacing-functions/4,9,10`, `cleartype#typeman-talk-dstroke-and-istroke/4-7`,
`cleartype#typeman-talk-vacuformround/3,4`] -/
def signatures : List (Known × List Nat × List Mark) := [
  (.stroke, [64, 65, 66], [.pushes 22, .does .RS, .does .IF]),
  (.spacing, [0, 1, 2, 4, 7, 8], [.does .SVTCA 1, .pushes 24, .does .RS, .does .IF]),
  (.spacing, [0, 1, 2, 4, 7, 8], [.does .SVTCA 1, .does .RTG, .pushes 24, .does .RS, .does .IF]),
  (.diagonal, [58], [.does .DUP, .does .DUP, .pushes 1, .does .ADD, .does .GC, .pushes 64, .does .SWAP, .does .WS]),
  (.vacuform, [0], [.does .RCVT, .does .SWAP, .does .GC, .does .ADD, .does .DUP, .pushes 38])]

/-- The ways to push one number, by the bytes of the instruction: PUSHB[0], PUSHW[0], and NPUSHB and NPUSHW with a 1 behind them. -/
def pushesOf (number : Nat) : List (List Nat) :=
  let low := number % 0x100
  let high := number / 0x100
  (if high = 0 then [[0xB0, low], [0x40, 1, low]] else []) ++ [[0xB8, high, low], [0x41, 1, high, low]]

/-- Whether the code from a place on has a signature. -/
def matches_ (b : Bytes) : (offset : Nat) → List Mark → Bool
  | _, [] => true
  | offset, .does i flags :: rest => (b.u8 offset).toOption.any (Instruction.of? · = some (i, flags)) && matches_ b (offset + 1) rest
  | offset, .pushes number :: rest => (pushesOf number).any fun bytes =>
    (bytes.zipIdx offset).all (fun (byte, place) => (b.u8 place).toOption = some byte) && matches_ b (offset + bytes.length) rest

/-- Which of them a function is. -/
def known? (number : Nat) (body : Cursor) : Option Known :=
  (signatures.find? fun (_, numbers, marks) => numbers.contains number && matches_ body.code body.offset marks).map (·.1)

/-- What an old font gets before such a function runs. The places 22 and 24 of the storage say that the size is not one for strokes and for spacing, and
place 8 that nothing is to be rounded to a vacuum form; that one counts only once both interpolations have run. The diagonal stroke gets another cut-in while it runs
(`controlValueCutIn`).
[`cleartype#spacing-functions/2,3,7`, `cleartype#typeman-talk-dstroke-and-istroke/2,8`, `cleartype#typeman-talk-vacuformround/2,6`] -/
def Known.prepare (k : Known) (m : Machine) : Machine :=
  let store (place : Nat) : Machine := { m with storage := m.storage.setIfInBounds place (some 0) }
  match k with
  | .stroke => store 22
  | .spacing => store 24
  | .diagonal => m
  | .vacuform => store 8

end Fonts.TrueType
