import Codecs.Notation.Tree
import Codecs.Notation.Value

/-!
# The state of a run

The variables, what is read of the input, and whether the run goes on (spec 068 FR21).
-/

namespace Codecs.Notation

/-- How a run goes on behind a statement. -/
inductive Signal where
  | on
  /-- Out of the loop: `break`. -/
  | left
  /-- Out of the function: `return`. -/
  | given
  /-- To the end: `State.why` says why. -/
  | stopped
deriving Repr, DecidableEq, Inhabited

/-- What ends a run before its end. -/
inductive Stop where
  /-- Nothing has. -/
  | none
  /-- Something is stored, asked or given back in this statement of the function that is not there. -/
  | nothing (function : String) (statement : Stmt)
  /-- The text has this function and we do not. -/
  | unsupported (function : String)
  /-- The input ends before what is read of it. -/
  | input
  /-- What the text requires of a conforming stream, in this statement of the function, does not hold. -/
  | refused (function : String) (statement : Stmt)
  /-- A loop went on for longer, or functions called each other deeper, than any input needs. -/
  | limit (what : String)
deriving Repr, Inhabited

structure State where
  signal : Signal := .on
  /-- What the last expression or function gave. -/
  value : Int := nothing
  array : Arr := .empty
  /-- The variables of the function that runs: its numbers, and its arrays. -/
  numbers : Array Int := #[]
  arrays : Array Arr := #[]
  /-- The variables of all functions. -/
  sharedNumbers : Array Int := #[]
  sharedArrays : Array Arr := #[]
  /-- The input, and the number of its next bit. -/
  input : ByteArray := .empty
  position : Nat := 0
  /-- The frames that were shown, each with its numbers and its arrays. -/
  shown : Array (List Int × List Arr) := #[]
  why : Stop := .none
deriving Inhabited

namespace State

def stop (s : State) (why : Stop) : State := { s with signal := .stopped, why }

/-- The bit of the input with this number, the highest of a byte first; nothing behind its end. -/
def bitAt (s : @& State) (n : Nat) : Int :=
  if h : n / 8 < s.input.size then ((s.input[n / 8].toNat >>> (7 - n % 8)) % 2 : Nat) else nothing

/-- The next bit of the input into a variable, the highest of a byte first. [VP9: 4.8/2/1, 2; 9.1/4/1, 2] -/
def readBit (s : State) (x : Nat) : State :=
  if h : s.position / 8 < s.input.size then
    let byte := s.input[s.position / 8]
    let bit : Nat := (byte.toNat >>> (7 - s.position % 8)) % 2
    { s with numbers := s.numbers.set! x bit, position := s.position + 1 }
  else s.stop .input

end State

end Codecs.Notation
