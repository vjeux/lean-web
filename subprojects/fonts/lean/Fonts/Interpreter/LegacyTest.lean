import Fonts.FileTest
import Fonts.Interpreter.Test

/-!
# Tests of the functions of old fonts that ClearType knows

The first instructions of each, as `cleartype` has them, with what is near to them and is another function, and what the machine does then.
-/

namespace Fonts.TrueType.LegacyTest

open Fonts.FileTest
open Fonts.TrueType.Test (at12 bare)

/-- What the function with a number is when it begins with these bytes. -/
def known (number : Nat) (bytes : List UInt8) : Option Known := known? number { code := window bytes }

/-- spec 064 FR4: `DStroke` and `IStroke` are the functions 64 to 66 that look at place 22 first (`cleartype#typeman-talk-dstroke-and-istroke`), whatever instruction pushes that number. -/
theorem strokes :
    [63, 64, 65, 66, 67].map (known · [0xB0, 22, 0x43, 0x58]) = [none, some .stroke, some .stroke, some .stroke, none] ∧
    [[0x40, 1, 22, 0x43, 0x58], [0xB8, 0, 22, 0x43, 0x58], [0x41, 1, 0, 22, 0x43, 0x58], [0xB0, 22, 0x43, 0x58, 0x99]].map (known 64) = List.replicate 4 (some .stroke) ∧
    -- another number, two of them, another high byte, no number, another instruction behind it, codes without an instruction, and a program that ends
    [[0xB0, 21, 0x43, 0x58], [0xB1, 22, 22, 0x43, 0x58], [0xB1, 21, 22, 0x43, 0x58], [0x40, 2, 22, 22, 0x43, 0x58], [0x40, 0, 0x43, 0x58], [0xB8, 1, 22, 0x43, 0x58], [0x41, 2, 0, 22, 0, 22, 0x43, 0x58], [0x20, 22, 0x43, 0x58],
      [0xB0, 22, 0x45, 0x58], [0xB0, 22, 0x43, 0x5C], [0x28, 22, 0x43, 0x58], [0xB0, 22, 0x28, 0x58], [0xB0, 22, 0x43], [0xB0, 22], [0xB0], [0x40], []].map (known 64) = List.replicate 17 none ∧
    -- the function can stand anywhere in a program
    known? 64 { code := window [0x99, 0x99, 0xB0, 22, 0x43, 0x58], offset := 2 } = some .stroke ∧ known? 64 { code := window [0xB0, 22, 0x43, 0x58], offset := 1 } = none ∧
    -- one of two numbers is not the number, in a byte or in two, and a word needs its high byte
    pushesOf 22 = [[0xB0, 22], [0x40, 1, 22], [0xB8, 0, 22], [0x41, 1, 0, 22]] ∧ pushesOf 0xFF = [[0xB0, 0xFF], [0x40, 1, 0xFF], [0xB8, 0, 0xFF], [0x41, 1, 0, 0xFF]] ∧ pushesOf 0x100 = [[0xB8, 1, 0], [0x41, 1, 1, 0]] := by
  decide +kernel

/-- spec 064 FR4: the functions for spacing are six of the first ones, with or without `RTG` (`cleartype#spacing-functions`); that of diagonal strokes is 58 (`cleartype#diagonal-stroke-function`), and the one that rounds with a
vacuum form is 0 (`cleartype#typeman-talk-vacuformround`). -/
theorem other_known_functions :
    (List.range 12).map (known · [0x01, 0xB0, 24, 0x43, 0x58]) = [some .spacing, some .spacing, some .spacing, none, some .spacing, none, none, some .spacing, some .spacing, none, none, none] ∧
    (List.range 12).map (known · [0x01, 0x18, 0xB0, 24, 0x43, 0x58]) = (List.range 12).map (known · [0x01, 0xB0, 24, 0x43, 0x58]) ∧
    [[0x00, 0xB0, 24, 0x43, 0x58], [0x01, 0xB0, 22, 0x43, 0x58], [0x01, 0x19, 0xB0, 24, 0x43, 0x58], [0x01, 0x18, 0xB0, 23, 0x43, 0x58], [0x00, 0x18, 0xB0, 24, 0x43, 0x58]].map (known 1) = List.replicate 5 none ∧
    let diagonal : List UInt8 := [0x20, 0x20, 0xB0, 1, 0x60, 0x46, 0xB0, 64, 0x23, 0x42]
    let vacuform : List UInt8 := [0x45, 0x23, 0x46, 0x60, 0x20, 0xB0, 38]
    [57, 58, 59].map (known · diagonal) = [none, some .diagonal, none] ∧ [0, 1].map (known · vacuform) = [some .vacuform, none] ∧
    -- each with one byte that is another one: GC[1] for GC[0], another number, and the last instruction
    [(3, 2), (5, 0x47), (7, 63), (9, 0x44)].map (fun (k, b) => known 58 (diagonal.set k b)) = List.replicate 4 none ∧ [(0, 0x46), (2, 0x47), (6, 37)].map (fun (k, b) => known 0 (vacuform.set k b)) = List.replicate 3 none := by
  decide +kernel

/-- What a program leaves on the stack, its top first, with a function that the font has and 26 places in the storage, each of them 1. -/
def leaves (number : Nat) (function : List UInt8) (program : List UInt8) (rendering : Rendering := { isClearType := true }) (graphics : Graphics := {}) (storage : Nat := 26) : Option (List Int) :=
  let z : Zone := { original := #[(0, 0), (64, 0), (5, 0), (6, 0), (0, 0), (0, 0)], current := #[(0, 0), (64, 0), (5, 0), (6, 0), (0, 0), (0, 0)], touched := .replicate 6 (false, false), isOn := .replicate 6 true, ends := #[1] }
  let m : Machine := { bare with storage := .replicate storage (some 1), controlValues := #[3], glyph := z, graphics, functions := [(number, { body := { code := window (function ++ [0x2D]) }, last := function.length })] }
  match ((runProgram (window (program ++ [0xB0, .ofNat number, 0x2B]))).run { at12 with program := .glyph false, unitsPerEm := 64, rendering }).run m with
  | .ok _ m => some m.stack
  | .error .. => none

/-- spec 064 FR4: an old font with ClearType reads 0 in place 22 or 24 when such a function runs, and takes the other way through it; a font that knows ClearType does not, nor does any without it. Storage that has no such place
stays as it is. -/
theorem functions_that_are_passed_by :
    let stroke : List UInt8 := [0xB0, 22, 0x43, 0x58, 0xB0, 7, 0x1B, 0xB0, 9, 0x59]
    let spacing : List UInt8 := [0x01, 0xB0, 24, 0x43, 0x58, 0xB0, 7, 0x1B, 0xB0, 9, 0x59]
    leaves 64 stroke [] = some [9] ∧ leaves 64 stroke [] {} = some [7] ∧ leaves 64 stroke [] (graphics := { isNativeClearType := true }) = some [7] ∧ leaves 63 stroke [] = some [7] ∧
    leaves 1 spacing [] = some [9] ∧ leaves 1 spacing [] {} = some [7] ∧ leaves 3 spacing [] = some [7] ∧
    -- place 24 for strokes, and 22 for spacing, stay 1; and there is no place 22 or 24 of 22 and 24 places
    leaves 64 (stroke ++ [0xB0, 24, 0x43, 0xB0, 8, 0x43]) [] = some [1, 1, 9] ∧ leaves 1 (spacing ++ [0xB0, 22, 0x43, 0xB0, 8, 0x43]) [] = some [1, 1, 9] ∧ leaves 64 stroke [] (storage := 23) = some [9] ∧
    leaves 64 stroke [] (storage := 22) = none ∧ leaves 1 spacing [] (storage := 24) = none := by
  decide +kernel

/-- spec 064 FR4: a vacuum form counts once both interpolations have run: place 8 is 0 then, and a distance one step more than it is, so that none is exactly a pixel. -/
theorem vacuum_forms :
    -- the point 1 and the control value 0 are on the stack; behind the signature come the places 8 and 22, and the distance from point 0 to point 1
    let form : List UInt8 := [0x45, 0x23, 0x46, 0x60, 0x20, 0xB0, 38, 0x22, 0xB0, 8, 0x43, 0xB0, 22, 0x43, 0xB1, 1, 0, 0x49]
    let put : List UInt8 := [0xB1, 1, 0]
    leaves 0 form ([0x30, 0x31] ++ put) = some [65, 1, 0] ∧ leaves 0 form ([0x31] ++ put) = some [64, 1, 1] ∧ leaves 0 form ([0x30] ++ put) = some [64, 1, 1] ∧ leaves 0 form ([0x30, 0x31] ++ put) {} = some [64, 1, 1] ∧
    -- the distance is the same again behind the function, and without the place the rest still counts
    leaves 0 (form ++ [0x22]) ([0x30, 0x31] ++ put) = some [] ∧ leaves 0 [0x45, 0x23, 0x46, 0x60, 0x20, 0xB0, 38, 0x22, 0xB1, 1, 0, 0x49] ([0x30, 0x31] ++ put) (storage := 8) = some [65] := by
  decide +kernel

end Fonts.TrueType.LegacyTest
