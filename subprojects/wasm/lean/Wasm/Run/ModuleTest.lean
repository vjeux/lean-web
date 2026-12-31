import Wasm.Run.Module

/-!
# What a module is said to have, for comparisons with engines

An engine that takes a module which is not valid, or refuses a valid one, is only known to do so where the module has what the row of the disagreements is about. The bodies here are those of `tests/profiles/wasm/`, which the engines
have answered.
-/

namespace Wasm.Run.ModuleTest

open Wasm.Run

/-- A module with a tag without parameters and one function, with this body in hexadecimal digits. -/
def moduleWith (body : String) : Option Module := do
  let code ← Protocol.Json.hex? (.str (String.ofList (body.toList.filter (· ≠ ' '))))
  let byte (n : Nat) : UInt8 := UInt8.ofNat n
  let head : List UInt8 := [0, 0x61, 0x73, 0x6D, 1, 0, 0, 0, 1, 4, 1, 0x60, 0, 0, 3, 2, 1, 0, 13, 3, 1, 0, 0, 10]
  let bytes := head ++ [byte (code.size + 4), 1, byte (code.size + 2), 0] ++ code.toList ++ [0x0B]
  (Binary.decode ⟨bytes.toArray⟩ {} .all).toOption

/-- Whether a module is valid, and if it is not, whether it is without the code that is never reached. -/
def isWrongOnlyUnreached (body : String) : Option (Bool × Bool) :=
  (moduleWith body).map fun m => ((validate m .all).toBool, Run.isWrongOnlyUnreached .all m)

/-- spec 016 FR8: what is wrong with a module is only in code that is never reached when the module is valid without it: what stands behind `unreachable` or a branch in the same block, with the blocks in it. -/
def unreached_code_is_told_apart : Bool :=
  -- An `i64.const` for an `i32.add`, a block that takes operands from an empty stack, and one that leaves a value; the same behind a branch.
  ["00 4200 6a 1a", "00 0240 6a 1a 0b", "00 0240 4100 0b", "0240 0c00 0240 6a 1a 0b 0b"].all (fun body => isWrongOnlyUnreached body == some (false, true)) ∧
  -- In a block that is reached, behind one that is not, and in the other half of an `if`.
  ["0240 6a 1a 0b", "0240 00 0b 6a 1a", "4100 0440 00 05 6a 1a 0b"].all (fun body => isWrongOnlyUnreached body == some (false, false)) ∧
  isWrongOnlyUnreached "00 6a 1a" == some (true, true)

#guard unreached_code_is_told_apart

/-- Whether a module has a label that not every engine takes. All of these are valid. -/
def hasOddLabels (body : String) : Option Bool := do
  let m ← moduleWith body
  guard (validate m .all).toBool
  pure (Run.Module.hasOddLabels m)

/-- spec 016 FR8: a `delegate` has an odd label when that is of no body of a `try` or of the function, and when it is never reached; a `rethrow` when its block is never reached. -/
def odd_labels_are_told_apart : Bool :=
  -- To the function, to a `try`, through a block to the function and to a `try`, and out of a catch; `rethrow` in a catch, in a block of it, and behind `unreachable` there.
  ["0640 1800", "0640 0640 1800 19 0b", "0240 0640 1801 0b", "0640 0240 0640 1801 0b 19 0b", "0640 0700 0640 1801 0b", "0640 0700 0900 0b", "0640 19 0240 0901 0b 0b", "0640 0700 00 0900 0b"].all (hasOddLabels · == some false) ∧
  -- To a block, a loop, an `if` and a catch, and one that is never reached; `rethrow` in a block that is never reached, and in a catch of such a `try`.
  ["0240 0640 1800 0b", "0340 0640 1800 0b", "4100 0440 0640 1800 0b", "0640 0700 0640 1800 0b", "00 0640 1800", "0640 0700 00 0240 0901 0b 0b", "00 0640 0700 0900 0b"].all (hasOddLabels · == some true)

#guard odd_labels_are_told_apart

end Wasm.Run.ModuleTest
