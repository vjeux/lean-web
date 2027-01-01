import EcmaEngine.ShortcutCorrect

/-!
# The number of hexadecimal digits, both ways

The kernel asks for the MV of `1F`, `01F` and `00000001F` as |HexDigits| (§12.9.3.1): with the function that knows the answer, and with the steps of ES2026 alone. Then come functions that would be
simpler and that the steps refute (spec 005 FR13): one that reads the digits from the other end, and one that takes ten for sixteen.
-/

namespace EcmaEngine.DigitsTest

open Ecma Ecma.Machine KernelTest EcmaEngine.ShortcutCorrect

abbrev M : Model := model .v8

/-- A |HexDigit| with this value. -/
def digit (d : Nat) : ParseNode := .node 1 ((n%"HexDigit.") * (if d < 9 then 256 else 65536) + (if d < 9 then 49 + d else (48 + (d + 1) / 10) * 256 + 48 + (d + 1) % 10)) 0 false 0 0 [.term 0 0] []

/-- |HexDigits| with these digits. The last one is the outermost. -/
def digits : List Nat → ParseNode
  | [] => .absent
  | d :: ds => ds.foldl (fun k d => .node 1 n%"HexDigits.2" 0 false 0 0 [k, digit d] []) (.node 1 n%"HexDigits.1" 0 false 0 0 [digit d] [])

/-- What MV gives for these digits, and in how many steps, from the call on. -/
def asked (P : Machine.Program) (ds : List Nat) (steps : Nat := 2000) : Option (Option Nat × Nat) :=
  let (tree, σ) := M.alloc M.empty n%"Record" []
  let caller : Proc := { id := 1, size := 2, code := ⟨[⟨1, .call 1 (.sdo n%"MV") [.var 0]⟩, ⟨1, .ret (.var 1)⟩]⟩ }
  let start : Machine.Config M KernelTest.host := ⟨[.alg 1 0 (initialLocals [.node tree (digits ds)] 2) 0], [], 0, σ, (), 0⟩
  let defs : Notation.NameMap (List (AlgId × Def)) := .node 1 [(1, .proc caller)] .leaf P.defs
  match run steps { P with defs, index := noIndex defs } KernelTest.host start [] with
  | .done (.math (.int n)) c _ => some (some n.toNat, c.steps)
  | .done _ c _ => some (none, c.steps)
  | _ => none

set_option maxRecDepth 100000

/-- spec 011 FR4, FR14 (§12.9.3.1): `1F`, `01F` and `00000001F` are 31 in two steps and in many. -/
theorem digits_both_ways : [[1, 15], [0, 1, 15], [0, 0, 0, 0, 0, 0, 0, 1, 15]].map (asked Es2026) = [some (some 31, 2), some (some 31, 2), some (some 31, 2)] ∧
    [[1, 15], [0, 1, 15], [0, 0, 0, 0, 0, 0, 0, 1, 15]].map (fun ds => (asked Es2026.plain ds).map (·.1)) = [some (some 31), some (some 31), some (some 31)] ∧
    ((asked Es2026.plain [0, 0, 0, 0, 0, 0, 0, 1, 15]).all fun p => Nat.blt 40 p.2) = true := by decide +kernel

/-- spec 011 FR4, spec 005 FR13: a function that read the digits from the other end, or took ten for sixteen, would say something else of `1F` than the steps do. -/
theorem not_another_number : (asked Es2026.plain [1, 15]).map (·.1) ≠ some (some (hexNumber 0 [15, 1])) ∧ (asked Es2026.plain [1, 15]).map (·.1) ≠ some (some ([1, 15].foldl (fun n d => n * 10 + d) 0)) := by decide +kernel

/-- spec 011 FR4 (§12.9.3.1): a number with more than 1,024 digits behind the zeros in front has no answer, and zeros in front are no such digits. -/
theorem no_number_with_many_digits : (hexNumberOf (1 :: List.replicate 1024 0)).isNone = true ∧ hexNumberOf (List.replicate 2000 0 ++ [1, 15]) = some 31 := by decide +kernel

end EcmaEngine.DigitsTest
