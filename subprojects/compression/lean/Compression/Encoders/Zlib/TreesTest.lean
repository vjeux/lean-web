import Compression.Encoders.Zlib.Trees

/-!
# Tests of the codes that zlib gives to symbols
-/

namespace Compression.Encoders.Zlib.TreesTest

/-- How often each of some symbols comes up, from the first one on. -/
def lengthsOf (d : Description) (freq : List Nat) : List Nat := buildTree d (freq ++ .replicate (d.elems - freq.length) 0).toArray

/-- spec 062 FR17: a code has two symbols at least: without any, the first two get one, with one symbol the first one that is below 2 or behind it, and with none of these the symbol 0. -/
def two_symbols_at_least : Bool :=
  lengthsOf distancesDescription [] == [1, 1] && lengthsOf distancesDescription [5] == [1, 1] && lengthsOf distancesDescription [0, 5] == [0, 1, 1] &&
  lengthsOf distancesDescription [0, 0, 0, 5] == [1, 0, 0, 1]

#guard two_symbols_at_least

/-- spec 062 FR17: symbols that come up less have longer codes. With frequencies as Fibonacci's numbers each code is one bit longer than the one before, and none is longer than it can be: of 19 symbols the first eight have the
seven bits that a code for lengths can have, and a leaf further up goes down for them. -/
def codes_that_would_be_too_long : Bool :=
  let fibonacci := ((List.range 19).foldl (fun (all, a, b) _ => (all ++ [a], b, a + b)) (([] : List Nat), 1, 1)).1
  lengthsOf literalsDescription (fibonacci.take 6) == [5, 5, 4, 3, 2, 1] &&
  let lengths := lengthsOf lengthsDescription fibonacci
  lengths.all (· ≤ 7) && lengths.getLast? == some 1 && (lengths.map fun l => 2 ^ (7 - l)).sum == 2 ^ 7

#guard codes_that_would_be_too_long

/-- spec 062 FR17: how the lengths of codes are said: up to 138 zeros at once, and up to six times the length before; two of the same are said one by one. -/
def runs_of_lengths : Bool :=
  scanTree (.replicate 140 0 ++ [8, 8, 8]) == [⟨18, 7, 127⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨8, 0, 0⟩, ⟨8, 0, 0⟩, ⟨8, 0, 0⟩] &&
  scanTree (.replicate 8 7 ++ .replicate 10 0 ++ [7]) == [⟨7, 0, 0⟩, ⟨16, 2, 3⟩, ⟨7, 0, 0⟩, ⟨17, 3, 7⟩, ⟨7, 0, 0⟩] && scanTree [] == []

#guard runs_of_lengths

end Compression.Encoders.Zlib.TreesTest
