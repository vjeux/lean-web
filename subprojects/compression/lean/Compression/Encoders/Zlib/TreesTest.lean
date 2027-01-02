import Compression.Encoders.Zlib.Trees

/-!
# Tests of the codes that zlib gives to symbols
-/

namespace Compression.Encoders.Zlib.TreesTest

open Compression.Deflate (Symbol)

/-- spec 062 FR17: the tables of `trees.h` by RFC 1951 (§3.2.5, §3.2.6): the fixed codes with their first bit lowest, which code a length and a distance have, the first of each, and the extra bits. Two places of `_dist_code` have no distance, and the last length is a code by itself, whose first one zlib has as 0. -/
def tables_by_the_standard : Bool :=
  let row (rows : Array (Nat × Nat)) (value : Nat) : Nat := (List.range rows.size).foldl (fun found i => if rows[i]!.1 ≤ value then i else found) 0
  let code (length value : Nat) : Nat × Nat := (reverseBits length value, length)
  staticLiterals == ((List.range 288).map fun s =>
      if s < 144 then code 8 (0x30 + s) else if s < 256 then code 9 (0x190 + (s - 144)) else if s < 280 then code 7 (s - 256) else code 8 (0xC0 + (s - 280))).toArray &&
    staticDistances == ((List.range 30).map (code 5)).toArray &&
    lengthCode == ((List.range 256).map fun n => row Gen.Deflate.lengths (n + 3)).toArray && baseLength == (Gen.Deflate.lengths.map (·.1 - 3)).set! 28 0 &&
    distCode == (((List.range 256).map fun n => row Gen.Deflate.distances (n + 1)) ++ [0, 0] ++ (List.range 254).map fun n => row Gen.Deflate.distances (128 * (n + 2) + 1)).toArray &&
    baseDist == Gen.Deflate.distances.map (·.1 - 1) && extraLengthBits == Gen.Deflate.lengths.map (·.2) && extraDistanceBits == Gen.Deflate.distances.map (·.2) &&
    extraLengthLengthBits == (List.replicate 16 0 ++ [2, 3, 7]).toArray && lengthOrder.toList == Gen.Deflate.order &&
    [0, 255, 256, 32767].map dCode == [0, 15, 16, 29]

#guard tables_by_the_standard

/-- spec 062 FR17: bits that are sent: one after the other into the same byte, over the end of a byte and of two, and the zeros behind the last ones; none of them change anything when the last byte is whole. -/
theorem bits_that_are_sent :
    let all (b : Bits) := (b.bytes.data.toList, b.buffer, b.valid)
    let b := (({} : Bits).send 5 3).send 3 2
    all {} = ([], 0, 0) ∧ all b = ([], 29, 5) ∧ all (b.send 6 3) = ([0xDD], 0, 0) ∧ all (b.send 0x2AB 10) = ([0x7D], 0x55, 7) ∧ all (b.send 0xFFFFF 20) = ([0xFD, 0xFF, 0xFF], 1, 1) ∧
    all b.windup = ([29], 0, 0) ∧ all (b.send 6 3).windup = ([0xDD], 0, 0) ∧ all (b.send 0 0) = all b := by
  decide +kernel

/-- spec 062 FR17: how many bits the symbols take: as often as each comes up its length and its extra bits, which the literals have from 265 on and the distances from 4. -/
def costs_of_symbols : Bool :=
  let once (n size : Nat) := (Array.replicate size 0).set! n 2
  [0, 256, 257, 264, 265, 284, 285].map (fun n => costOf literalsDescription (once n 286) fun _ => 7) == [14, 14, 14, 14, 16, 24, 14] &&
    [0, 3, 4, 29].map (fun n => costOf distancesDescription (once n 30) fun _ => 5) == [10, 10, 12, 36] && [15, 16, 17, 18].map (fun n => costOf lengthsDescription (once n 19) id) == [30, 36, 40, 50]

#guard costs_of_symbols

/-- spec 062 FR17: how many of the lengths of the code for lengths are sent: those up to the last one in their order that isn't 0, and four at least. -/
theorem lengths_that_are_sent :
    let of (symbols : List Nat) := lengthsSent ((List.range 19).map fun s => if s ∈ symbols then 3 else 0) 19
    [of [], of [16], of [0], of [8], of [7], of [15], of [1, 15], of [1]] = [4, 4, 4, 5, 6, 19, 19, 18] := by
  decide +kernel

/-- spec 062 FR17: codes by their lengths, with the first bit lowest: those of the text's example (RFC 1951 §3.2.2), and a symbol without a length has none. -/
theorem codes_of_lengths :
    genCodes [3, 3, 3, 3, 3, 2, 4, 4] = #[(2, 3), (6, 3), (1, 3), (5, 3), (3, 3), (0, 2), (7, 4), (15, 4)] ∧ genCodes [0, 1, 0, 1] = #[(0, 0), (0, 1), (0, 0), (1, 1)] ∧ genCodes [] = #[] := by
  decide +kernel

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

/-- spec 062 FR17: how long codes get when the counts are those of Fibonacci, for which they would be as long as there are symbols: 15 bits at most (RFC 1951 §3.2.7), by `build_tree` of zlib 1.3, which was called with these counts. -/
def codes_of_fifteen_bits : Bool :=
  let fibonacci := [1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181]
  [literalsDescription, distancesDescription].all fun d =>
    lengthsOf d (fibonacci.take 16) == [15, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] && lengthsOf d fibonacci == [15, 15, 15, 15, 15, 15, 14, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]

#guard codes_of_fifteen_bits

/-- spec 062 FR17: the lengths of codes where symbols come up as often, which zlib orders by how deep what they are united with is, and by where its heap has them: by `build_tree` of zlib 1.3, which gave the same as the function here for some ten
thousand sets of counts. -/
def codes_of_symbols_as_often : Bool :=
  lengthsOf literalsDescription [0, 1, 0, 1, 256, 1, 2, 4096, 4096, 1024, 8192, 0, 64, 1, 1, 4096, 0, 128, 4096, 1, 256, 2, 128, 16, 8, 2048, 16, 256, 1024, 8, 8, 1, 512, 128, 4096, 8192, 2048, 64, 8] ==
      [0, 15, 0, 15, 7, 15, 15, 3, 3, 5, 3, 0, 9, 15, 15, 3, 0, 8, 4, 15, 7, 13, 8, 11, 12, 5, 12, 7, 6, 12, 13, 15, 7, 9, 3, 3, 4, 9, 12] &&
    lengthsOf distancesDescription [2048, 128, 0, 8192, 8192, 4, 2048, 32, 64, 0, 2048, 0, 8192, 128, 1024, 4, 0, 0, 128, 1, 16, 1, 16, 512, 64, 1] ==
      [4, 8, 0, 2, 2, 13, 4, 10, 9, 0, 4, 0, 2, 8, 5, 15, 0, 0, 9, 15, 11, 15, 12, 6, 9, 15]

#guard codes_of_symbols_as_often

/-- spec 062 FR17: how many lengths of the code for lengths are said (HCLEN, RFC 1951 §3.2.7): all 19 when the last one of their order, 15, comes up, and no zeros at the end. -/
def all_lengths_are_said : Bool :=
  let literals := (Array.replicate 286 0).set! 256 1
  let fibonacci := [1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597]
  (Trees.of (fibonacci.zipIdx.foldl (fun all (count, n) => all.set! n count) literals) (.replicate 30 0)).sent == 19 && (Trees.of literals (.replicate 30 0)).sent == 18

#guard all_lengths_are_said

end Compression.Encoders.Zlib.TreesTest
