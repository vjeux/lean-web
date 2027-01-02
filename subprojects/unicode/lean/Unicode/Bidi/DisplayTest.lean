import Unicode.Bidi.Laws
import Unicode.Normalization.Data
import Unicode.Properties.PointSets

/-!
# The tables and the examples of UAX #9

The suites have every text of up to four types and 91,707 texts of characters (`unicode/bidi`). Here are the annex's tables of formatting characters, its examples with runs and with the types at their ends, its lists of what each rule
makes of a few types, and texts that are canonically equivalent.
-/

namespace Unicode.Bidi

open Unicode (reference)
open PointSets
open Database (ofNumber textOf)

/-- Types as characters that nobody knows. -/
private def ofTypes (types : List BidiClass) : List Piece := types.map (.character 0)

private def left : Protocol := { base := .is .left }
private def right : Protocol := { base := .is .right }

/-- The levels of a text by its types. -/
private def levelsOfTypes (types : List BidiClass) (protocol : Protocol := left) : List (Option Nat) := (levelsOf reference protocol (ofTypes types)).levels

/-- spec 061 FR3: the formatting characters of §2, all in the order of its tables, each with the type of its name; the three marks are strong, and no other character has one of the nine types of the others.
[UAX #9: 2.1/table-1; 2.2/table-1; 2.3/table-1; 2.4/table-1; 2.5/table-1; 2.6/table-1] -/
theorem formatting_characters :
    ([0x202A, 0x202B, 0x202D, 0x202E, 0x202C, 0x2066, 0x2067, 0x2068, 0x2069, 0x200E, 0x200F, 0x61C].map reference.bidiClass) = [.LRE, .RLE, .LRO, .RLO, .PDF, .LRI, .RLI, .FSI, .PDI, .L, .R, .AL] ∧
    having Gen.bidiClassOfClass (fun n => let type := BidiClass.ofNat n; isEmbeddingInitiator type || isIsolateInitiator type || type == .PDF || type == .PDI) = ranges [(0x202A, 0x202E), (0x2066, 0x2069)] := by
  decide +kernel

/-- spec 061 FR3: what each formatting character does to the text behind it, by its description: an embedding, an override, an isolate, and FSI by what stands behind it; and a mark by itself has the direction of its name.
[UAX #9: 2.1/table-1; 2.2/table-1; 2.3/table-1; 2.4/table-1; 2.5/table-1; 2.6/table-1; 1/requirement-1/1; explains: 1/requirement-1/2] -/
theorem effects_of_formatting_characters :
    let of (text : List Nat) (protocol : Protocol := left) := (levelsOf reference protocol (piecesOf reference text)).levels
    of [0x202A, 0x5D0, 0x202C] = [none, some 3, none] ∧ of [0x202B, 0x61, 0x202C] = [none, some 2, none] ∧ of [0x202D, 0x5D0, 0x202C] = [none, some 2, none] ∧ of [0x202E, 0x61, 0x202C, 0x61] = [none, some 1, none, some 0] ∧
    of [0x2066, 0x5D0, 0x2069] = [some 0, some 3, some 0] ∧ of [0x2067, 0x61, 0x2069] = [some 0, some 2, some 0] ∧ of [0x2068, 0x5D0, 0x2069] = [some 0, some 1, some 0] ∧ of [0x2068, 0x61, 0x2069] = [some 0, some 2, some 0] ∧
    of [0x200E] right = [some 2] ∧ of [0x200F] = [some 1] ∧ of [0x61C, 0x31] = [some 1, some 2] := by
  decide +kernel

/-! ## Runs -/

/-- Whether the isolating run sequences of a text at level 0 are some: the places of each, its level, and the types at its ends, in any order. -/
private def hasSequences (types : List BidiClass) (all : List (List Nat × Nat × Direction × Direction)) : Bool :=
  let text := types.map ((0, ·))
  let own := (sequences 0 (itemsOf text (explicitLevels 0 [] (.start 0) types))).map fun s => (s.items.map (·.place), s.level, s.start, s.stop)
  own.length == all.length && all.all own.contains

/-- spec 061 FR3: the three texts of §3.1.2, with the level runs and the sequences that the annex lists. Each text is a letter here, in the order of their numbers. [UAX #9: heading-20/prose-1; heading-20/prose-2; heading-20/prose-3;
heading-20/prose-4; heading-20/prose-5; heading-20/prose-6; heading-20/prose-7; heading-20/prose-8; heading-20/prose-9; heading-21/prose-1; heading-21/prose-2; heading-21/prose-3; heading-21/prose-4; heading-21/prose-5;
heading-21/prose-6; heading-21/prose-7; heading-21/prose-8; heading-21/prose-9; heading-21/prose-10; heading-21/prose-11; heading-22/prose-1; heading-22/prose-2; heading-22/prose-3; heading-22/prose-4; heading-22/prose-5; heading-22/prose-6; heading-22/prose-7; heading-22/prose-8; heading-22/prose-9; heading-22/prose-10; heading-22/prose-11; heading-22/prose-12; heading-22/prose-13; heading-22/prose-14; heading-22/prose-15; 3.1.2/prose-32; 3.1.2/prose-33] -/
theorem sequences_of_the_examples :
    let runs (types : List BidiClass) := (levelRuns 0 (itemsOf (types.map ((0, ·))) (explicitLevels 0 [] (.start 0) types))).map fun run => (run.reversed.reverse.map (·.place), run.first.level)
    let embeddings : List BidiClass := [.L, .RLE, .L, .PDF, .RLE, .L, .PDF, .L]
    let isolates : List BidiClass := [.L, .RLI, .L, .PDI, .RLI, .L, .PDI, .L]
    let nested : List BidiClass := [.L, .RLI, .L, .LRI, .L, .RLE, .L, .PDF, .L, .PDI, .L, .PDI, .L]
    runs embeddings = [([0], 0), ([2, 5], 1), ([7], 0)] ∧ hasSequences embeddings [([0], 0, .left, .right), ([2, 5], 1, .right, .right), ([7], 0, .right, .left)] = true ∧
    runs isolates = [([0, 1], 0), ([2], 1), ([3, 4], 0), ([5], 1), ([6, 7], 0)] ∧ hasSequences isolates [([0, 1, 3, 4, 6, 7], 0, .left, .left), ([2], 1, .right, .right), ([5], 1, .right, .right)] = true ∧
    runs nested = [([0, 1], 0), ([2, 3], 1), ([4], 2), ([6], 3), ([8], 2), ([9, 10], 1), ([11, 12], 0)] ∧
    hasSequences nested [([0, 1, 11, 12], 0, .left, .left), ([2, 3, 9, 10], 1, .right, .right), ([4], 2, .left, .right), ([6], 3, .right, .right), ([8], 2, .right, .left)] = true := by
  decide +kernel

/-- spec 061 FR3: the three texts of X10 with their tables: the level of each sequence, and the types at its start and its end. [UAX #9: 3.3.3/prose-13; 3.3.3/prose-14; 3.3.3/prose-15; 3.3.3/table-1; 3.3.3/table-2; 3.3.3/table-3] -/
theorem ends_of_the_examples :
    hasSequences [.L, .RLE, .L, .LRE, .L, .PDF, .L, .PDF, .RLE, .L, .PDF, .L] [([0], 0, .left, .right), ([2], 1, .right, .left), ([4], 2, .left, .left), ([6, 9], 1, .left, .right), ([11], 0, .right, .left)] = true ∧
    hasSequences [.L, .RLI, .L, .LRI, .L, .PDI, .L, .PDI, .RLI, .L, .PDI, .L] [([0, 1, 7, 8, 10, 11], 0, .left, .left), ([2, 3, 5, 6], 1, .right, .right), ([4], 2, .left, .left), ([9], 1, .right, .right)] = true ∧
    hasSequences [.L, .RLE, .L, .LRI, .L, .RLE, .L, .PDI, .L, .PDF, .L]
      [([0], 0, .left, .right), ([2, 3, 7, 8], 1, .right, .right), ([4], 2, .left, .right), ([6], 3, .right, .right), ([10], 0, .right, .left)] = true := by
  decide +kernel

/-! ## Types -/

/-- spec 061 FR3: what W1 to W7 make of a few types, by the lists of §3.3.4, and the cases of their sentences that aren't in these. NI is WS here.
[UAX #9: 3.3.4/requirement-2/1 to 3; 3.3.4/prose-2; 3.3.4/prose-3/1 to 3; 3.3.4/data-2; 3.3.4/data-3; 3.3.4/data-4; 3.3.4/data-5; 3.3.4/data-6; 3.3.4/prose-4/1, 2; 3.3.4/prose-5/1 to 3; 3.3.4/prose-6/1, 2; 3.3.4/prose-7/1, 2;
3.3.4/prose-8/1 to 3; explains: 3.3.4/requirement-2/4] -/
theorem weak_types_of_the_lists :
    [[.AL, .NSM, .NSM], [.NSM], [.LRI, .NSM], [.PDI, .NSM]].map (w1 .right) = [[.AL, .AL, .AL], [.R], [.LRI, .ON], [.PDI, .ON]] ∧
    [[.AL, .EN], [.AL, .WS, .EN], [.WS, .EN], [.L, .WS, .EN], [.R, .WS, .EN]].map (w2 .right) = [[.AL, .AN], [.AL, .WS, .AN], [.WS, .EN], [.L, .WS, .EN], [.R, .WS, .EN]] ∧
    w3 [.AL, .R, .L] = [.R, .R, .L] ∧
    [[.EN, .ES, .EN], [.EN, .CS, .EN], [.AN, .CS, .AN], [.AN, .ES, .AN], [.EN, .CS, .AN], [.EN, .CS, .CS, .EN]].map w4 = [[.EN, .EN, .EN], [.EN, .EN, .EN], [.AN, .AN, .AN], [.AN, .ES, .AN], [.EN, .CS, .AN], [.EN, .CS, .CS, .EN]] ∧
    [[.ET, .ET, .EN], [.EN, .ET, .ET], [.AN, .ET, .EN]].map w5 = [[.EN, .EN, .EN], [.EN, .EN, .EN], [.AN, .EN, .EN]] ∧
    [[.AN, .ET], [.L, .ES, .EN], [.EN, .CS, .AN], [.ET, .AN]].map w6 = [[.AN, .ON], [.L, .ON, .EN], [.EN, .ON, .AN], [.ON, .AN]] ∧
    [[.L, .WS, .EN], [.R, .WS, .EN]].map (w7 .right) = [[.L, .WS, .L], [.R, .WS, .EN]] := by
  decide +kernel

/-- spec 061 FR3: what N1 and N2 make of a neutral type between two others, by the lists of §3.3.5, where eos is L and sos is R for those at an end; numbers are like R, and N2 gives the embedding direction, which is L at an even level.
[UAX #9: 3.3.5/prose-13/1 to 4; 3.3.5/data-1; 3.3.5/data-2; 3.3.5/data-3; 3.3.5/prose-14/1, 2; 3.3.5/prose-15/1, 2; 3.3.5/prose-16; 3.1.4/table-1] -/
theorem neutral_types_of_the_lists :
    let of (before after : BidiClass) := (n1n2 .right .left .left [before, .WS, after])[1]?
    of .L .L = some .L ∧ ([BidiClass.R, .AN, .EN].all fun a => [BidiClass.R, .AN, .EN].all fun b => of a b == some .R) = true ∧
    [Direction.left, .right].map (fun e => (n1n2 .right .left e [.L, .WS], n1n2 .right .left e [.R, .WS], n1n2 .right .left e [.WS, .L], n1n2 .right .left e [.WS, .R])) =
      [([.L, .L], [.R, .L], [.L, .L], [.R, .R]), ([.L, .L], [.R, .R], [.R, .L], [.R, .R])] ∧
    [BidiClass.B, .S, .WS, .ON, .FSI, .LRI, .RLI, .PDI, .L, .R, .EN, .AN].map strongOf = List.replicate 8 none ++ [some .left, some .right, some .right, some .right] := by
  decide +kernel

/-- spec 061 FR3: the four rows of table 5, at every level that there is: by how much each type goes up. [UAX #9: 3.3.6/table-1; 3.3.6/prose-1/1, 2; 3.3.6/prose-2/1, 2] -/
theorem levels_by_table_5 :
    ((List.range 126).all fun level =>
      let up (type : BidiClass) := implicitLevel level type - level
      [up .L, up .R, up .AN, up .EN] == (if level % 2 = 0 then [0, 1, 2, 2] else [1, 0, 1, 1])) = true := by
  decide +kernel

/-! ## Brackets -/

/-- spec 061 FR3: the texts that the annex has beside BD16, by the places of their pairs, which are counted from 1 there and from 0 here; a bracket of one kind closes none of another; and 63 can be open, and not 64, with which
there are no pairs at all, also in front. [UAX #9: 3.1.3/prose-4/1 to 3; 3.1.3/prose-5/1, 2; 3.1.3/prose-7; 3.1.3/prose-8; 3.1.3/prose-9; 3.1.3/prose-10; 3.1.3/prose-11; 3.1.3/prose-6/1, 2] -/
theorem pairs_of_brackets :
    let of (text : String) := bracketPairs (text.toList.map fun c => bracket? reference c.toNat (reference.bidiClass c.toNat))
    of "a)b(c" = [] ∧ of "a(b]c" = [] ∧ of "a(b)c" = [(1, 3)] ∧ of "a(b[c)d]" = [(1, 5)] ∧ of "a(b]c)d" = [(1, 5)] ∧ of "a(b)c)d" = [(1, 3)] ∧ of "a(b(c)d" = [(3, 5)] ∧ of "a(b(c)d)" = [(1, 7), (3, 5)] ∧
    of "a(b{c}d)" = [(1, 7), (3, 5)] ∧ (of ("[]" ++ String.ofList (List.replicate 63 '(') ++ ")")).length = 2 ∧ of ("[]" ++ String.ofList (List.replicate 64 '(') ++ ")") = [] := by
  decide +kernel

/-- spec 061 FR3: only ON is a bracket of a pair: one that an override has made L or R isn't; and U+2329 with U+232A goes with U+3008 and U+3009, the only brackets that have a canonical equivalent, in every version.
[UAX #9: 3.1.3/prose-2/1, 2; 3.1.3/prose-3/1, 2; 3.1.3/prose-4/1 to 3; 3.3.5/prose-4; 3.1.3/1] -/
theorem brackets_by_their_types :
    bracket? reference 0x28 .L = none ∧ bracket? reference 0x28 .ON = some (true, [0x29]) ∧ bracket? reference 0x29 .ON = some (false, [0x29]) ∧ bracket? reference 0x61 .ON = none ∧
    (editions.all fun db => bracket? db 0x2329 .ON == some (true, [0x3009]) && bracket? db 0x3008 .ON == some (true, [0x3009]) && bracket? db 0x232A .ON == some (false, [0x3009]) && bracket? db 0x3009 .ON == some (false, [0x3009])) = true ∧
    (editions.all fun db => db.decompositionMappingTable.check fun c _ => db.bidiPairedBracketType c == .None || db.decompositionType c != .Canonical || c == 0x2329 || c == 0x232A) = true := by
  decide +kernel

/-! ## Canonical equivalence (§3.2) -/

/-- Whether a character has the type of the first one of its canonical mapping, whose number the table has, and the others are marks or have that type too. Where it has no such mapping, nothing is asked. -/
private def keepsType (db : Database) (c number : Nat) : Bool := db.decompositionType c != .Canonical || match textOf number with
  | first :: others => ofNumber (fun first => db.bidiClass first == db.bidiClass c) first && others.all (ofNumber fun d => db.bidiClass d == .NSM || db.bidiClass d == db.bidiClass c)
  | [] => false

/-- spec 061 FR3: every character that is canonically equivalent to others has the type of the first of these, and each of the others is NSM, which gets the type of the one in front of it by W1, or has that type too, as the vowel signs of
Kannada have for whose sake some marks are L. So a text has the same levels as its normal forms: what a character is decomposed to is decomposed in the same way, and syllables of Hangul are L as their jamo are. Three vowel signs of Balinese don't keep to that in 17.0.0, and do in 18.0.0 (`bidi-of-balinese-vowels`). [UAX #9: 3.2/prose-5/2;
explains: 3.2/prose-5/1, 3] -/
theorem types_of_equivalent_texts :
    (∀ db ∈ editions, (db.decompositionMappingTable.check fun c number => db.bidiClass 0x1B3A == .NSM && [0x1B3B, 0x1B3D, 0x1B43].contains c || keepsType db c number) = true) ∧
    editions.map (fun db => db.bidiClass 0x1B3A == .NSM) = [true, false] ∧
    Nat.land (having Gen.bidiClassOfClass fun n => BidiClass.ofNat n == .L) (ranges [(0x1100, 0x1112), (0x1161, 0x1175), (0x11A8, 0x11C2), (0xAC00, 0xD7A3)]) = ranges [(0x1100, 0x1112), (0x1161, 0x1175), (0x11A8, 0x11C2), (0xAC00, 0xD7A3)] :=
  ⟨Database.of_editions (by decide +kernel) (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- spec 061 FR3: two such texts with their levels: a vowel sign of Balinese, behind a letter of Hebrew, by both versions, and one of Kannada at the start of a text to the left. [UAX #9: 3.2/prose-5/2] -/
theorem levels_of_equivalent_texts :
    editions.map (fun db => ([[0x5D0, 0x1B3B], [0x5D0, 0x1B3A, 0x1B35]].map fun text => (levelsOf db left (piecesOf db text)).levels)) = [[[some 1, some 0], [some 1, some 1, some 0]], [[some 1, some 0], [some 1, some 0, some 0]]] ∧
    reference.bidiClass 0xCBF = .L ∧ (levelsOf reference right (piecesOf reference [0xCC0, 0x21])).levels = [some 2, some 1] ∧ (levelsOf reference right (piecesOf reference [0xCBF, 0xCD5, 0x21])).levels = [some 2, some 2, some 1] := by
  decide +kernel

end Unicode.Bidi
