import Unicode.Bidi.Display

/-!
# The examples that UAX #9 works out

Each text has the structure of one in the annex, with other letters: small ones go to the right, and capitals to the left. U+2067 and U+2066 stand where the annex has `<` and `>` for RLI and LRI, and U+2069 where it has `=` for PDI.
-/

namespace Unicode.Bidi

open Unicode (reference)

private def pieces (text : String) : List Piece := text.toList.map fun c => .character c.toNat (if 0x41 ≤ c.toNat && c.toNat ≤ 0x5A then .R else reference.bidiClass c.toNat)

/-- What somebody sees of a text on one line. -/
private def seen (direction : Direction) (text : String) : String :=
  String.ofList ((linesOf reference { base := .is direction } (pieces text)).flatten.map fun s => Char.ofNat (if s.isMirrored then mirrored reference s.point else s.point))

/-- The levels of a text on one line, as digits. -/
private def digits (direction : Direction) (text : String) : String :=
  let own := levelsOf reference { base := .is direction } (pieces text)
  String.ofList ((lineLevels (((pieces text).map (·.own.2)).zip (own.levels.zip own.bases))).map fun level => level.elim 'x' fun level => Char.ofNat (0x30 + level))

/-- A text when everything at some levels is reversed, from the highest one to `level`. -/
private def reversed (direction : Direction) (text : String) (level : Nat) : String :=
  let own := levelsOf reference { base := .is direction } (pieces text)
  let line := ((lineLevels (((pieces text).map (·.own.2)).zip (own.levels.zip own.bases))).zipIdx.filterMap fun (own, i) => own.map (i, ·))
  let all := ((List.range (5 - level)).map (5 - · - 1)).foldl (fun line level => reverseRuns (level + 1) [] [] line) line
  String.ofList (all.filterMap fun (place, _) => text.toList[place]?)

/-- spec 061 FR3: the four texts of L2, with their levels, each step of the reversal, and what is seen. [UAX #9: 3.4/prose-14/1, 2; 3.4/prose-15/1, 2; 3.4/prose-16/1, 2; 3.4/prose-17/1, 2; 3.4/table-1; 3.4/table-2; 3.4/table-3;
3.4/table-4; 3.4/prose-11/1, 2] -/
theorem lines_of_the_examples :
    let second := "\u2067abc DEFGH IJK.\u2069"
    let third := "ab cdef “\u2067ghi JKLMN OPQ\u2069.” “\u2067RS TUVW\u2069,” klm nopqrs."
    let fourth := "ABC DEF GHI '\u2066jk lmno “\u2067pqr STUVW XYZ\u2069”\u2069'?"
    digits .left "abc defgh IJK." = "00000000001110" ∧ reversed .left "abc defgh IJK." 0 = "abc defgh KJI." ∧
    digits .left second = "0222111111111110" ∧ reversed .left second 1 = "\u2067cba DEFGH IJK.\u2069" ∧ reversed .left second 0 = "\u2067.KJI HGFED abc\u2069" ∧ seen .left second = ".KJI HGFED abc" ∧
    digits .left third = "000000000022211111111110000001111111000000000000000" ∧ reversed .left third 1 = "ab cdef “\u2067ihg JKLMN OPQ\u2069.” “\u2067RS TUVW\u2069,” klm nopqrs." ∧
    seen .left third = "ab cdef “QPO NMLKJ ghi.” “WVUT SR,” klm nopqrs." ∧
    digits .right fourth = "111111111111112222222222444333333333322111" ∧ reversed .right fourth 3 = "ABC DEF GHI '\u2066jk lmno “\u2067rqp STUVW XYZ\u2069”\u2069'?" ∧
    reversed .right fourth 2 = "ABC DEF GHI '\u2066jk lmno “\u2067ZYX WVUTS pqr\u2069”\u2069'?" ∧ reversed .right fourth 1 = "ABC DEF GHI '\u2066”\u2069rqp STUVW XYZ\u2067“ onml kj\u2069'?" ∧
    reversed .right fourth 0 = "?'\u2069jk lmno “\u2067ZYX WVUTS pqr\u2069”\u2066' IHG FED CBA" ∧ seen .right fourth = "?'jk lmno “ZYX WVUTS pqr”' IHG FED CBA" := by
  decide +kernel

/-- spec 061 FR3: the three texts of N0 in a paragraph to the left, with the types of the brackets and what is seen, and the second one with two words exchanged, on either side of a bracket.
[UAX #9: 3.3.5/prose-6/1, 2; 3.3.5/prose-7; 3.3.5/prose-8/1, 2; 3.3.5/prose-9; 3.3.5/prose-10; 3.3.5/prose-11/1, 2; 3.3.5/prose-12; 3.3.5/table-1; 3.3.5/table-2; 3.3.5/table-3; 3.3.5/1] -/
theorem brackets_of_the_examples :
    let types (text : String) : List BidiClass :=
      let own := (pieces text).map (·.own)
      n0 reference .right .right (own.map (·.1)) (own.map (·.2)) (resolveWeak .right none (own.map (·.2)))
    let brackets (text : String) := ((text.toList.zip (types text)).filter fun (c, _) => "()[]".toList.contains c).map (·.2)
    brackets "AB(CD[&ef]!)gh" = [.R, .R, .R, .R] ∧ seen .right "AB(CD[&ef]!)gh" = "gh(![ef&]DC)BA" ∧
    brackets "smi (fab ARA) HEB" = [.R, .R] ∧ seen .right "smi (fab ARA) HEB" = "BEH (ARA fab) smi" ∧ brackets "HEB (fab ARA) smi" = [.R, .R] ∧ brackets "smi (ARA fab) HEB" = [.R, .R] ∧
    brackets "ARA boo(s)" = [.L, .L] ∧ seen .right "ARA boo(s)" = "boo(s) ARA" := by
  decide +kernel

/-- spec 061 FR3: numbers in a text to the left: a list of them goes to the left, for no comma with a space is a part of one, and behind a word that goes to the right a number goes with that. [UAX #9: 3.3.5/prose-17/1, 2; 3.3.5/data-5/1, 2] -/
theorem lists_of_numbers :
    seen .left "ab cdef \"XYZ ZYX WVU 123, 456, 789, OP\"." = "ab cdef \"PO ,789 ,456 ,123 UVW XYZ ZYX\"." ∧ seen .right "AB CD E fgh 500, IJ." = ".JI ,fgh 500 E DC BA" := by
  decide +kernel

/-- spec 061 FR3: what a mark or an isolate changes at the end of a quotation: the sign behind the last word stands on its left, and a number behind the quotation doesn't go with it. [UAX #9: 6.3/data-2/1, 2; 6.3/data-3/1, 2; 6.3/data-4/1, 2] -/
theorem quotations_of_the_examples :
    seen .left "ab cdef “X YZYX WVUTS!”, abc defghij." = "ab cdef “STUVW XYZY X!”, abc defghij." ∧ seen .left "ab cdef “\u2067X YZYX WVUTS!\u2069”, abc defghij." = "ab cdef “!STUVW XYZY X”, abc defghij." ∧
    seen .left "ab cdef “X YZYX WVUTS!\u200F”, abc defghij." = "ab cdef “!STUVW XYZY X”, abc defghij." ∧
    seen .left "ab cd efghij “\u2067XY ZYXWVU TS abcd\u2069” - $19.95 ef." = "ab cd efghij “abcd ST UVWXYZ YX” - $19.95 ef." := by
  decide +kernel

/-- spec 061 FR3: four Arabic letters, the first two in an override to the right and the others in one to the left, by formatting characters behind a mark for the direction of the paragraph, and by markup: each pair joins as the
letters stand in the text, and the pairs are ordered by the paragraph. The space between the two overrides is one of the text: without it both are in one run to the left, and the pairs stand the other way round. [UAX #9: 3.5/prose-2/1;
3.5/prose-3; 3.5/prose-4; 3.5/prose-5; 3.5/prose-6; 3.5/table-1; 3.5/table-2; explains: 3.5/prose-2/2] -/
theorem shapes_of_the_example :
    let letters := [0x62C, 0x639, 0x644, 0x645]
    let of (protocol : Protocol) (text : List Piece) :=
      let points := (text.filter Piece.isCharacter).map (·.own.1)
      let forms := joinedForms reference points (levelsOf reference protocol text).levels
      (linesOf reference protocol text).flatten.filterMap fun s => if letters.contains s.point then some (letters.idxOf s.point + 1, (forms[s.place]?).join) else none
    let controls := [0x202D, 0x62C, 0x639, 0x202C, 0x20, 0x202E, 0x644, 0x645, 0x202C]
    let markup : List Piece := [.first .lri, .first .lro] ++ piecesOf reference [0x62C, 0x639] ++ [.last .lro, .last .lri] ++ piecesOf reference [0x20] ++ [.first .rli, .first .rlo] ++ piecesOf reference [0x644, 0x645] ++ [.last .rlo, .last .rli]
    let toTheRight := [(1, some JoinedForm.final), (2, some .initial), (4, some .final), (3, some .initial)]
    let toTheLeft := [(4, some JoinedForm.final), (3, some .initial), (1, some .final), (2, some .initial)]
    of {} (piecesOf reference (0x200E :: controls)) = toTheRight ∧ of {} (piecesOf reference (0x200F :: controls)) = toTheLeft ∧
    of { base := .is .left } (piecesOf reference controls) = toTheRight ∧ of { base := .is .right } (piecesOf reference controls) = toTheLeft ∧
    of { base := .is .left } markup = toTheRight ∧ of { base := .is .right } markup = toTheLeft ∧
    of { base := .is .left } (piecesOf reference (controls.filter (· != 0x20))) = toTheLeft := by
  decide +kernel

/-- spec 061 FR3: the next odd and the next even level of each level, and that an embedding beyond the limit, or behind another one that is, leaves the level as it is. [UAX #9: heading-30/prose-5/1, 2; heading-30/prose-10/1, 2] -/
theorem levels_above :
    [0, 1, 2, 3, 4].map (levelAbove · .right) = [1, 3, 3, 5, 5] ∧ [0, 1, 2, 3, 4, 5].map (levelAbove · .left) = [2, 2, 4, 4, 6, 6] ∧
    ((List.range 126).all fun level => [Direction.left, .right].all fun direction =>
      let after := (State.start level).embed direction none
      after.last.level == (if levelAbove level direction ≤ 125 then levelAbove level direction else level) && (after.embed direction none).last.level == (if after.overflowEmbeddings = 0 then ((State.start after.last.level).embed direction none).last.level else level)) = true ∧
    ([({ last := { level := 2 }, overflowIsolates := 1 } : State), { last := { level := 2 }, overflowEmbeddings := 1 }].all fun s => (s.embed .right none).last.level == 2) = true := by
  decide +kernel

/-- spec 061 FR3: BD9 and BD11 by their conditions: one of each kind in the other, an initiator without its end, and ends that belong to what is around it; and the character behind a matching PDF or PDI has the level of what was in front
of the initiator, in every text of up to five characters. [UAX #9: 3.1.2/prose-7/1, 2; 3.1.2/prose-8; 3.1.2/prose-17; 3.1.2/prose-18; 3.1.2/prose-19; 3.1.2/prose-20/1, 2; explains: 3.1.2/prose-9; 3.1.2/prose-21] -/
theorem matching_characters :
    matchesFrom 0 [.LRI, .LRE, .PDI, .PDF] = [some 2, none, none, none] ∧ matchesFrom 0 [.LRE, .LRI, .PDF, .PDI, .PDF] = [some 4, some 3, none, none, none] ∧ matchesFrom 0 [.LRE, .RLE, .PDF, .L, .PDF] = [some 4, some 2, none, none, none] ∧
    matchesFrom 0 [.LRE, .FSI, .PDF] = [none, none, none] ∧ matchesFrom 0 [.RLI, .LRO, .PDI, .L, .PDF] = [some 2, none, none, none, none] ∧
    -- A letter in front of an initiator and one behind its end are in the same embedding, whatever stands between these two.
    ((Nat.repeat (fun texts => texts.flatMap fun text => [BidiClass.RLE, .LRI, .PDF, .PDI].map (· :: text)) 4 [[]]).all fun text => (matchesFrom 0 text).head?.join != some 3 ||
      (fun (levels : List (Option Nat)) => levels.head? == levels.getLast?) (levelsOf reference { base := .is .left } ((BidiClass.R :: text ++ [BidiClass.R]).map (.character 0))).levels) = true := by
  decide +kernel

end Unicode.Bidi
