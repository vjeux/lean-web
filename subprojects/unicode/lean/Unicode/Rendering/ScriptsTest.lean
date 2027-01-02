import Unicode.Rendering.Scripts
import Unicode.Sets

/-!
# What UAX #24 says of the two properties, held against the data of every code point, and its examples of runs

Each statement names its sentence.
-/

namespace Unicode.ScriptsTest

open Database

/-- The code points with one of some scripts, each as a bit. -/
private def withScript (values : List Script) : Nat := reference.classesTable.within (Gen.scriptOfClass.bits fun n => values.contains (Script.ofNat n))

/-- The code points with one of some categories, each as a bit. -/
private def withCategory (values : List GeneralCategory) : Nat := reference.classesTable.within (Gen.generalCategoryOfClass.bits fun n => values.contains (GeneralCategory.ofNat n))

/-- spec 061 FR9: UAX #24 §2.1/prose-2 and §4.1/prose-2: of all code points, those that are not assigned, private, or surrogates have Unknown, and no others. Noncharacters are not assigned. -/
theorem unknown_scripts : withScript [.Unknown] = withCategory [.Cn, .Co, .Cs] ∧ [0xFFFE, 0xFFFF, 0xFDD0, 0x10FFFF].map reference.generalCategory = .replicate 4 .Cn := by decide +kernel

/-- spec 061 FR9: UAX #24 §2.1/requirement-1: what has Inherited is a nonspacing or an enclosing mark, or one of the two joiners. Not every mark has it: U+05B0, which only Hebrew has, has Hebrew (§5.2/requirement-2), and every spacing one has a script or Common. [UAX #24: 2.1/requirement-1/2; 5.2/requirement-2/1 to 3; explains: 2.1/requirement-1/1] -/
theorem inherited_scripts :
    withScript [.Inherited] = Nat.lor (Nat.land (withScript [.Inherited]) (withCategory [.Mn, .Me])) (Nat.lor (2 ^ 0x200C) (2 ^ 0x200D)) ∧ [0x300, 0x20DD, 0x5B0].map reference.script = [.Inherited, .Inherited, .Hebrew] ∧
    Nat.land (withScript [.Inherited]) (withCategory [.Mc]) = 0 := by
  decide +kernel

/-- spec 061 FR9: UAX #24 §2.1/prose-1, §2.1/requirement-2 and §2.1/prose-6: a letter with a script, a sign with Common, and how many scripts there are with the three values that are none. [UAX #24: 2.1/prose-1/3, prose-6/1; explains: 2.1/prose-1/1, prose-6/3] -/
theorem values_of_script :
    [0x41F, 0x41, 0x28, 0x3042].map reference.script = [.Cyrillic, .Latin, .Common, .Hiragana] ∧ (Named.all (α := Script)).length = 179 ∧ ((Named.all (α := Script)).filter (·.1.isImplicit)).length = 3 := by
  decide +kernel

/-- spec 061 FR9: UAX #24 §2.2/table-1, the thirteen rows that are about one value: its long and its short name, and the second short one of two. What ISO 15924 has beside them is none of them (§2.2/requirement-1). [UAX #24: 2.1/prose-6/2; 2.2/requirement-1/1 to 4; 2.5/requirement-1/1, 2; 4.3/requirement-1/1; explains: 2.5/requirement-1/3, 4] -/
theorem names_of_scripts :
    [Script.Common, .Inherited, .Unknown, .Latin, .Cyrillic, .Coptic, .Armenian, .Georgian, .Hebrew, .Arabic, .Syriac, .Braille, .Han].map Named.names =
      [["Zyyy", "Common"], ["Zinh", "Inherited", "Qaai"], ["Zzzz", "Unknown"], ["Latn", "Latin"], ["Cyrl", "Cyrillic"], ["Copt", "Coptic", "Qaac"], ["Armn", "Armenian"], ["Geor", "Georgian"], ["Hebr", "Hebrew"],
        ["Arab", "Arabic"], ["Syrc", "Syriac"], ["Brai", "Braille"], ["Hani", "Han"]] ∧
    ["Latf", "Cyrs", "Aran", "Hans", "Jpan", "Kore", "Hanb"].map (Named.ofName? Script) = .replicate 7 none := by
  decide +kernel

/-- spec 061 FR9: UAX #24 §2.2/prose-5: the names that begin with a Q are second ones of two scripts, and no first one. [UAX #24: 2.2/prose-5/1, 3, 4; explains: 2.2/prose-5/2] -/
theorem names_with_a_q :
    ((Named.all (α := Script)).filter fun (_, names) => names.any (·.startsWith "Qa")) = [(.Coptic, ["Copt", "Coptic", "Qaac"]), (.Inherited, ["Zinh", "Inherited", "Qaai"])] := by
  decide +kernel

/-- spec 061 FR9: UAX #24 §2.5/requirement-2 and §4.3/requirement-1: no name leads to two scripts, nor does one without the differences that loose matching ignores. [UAX #24: 2.5/requirement-2/1, 3; 4.3/requirement-1/2] -/
theorem names_lead_to_one_script :
    let all := (Named.all (α := Script)).flatMap fun (_, names) => (names.map looseName).eraseDups
    all.eraseDups.length = all.length ∧ ["greek", "GREEK", "New Tai Lue", "new-tai-lue", "NewTaiLue"].map (Named.ofLooseName? Script) = [some .Greek, some .Greek, some .New_Tai_Lue, some .New_Tai_Lue, some .New_Tai_Lue] := by
  decide +kernel

/-- spec 061 FR9: UAX #24 §2.7/table-1, §2.7/table-2 and §2.7/table-3: symbols with Common though their compatibility decompositions have characters of a script, and four with the script of theirs. U+00A9 and U+214D have no decomposition in which there is another one. -/
theorem scripts_of_symbols :
    [0x249C, 0x24B6, 0x1F130, 0x3382, 0x1F12A, 0x3192, 0x3220, 0x3244, 0x3280, 0x32C0, 0x3358, 0x337B, 0x33E0, 0x2122, 0x2120, 0xA9, 0x210F, 0x2109, 0x214D].map reference.script = .replicate 19 .Common ∧
    [0x32D0, 0x3260, 0x3200, 0x3300].map reference.script = [.Katakana, .Hangul, .Hangul, .Katakana] := by
  decide +kernel

/-- spec 061 FR9: UAX #24 §3/table-1, its nineteen rows: the set, the script and the category of each, in the order of the page. [UAX #24: 3/prose-2/1, 2, prose-4/1, 2; 3.1/requirement-5/3 to 5, prose-10; 5.3/prose-5/1, 2; explains: 3/prose-2/4; 5.3/prose-5/3] -/
theorem sets_by_table_7 :
    [0x20, 0x32A, 0x243F, 0xFFFF, 0x61, 0x363, 0x1CD1, 0x30FC, 0x3099, 0x1CD0, 0x1802, 0x60C, 0x640, 0x96F, 0x9EF, 0x1049].map
      (fun c => (((reference.scriptExtensions c).map fun s => (Named.names s).headD ""), reference.script c, reference.generalCategory c)) =
      [(["Zyyy"], .Common, .Zs), (["Zinh"], .Inherited, .Mn), (["Zzzz"], .Unknown, .Cn), (["Zzzz"], .Unknown, .Cn), (["Latn"], .Latin, .Ll), (["Latn"], .Inherited, .Mn), (["Deva"], .Inherited, .Mn),
        (["Hira", "Kana"], .Common, .Lm), (["Hira", "Kana"], .Inherited, .Mn), (["Beng", "Deva", "Gran", "Knda"], .Inherited, .Mn), (["Mong", "Phag"], .Common, .Po),
        (["Arab", "Gara", "Nkoo", "Rohg", "Syrc", "Thaa", "Yezi"], .Common, .Po), (["Adlm", "Arab", "Mand", "Mani", "Ougr", "Phlp", "Rohg", "Sogd", "Syrc"], .Common, .Lm),
        (["Deva", "Dogr", "Kthi", "Mahj"], .Devanagari, .Nd), (["Beng", "Cakm", "Sylo"], .Bengali, .Nd), (["Cakm", "Mymr", "Tale"], .Myanmar, .Nd)] := by
  decide +kernel

/-- Whether a set is one that §3.1 allows for a character with a script: A, it is not empty (§3.1/prose-2, §3.1/prose-3); B, no script is in it twice (§3.1/prose-4), and here they are in the order of their names, by which two equal sets are one (§3.1/requirement-1); C, an implicit value is there
alone (§3.1/prose-5); and D, an explicit script of the character is in it (§3.1/requirement-2). An implicit value in it is that of the character (§3.1/table-1). -/
def isAllowed (script : Script) (set : List Script) : Bool :=
  let name (s : Script) : Nat := ((Named.names s).headD "").toList.foldl (fun n c => n * 256 + c.toNat) 0
  !set.isEmpty && (set.zip set.tail).all (fun (a, b) => name a < name b) && (!set.any Script.isImplicit || set == [script]) && (script.isImplicit || set.contains script) && (script != .Unknown || set == [script])

theorem classes_have_allowed_sets : ((List.range 8192).all fun k => isAllowed (Class.script k) (Class.scriptExtensions k)) = true := by decide +kernel

/-- spec 061 FR9: UAX #24 §3.1/prose-2 to §3.1/requirement-2, of every code point of both versions: each has one set, and the set is allowed. [UAX #24: 2.1/prose-1/2; 3/prose-2/3; 3.1/prose-2/1, 2, prose-3/1, 2, prose-4, requirement-1, prose-5] -/
theorem sets_are_allowed (db : Database) (c : Nat) : isAllowed (db.script c) (db.scriptExtensions c) = true :=
  List.all_eq_true.1 classes_have_allowed_sets _ (List.mem_range.2 (Nat.mod_lt _ (by decide)))

/-- spec 061 FR9, spec 005 FR13: UAX #24 §3.1/prose-8 and §3.1/table-1, the six sets that are not allowed, by its rows; and that of a text in another order of names. -/
theorem wrong_sets_are_refused :
    [(Script.Unknown, [Script.Latin]), (.Inherited, [.Common]), (.Latin, [.Latin, .Latin]), (.Inherited, [.Inherited, .Common]), (.Latin, [.Latin, .Common]), (.Han, [.Latin, .Greek]), (.Common, [.Latin, .Greek]), (.Latin, [])].map
      (fun (s, set) => isAllowed s set) = .replicate 8 false ∧ [(Script.Common, [Script.Greek, Script.Latin]), (.Latin, [.Latin]), (.Unknown, [.Unknown])].map (fun (s, set) => isAllowed s set) = .replicate 3 true := by
  decide +kernel

/-- spec 061 FR9: UAX #24 §3.1/requirement-5 and §3.1/data-1: that a set with more than the own script belongs to a character with an implicit one is not so for every code point: U+096F has Devanagari and four scripts. [UAX #24: 3.1/requirement-5/6; explains: 3.1/requirement-5/1, 2] -/
theorem shared_digits : reference.scriptExtensions 0x96F ≠ [reference.script 0x96F] ∧ (reference.script 0x96F).isImplicit = false := by decide +kernel

/-- spec 061 FR9: UAX #24 §4.2/prose-2: a code point that the file doesn't list has the set of its own script alone; U+1CF5, which it lists with one script, has Common by itself. -/
theorem sets_by_default : (reference.scriptExtensions 0x41, reference.script 0x41) = ([.Latin], .Latin) ∧ (reference.scriptExtensions 0x1CF5, reference.script 0x1CF5) = ([.Bengali], .Common) := by decide +kernel

/-- spec 061 FR9: UAX #24 §1.4/prose-2: the letters of a script have primary weights next to each other: those of Latin, Greek, Cyrillic, Hebrew and Arabic in this order, and punctuation, signs, currencies and digits before all of them. [UAX #24: 1.4/prose-2/1 to 4; explains: 1.4/prose-2/5] -/
theorem weights_by_script :
    let weight (c : Nat) := ((reference.collationEntry? [c]).bind (·.head?)).map (·.primary)
    (([0x21, 0x2B, 0x24, 0x31, 0x61, 0x7A, 0x3B1, 0x3C9, 0x430, 0x44F, 0x5D0, 0x5EA, 0x627, 0x64A].map fun c => (weight c).getD 0).zip [0x2B, 0x24, 0x31, 0x61, 0x7A, 0x3B1, 0x3C9, 0x430, 0x44F, 0x5D0, 0x5EA, 0x627, 0x64A]).all
      (fun (a, next) => a != 0 && a < (weight next).getD 0) = true := by
  decide +kernel

/-! ## Runs (§5) -/

/-- The characters of a text, as numbers. -/
private def points (text : String) : List Nat := text.toList.map Char.toNat

/-- spec 061 FR9: UAX #24 §5.1/requirement-1 and §5.1/requirement-2, with a Greek letter in brackets in an English sentence: the closing bracket belongs to what the opening one does, and by the script of the character before alone it would be Greek. [UAX #24: 5.1/requirement-1/1, 2, 4, requirement-2/2] -/
theorem script_runs_cases :
    let text := points "... gamma (γ) is..."
    reference.scriptRuns text = [(.Latin, 11), (.Greek, 1), (.Latin, 7)] ∧ reference.scriptRuns text { hasPairs := false } = [(.Latin, 11), (.Greek, 3), (.Latin, 5)] ∧
    -- What stands before the first letter goes with it, unless one wants otherwise.
    reference.scriptRuns (points "(a)") { isFirstLikeNext := false } = [(.Common, 1), (.Latin, 1), (.Common, 1)] ∧ reference.scriptRuns (points "12") = [(.Common, 2)] := by
  decide +kernel

/-- spec 061 FR9: UAX #24 §5.1/requirement-2: brackets in brackets: each closes its own, and one that nothing opened is as any other sign. An opening bracket without a closing one is forgotten once one around it is closed. [UAX #24: 5.1/requirement-2/1; explains: 5.1/requirement-2/3, 4] -/
theorem brackets_in_runs :
    reference.scriptRuns (points "a(β[γ]δ)") = [(.Latin, 2), (.Greek, 5), (.Latin, 1)] ∧ reference.scriptRuns (points "aβ)") = [(.Latin, 1), (.Greek, 2)] ∧
    reference.scriptRuns (points "a(β[γ)δ]") = [(.Latin, 2), (.Greek, 3), (.Latin, 1), (.Greek, 2)] := by
  decide +kernel

/-- spec 061 FR9: UAX #24 §5.2/requirement-1, §5.2/requirement-3 and §2.1/prose-5: a mark goes with its letter whatever its own script is: a Hebrew point on a Latin letter, a Devanagari vowel sign, a joiner. Each ends no run. [UAX #24: 2.1/prose-5/1 to 3; 5.2/requirement-1/1, 2, requirement-3/1, requirement-4/1 to 3] -/
theorem marks_in_runs :
    reference.scriptRuns [0x61, 0x5B0, 0x62] = [(.Latin, 3)] ∧ reference.scriptRuns [0x1820, 0x93E, 0x1821] = [(.Mongolian, 3)] ∧ reference.scriptRuns [0x628, 0x200D, 0x61] = [(.Arabic, 2), (.Latin, 1)] ∧
    -- A sign with a Hebrew point alone, as §5.2/requirement-4 has it when one wants it so.
    (reference.scriptRuns [0x61, 0x25CC, 0x5B0], reference.scriptRuns [0x61, 0x25CC, 0x5B0] { isBaseLikeMarks := true }) = ([(.Latin, 3)], [(.Latin, 1), (.Hebrew, 2)]) := by
  decide +kernel

/-- spec 061 FR9: UAX #24 §5.3/requirement-2, §2.1/requirement-3 and §3/prose-4: U+30FC goes on with a run of Hiragana and with one of Katakana, and not with one of Latin, with which it goes when one looks only at Script. [UAX #24: 2.1/requirement-3/1, 2; explains: 2.1/requirement-3/3 to 5] -/
theorem sound_marks_in_runs :
    [[0x3042, 0x30FC], [0x30AB, 0x30FC], [0x61, 0x30FC]].map reference.scriptRuns = [[(.Hiragana, 2)], [(.Katakana, 2)], [(.Latin, 1), (.Hiragana, 1)]] ∧
    reference.scriptRuns [0x61, 0x30FC, 0x30AB] = [(.Latin, 1), (.Katakana, 2)] ∧ reference.scriptRuns [0x61, 0x30FC] { hasExtensions := false } = [(.Latin, 2)] := by
  decide +kernel

/-- spec 061 FR9, spec 005 FR13: `scriptsOf_mark` refuses a cut that asks each character for its own script: it has a boundary between a Latin letter and a Hebrew point on it. -/
theorem wrong_runs_are_refused : ([0x61, 0x5B0].map reference.script, reference.isCombiningPart 0x5B0) = ([.Latin, .Hebrew], true) ∧ reference.scriptsOf [0x61, 0x5B0] = [.Latin, .Latin] := by decide +kernel

end Unicode.ScriptsTest
