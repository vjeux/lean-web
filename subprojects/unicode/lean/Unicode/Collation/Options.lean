import Unicode.Collation.Keys
import Unicode.Collation.RootData
import Unicode.Collation.Rules

/-!
# The settings of a tailoring

UTS #35 Part 5, `#Setting_Options`: what `[keyword value]` in a rule text and the keys of a language tag set. A name or a
value that the table there does not have is an error, and nothing is guessed.
-/

namespace Unicode.Collation

/-- The groups of characters below the letters, in their order (`#Script_Reordering`). -/
inductive CoreGroup where
  | space
  | punctuation
  | symbol
  | currency
  | digit
deriving Repr, DecidableEq, Inhabited

/-- What can be moved by `[reorder …]`: a group, a script by its code, or all that the list does not name. -/
inductive ReorderCode where
  | group (group : CoreGroup)
  | script (code : String)
  | others
deriving Repr, DecidableEq, Inhabited

/-- Which case comes first, when a tailoring says one. -/
inductive CaseFirst where
  | off
  | lower
  | upper
deriving Repr, DecidableEq, Inhabited

/-- The settings, with what the root collation of the locale data has for each: other than in UTS #10, nothing is shifted and
symbols are not variable. [Setting_Options/requirement-1/1 to 4; non_variable_symbols/prose-3] -/
structure Options where
  strength : Strength := .tertiary
  isShifted : Bool := false
  isBackwards : Bool := false
  isNormalizing : Bool := false
  hasCaseLevel : Bool := false
  caseFirst : CaseFirst := .off
  isNumeric : Bool := false
  reorder : List ReorderCode := []
  lastVariable : CoreGroup := .punctuation
  /-- Whether Hiragana stands in front of all else that is not variable at the fourth level, where variable characters are shifted. The text has given this up for rules with a fourth weight. -/
  isHiraganaFirst : Bool := false
deriving Repr, DecidableEq, Inhabited

namespace Options

def group? : String → Option CoreGroup
  | "space" => some .space
  | "punct" => some .punctuation
  | "symbol" => some .symbol
  | "currency" => some .currency
  | "digit" => some .digit
  | _ => none

/-- Whether a word in small letters is the code of a script that a release of the locale data has (`validity/script.xml`): the short name of a script, or one of a few others. [Script_Reordering/prose-5] -/
def isScript (root : RootData) (word : String) : Bool :=
  root.scripts.contains word || ((Unicode.Named.all (α := Unicode.Script)).any fun (_, names) => names.head?.any (·.toLower == word)) && !root.withoutScripts.contains word

/-- What a word of `[reorder …]` names. `Zzzz` is another name of `others`. `Zyyy` and `Zinh` are no scripts that can be moved. [Script_Reordering/prose-4; Script_Reordering/prose-5; Script_Reordering/requirement-1/1, 2] -/
def reorderCode? (root : RootData) (word : String) : Option ReorderCode := match group? word with
  | some group => some (.group group)
  | none =>
    let own := word.toLower
    if own == "others" || own == "zzzz" then some .others
    else if isScript root own && own != "zyyy" && own != "zinh" then some (.script own)
    else none

/-- A row of table 1: a key of a language tag with its value, the words of the rule that means the same, and what both set. -/
structure Row where
  key : String × String
  /-- `kb-false` has none. -/
  rule : Option (List String)
  set : Options → Options

/-- Table 1, but for `kr` and `vt`, whose values are lists (`set?`, `setKey?`, `Tailored.withVariableTop`). [Setting_Options/table-1; Setting_Options/prose-1/1, 2; Common_Settings/prose-2; Common_Settings/prose-3; Common_Settings/prose-4; Common_Settings/prose-5; Common_Settings/prose-6; non_variable_symbols/prose-4] -/
def rows : List Row :=
  let row (key value : String) (rule : List String) (set : Options → Options) : Row := ⟨(key, value), some rule, set⟩
  [row "ks" "level1" ["strength", "1"] ({ · with strength := .primary }),
    row "ks" "level2" ["strength", "2"] ({ · with strength := .secondary }),
    row "ks" "level3" ["strength", "3"] ({ · with strength := .tertiary }),
    row "ks" "level4" ["strength", "4"] ({ · with strength := .quaternary }),
    row "ks" "identic" ["strength", "I"] ({ · with strength := .identical }),
    row "ka" "noignore" ["alternate", "non-ignorable"] ({ · with isShifted := false }),
    row "ka" "shifted" ["alternate", "shifted"] ({ · with isShifted := true }),
    row "kb" "true" ["backwards", "2"] ({ · with isBackwards := true }),
    ⟨("kb", "false"), none, ({ · with isBackwards := false })⟩,
    row "kk" "true" ["normalization", "on"] ({ · with isNormalizing := true }),
    row "kk" "false" ["normalization", "off"] ({ · with isNormalizing := false }),
    row "kc" "true" ["caseLevel", "on"] ({ · with hasCaseLevel := true }),
    row "kc" "false" ["caseLevel", "off"] ({ · with hasCaseLevel := false }),
    row "kf" "upper" ["caseFirst", "upper"] ({ · with caseFirst := .upper }),
    row "kf" "lower" ["caseFirst", "lower"] ({ · with caseFirst := .lower }),
    row "kf" "false" ["caseFirst", "off"] ({ · with caseFirst := .off }),
    row "kh" "true" ["hiraganaQ", "on"] ({ · with isHiraganaFirst := true }),
    row "kh" "false" ["hiraganaQ", "off"] ({ · with isHiraganaFirst := false }),
    row "kn" "true" ["numericOrdering", "on"] ({ · with isNumeric := true }),
    row "kn" "false" ["numericOrdering", "off"] ({ · with isNumeric := false }),
    row "kv" "space" ["maxVariable", "space"] ({ · with lastVariable := .space }),
    row "kv" "punct" ["maxVariable", "punct"] ({ · with lastVariable := .punctuation }),
    row "kv" "symbol" ["maxVariable", "symbol"] ({ · with lastVariable := .symbol }),
    row "kv" "currency" ["maxVariable", "currency"] ({ · with lastVariable := .currency })]

/-- The settings with another list for reordering, which takes the place of the one before, is not empty and names nothing twice (`#Script_Reordering`). `root` says which scripts there are. [Script_Reordering/prose-7; Script_Reordering/requirement-2/1, 2; Interpretation_reordering/requirement-1/1 to 4] -/
def withReorder? (root : RootData) (options : Options) (words : List String) : Option Options := do
  let codes ← words.mapM (reorderCode? root)
  if codes.isEmpty || codes.eraseDups.length != codes.length then none else some { options with reorder := codes }

/-- The settings after a rule `[keyword value]`: `none` when there is no such setting, or none with this value. [Script_Reordering/table-1; Script_Reordering/prose-2] -/
def set? (root : RootData) (options : Options) : List String → Option Options
  | "reorder" :: codes => withReorder? root options codes
  | words => (rows.find? (·.rule == some words)).map (·.set options)

/-- The settings after a key of a language tag with its value; a key without one is `true`. [Script_Reordering/table-1; Script_Reordering/prose-2] -/
def setKey? (root : RootData) (options : Options) (key value : String) : Option Options := match key with
  | "kr" => withReorder? root options ((value.splitOn "-").filter (!·.isEmpty))
  | _ => (rows.find? (·.key == (key, if value.isEmpty then "true" else value))).map (·.set options)

/-- The keys of a language tag that set something here; `co` names a collation. -/
def isKey (key : String) : Bool := key == "kr" || key == "vt" || rows.any (·.key.1 == key)

end Options

end Unicode.Collation
