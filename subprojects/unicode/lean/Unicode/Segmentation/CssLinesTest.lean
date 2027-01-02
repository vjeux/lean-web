import Unicode.Segmentation.CssLines
import Unicode.Segmentation.RulesLaws

/-!
# What CSS's lines have to keep to (CSS Text 4 §5, §6, Appendix F)
-/

namespace Unicode.Segmentation

open Unicode (reference)

/-! ## What holds of every text -/

section
variable (db : Database)

theorem length_cssDecisionsFrom (rules : Rules) (done : List Decision) (one : CssCharacter) (before front behind : List Seen) (text : List (CssCharacter × Bool)) (h : front.length = text.length) :
    (cssDecisionsFrom db rules done one before front behind text).length = done.length + text.length + 1 := by
  induction text generalizing done one before front behind with
  | nil => simp [cssDecisionsFrom]
  | cons c text ih => match front, h with
    | own :: front, h =>
      simp only [cssDecisionsFrom]
      rw [ih _ _ _ _ _ (by simpa using h)]
      simp [Nat.add_assoc, Nat.add_comm 1]

theorem length_insideUnits (last : Option CssCharacter) (text : List (CssCharacter × Bool)) : (insideUnits db last text).length = text.length := by
  induction text generalizing last with
  | nil => rfl
  | cons c text ih => simp [insideUnits, ih]

theorem length_insideClusters (done : List Bool) (before text : List Nat) : (insideClusters db done before text).length = done.length + text.length := by
  induction text generalizing done before with
  | nil => simp [insideClusters]
  | cons c text ih => simp [insideClusters, ih, Nat.add_assoc, Nat.add_comm 1]

theorem length_seenAfter' (rules : Rules) (letter : Traits) (text : List (Traits × Bool)) : (rules.seenAfter letter [] none text).length = text.length := by
  simp [Rules.length_seenAfter]

theorem length_cssDecisionsBy (rules : Rules) (text : List (CssCharacter × Bool)) : (cssDecisionsBy db rules text).length = text.length := by
  match text with
  | [] => rfl
  | (c, isInside) :: text =>
    rw [cssDecisionsBy]
    simp only
    rw [length_cssDecisionsFrom _ _ _ _ _ _ _ _ (by rw [List.length_tail, length_seenAfter', List.length_map, List.length_cons, Nat.add_sub_cancel])]
    simp

/-- spec 061 FR14: every character of an inline formatting context has something behind it. -/
theorem length_cssLineBreaks (text : List CssCharacter) : (cssLineBreaks db text).length = text.length := by
  rw [cssLineBreaks, List.length_map, cssDecisions, length_cssDecisionsBy, length_insideUnits]
  simp [length_insideClusters]

end

/-! ## What the keywords do -/

/-- A text of one element, with what is behind its characters but the last: `·` none, `|` one can end there, `!` one has to. -/
private def shown (text : List Nat) (lineBreak : CssLineBreak := .auto) (wordBreak : CssWordBreak := .normal) (language : String := "") : String :=
  String.ofList ((cssLineBreaks reference (text.map fun point => { point, language, lineBreak, wordBreak })).dropLast.map fun | .no => '·' | .allowed => '|' | .mandatory => '!')

/-- The code points of a text. -/
private def points (s : String) : List Nat := s.toList.map Char.toNat

/-- spec 061 FR14: the languages that Appendix F names, and those with a script of their own in their tag. [CSS Text 4: writing-system-chinese; writing-system-japanese; writing-system-korean; script-tagging/requirement-2/2; writing-system-known] -/
theorem writing_systems :
    (["zh", "ZH-Hant-TW", "zh-yue", "cmn", "yue-HK", "en-Hani", "ko-Bopo", "ja-Hans"].all (writingSystem · == .chinese)) = true ∧ (["ja", "ja-JP", "en-Jpan", "ko-Kana", "zh-Hrkt", "de-Hira"].all (writingSystem · == .japanese)) = true ∧
    (["ko", "ko-KR", "en-Kore", "ja-Hang", "zh-Jamo"].all (writingSystem · == .korean)) = true ∧
    (["", "de", "ja-Latn", "zh-Latn-CN", "ko-Latn", "ja-Zyyy", "jav", "x-ja", "en-x-jpan", "zh-cmn-Latn"].all (writingSystem · == .other)) = true := by
  decide +kernel

/-- spec 061 FR14: `line-break: anywhere` is stronger than every class and every value of `word-break`, GL, WJ and ZWJ among them, and keeps clusters whole; and what ends a line does so all the same.
[CSS Text 4: line-break-property/requirement-2/1; line-break-details/requirement-3; word-break-property/requirement-5] -/
theorem anywhere_is_stronger :
    shown (points "a\u00A0b\u2060(c)") .anywhere = "||||||" ∧ shown (points "a \u200Db") .anywhere = "|||" ∧ shown (points "一\u3099一") .anywhere = "·|" ∧ shown [0x1F468, 0x200D, 0x1F469, 0x61, 0x308, 0x62] .anywhere = "··|·|" ∧ shown (points "日本") .anywhere .keepAll = "|" ∧
    shown (points "กข") .anywhere .manual = "|" ∧ shown [0x61, 0xA, 0x62] .anywhere = "·!" := by
  decide +kernel

/-- spec 061 FR14: `word-break` makes one thing of all letters: ideographs, between which a line can end, or words without breaks, in which a line can still end at U+200B and beside an object; what is no letter stays as it is.
[CSS Text 4: word-break-property/prose-1, prose-5, prose-6, prose-10, prose-11, prose-12; word-break-property/requirement-4] -/
theorem letters_by_word_break :
    shown (points "ab1一กข한\u0661") .auto .breakAll = "|||||||" ∧ shown (points "ab1一한\u0661") .auto .keepAll = "·····" ∧ shown (points "一กข") .auto .keepAll = "·|" ∧ shown (points "a.b") .auto .breakAll = "·|" ∧ shown (points "(a)") .auto .breakAll = "··" ∧
    shown (points "一。一") .auto .keepAll = "·|" ∧ shown [0x4E00, 0x200B, 0x4E00, 0xFFFC, 0x4E00] .auto .keepAll = "·|||" ∧ shown (points "一 一") .auto .keepAll = "·|" ∧ shown (points "กข") = "|" ∧ shown (points "กข") .auto .manual = "·" := by
  decide +kernel

/-- spec 061 FR14: the characters that the four levels of strictness are about, each with what is in front of it or behind it in `loose`, `normal` and `strict`, in Japanese and without a language: small Kana, iteration marks, leaders, the
two hyphens of Kana, centered marks, a suffix, a prefix, and hyphens behind an ideograph and behind a letter. [CSS Text 4: line-break-property/prose-2 to 16; line-break-property/requirement-3/3] -/
theorem levels_of_strictness :
    let of (text : String) := ["ja", ""].map fun language => [CssLineBreak.loose, .normal, .strict].map fun level => shown (points text) level .normal language == "|"
    (["一ぁ", "一ー"].all (of · == [[true, true, false], [true, true, false]])) = true ∧
    (["一々", "一〻", "一ゝ", "一ゞ", "一ヽ", "一ヾ", "……", "‥…", "一‐", "一–"].all (of · == [[true, false, false], [true, false, false]])) = true ∧
    (["一〜", "一゠"].all (of · == [[true, true, false], [false, false, false]])) = true ∧
    (["一・", "一：", "一；", "一･", "一‼", "一⁇", "一⁈", "一⁉", "一！", "一？", "一％", "1℃", "￥一", "№1"].all (of · == [[true, false, false], [false, false, false]])) = true ∧
    (["a‐", "1–", "一、", "一!", "1%", "$1", "一」"].all (of · == [[false, false, false], [false, false, false]])) = true := by
  decide +kernel

/-- spec 061 FR14: where elements with other values meet, `break-all` and `anywhere` of one of the two allow a break, and `keep-all` of one forbids it unless they do; `line-break` is that of the character behind the place. -/
theorem values_at_a_border :
    let two (c d : CssCharacter) : Option Break := (cssLineBreaks reference [c, d]).head?
    two { point := 0x61, wordBreak := .breakAll } { point := 0x62 } = some .allowed ∧ two { point := 0x61 } { point := 0x62, wordBreak := .breakAll } = some .allowed ∧ two { point := 0x4E00, wordBreak := .keepAll } { point := 0x4E00 } = some .no ∧
    two { point := 0x4E00 } { point := 0x4E00, wordBreak := .keepAll } = some .no ∧ two { point := 0x4E00, wordBreak := .keepAll } { point := 0x4E00, wordBreak := .breakAll } = some .allowed ∧
    two { point := 0x28, lineBreak := .anywhere } { point := 0x61 } = some .allowed ∧ two { point := 0x28 } { point := 0x61, lineBreak := .anywhere } = some .allowed ∧
    two { point := 0x4E00, lineBreak := .strict } { point := 0x3005, lineBreak := .loose } = some .allowed ∧ two { point := 0x4E00, lineBreak := .loose } { point := 0x3005, lineBreak := .strict } = some .no := by
  decide +kernel

/-- spec 061 FR14: a dictionary would know better only between letters of Thai, Lao, Khmer and Burmese. [CSS Text 4: lexical-breaking/requirement-1/2; fallback-breaking/requirement-1] -/
theorem where_a_dictionary_helps :
    let asks (text : List Nat) (wordBreak : CssWordBreak := .normal) : Bool := cssNeedsDictionary reference (text.map fun point => { point, wordBreak })
    asks (points "กขค") = true ∧ asks (points "ກຂ") = true ∧ asks (points "កខ") = true ∧ asks (points "ကခ") = true ∧ asks (points "กa 一ข") = false ∧ asks (points "กข") .manual = false ∧ asks (points "กข") .breakAll = false ∧
    asks [0x1950, 0x1951] = false ∧ asks (points "ก ข") = false := by
  decide +kernel

end Unicode.Segmentation
