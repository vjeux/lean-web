import Unicode.Segmentation.Lines

/-!
# Where a line of a text ends with CSS's `line-break` and `word-break` (CSS Text 4 §5, §6, Appendix F)

CSS has the rules of UAX #14, and two properties that change them for each character: how strict the rules are, and what is a word. `cssLineBreaks` says what is behind each character of an inline formatting context, whose
characters can have different values of the two and different languages.

Whose job something is: here is what changes classes and rules. What is about boxes isn't: where lines wrap at all (`text-wrap-mode`), `overflow-wrap`, `hyphens`, and the white space that CSS collapses, which isn't in the text
any more. An atomic inline is U+FFFC.
-/

namespace Unicode.Segmentation

/-! ## The values of the properties, and the writing system of a language -/

/-- `line-break`. -/
inductive CssLineBreak where
  | auto
  | loose
  | normal
  | strict
  | anywhere
deriving Repr, DecidableEq, Inhabited

/-- `word-break`. [CSS Text 4: valdef-word-break-break-word/1, 2; word-break-property/prose-8; word-break-property/requirement-3/1, 2] -/
inductive CssWordBreak where
  | normal
  | breakAll
  | keepAll
  | manual
  /-- As `normal` for every language: nobody here detects phrases, and no browser does. -/
  | autoPhrase
  /-- As `normal`. What it says of `overflow-wrap` besides is for whoever makes lines. -/
  | breakWord
deriving Repr, DecidableEq, Inhabited

/-- A character of an inline formatting context, with what its element has: the content language, which is empty where nobody knows it, and the values of two properties. -/
structure CssCharacter where
  point : Nat
  language : String := ""
  lineBreak : CssLineBreak := .auto
  wordBreak : CssWordBreak := .normal
deriving Repr, DecidableEq

/-- The writing systems on which a rule of this text depends. -/
inductive WritingSystem where
  | chinese
  | japanese
  | korean
  | other
deriving Repr, DecidableEq

/-- The writing system that a language is written in: that of the script which its tag names, the second subtag or the one behind an extended language, and where it names none, the one that the language has most often.
[CSS Text 4: script-tagging/requirement-2/1, 2, 3; writing-system-chinese/1; writing-system-japanese/1; writing-system-korean/1; writing-system-known/1] -/
def writingSystem (language : String) : WritingSystem :=
  let subtags := (subtagsOf [] (language.toList.map Char.toLower)).takeWhile (·.length != 1)
  let isOneOf (names : List String) (own : List Char) : Bool := names.any (·.toList == own)
  match subtags.tail.find? (·.length == 4) with
  | some script =>
    if isOneOf ["hant", "hans", "hani", "hanb", "bopo"] script then .chinese
    else if isOneOf ["jpan", "hrkt", "hira", "kana"] script then .japanese
    else if isOneOf ["kore", "hang", "jamo"] script then .korean
    else .other
  | none =>
    let own := subtags.headD []
    if isOneOf chineseLanguages own then .chinese else if isOneOf ["ja", "jpn"] own then .japanese else if isOneOf ["ko", "kor"] own then .korean else .other
where
  /-- The subtags of a tag, between its hyphens. `own` has what is read of the next one, the last character first. -/
  subtagsOf : (own text : List Char) → List (List Char)
    | own, [] => [own.reverse]
    | own, c :: text => if c == '-' then own.reverse :: subtagsOf [] text else subtagsOf (c :: own) text
  /-- Chinese, by its own subtags and by those of the languages that IANA's registry has below `zh`. -/
  chineseLanguages : List String :=
    ["zh", "zho", "chi", "cdo", "cjy", "cmn", "cnp", "cpx", "csp", "czh", "czo", "gan", "hak", "hnm", "hsn", "luh", "lzh", "mnp", "nan", "sjc", "wuu", "yue"]

/-- Whether a language is written as Chinese or Japanese is. -/
def CssCharacter.isChineseOrJapanese (c : CssCharacter) : Bool := [.chinese, .japanese].contains (writingSystem c.language)

/-! ## What a character is -/

/-- Whether an atomic inline stands there. -/
def CssCharacter.isObject (c : CssCharacter) : Bool := c.point == 0xFFFC

/-- Spaces and tabs, and a carriage return, which is a space in all respects. [CSS Text 4: white-space-processing/prose-3; white-space-phase-1/prose-6] -/
def CssCharacter.isSpace (c : CssCharacter) : Bool := [0x20, 0x9, 0xD].contains c.point

/-- What has to end a line: a segment break, U+2028 and U+2029. The text has the other characters of BK and NL too, U+000B, U+000C and U+0085, and no browser ends a line there that has room (`css-lines`).
[CSS Text 4: line-break-details/requirement-1] -/
def CssCharacter.endsLine (c : CssCharacter) : Bool := [0xA, 0x2028, 0x2029].contains c.point

/-- U+0085, behind which a line can end, whatever follows, and in front of which none does (`css-lines`). [CSS Text 4: line-break-details/requirement-1] -/
def CssCharacter.isNextLine (c : CssCharacter) : Bool := c.point == 0x85

section
variable (db : Database)

/-- Whether a character begins a typographic letter unit, or is taken for one by `word-break`: a letter, a number, or what has NU, AL, AI, ID or SA. [CSS Text 4: typographic-letter-unit/1, 2; word-break-property/prose-1, prose-10] -/
def CssCharacter.isLetter (c : CssCharacter) : Bool :=
  let category := db.generalCategory c.point
  [.Lu, .Ll, .Lt, .Lm, .Lo, .Nd, .Nl, .No].contains category || ([.NU, .AL, .AI, .ID, .SA].contains (db.lineBreak c.point) && ![.Mn, .Mc, .Me].contains category)

/-- The scripts with the class SA whose words the browsers find with a dictionary. They take the others for letters, and nobody has words for them. -/
def scriptsWithDictionaries : List Script := [.Thai, .Lao, .Khmer, .Myanmar]

/-- Whether a dictionary would say where a line can end beside a character: one of a script without spaces between its words, where `word-break` lets somebody look for words. [CSS Text 4: lexical-breaking/requirement-1/1, 2; word-break-property/requirement-2/1, 2] -/
def CssCharacter.isOfWords (c : CssCharacter) : Bool :=
  c.isLetter db && db.lineBreak c.point == .SA && scriptsWithDictionaries.contains (db.script c.point) && ![.manual, .breakAll].contains c.wordBreak

/-- A class that no rule names, since LB1 gives it to nobody: what has it can be divided from both neighbors, unless one of these has a rule. -/
def free : LineBreak := .XX

/-- Characters that are wide in an East Asian text. [CSS Text 4: line-break-property/prose-15, prose-16] -/
def isWideAffix (c : Nat) : Bool := [.A, .F, .W].contains (db.eastAsianWidth c)

/-- What the rules ask of a character: its class is that of UAX #14 but for what CSS says. `isBehind` is whether it stands behind the place that they are asked about, or in front of it: in front of a suffix a line can end, and behind a prefix.

- White space has SP, and an object is seen as the end of a line is, for both sides of it are decided before any rule is asked.
- `break-all` makes ID of every letter. What has BB and is a letter, as U+02C8, keeps it in every browser, and behind one with NS, as 々, a line can end even in front of a `%` (`css-lines`).
- With `loose` a line can begin with an iteration mark, and in Chinese and Japanese with some centered marks of punctuation and wide suffixes, and end with wide prefixes. With `loose` and `normal` it can begin with 〜 and ゠ in these two.
- Small Kana can begin one with `loose`, and with `normal`, where the text forbids it and every browser does it (`css-lines`). With `auto`, which is free, it is so in Japanese and Korean, as in Chromium and WebKit.

[CSS Text 4: word-break-property/prose-5/1; word-break-property/prose-10; line-break-property/prose-2/1, prose-3, prose-4, prose-5, prose-6, prose-9, prose-10, prose-11, prose-13, prose-14, prose-15, prose-16; line-break-property/requirement-1;
line-break-property/requirement-3/1, 2, 3; explains: line-break-property/prose-2/2; word-break-property/prose-5/2] -/
def CssCharacter.traits (c : CssCharacter) (isBehind : Bool) : Traits :=
  let own := Segmentation.traits db c.point
  let style := c.lineBreak
  let value : LineBreak :=
    if c.isSpace then .SP
    else if c.isObject then .BK
    else if c.point == 0xB || c.point == 0xC then .CM
    else if c.wordBreak == .breakAll && c.isLetter db && own.lineBreak != .BB && (isBehind || own.lineBreak != .NS) then .ID
    else if db.lineBreak c.point == .CJ then
      match style with
      | .loose | .normal => .ID
      | .auto => if [.japanese, .korean].contains (writingSystem c.language) then .ID else .NS
      | _ => .NS
    else if isBehind && (style == .loose && iterationMarks.contains c.point || [.loose, .normal].contains style && hyphensOfKana.contains c.point && c.isChineseOrJapanese) then free
    else if isBehind && style == .loose && c.isChineseOrJapanese && centeredMarks.contains c.point then free
    else if style == .loose && c.isChineseOrJapanese && own.lineBreak == (if isBehind then .PO else .PR) && isWideAffix db c.point then free
    else own.lineBreak
  { own with lineBreak := value }
where
  /-- 々, 〻, ゝ, ゞ, ヽ and ヾ. -/
  iterationMarks : List Nat := [0x3005, 0x303B, 0x309D, 0x309E, 0x30FD, 0x30FE]
  /-- 〜 and ゠. -/
  hyphensOfKana : List Nat := [0x301C, 0x30A0]
  /-- ・, ：, ；, ･, ‼, ⁇, ⁈, ⁉, ！ and ？. -/
  centeredMarks : List Nat := [0x30FB, 0xFF1A, 0xFF1B, 0xFF65, 0x203C, 0x2047, 0x2048, 0x2049, 0xFF01, 0xFF1F]

/-! ## Where a line can end -/

/-- The rules of §6.2 of UAX #14, as all three browsers have them. CSS leaves the set of rules open. Between two characters of ASCII none ends a line in `$(`, `)%` and `/1`, and each does behind a `-` in front of a letter. And behind a
Hebrew letter with a character of BA none ends one in front of a letter, nor in front of an ideograph behind U+2013, as LB21a was before HH came out of BA. [CSS Text 4: line-break-property/requirement-1] -/
def cssRules (rules : List Rule) : List Rule :=
  let points (text : String) : Chars := (text.toList.map fun c => Chars.point c.toNat).foldr .or (.point 0)
  [⟨"ASCII", [.one (.point 0x24)], .no, [.one (points "([{")]⟩, ⟨"ASCII", [.one (points ")]}")], .no, [.one (points "$%+\\")]⟩,
    ⟨"ASCII", [.one (.point 0x2F)], .no, [.one (.and (.lineBreak .NU) (points "0123456789"))]⟩] ++
  rules.flatMap fun rule => match rule with
    | ⟨"LB20a", .one hyphen :: left, says, [.one letter]⟩ => [
        ⟨rule.name, .one (.and hyphen (.not (.point 0x2D))) :: left, says, [.one letter]⟩,
        ⟨rule.name, .one (.and hyphen (.point 0x2D)) :: left, says, [.one (.and letter (.not (points ("#&*<=>@^_`~" ++ "ABCDEFGHIJKLMNOPQRSTUVWXYZ" ++ "abcdefghijklmnopqrstuvwxyz"))))]⟩]
    | ⟨"LB21a", _ :: left, says, _⟩ => [rule, ⟨rule.name, .one (points "|–") :: left, says, [.one (.or (.lineBreak .AL) (.lineBreak .ID))]⟩]
    | ⟨"LB19a", left, says, right⟩ => [⟨rule.name, notFree left, says, notFree right⟩]
    -- The only wide suffix that Latin-1 has stays with a letter in every browser.
    | ⟨"LB24", [.one letter], says, [.one (.or (.lineBreak .PR) (.lineBreak .PO))]⟩ => [rule, ⟨rule.name, [.one letter], says, [.one (.point 0xB0)]⟩]
    | _ => [rule]
where
  /-- What is free by CSS can be divided from a quotation mark, too, unless this one opens or closes towards it. -/
  notFree : List Part → List Part
    | .one s :: parts => .one (.and s (.not (.lineBreak free))) :: parts
    | parts => .one (.not (.lineBreak free)) :: parts

/-- What decides between two typographic character units, `one` and `other` by the first character of each, or inside of one, where a line can only end in front of the color of an emoji behind what is none, as in every browser. `before` and `after` have the text on both sides as the rules see it. Where elements with other values of a
property meet, the text leaves open whose it is: a break that one side allows by `anywhere` or `break-all` is one, and then one that a side forbids by `keep-all` is none, as in two of three browsers each.

[CSS Text 4: line-break-details/requirement-2; line-break-property/requirement-2/1, 2; line-break-property/prose-7, prose-8, prose-12; white-space-phase-1/prose-6; word-break-property/prose-3/1, 2, 3; word-break-property/prose-6/1, 2, 3, prose-11, prose-12;
word-break-property/requirement-4, requirement-5; fallback-breaking/requirement-1; explains: line-break-property/requirement-2/3] -/
def cssDecision (rules : Rules) (one other : CssCharacter) (isInside : Bool) (before after : List Seen) : Decision :=
  let isOfOne (is : CssCharacter → Bool) := is one || is other
  let areBoth (is : CssCharacter → Bool) := is one && is other
  let isLoose := other.lineBreak == .loose
  if one.endsLine then ⟨"forced", .mandatory⟩
  else if one.isNextLine then ⟨"next line", .allowed⟩
  else if other.point == 0xA then ⟨"LB6", .no⟩
  else if isOfOne (·.lineBreak == .anywhere) && !isInside then ⟨"anywhere", .allowed⟩
  else if other.endsLine || other.isNextLine then ⟨"LB6", .no⟩
  else if other.isSpace then ⟨"LB7", .no⟩
  else if one.isSpace then ⟨"space", .allowed⟩
  else if isOfOne (·.isObject) then ⟨"object", .allowed⟩
  else match ({ rules with others := [] } : Rules).decision before after with
    | some own => own
    | none =>
      if isInside && !(db.lineBreak other.point == .EM && !db.isExtendedPictographic one.point) then ⟨"unit", .no⟩
      else if areBoth (·.isOfWords db) then ⟨"dictionary", .allowed⟩
      else if isOfOne (·.wordBreak == .keepAll) && !isOfOne (·.wordBreak == .breakAll) && areBoth (·.isLetter db) then ⟨"keep-all", .no⟩
      else if isLoose && ((before.find? (·.others.isSome)).bind (·.others)).any (·.lineBreak == .ID) && [0x2010, 0x2013].contains other.point then ⟨"hyphen", .allowed⟩
      else if isLoose && areBoth (db.lineBreak ·.point == .IN) then ⟨"inseparable", .allowed⟩
      else (rules.decision before after).getD ⟨"LB31", .allowed⟩

/-- The decisions behind the characters of a text. `one` is the unit in front, `before` the text in front of the place as the rules see it there, and `front` and `behind` the rest of the text as they see it on either side of a place. -/
def cssDecisionsFrom (rules : Rules) : (done : List Decision) → (one : CssCharacter) → (before front behind : List Seen) → (text : List (CssCharacter × Bool)) → List Decision
  | done, one, before, own :: front, behind, (c, isInside) :: text =>
    cssDecisionsFrom rules (cssDecision db rules one c isInside before behind :: done) (if isInside then one else c) (own :: before) front behind.tail text
  | done, _, _, _, _, _ => (⟨"LB3", .mandatory⟩ :: done).reverse

/-- For each character of a text whether it goes on with the typographic character unit in front of it, which is an extended grapheme cluster, but for two things in which every browser differs: a mark behind a space or an object begins
a unit of its own, and so does what stands behind a sign that a cluster begins with, as U+0600 in front of a number. [CSS Text 4: line-break-details/requirement-3/1, 2] -/
def insideUnits : (last : Option CssCharacter) → (text : List (CssCharacter × Bool)) → List (CssCharacter × Bool)
  | _, [] => []
  | last, (c, isInside) :: text =>
    let isByItself (last : CssCharacter) := last.isSpace || last.isObject || db.graphemeClusterBreak last.point == .Prepend
    (c, isInside && !last.any isByItself) :: insideUnits (some c) text

/-- What decides behind each character of a text that is divided into units, by some rules. -/
def cssDecisionsBy (rules : Rules) (text : List (CssCharacter × Bool)) : List Decision :=
  let letter := Segmentation.traits db rules.ignore.takenFor
  let seen (isBehind : Bool) := rules.seenAfter letter [] none (text.map fun (c, _) => (c.traits db isBehind, false))
  let front := seen false
  match text with
  | [] => []
  | (c, _) :: text => cssDecisionsFrom db rules [] c (front.take 1) front.tail (seen true).tail text

/-- What decides behind each character of an inline formatting context, whether a line can end there, has to, or can't. -/
def cssDecisions (text : List CssCharacter) : List Decision :=
  cssDecisionsBy db { db.lineRules with others := cssRules db.lineRules.others } (insideUnits db none (text.zip (insideClusters db [] [] (text.map (·.point)))))

/-- What is behind each character of an inline formatting context: whether a line can end there, has to, or can't. Behind the last one it has to. [CSS Text 4: line-break-property/requirement-1, requirement-3] -/
def cssLineBreaks (text : List CssCharacter) : List Break := (cssDecisions db text).map (·.says)

/-- Whether a dictionary would say something else than `cssLineBreaks`, which has none: two letters of Thai, Lao, Khmer or Burmese beside each other, between which a line can end here wherever they are.
[CSS Text 4: fallback-breaking/requirement-1; lexical-breaking/requirement-1/2] -/
def cssNeedsDictionary (text : List CssCharacter) : Bool := (cssDecisions db text).any (·.rule == "dictionary")

end

end Unicode.Segmentation
