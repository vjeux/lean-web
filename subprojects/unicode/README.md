# Unicode and text algorithms

The Unicode Standard as data and algorithms: the Character Database, normalization, bidirectional text, line breaking, segmentation and collation. JavaScript, Intl, fonts and layout use these definitions.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

## Use it from Lean

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `lake build Unicode`. Each block below is a whole file, and `-- …` has what a command prints.

`import Unicode.Text` has the characters and the forms of strings, `import Unicode.Casing.Text` their case too, `import Unicode.Collation.Text` their order, and `open Unicode` the names of all.

**A property of a character** is a function of a version. `reference` is the newest one, Unicode 18.0.0:

```lean
import Unicode.Text
open Unicode

#eval reference.generalCategory 'é'
-- Unicode.GeneralCategory.Ll
#eval Named.names (reference.generalCategory 'é')
-- ["Ll", "Lowercase_Letter"]
#eval reference.script 'я'
-- Unicode.Script.Cyrillic
#eval reference.isAlphabetic 'я'
-- true
#eval reference.numericValue '½'
-- some (1 : Rat)/2
#eval reference.lineBreak '猫'
-- Unicode.LineBreak.ID
#eval ofCodePoints (reference.uppercaseMapping 'ß')
-- "SS"
```

There is a function for each of the 106 properties, with the name that Unicode gives it, and it takes any code point, as `reference.generalCategory 0xD800`. `property? "Script"` finds a property by a name that a program reads, and `Named.ofLooseName? Script "latin"` a value.

**The four normal forms** of a string, and whether two strings are the same by them:

```lean
import Unicode.Text
open Unicode

#eval "café".length
-- 4
#eval ("café".normalize .nfd).length
-- 5
#eval ("café".normalize .nfd).normalize .nfc == "café"
-- true
#eval "ﬁn".normalize .nfkc
-- "fin"

-- "é" as one character, and as an "e" with an accent
#eval "\u00E9" == "e\u0301"
-- false
#eval "\u00E9".isEquivalentTo "e\u0301"
-- true
#eval "ﬁn".isEquivalentTo "fin"
-- false
#eval "ﬁn".isCompatibleWith "fin"
-- true
```

Every string has its forms, so nothing can fail here. A text with surrogates, which JavaScript has and Lean's `String` can't have, is a list of code points: `reference.normalize .nfd [0xD800, 0xE9]`.

**The case of a string,** and whether two strings are the same but for their case:

```lean
import Unicode.Casing.Text
open Unicode

#eval "Straße".uppercase
-- "STRASSE"
#eval "ΟΔΥΣΣΕΥΣ".lowercase
-- "οδυσσευς"

-- Turkish and Azerbaijani have an i with a dot and one without, and Lithuanian keeps the dot under an accent
#eval "ILIK".lowercase "tr"
-- "ılık"
#eval ("Ì".lowercase "lt").codePoints
-- [105, 775, 768]

#eval "Fuß".isCaselessMatch "FUSS"
-- true

-- Å as one character, and a small one with its ring apart
#eval ["\u00C5".isCaselessMatch "a\u030A", "\u00C5".isCaselessMatch "a\u030A" .canonical]
-- [false, true]
```

The four ways to match are the standard's (`CaselessMatching`), and `reference.titlecaseWords` gives title case to a text that is divided into words.

**The order of strings** for people, by Unicode's collation algorithm: letters first, then accents, then case, and punctuation not at all.

```lean
import Unicode.Collation.Text
open Unicode Collation

#eval ["zebra", "Émile", "co-op", "Zürich", "emil", "coop", "Coop"].mergeSort (·.collate · |>.isLE)
-- ["co-op", "coop", "Coop", "emil", "Émile", "zebra", "Zürich"]

-- the same letters, whatever their accents and case are
#eval "Élève".collate "eleve" { strength := 1 }
-- Ordering.eq

-- punctuation as characters like all others
#eval "co-op".collate "coop" { variables := .nonIgnorable }
-- Ordering.lt

#eval sortKey (ofDatabase reference) {} "Nil".codePoints
-- [9767, 9614, 9691, 0, 32, 32, 32, 0, 8, 2, 2]
```

This is the default order, which no language has exactly; the tailorings of CLDR for each of them come next.

**Another version of Unicode** is another argument. Those that are here answer side by side:

```lean
import Unicode.Text
open Unicode

#eval editions.map (·.version)
-- ["17.0.0", "18.0.0"]

-- the figure dash changed its class for line breaks
#eval editions.map (·.lineBreak '\u2012')
-- [Unicode.LineBreak.HH, Unicode.LineBreak.BA]
#eval "é".normalize .nfd v17_0_0 == "é".normalize .nfd
-- true
```

**In a proof of your own:** what is said of the forms holds for every string, not only for those that somebody tried, and Lean's kernel has checked the data of each version for it. Here a table of users is asked by names in NFC, and whoever types an equivalent name finds the same user:

```lean
import Unicode.Text
open Unicode

def find (users : List (String × Nat)) (name : String) : Option Nat := users.lookup (name.normalize .nfc)

theorem find_same (users : List (String × Nat)) {a b : String} (h : a.isEquivalentTo b = true) : find users a = find users b := by
  rw [find, find, (isEquivalentTo_iff reference_mem a b .nfc rfl).1 h]

-- And a form of a form is the same form.
example (s : String) : (s.normalize .nfkd).normalize .nfkd = s.normalize .nfkd := normalize_normalize reference_mem s .nfkd
```

The laws of case are of the same kind: a string matches its lower case, and what is folded once is folded.

```lean
import Unicode.Casing.Text
open Unicode

example (s : String) : s.isCaselessMatch s.lowercase = true := isCaselessMatch_lowercase reference_mem s
example (s : String) : s.casefold.casefold = s.casefold := casefold_casefold reference_mem s false
```

And the order of strings is one that a sort can use, by any table and any settings: whoever sorts by it can rely on that without looking at the data.

```lean
import Unicode.Collation.Text
open Unicode Collation

example (c : Collator) (a b d : List Nat) (h : c.le a b) (h' : c.le b d) : c.le a d := c.le_trans h h'
example (s : String) : s.collate (s.normalize .nfd) = .eq := collate_normalize reference_mem s .nfd {} rfl
```

**Domain names** with characters of any language, as the network has them and as people read them (UTS #46):

```lean
import Unicode.Idna.Idna2008
import Unicode.Idna.Laws
import Unicode.Text
open Unicode Idna

/-- A domain for the network, or what is wrong with it. -/
def forNetwork (domain : String) (flags : Flags := {}) : String := match toAscii reference flags (String.codePoints domain) with
  | .ok d => ofCodePoints d
  | .error errors => " ".intercalate (errors.map Error.name)

#eval forNetwork "Bücher.example"
-- "xn--bcher-kva.example"

-- the names of what is wrong are those of Unicode's own test file: an underscore, and a label of 70 letters
#eval forNetwork "a_b.example"
-- "U1"
#eval forNetwork "a_b.example" { useStd3AsciiRules := false }
-- "a_b.example"

#eval ofCodePoints (toUnicode reference {} (String.codePoints "xn--bcher-kva.example")).domain
-- "bücher.example"

-- IDNA2008 maps nothing, and has fewer characters
#eval match Idna2008.lookup reference (String.codePoints "☃.example") with
  | .ok d => ofCodePoints d
  | .error why => reprStr why
-- "Unicode.Idna.Idna2008.Refusal.character 9731"

-- What ToASCII gives is ASCII, whatever it was asked.
example {flags : Flags} {domain d : List Nat} (h : toAscii reference flags domain = .ok d) : d.all isAscii = true := toAscii_isAscii h
```

A browser takes a host with the flags of the URL Standard, `{ checkHyphens := false, useStd3AsciiRules := false, verifyDnsLength := false }`, so it asks for the joiners and the Bidi rule. The three that it turns off are what registries and DNS ask for besides, and they are on by default here.

**Scripts, widths, and Arabic marks** for whoever draws a text, which are about code points (UAX #24, #11 and #53). What these annexes leave open is an argument:

```lean
import Unicode.Rendering.ArabicMarks
import Unicode.Rendering.Scripts
import Unicode.Rendering.Widths
open Unicode

def points (s : String) : List Nat := s.toList.map Char.toNat

-- The closing bracket belongs to what the opening one belongs to.
#eval reference.scriptRuns (points "gamma (γ) is")
-- [(Unicode.Script.Latin, 7), (Unicode.Script.Greek, 1), (Unicode.Script.Latin, 4)]
#eval (points "aγ猫").map (reference.isWide · .eastAsian)
-- [false, true, true]
#eval (points "aγ猫").map (reference.isWide · .other)
-- [false, false, true]

-- A letter with a vowel and a shadda, in canonical order, and in the order in which they are put around it.
#eval reference.arabicMarkOrder [0x628, 0x64E, 0x651] == [0x628, 0x651, 0x64E]
-- true
```

**Identifiers** of programming languages (UAX #31): the default ones, and those of a language with sets of its own. Each normal form of an identifier is one, and its upper and lower case:

```lean
import Unicode.Syntax.Identifiers
open Unicode Unicode.Database

def points (s : String) : List Nat := s.toList.map Char.toNat

#eval ["été", "x1", "1x", "a-b"].map fun s => reference.isIdentifier (points s)
-- [true, true, false, false]
#eval isIdentifierWith reference.isXidStart reference.isXidContinue (· == 0x2D) (points "a-b")
-- true

example (text : List Nat) (h : reference.isIdentifier text = true) : reference.isIdentifier (reference.normalize .nfkc text) = true :=
  isIdentifier_normalize (by simp [editions, reference]) .nfkc h
```

**Emoji** in a text (UTS #51): what form a text has by the grammar, its parts for whoever has no glyph for all of it, and whether it is written in full:

```lean
import Unicode.Emoji.Sequences
import Unicode.Text
open Unicode

def points (s : String) : List Nat := s.toList.map Char.toNat

-- A family, a heart as text by default, the same with its selector, and a letter.
#eval ["👨\u200D👩\u200D👧", "❤", "❤\uFE0F", "a"].map fun s => reference.emojiForm? (points s)
-- [some (Unicode.EmojiForm.zwj), some (Unicode.EmojiForm.character), some (Unicode.EmojiForm.presentation), none]
#eval (reference.emojiElements? 5 (points "👨\u200D👩\u200D👧")).map (·.map (ofCodePoints ·.2))
-- some ["👨", "👩", "👧"]
#eval ["❤", "❤\uFE0F"].map fun s => reference.emojiQualification? (points s)
-- [some (Unicode.EmojiQualification.none), some (Unicode.EmojiQualification.full)]

-- Whether a flag is that of a region is asked of whoever knows the regions, as CLDR does.
#eval reference.isValidFlag (fun region => region == points "FR") (points "🇫🇷")
-- true
```

**Encoding forms** (chapter 3, §3.9 and §3.10): a text as code units of 8, 16 or 32 bits and back, with one U+FFFD for each maximal subpart of what is ill-formed, and as the bytes of an encoding scheme:

```lean
import Unicode.Encoding.Laws
open Unicode EncodingForm

#eval utf8.encode? [0xE9, 0x1F600]
-- some [195, 169, 240, 159, 152, 128]
#eval utf16.encode? [0xE9, 0x1F600]
-- some [233, 55357, 56832]

-- A letter, the beginning of a sequence of three bytes, and a letter.
#eval (utf8.decode? [0x61, 0xE2, 0x82, 0x62], utf8.decode [0x61, 0xE2, 0x82, 0x62])
-- (none, [97, 65533, 98])
#eval utf16.convert? utf8 [0xD83D, 0xDE00]
-- some [240, 159, 152, 128]
#eval (EncodingScheme.utf16.parse [0xFF, 0xFE, 0x61, 0x00]).1
-- [97]

-- A sequence is decoded to a text exactly when the text is encoded to it.
example {units text : List Nat} : utf8.decode? units = some text ↔ utf8.encode? text = some units := utf8.decodes_iff
```

**Lines** (UAX #14): where a line of a text can end or has to, with the rule that says so, and a text in lines with so much room each. Other ways to divide lines are a `Tailoring`, as Korean by its spaces alone:

```lean
import Unicode.Segmentation.Lines
open Unicode Unicode.Segmentation

def points (s : String) : List Nat := s.toList.map Char.toNat

#eval (lineBreaks reference (points "a b")).map fun own => own.map fun d => (d.says, d.rule)
-- [some (Unicode.Segmentation.Break.no, "LB2"),
--  some (Unicode.Segmentation.Break.no, "LB7"),
--  some (Unicode.Segmentation.Break.allowed, "LB18"),
--  some (Unicode.Segmentation.Break.mandatory, "LB3")]
#eval (({ db := reference, room := 10 } : Measure).lines (points "12.50% of (all) texts")).map (·.map Char.ofNat |> String.ofList)
-- ["12.50% of ", "(all) ", "texts"]
#eval ((linePieces reference (points "가나 다")).length, (linePieces reference (points "가나 다") koreanBySpaces).length)
-- (3, 2)
```

**Lines of a page** (CSS Text 4 §5 and §6): the same with `line-break` and `word-break`, which every character can have from another element, with its language:

```lean
import Unicode.Segmentation.CssLines
open Unicode Unicode.Segmentation

def element (s : String) (lineBreak : CssLineBreak) (wordBreak : CssWordBreak) : List CssCharacter :=
  s.toList.map fun c => { point := c.toNat, language := "ja", lineBreak, wordBreak }

#eval cssLineBreaks reference (element "一ぁ" .strict .normal) == [.no, .mandatory]
-- true
#eval cssLineBreaks reference (element "一" .loose .normal ++ element "ぁb" .loose .breakAll) == [.allowed, .allowed, .mandatory]
-- true
#eval cssNeedsDictionary reference (element "กาแฟดำ" .auto .normal)
-- true
```

**Texts in two directions** (UAX #9): the level of each character, and the order in which a line is seen from left to right. Markup stands in the text as `.first` and `.last`, as if formatting characters were there:

```lean
import Unicode.Bidi.Laws
open Unicode Unicode.Bidi

def pieces (s : String) : List Piece := piecesOf reference (s.toList.map Char.toNat)
def seen (protocol : Protocol) (text : List Piece) : String :=
  String.ofList ((linesOf reference protocol text).flatten.map fun c => Char.ofNat (if c.isMirrored then mirrored reference c.point else c.point))

#eval (levelsOf reference {} (pieces "a (אב) 12")).levels
-- [some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 2, some 2]
#eval seen {} (pieces "a (אב) 12") == "a (בא) 12"
-- true
#eval seen { base := .is .right } (pieces "a (אב) 12") == "12 (בא) a"
-- true

-- The same with the brackets in an element that goes to the left.
#eval seen {} (pieces "a " ++ [.first .rli] ++ pieces "(אב)" ++ [.last .rli] ++ pieces " 12") == "a (בא) 12"
-- true

-- L2 shows each character of a line once.
example (levels : List (Option Nat)) : (reorder levels).Perm ((levels.zipIdx.filter (·.1.isSome)).map (·.2)) := reorder_perm levels
```

**What isn't here yet:** the division of texts into words and sentences and the orders of single languages; [the plan](specs/061-unicode/plan.md) has their order. The data for them are here already, as `reference.wordBreak` and `reference.bidiClass`. The names of characters, such as LATIN SMALL LETTER E, are left out on purpose, because nothing in a browser reads them ([spec 061](specs/061-unicode/spec.md) FR18).

## What is in this folder

- [Spec 061](specs/061-unicode/spec.md) says what it has to do, and which tests hold it to that.
- Its [plan](specs/061-unicode/plan.md) says in which order, and what is done.
- `lean/Unicode/` is its library, `Unicode`. It imports nothing but Lean's own library. The Character Database, encoding forms, normalization, case, collation, domain names, identifiers, emoji, and what of scripts, widths and Arabic marks drawing needs are there, in versions 17.0.0 and 18.0.0; the other algorithms come next.
- `crates/unicode-tables` generates the database's tables from the files that Unicode publishes, and `crates/unicode-tests` has the suites, which read them once more.
- `tests/` has what the suites are expected to do, and in `tests/examples-as-first-written/` the statements of `Unicode.EncodingTest`, `ConformanceTest`, `EmojiTest`, `BreaksTest` and `OrientationTest` as they were before any program ran on them, with how the first run went ([spec 006](../../specs/006-milestones-and-lanes/spec.md) DEC-27). The annexes are cited by the numbers of their sections and definitions, and none of their words are here ([spec 003](../../specs/003-repository-and-tooling/spec.md) FR14).

## Checking

To check it alone, from the root of the repository:

```
cargo xtask conformance unicode/database
cargo xtask conformance unicode/normalization
cargo xtask conformance unicode/casing
cargo xtask conformance unicode/collation
cargo xtask conformance unicode/idna
cargo xtask conformance unicode/emoji
cargo xtask conformance unicode/emoji-codes
cargo xtask conformance unicode/forms
cargo xtask conformance unicode/clusters
cargo xtask conformance unicode/breaks
cargo xtask conformance unicode/bidi
cargo xtask conformance unicode/unicode-examples
cargo xtask full-check --cycle --sub-project unicode
```
