import Fonts.Layout.Profile

/-!
# What HarfBuzz does beside OpenType

The choices of HarfBuzz 15.2.0, which shapes the text of Chromium, Firefox and WebKit, in the standard's words; `docs/disagreements.md` has what somebody asked and what came. The first 77 were found by running the program. What the
parts of a fraction get (`hasFractions`) is from its source, and of the others that came later nothing records how they were found: `spec-data/harfbuzz/` has its notice, with what is known of each.
-/

namespace Fonts.Layout.HarfBuzz

/-- Numbers in the place of canonical combining classes, by which marks come in the order that fonts are made for. It was asked for each two of the 55 classes of Unicode 18, and for each mark with each class.

- Hebrew: the points in the order `shin dot`, `sin dot`, `dagesh`, `rafe`, `holam`, the points below from `hiriq` on, `patah`, `qamats`, and the others.
- Arabic: `shadda` before the vowel signs.
- Tibetan: signs below before those above, and U+0F39 before all of them.
- Telugu, Thai and Lao: the marks of these classes before all others. -/
def markOrder : MarkOrder where
  classes := [(84, 4), (91, 5), (103, 3), (10, 22), (11, 15), (12, 16), (13, 17), (14, 23), (15, 18), (16, 19), (17, 20), (18, 21), (19, 14), (20, 24), (21, 12), (22, 25), (23, 13), (24, 10), (25, 11),
    (27, 28), (28, 29), (29, 30), (30, 31), (31, 32), (32, 33), (33, 27), (130, 132), (132, 131)]
  last := [0x1A60, 0x0FC6]
  own := [(0x0F39, 127)]
  hasArabicOrder := true
  -- the list as it was before Unicode 18
  arabicList db c := db.isModifierCombiningMark c && ![0x10EF4, 0x10EF6, 0x10EF9].contains c

/-- What characters with a canonical mapping are asked of the font as, by the model. It was asked for all 1,046 of them in each of 19 scripts. -/
def compositions : String → Composition
  | "hangul" => .kept
  | "indic" | "khmer" | "universal" | "sinhala" | "tibetan" | "buginese" | "javanese" => .signsInParts
  | "myanmar" => .throughParts
  | _ => .preferred

/-- The characters that Unicode excludes from composition and that are made all the same: the Hebrew ones with a point, in Hebrew, and Bengali `yya` in the Indic scripts. -/
def excluded : String → Nat → Bool
  | "hebrew", c => 0xFB1D ≤ c && c ≤ 0xFB4E
  | "indic", c => c = 0x09DF
  | _, _ => false

end HarfBuzz

/-- What a cluster of a script is, and which characters have another class there than on their page. These were found by asking HarfBuzz for all sequences of up to five characters, one of each class.

- **Khmer:** any number of subscripts, and one more behind the vowels; a register shifter or a Robat behind the base and behind each subscript; one vowel of each of the four types, in this order;
  signs above the base between them, as many as there are; and `U+17D3`, `U+17DD` and the signs behind the base at the end. A space is no base, and neither are `U+17B4` and `U+17B5`.
- **Myanmar:** a variation selector behind vowels before the base; tones and what goes with them in any order; and the digit 0 is like the others. -/
def HarfBuzz.clusters : String → List (String × Fonts.Script.Pattern)
  | "khmer" =>
    let signs := "((J)* AbvS)* "
    [("syllable", Fonts.Script.pattern ("< <Cons | IndV> [[J] <RegShift | Robat>] | Number > [<RegShift | Robat>] (COENG <Cons | IndV> [[J] <RegShift | Robat>])* < COENG | " ++ signs ++
      "< [PreV] " ++ signs ++ "[BlwV] " ++ signs ++ "[[J] <AbvV>] " ++ signs ++ "[PstV] | PreAbvV " ++ signs ++ "[PstV] | PrePstV > " ++ signs ++ "[COENG <Cons | IndV>] (PstS)* >"))]
  | "universal" =>
    let signs := "(CMAbv)* (CMBlw)* "
    -- behind the vowel signs, and right behind a virama that is seen
    let modifiers := "(VMPre)* (VMAbv)* (VMBlw)* (VMPst)* "
    let finals := "(FAbv)* (FBlw)* (FPst)* (FM)* "
    let medials := "[MPre] [MAbv] [MBlw] [MPst] "
    let vowels := "(VPre)* (VAbv)* (VBlw)* (VPst)* "
    -- the sign of Tai Tham that joins a letter to what is before it does so behind vowels, too, and that letter is a final one; or it ends a cluster
    let more := signs ++ "(< < H | IS | SK > B | SUB > " ++ signs ++ ")* < " ++ medials ++ "< < " ++ vowels ++ "| H > " ++ modifiers ++ "(SK B)* < " ++ finals ++ "| SK > | IS > | RK > "
    let own (kind text : String) : String × Fonts.Script.Pattern := (kind, (Fonts.Script.pattern text).followedBy "VS")
    [own "standard" ("[< R | CS >] B " ++ more), own "number joiner" "N (HN N)* HN", own "numeral" "N (HN N)*", own "joiner" "[R] Circle HN (N HN)* [N]",
     -- all other characters carry signs like a letter does, also a bracket around hieroglyphs, but are no part of a word
     own "symbol" ("< [< R | CS >] GB | IND | S | SB > " ++ more), own "hieroglyphs" "(SB)* G (HR)* (HM)* (SE)* (J (SB)* G (HR)* (HM)* (SE)*)* [J]", own "other" "< O | WJ | J | SB | SE | HM | HR >"]
  | "myanmar" => [("simple", Fonts.Script.pattern "J"), ("complex", Fonts.Script.pattern "[KL As H] <C | IV | D | GB> [VS] (H <C | IV> [VS])* < H | (As)* [MY [As]] [MR] [<MW [As] | [MW] MH [As]>] (VPre [VS])* (VAbv)* \
      (VBlw)* (A)* [DB [As]] (VPst [MH] (As)* (VAbv)* (A)* [DB [As]])* (<V | PT (A)* [DB] [As]>)* [J] >")]
  | "indic" =>
    let joiner := "<ZWNJ | ZWJ>"
    let marks := "[ZWJ] [N [N]] "
    let half := "[" ++ joiner ++ "] H [ZWJ [N]] "
    let last := "[[" ++ joiner ++ "] SM [SM] [ZWNJ]] (<VD | A>)* "
    let letters := "(C " ++ marks ++ half ++ ")* C " ++ marks
    let more := "(" ++ half ++ letters ++ ")* [CM] < " ++ half ++ "| H ZWNJ | ((" ++ joiner ++ ")* <M | SM MPst> [N] [H])* > " ++ last
    [("consonant", Fonts.Script.pattern ("[Repha | CS] " ++ letters ++ more)),
     ("vowel", Fonts.Script.pattern ("[Repha | Ra H] V [N [N]] <ZWJ | " ++ more ++ ">")),
     ("standalone", Fonts.Script.pattern ("[Repha | CS | Ra H] NBSP [N [N]] " ++ more)),
     ("symbol", Fonts.Script.pattern ("Symbol [N] " ++ last)),
     ("sign", Fonts.Script.pattern ("< Repha Circle | Circle [Ra H] > [N [N]] " ++ more))]
  | _ => []
def HarfBuzz.classes : String → NamedClasses
  | "khmer" => [("J", [(0x200C, 0x200D)]), ("PstS", [(0x17D3, 0x17D3), (0x17DD, 0x17DD)]), ("Number", [(0x00A0, 0x00A0), (0x25CC, 0x25CC)]), ("Other", [(0x0020, 0x0020), (0x17B4, 0x17B5)]),
    ("PreAbvV", [(0x17BE, 0x17BE)]), ("PrePstV", [(0x17BF, 0x17C0), (0x17C4, 0x17C5)])]
  | "indic" => [("V", [(0x25CC, 0x25CC)]),
    ("NBSP", [(0x0966, 0x096F), (0x0980, 0x0980), (0x09E6, 0x09EF), (0x09FC, 0x09FC), (0x0A66, 0x0A6F), (0x0AE6, 0x0AEF), (0x0B66, 0x0B6F), (0x0BE6, 0x0BEF), (0x0C66, 0x0C6F), (0x0C80, 0x0C80), (0x0CE6, 0x0CEF),
      (0x0D04, 0x0D04), (0x0D66, 0x0D6F), (0x1CFA, 0x1CFA), (0x2010, 0x2015), (0x2022, 0x2022)]),
    ("SM", [(0x0953, 0x0954)]), ("N", [(0x0AFB, 0x0AFB), (0x0B55, 0x0B55)]), ("M", [(0x0A40, 0x0A40), (0x0A51, 0x0A51)]), ("MPst", [(0x0A40, 0x0A40)]), ("CM", [(0x0A75, 0x0A75)]),
    ("Symbol", [(0x093D, 0x093D), (0x09BD, 0x09BD), (0x0ABD, 0x0ABD), (0x0B3D, 0x0B3D), (0x0C3D, 0x0C3D), (0x0CBD, 0x0CBD), (0x0D3D, 0x0D3D), (0xA8F2, 0xA8F7), (0x1CE9, 0x1CEC), (0x1CEE, 0x1CF1)])]
  | "universal" => [("IND", [(0x0E4C, 0x0E4C), (0x0ECE, 0x0ECE), (0x2015, 0x2015), (0x2022, 0x2022), (0x25FB, 0x25FE), (0x0EBC, 0x0EBC), (0x0E31, 0x0E31), (0x0E34, 0x0E3A), (0x0E47, 0x0E4B), (0x0E4D, 0x0E4E),
      (0x0EB1, 0x0EB1), (0x0EB4, 0x0EBB), (0x0EC8, 0x0ECD), (0x0E01, 0x0E2E), (0x0E30, 0x0E30), (0x0E32, 0x0E33), (0x0E40, 0x0E45), (0x0E50, 0x0E59), (0x0E81, 0x0EB0), (0x0EB2, 0x0EB3), (0x0EBD, 0x0EC4),
      (0x0ED0, 0x0ED9), (0x0EDC, 0x0EDF), (0x0620, 0x0620), (0x0622, 0x063F), (0x0641, 0x064A), (0x066E, 0x066F), (0x0671, 0x06D5), (0x06EE, 0x06EF), (0x06FA, 0x06FC), (0x06FF, 0x06FF), (0x0710, 0x0710),
      (0x0712, 0x072F), (0x074D, 0x077F), (0x0800, 0x0815), (0x0860, 0x08C8), (0x10EC2, 0x10EC7), (0x10ED9, 0x10EEE)]),
    ("IS", [(0x1039, 0x1039), (0x17D2, 0x17D2), (0x1BAB, 0x1BAB), (0xAAF6, 0xAAF6), (0x10A3F, 0x10A3F), (0x11133, 0x11133), (0x113D0, 0x113D0), (0x1193E, 0x1193E), (0x11A47, 0x11A47),
      (0x11A99, 0x11A99), (0x11D45, 0x11D45), (0x11D97, 0x11D97), (0x11F42, 0x11F42)]),
    -- a virama that is a vowel sign, too, and digits above and below the line that stand alone or behind a letter
    ("SK", [(0x1A60, 0x1A60)]), ("H", [(0x0DCA, 0x0DCA)]), ("VPst", [(0x0DCA, 0x0DCA)]), ("MPre", [(0x1171E, 0x1171E)]), ("VMAbv", [(0x11302, 0x11303), (0x114C1, 0x114C1)]),
    ("O", [(0x00B2, 0x00B3), (0x2074, 0x2074), (0x2082, 0x2084)]), ("FM", [(0x00B2, 0x00B3), (0x2074, 0x2074), (0x2082, 0x2084)])]
  | "myanmar" => [("KL", [(0x1004, 0x1004), (0x101B, 0x101B), (0x105A, 0x105A)]), ("C", [(0x1004, 0x1004), (0x101B, 0x101B), (0x105A, 0x105A)]), ("D", [(0x1040, 0x1040)])]
  | _ => []

def HarfBuzz.circle : String → List String
  | "indic" => ["Circle", "NBSP"]
  | "universal" => ["Circle", "B"]
  | _ => []

/-- What HarfBuzz does otherwise than the pages of the Indic scripts, found with fonts that have some basic forms (`docs/disagreements.md`). -/
def HarfBuzz.indic (script : String) (own : Fonts.Script.Indic.Indic) : Fonts.Script.Indic.Indic :=
  { own with
    joinersBeforeSigns := true, isLastVowelFirst := true, isNuktaWithNext := true, passesJoiners := true, stopsAtPrebase := true, hasRephOnHalf := false, hasJoinerBeforeVirama := script = "knda"
    rephNeedsLetter := true, rephStopsAtVirama := true, rephBeforeSigns := true, initNeedsFront := true
    asksBothOrders := true, hasInit := true, keepsLastVirama := script = "knda"
    -- the same for all nine scripts
    basic? := some ["nukt", "akhn", "rphf", "rkrf", "pref", "blwf", "abvf", "half", "pstf", "vatu", "cjct"]
    rephBy := if script = "telu" then .viramaAndJoiner else if script = "mlym" then .character else .virama
    movedReph? := if script = "guru" || script = "gujr" then some .AfterPostscript else none
    moved := match script with
      | "deva" => [([(0x093A, 0x093B), (0x094F, 0x094F), (0x0955, 0x0957), (0xA8FF, 0xA8FF)], some .AfterSubscript)]
      | "beng" => [([(0x0981, 0x0981)], none)]
      | "guru" => [([(0x0A47, 0x0A48), (0x0A4B, 0x0A4C)], some .AfterPostscript), ([(0x0A01, 0x0A02), (0x0A70, 0x0A71)], none)]
      | "telu" => [([(0x0C62, 0x0C63)], some .BeforeSubscript)]
      | "mlym" => [([(0x0D3B, 0x0D3C)], some .AfterSubscript), ([(0x0D44, 0x0D44), (0x0D62, 0x0D63)], some .AfterPostscript)]
      | _ => [] }

/-- Letters with a mark that Indic scripts keep as they are, also for a font that has only their parts. -/
def HarfBuzz.whole : String → List Nat
  | "indic" => [0x0931, 0x09DC, 0x09DD, 0x0B94]
  | _ => []

/-! ## Its stages

Each was found with fonts that have one lookup for each of 90 features: the order in which the program applies them, with the lookups in the one order and in the other, tells which features it applies
together; and with rules over `U+200C`, `U+200D` and over the end of a syllable, how each of them goes over a text. -/

/-- Features that come before all others, together: those for the direction of a line, for fractions, and one form by chance. -/
def HarfBuzz.leading : List String := ["ltra", "ltrm", "rtla", "rtlm", "frac", "numr", "dnom", "rand"]
/-- Features that are on in every script, and those that are on only in horizontal text. In a vertical one `vert` is in their place. -/
def HarfBuzz.always (isVertical : Bool) : List String := if isVertical then ["rlig", "vert"] else ["rlig", "calt", "clig", "curs", "liga", "rclt"]

open Fonts.Script (Stage each) in
/-- The stages of a model. Vertical text in Arabic letters has those of other scripts, for its letters have no forms there. -/
def HarfBuzz.stages (isVertical hasRclt : Bool) : String → List Stage
  | "arabic" => if isVertical then [together] else forms ++ each ["rlig"] ++ contextual ++ [.rest ["clig", "curs", "liga", "mset"]]
  | "syriac" => if isVertical then [together] else [.apply (leading ++ ["stch"]), .order, .apply ["locl", "ccmp"]] ++ joined ++ contextual ++ [.rest ["clig", "curs", "liga", "mset", "rlig"]]
  | "hangul" => [.rest (leading ++ ["locl", "ccmp", "ljmo", "vjmo", "tjmo"] ++ always isVertical)]
  | "khmer" => [.apply leading, .order, .apply ["locl", "ccmp", "pref", "blwf", "abvf", "pstf", "cfar"], .rest (["pres", "abvs", "blws", "psts", "clig"] ++ (always isVertical).filter (· ≠ "liga"))]
  | "myanmar" => [.apply leading, .apply ["locl", "ccmp"], .order] ++ each ["rphf", "pref", "blwf", "pstf"] ++ [.rest (["pres", "abvs", "blws", "psts"] ++ always isVertical)]
  | "indic" => [.apply leading, .apply ["locl", "ccmp"], .order] ++ each ["nukt", "akhn", "rphf", "rkrf", "pref", "blwf", "abvf", "half", "pstf", "vatu", "cjct"] ++
    [.order, .rest (["init", "pres", "abvs", "blws", "psts", "haln"] ++ (always isVertical).filter (· ≠ "liga"))]
  | "universal" => [.apply leading, .apply ["locl", "ccmp", "nukt", "akhn"], .apply ["rphf"], .apply ["pref"], .apply ["rkrf", "abvf", "blwf", "half", "pstf", "vatu", "cjct"], .order, .order,
    .apply ["isol", "init", "medi", "fina"], .rest (["pres", "abvs", "blws", "psts", "haln"] ++ always isVertical)]
  | _ => [together]
where
  together : Stage := .rest (leading ++ ["locl", "ccmp"] ++ always isVertical)
  joined : List Stage := each ["isol", "fina", "fin2", "fin3", "medi", "med2", "init"]
  /-- `calt` before the ligatures in a font that has no `rclt`, and else with both of them and those. -/
  contextual : List Stage := if hasRclt then [] else each ["calt"]
  forms : List Stage := [.apply (leading ++ ["stch"]), .order, .apply ["locl", "ccmp"]] ++ joined

/-- The direction that a text has when its line goes in another one. It was asked for each script in each of the four:

- A line that goes against its script is laid out in the direction of that and turned, and one that goes up is laid out as one that goes down. Old Italic, Old Hungarian, Runes and Tifinagh go both ways.
- A text of a script that goes to the left keeps the direction to the right when it has digits, or nothing that goes to one of the sides, and no letter that goes to the right. -/
def HarfBuzz.turnedInto? (db : Unicode.Database) (script : String) (text : List Nat) (line : Direction) : Option Direction :=
  let own := script.toLower
  let hasLetter := text.any fun c => match db.generalCategory c with | .Lu | .Ll | .Lt | .Lo | .Lm => true | _ => false
  let hasDigit := text.any (db.generalCategory · = .Nd)
  match line with
  | .bottomToTop => some .topToBottom
  | .topToBottom => none
  | .leftToRight => if toLeft.contains own && !(hasDigit && !hasLetter) then some .rightToLeft else none
  | .rightToLeft => if toLeft.contains own || ["hung", "ital", "runr", "tfng"].contains own then none else some .leftToRight
where
  toLeft : List String := ["adlm", "arab", "avst", "chrs", "cprt", "elym", "gara", "rohg", "hatr", "hebr", "armi", "phli", "prti", "khar", "lydi", "mand", "mani", "mend", "merc", "mero", "nbat", "nkoo",
    "narb", "sogo", "sarb", "orkh", "ougr", "palm", "phnx", "phlp", "samr", "sidt", "sogd", "syrc", "thaa", "yezi"]

/-- Which clusters of the Universal engine are part of a word. The letters of the scripts in the list have their forms by Unicode's types instead. -/
def HarfBuzz.joins? (script : String) : Option (String → Bool) :=
  if ["adlm", "chrs", "gara", "mand", "mani", "mong", "nkoo", "ougr", "phag", "phlp", "rohg", "sogd"].contains script then none
  else some fun kind => ["", "standard", "joiner", "number joiner", "numeral"].contains kind

/-- How a feature goes over a text: whether it passes over `U+200D` in a sequence and over `U+200C` around one, and whether it sees only one syllable. Those that nothing is said of pass over both and see the
whole text. -/
def HarfBuzz.manner (model tag : String) : Manner :=
  let early := ["locl", "ccmp"].contains tag
  let presentation := ["pres", "abvs", "blws", "psts", "haln"].contains tag
  let free : Manner := { passesJoiner := true, passesNonJoiner := true }
  match model with
  | "arabic" | "syriac" => if joining.contains tag || early || ["rlig", "calt", "clig", "liga", "mset"].contains tag then { passesNonJoiner := true } else free
  | "khmer" =>
    if early then { passesJoiner := true, isInside := true } else if ["pref", "blwf", "abvf", "pstf", "cfar"].contains tag then { isInside := true } else if presentation then {} else free
  | "indic" =>
    if early then { passesJoiner := true, isInside := true } else if presentation || tag = "init" || basic.contains tag then { isInside := true } else free
  | "myanmar" => if early || ["rphf", "pref", "blwf", "pstf"].contains tag then { isInside := true } else if presentation then { passesNonJoiner := true } else free
  | "universal" =>
    if early || tag = "nukt" then { passesJoiner := true, isInside := true }
    else if basic.contains tag then { isInside := true }
    else if presentation then { passesNonJoiner := true }
    else free
  | "hangul" => if ["ljmo", "vjmo", "tjmo"].contains tag then {} else free
  | _ => free
where
  joining : List String := ["isol", "fina", "fin2", "fin3", "medi", "med2", "init"]
  basic : List String := ["nukt", "akhn", "rphf", "rkrf", "pref", "blwf", "abvf", "half", "pstf", "vatu", "cjct"]

/-- Which characters its lookups pass over: those with Default_Ignorable_Code_Point, but Mongolian's variation selectors and the tags only in `GPOS`, and the fillers of Hangul and the controls of shorthand
not at all. It was asked for each of the 4,174 characters. -/
def HarfBuzz.veil (db : Unicode.Database) (c : Nat) : Veil :=
  if c = 0x200C then .nonJoiner
  else if c = 0x200D then .joiner
  else if !db.isDefaultIgnorableCodePoint c || [0x115F, 0x1160, 0x3164, 0xFFA0].contains c || (0x1BCA0 ≤ c && c ≤ 0x1BCA3) then .seen
  else if (0x180B ≤ c && c ≤ 0x180D) || c = 0x180F || (0xE0020 ≤ c && c ≤ 0xE007F) then .hiddenInPositions
  else .hidden

/-- Which features are on when nobody asks: some in every text, and those of a model. Four of them are the program's own name. It was asked for each of the 130 registered features in fonts that have only one,
for 13 scripts and three directions. No feature turns off another one, so a user can have any of them together. Vertical text has `vert` and none of those that are for horizontal lines, and those of a model
are on in it, too, but for the forms of letters that join. -/
def HarfBuzz.isDefault (model : String) (o : Occasion) (tag : String) : Bool :=
  always_.contains tag || own.contains tag ||
    if o.isVertical then tag = "vert"
    else if ["ltra", "ltrm"].contains tag then !o.isRightToLeft
    else if ["rtla", "rtlm"].contains tag then o.isRightToLeft
    else ["calt", "clig", "curs", "dist", "kern", "rclt"].contains tag || tag = "liga" && !["khmer", "indic"].contains model
where
  always_ : List String := ["abvm", "blwm", "ccmp", "locl", "mark", "mkmk", "rand", "rlig", "rvrn", "Harf", "HARF", "Buzz", "BUZZ"]
  presentation : List String := ["pres", "abvs", "blws", "psts"]
  own : List String := match model with
    | "arabic" | "syriac" => if o.isVertical then [] else ["stch", "mset"]
    | "khmer" => "clig" :: presentation
    | "indic" => ["nukt", "akhn", "rkrf", "vatu", "cjct", "haln"] ++ presentation
    | "myanmar" => ["rphf", "pref", "blwf", "pstf"] ++ presentation
    | "universal" => ["nukt", "akhn", "rphf", "pref", "rkrf", "abvf", "blwf", "half", "pstf", "vatu", "cjct", "haln"] ++ presentation
    | _ => []
/-- What somebody asks of features, one request after the other, each for the whole text or for a part of it: what counts for the whole text, and what for its parts. Where the last request for a feature is for the whole text, its parts
don't count. Else all of them do, also those from before one for the whole text. A value has as many bits as the largest one since the last request for the whole text, and eight at most. -/
def HarfBuzz.asked (all : List (String × Nat × Option (Nat × Nat))) : List (String × Nat) × List (Nat × Nat × String × Nat) :=
  let own (tag : String) := all.filter (·.1 = tag)
  let most (tag : String) : Nat := (own tag).foldl (fun most (_, value, part?) => if part?.isNone then value else max most value) 1
  let cut (tag : String) (value : Nat) : Nat := value % 2 ^ min 8 (if most tag = 0 then 0 else (most tag).log2 + 1)
  let whole := (all.map (·.1)).eraseDups.filterMap fun tag => ((own tag).filterMap fun (_, value, part?) => if part?.isNone then some value else none).getLast?.map fun value => (tag, cut tag value)
  let parts := all.filterMap fun (tag, value, part?) => if (own tag).getLast?.any (·.2.2.isNone) then none else part?.map fun (first, stop) => (first, stop, tag, cut tag value)
  (whole, parts)

/-- Which settings of Apple's registry the tags of OpenType stand for: the type, the setting for on, and the one for off. The program was asked with each of OpenType's registered tags, on and off, in fonts whose `morx` has one rule for each of the 46 settings of a type, for 46 types: 79 tags have a setting. -/
def HarfBuzz.meanings : List Apple.Meaning :=
  ([("afrc", 11, 1, 0), ("c2pc", 38, 2, 0), ("c2sc", 38, 1, 0), ("calt", 36, 0, 1), ("case", 33, 0, 1), ("clig", 1, 18, 19), ("cpsp", 33, 2, 3), ("cswh", 36, 4, 5), ("dlig", 1, 4, 5), ("expt", 20, 10, 16),
    ("frac", 11, 2, 0), ("fwid", 22, 1, 7), ("halt", 22, 6, 7), ("hist", 40, 0, 1), ("hkna", 34, 0, 1), ("hlig", 1, 20, 21), ("hngl", 23, 1, 0), ("hojo", 20, 12, 16), ("hwid", 22, 2, 7), ("ital", 32, 2, 3),
    ("jp04", 20, 11, 16), ("jp78", 20, 2, 16), ("jp83", 20, 3, 16), ("jp90", 20, 4, 16), ("liga", 1, 2, 3), ("lnum", 21, 1, 2), ("mgrk", 15, 10, 11), ("nlck", 20, 13, 16), ("onum", 21, 0, 2), ("ordn", 10, 3, 0),
    ("palt", 22, 5, 7), ("pcap", 37, 2, 0), ("pkna", 22, 0, 7), ("pnum", 6, 1, 4), ("pwid", 22, 0, 7), ("qwid", 22, 4, 7), ("rlig", 1, 0, 1), ("ruby", 28, 2, 3), ("sinf", 10, 4, 0), ("smcp", 37, 1, 0),
    ("smpl", 20, 1, 16), ("subs", 10, 2, 0), ("sups", 10, 1, 0), ("swsh", 36, 2, 3), ("titl", 19, 4, 0), ("tnam", 20, 14, 16), ("tnum", 6, 0, 4), ("trad", 20, 0, 16), ("twid", 22, 3, 7), ("unic", 3, 14, 15),
    ("valt", 22, 5, 7), ("vert", 4, 0, 1), ("vhal", 22, 6, 7), ("vkna", 34, 2, 3), ("vpal", 22, 5, 7), ("vrt2", 4, 0, 1), ("vrtr", 4, 2, 3), ("zero", 14, 4, 5)].map fun (tag, type, on, off) => { tag, type, on, off }) ++
  Apple.stylisticSets

/-- What HarfBuzz does with Apple's tables. -/
def HarfBuzz.apple : Apple.Manner where
  morph := { putsZero := true, changesLastAtEnd := true, needsNextForLigature := true, hasOneLigature := true, mostComponents := 64, marksFirst := true, forgetsMoved := true, lacksFormat10 := true, ignoresCoverage := true,
             mostRearranged? := some 64, skipsIdle := true, givesClassOn := true, staysDeleted := true, hasInsertionTable := true, staysBeforeInserted := true }
  kern := { isSplit := true, isUpwards := true, addsAll := true, replacesAcross := true, keepsStack := true, clearsWhenFull := true, skipsIdle := true, needsClasses := true, lacksFormat10 := true, addsOrigins := true, halvesOffsets := true, chainsAll := true, putsAtOnce := true, pushesEnd := true, pairsFirstMark := true, countsFromSubtable := true, skipsBackwardPairs := true, lacksTuples := true, hasOriginForNone := true, ignoresCoverage := true, lacksOutlines := true, mostApart? := some 32767 }
  meanings := HarfBuzz.meanings
  hasAlternatives := true
  readsLooseTags := true
  prefersGsubInColumns := true
  tracksModernFonts := true
  tracksGraphemes := true
  holdsTracks := true
  hidesChanged := true
  isSimpleBesideGpos := true
  cancelsWidths := true
  keepsWidthsForMachines := true

/-- HarfBuzz 15.2.0. -/
def Profile.harfBuzz : Profile where
  staging? model isVertical there := some { stages := HarfBuzz.stages isVertical (there.contains "rclt") model, manner := fun tag => { HarfBuzz.manner model tag with keepsComponents := true, deletes := true, countsLetters := true, lacksReverseInside := true } }
  positioningManner tag := { passesJoiner := !["mark", "mkmk"].contains tag, keepsComponents := true, passesParts := true, seesBases := true, needsMarks := true }
  sharesBits := true
  hidesLate := true
  veils := HarfBuzz.veil
  hasAllKhmerForms := true
  isLastKhmerFirst := true
  cutsAtJoints := true
  attachesAtOnce := true
  joinsBackwards := true
  forgivesSets := true
  mostChain? := some 64
  hasVerticalForms := true
  hasOneRo := true
  hasOldRules := true
  olderTags := [("orya", "orya")]
  usersDecide := true
  fixed := [("indic", "liga"), ("khmer", "liga"), ("khmer", "clig")]
  offForJamo := ["calt"]
  hasSingleJamo := true
  hasPresentationForms := true
  -- found by asking for each of the 480 of them; and Lam, Lam and Heh are one glyph in fonts that have U+F201
  presentationLigatures := [
    0xFC08, 0xFC0E, 0xFC12, 0xFC32, 0xFC3F, 0xFC40, 0xFC41, 0xFC42, 0xFC43, 0xFC44, 0xFC4E, 0xFC5E, 0xFC60, 0xFC61, 0xFC62, 0xFC6A, 0xFC6D, 0xFC6F, 0xFC70, 0xFC73, 0xFC75, 0xFC86, 0xFC8F, 0xFC91, 0xFC94,
    0xFC9C, 0xFC9D, 0xFC9E, 0xFC9F, 0xFCA1, 0xFCA2, 0xFCA3, 0xFCA4, 0xFCA8, 0xFCAA, 0xFCAC, 0xFCB0, 0xFCC9, 0xFCCA, 0xFCCB, 0xFCCC, 0xFCCD, 0xFCCE, 0xFCCF, 0xFCD0, 0xFCD1, 0xFCD2, 0xFCD3, 0xFCD5, 0xFCDA,
    0xFCDB, 0xFCDC, 0xFCDD, 0xFD30, 0xFD88, 0xFEF5, 0xFEF6, 0xFEF7, 0xFEF8, 0xFEF9, 0xFEFA, 0xFEFB, 0xFEFC]
  ownLigatures := [(0xF201, [0x0644, 0x0644, 0x0647])]
  usesKern := ["standard", "arabic", "syriac", "hebrew", "thaana", "hangul"].contains
  apple := HarfBuzz.apple
  amPasses := [(0x0E31, 0x0E31), (0x0E34, 0x0E37), (0x0E3B, 0x0E3B), (0x0E47, 0x0E4E), (0x0EB1, 0x0EB1), (0x0EB4, 0x0EB7), (0x0EBB, 0x0EBB), (0x0EC7, 0x0ECE)]
  joining script := { joinersHaveForms := true, hasIsolated := false, follows := fun c => script = "mong" && (0x180B ≤ c && c ≤ 0x180D || c = 0x180F) }
  splitsAllAm := true
  firstWithAllTypes := true
  looksUpEverywhere := ["vert"]
  mirrorOf? db c := (db.bidiMirroringGlyph c).bind (·.head?)
  default? := some HarfBuzz.isDefault
  hasCharactersFirst := false
  joins? := HarfBuzz.joins?
  circlePeriod? := some 15
  replacesSpaces := true
  turnedInto? := HarfBuzz.turnedInto?
  mirrors := Direction.isReversed
  joinsUnlessMarked := (· = "hebrew")
  hidesIdleJoiners := true
  hasFractions := true
  hasVerticalOrigins := true
  marksGoBack := true
  isMark db c := db.generalCategory c = .Mn && !db.isDefaultIgnorableCodePoint c
  hasHangulTones := true
  placesMarks := ["standard", "arabic", "syriac", "hebrew", "thaana", "hangul"].contains
  marksLoseWidthsLate model := !["universal", "myanmar"].contains model
  stretchesInFront := true
  circle := HarfBuzz.circle
  signs model := if model = "universal" then ["ZWNJ", "R", "HN", "H", "IS", "SK", "RK", "SUB", "CMAbv", "CMBlw", "MPre", "MAbv", "MBlw", "MPst", "VPre", "VAbv", "VBlw", "VPst", "VMPre", "VMAbv", "VMBlw", "VMPst",
    "FAbv", "FBlw", "FPst", "FM"] else []
  clusters := HarfBuzz.clusters
  classes := HarfBuzz.classes
  marks? := some HarfBuzz.markOrder
  compositions := HarfBuzz.compositions
  excluded := HarfBuzz.excluded
  -- a font for these scripts can have the rules of the Universal engine, by a third tag that no page of OpenType has
  newerTags := [("deva", "dev3"), ("beng", "bng3"), ("guru", "gur3"), ("gujr", "gjr3"), ("orya", "ory3"), ("taml", "tml3"), ("telu", "tel3"), ("knda", "knd3"), ("mlym", "mlm3")]
  needsOwnTag := ["universal", "indic", "myanmar", "syriac", "arabic"]
  otherTags := ["dflt", "latn"]
  hasCircles := ["indic", "khmer", "myanmar", "universal", "sinhala", "tibetan", "buginese", "javanese"].contains
  sharesCircles := true
  needsCircle := true
  mostAround := 5
  indic := HarfBuzz.indic
  whole := HarfBuzz.whole
  isLastVowelFirst := true
  hasCircleAtStart := true
  circlesForForbidden := ["indic", "universal"]

end Fonts.Layout
