-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Layout.Registry

/-!
# What the pages about scripts list

For each script the features in their order, the stages in which they are applied, the classes of characters, where some of them
are put, its languages, and characters that a font is to have.
-/

namespace Fonts.Scripts

namespace Arabic

/-- The stages in which features are applied, each with its features in their order. (`script-arabic#shaping-features/1,2,3,4,5,6,7,8,9,10,11,12,13`) -/
def substitution : List (String × List String) :=
  [("Language forms", ["ccmp", "isol", "fina", "medi", "init", "rlig", "calt"]), ("Typographical forms", ["liga", "dlig", "cswh", "mset"])]

/-- The stages in which features are applied, each with its features in their order. (`script-arabic#positioning-features/1,2,3,4,5,6,7,8`) -/
def positioning : List (String × List String) :=
  [("Cursive connection", ["curs"]), ("Kerning", ["kern"]), ("Mark to base", ["mark"]), ("Mark to Mark", ["mkmk"])]

/-- The classes of its characters. (`script-arabic#handling-invalid-combining-marks/18`) -/
def classes : NamedClasses :=
  [("DIAC1", [(0x064B, 0x064B), (0x064C, 0x064C), (0x064E, 0x064E), (0x064F, 0x064F), (0x0652, 0x0652), (0x0657, 0x0657), (0x0658, 0x0658), (0x06E1, 0x06E1)]),
  ("DIAC2", [(0x064D, 0x064D), (0x0650, 0x0650), (0x0656, 0x0656)]), ("DIAC3", [(0x0651, 0x0651)]),
  ("DIAC4", [(0x0610, 0x0614), (0x0659, 0x0659), (0x06D6, 0x06DC), (0x06DF, 0x06DF), (0x06E0, 0x06E0), (0x06E2, 0x06E2), (0x06E4, 0x06E4), (0x06E7, 0x06E7), (0x06E8, 0x06E8), (0x06EB, 0x06EB), (0x06EC, 0x06EC)]),
  ("DIAC5", [(0x06E3, 0x06E3), (0x06EA, 0x06EA), (0x06ED, 0x06ED)]), ("DIAC6", [(0x0670, 0x0670)]), ("DIAC7", [(0x0653, 0x0653)]),
  ("DIAC8", [(0x0654, 0x0654), (0x0655, 0x0655)])]

/-- The features in the order in which they are applied. (`script-arabic#features/7`) -/
def features : List ScriptFeature :=
  [⟨"ccmp", false, .required⟩, ⟨"isol", false, .required⟩, ⟨"fina", false, .required⟩, ⟨"medi", false, .required⟩,
  ⟨"init", false, .required⟩, ⟨"rlig", false, .required⟩, ⟨"rclt", false, .required⟩, ⟨"calt", false, .required⟩,
  ⟨"liga", false, .on⟩, ⟨"dlig", false, .off⟩, ⟨"cswh", false, .off⟩, ⟨"mset", false, .required⟩,
  ⟨"curs", true, .required⟩, ⟨"kern", true, .required⟩, ⟨"mark", true, .required⟩, ⟨"mkmk", true, .required⟩]

/-- The tags of its script and languages, and their names. (`script-arabic#appendix-a-writing-system-tags/10`) -/
def languages : List (String × String × String) :=
  [("arab", "dflt", "default script handling"), ("arab", "ARA ", "Arabic"), ("arab", "BLI ", "Baluchi"), ("arab", "BLT ", "Balti"),
  ("arab", "BBR ", "Berber"), ("arab", "BRH ", "Brahui"), ("arab", "FAR ", "Persian"), ("arab", "FUL ", "Fulah"),
  ("arab", "HAU ", "Hausa"), ("arab", "HND ", "Hindko"), ("arab", "KNR ", "Kanuri"), ("arab", "KSH ", "Kashmiri"),
  ("arab", "KHW ", "Khowar"), ("arab", "KUR ", "Kurdish"), ("arab", "LDK ", "Ladakhi"), ("arab", "MLY ", "Malay"),
  ("arab", "MND ", "Mandinka"), ("arab", "PAS ", "Pashto"), ("arab", "PAN ", "Punjabi"), ("arab", "SRK ", "Saraiki"),
  ("arab", "SND ", "Sindhi"), ("arab", "SML ", "Somali"), ("arab", "SWK ", "Swahili"), ("arab", "URD ", "Urdu"),
  ("arab", "UYG ", "Uyghur")]

end Arabic

namespace Bengali

/-- Where characters are put in a syllable. (`script-bengali#character-reordering-classes-for-bengali/1`) -/
def reordered : List Reordered :=
  [⟨.AfterSubscript, [(0x09B0, 0x09B0), (0x09F0, 0x09F0)], true⟩,
  ⟨.BeforeHalf, [(0x09BF, 0x09BF), (0x09C7, 0x09C7), (0x09C8, 0x09C8)], false⟩,
  ⟨.AfterSubscript, [(0x09C1, 0x09C4), (0x09E2, 0x09E2), (0x09E3, 0x09E3)], false⟩,
  ⟨.AfterPostscript, [(0x09BE, 0x09BE), (0x09C0, 0x09C0), (0x09D7, 0x09D7)], false⟩,
  ⟨.AfterPostscript, [(0x0981, 0x0981)], false⟩]

/-- The stages in which features are applied, each with its features in their order. (`script-bengali#shaping-features/1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21`) -/
def substitution : List (String × List String) :=
  [("Localized forms", ["locl"]), ("Basic Shaping forms", ["nukt", "akhn", "rphf", "blwf", "half", "pstf", "vatu", "cjct"]),
  ("Presentation forms", ["init", "pres", "abvs", "blws", "psts", "haln", "calt"])]

/-- The stages in which features are applied, each with its features in their order. (`script-bengali#positioning-features/1,2,3,4,5,6,7,8,9,10`) -/
def positioning : List (String × List String) :=
  [("Kerning", ["kern", "dist"]), ("Above-base marks", ["abvm"]), ("Below-base marks", ["blwm"])]

/-- The features in the order in which they are applied. (`script-bengali#features/10`) -/
def features : List ScriptFeature :=
  [⟨"locl", false, .required⟩, ⟨"nukt", false, .required⟩, ⟨"akhn", false, .required⟩, ⟨"rphf", false, .required⟩,
  ⟨"blwf", false, .required⟩, ⟨"half", false, .required⟩, ⟨"pstf", false, .required⟩, ⟨"vatu", false, .required⟩,
  ⟨"cjct", false, .required⟩, ⟨"init", false, .required⟩, ⟨"pres", false, .required⟩, ⟨"abvs", false, .required⟩,
  ⟨"blws", false, .required⟩, ⟨"psts", false, .required⟩, ⟨"haln", false, .required⟩, ⟨"calt", false, .on⟩,
  ⟨"kern", true, .required⟩, ⟨"dist", true, .required⟩, ⟨"abvm", true, .required⟩, ⟨"blwm", true, .required⟩]

/-- The tags of its script and languages, and their names. (`script-bengali#appendix-a-writing-system-tags/10`) -/
def languages : List (String × String × String) :=
  [("bng2", "dflt", "default script handling"), ("bng2", "ASM ", "Assamese"), ("bng2", "BEN ", "Bangla"), ("bng2", "MNI ", "Manipuri")]

end Bengali

namespace Buginese

/-- The classes of its characters. (`script-buginese#analyzing-the-characters/6`) -/
def classes : NamedClasses :=
  [("C", [(0x1A00, 0x1A16)]),
  ("GB", [(0x00A0, 0x00A0), (0x00D7, 0x00D7), (0x2012, 0x2015), (0x2022, 0x2022), (0x25CC, 0x25CC), (0x25FB, 0x25FE)]),
  ("J", [(0x200C, 0x200C), (0x200D, 0x200D)]), ("R", [(0x1A1C, 0x1A1C), (0x1A1D, 0x1A1D)]),
  ("S", [(0x1A1E, 0x1A1E), (0x1A1F, 0x1A1F), (0xA9CF, 0xA9CF)]), ("VAbv", [(0x1A17, 0x1A17), (0x1A1B, 0x1A1B)]),
  ("VBlw", [(0x1A18, 0x1A18)]), ("VPre", [(0x1A19, 0x1A19)]), ("VPst", [(0x1A1A, 0x1A1A)]), ("VS", [(0xFE00, 0xFE0F)]),
  ("WJ", [(0x2060, 0x2060)])]

/-- The stages in which features are applied, each with its features in their order. (`script-buginese#apply-opentype-gsub-features-for-localized-forms-and-basic-shaping-forms/5,6`) -/
def substitution : List (String × List String) :=
  [("Localized forms", ["locl"])]

/-- The stages in which features are applied, each with its features in their order. (`script-buginese#apply-opentype-gsub-features-for-presentation-forms/4,5,6,7,8,9`) -/
def presentation : List (String × List String) :=
  [("Presentation forms", ["ccmp", "rlig", "liga", "clig", "calt"])]

/-- The stages in which features are applied, each with its features in their order. (`script-buginese#apply-opentype-gpos-features/4,5,6,7,8,9,10`) -/
def positioning : List (String × List String) :=
  [("Kerning", ["dist", "kern"]), ("Mark Placement", ["mark", "mkmk"])]

/-- The features in the order in which they are applied. (`script-buginese#features-of-the-buginese-script/7`) -/
def features : List ScriptFeature :=
  [⟨"locl", false, .optional⟩, ⟨"ccmp", false, .required⟩, ⟨"rlig", false, .required⟩, ⟨"liga", false, .optional⟩,
  ⟨"clig", false, .optional⟩, ⟨"calt", false, .optional⟩, ⟨"kern", true, .optional⟩, ⟨"dist", true, .required⟩,
  ⟨"mark", true, .required⟩, ⟨"mkmk", true, .required⟩]

/-- Characters that a font is to have. (`script-buginese#recommended-glyphs/2`) -/
def recommended : List (Nat × String) :=
  [(0x200B, "Zero Width Space"), (0x200C, "Zero Width Non-Joiner"), (0x200D, "Zero Width Joiner"), (0x25CC, "Dotted Circle"),
  (0x00A0, "No-break space"), (0x00D7, "Multiplication sign"), (0x2012, "Figure dash"), (0x2013, "En dash"), (0x2014, "Em dash"),
  (0x2015, "Horizontal bar"), (0x2022, "Bullet"), (0x25FB, "White medium square"), (0x25FC, "Black medium square"),
  (0x25FD, "White medium small square"), (0x25FE, "Black medium small square")]

/-- The tags of its script and languages, and their names. (`script-buginese#writing-system-and-language-tags/9`) -/
def languages : List (String × String × String) :=
  [("bugi", "dflt", "default script handling"), ("bugi", "BUG ", "Bugis"), ("bugi", "MKR ", "Makasar"), ("bugi", "MDR ", "Mandar")]

end Buginese

namespace Devanagari

/-- Where characters are put in a syllable. (`script-devanagari#character-reordering-classes-for-devanagari/1`) -/
def reordered : List Reordered :=
  [⟨.BeforePostscript, [(0x0930, 0x0930)], true⟩, ⟨.BeforeHalf, [(0x093F, 0x093F)], false⟩,
  ⟨.AfterSubscript, [(0x0945, 0x0948)], false⟩, ⟨.AfterSubscript, [(0x0941, 0x0944), (0x0962, 0x0962), (0x0963, 0x0963)], false⟩,
  ⟨.AfterSubscript, [(0x093E, 0x093E), (0x0940, 0x0940), (0x0949, 0x094C)], false⟩]

/-- The stages in which features are applied, each with its features in their order. (`script-devanagari#shaping-features/1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21`) -/
def substitution : List (String × List String) :=
  [("Localized forms", ["locl"]), ("Basic Shaping forms", ["nukt", "akhn", "rphf", "rkrf", "blwf", "half", "vatu", "cjct"]),
  ("Presentation forms", ["pres", "abvs", "blws", "psts", "haln", "calt"])]

/-- The stages in which features are applied, each with its features in their order. (`script-devanagari#positioning-features/1,2,3,4,5,6,7,8,9,10`) -/
def positioning : List (String × List String) :=
  [("Kerning", ["kern", "dist"]), ("Above-base marks", ["abvm"]), ("Below-base marks", ["blwm"])]

/-- The features in the order in which they are applied. (`script-devanagari#features/10`) -/
def features : List ScriptFeature :=
  [⟨"locl", false, .required⟩, ⟨"nukt", false, .required⟩, ⟨"akhn", false, .required⟩, ⟨"rphf", false, .required⟩,
  ⟨"rkrf", false, .required⟩, ⟨"blwf", false, .required⟩, ⟨"half", false, .required⟩, ⟨"vatu", false, .required⟩,
  ⟨"cjct", false, .required⟩, ⟨"pres", false, .required⟩, ⟨"abvs", false, .required⟩, ⟨"blws", false, .required⟩,
  ⟨"psts", false, .required⟩, ⟨"haln", false, .required⟩, ⟨"calt", false, .on⟩, ⟨"kern", true, .required⟩,
  ⟨"dist", true, .required⟩, ⟨"abvm", true, .required⟩, ⟨"blwm", true, .required⟩]

/-- The tags of its script and languages, and their names. (`script-devanagari#appendix-a-writing-system-tags/10`) -/
def languages : List (String × String × String) :=
  [("dev2", "dflt", "default script handling"), ("dev2", "HIN ", "Hindi"), ("dev2", "KSH ", "Kashmiri"), ("dev2", "KOK ", "Konkani"),
  ("dev2", "MAR ", "Marathi"), ("dev2", "NEP ", "Nepali"), ("dev2", "SAN ", "Sanskrit"), ("dev2", "SND ", "Sindhi")]

end Devanagari

namespace Gujarati

/-- Where characters are put in a syllable. (`script-gujarati#character-reordering-classes-for-gujarati/1`) -/
def reordered : List Reordered :=
  [⟨.BeforePostscript, [(0x0AB0, 0x0AB0)], true⟩, ⟨.BeforeHalf, [(0x0ABF, 0x0ABF)], false⟩,
  ⟨.AfterSubscript, [(0x0AC5, 0x0AC5), (0x0AC7, 0x0AC7), (0x0AC8, 0x0AC8)], false⟩,
  ⟨.AfterPostscript, [(0x0AC1, 0x0AC4), (0x0AE2, 0x0AE2), (0x0AE3, 0x0AE3)], false⟩,
  ⟨.AfterPostscript, [(0x0ABE, 0x0ABE), (0x0AC0, 0x0AC0), (0x0AC9, 0x0AC9), (0x0ACB, 0x0ACB), (0x0ACC, 0x0ACC)], false⟩]

/-- The stages in which features are applied, each with its features in their order. (`script-gujarati#shaping-features/1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21`) -/
def substitution : List (String × List String) :=
  [("Localized forms", ["locl"]), ("Basic Shaping forms", ["nukt", "akhn", "rphf", "rkrf", "blwf", "half", "vatu", "cjct"]),
  ("Presentation forms", ["pres", "abvs", "blws", "psts", "haln", "calt"])]

/-- The stages in which features are applied, each with its features in their order. (`script-gujarati#positioning-features/1,2,3,4,5,6,7,8,9,10`) -/
def positioning : List (String × List String) :=
  [("Kerning", ["kern", "dist"]), ("Above-base marks", ["abvm"]), ("Bel0w-base marks", ["blwm"])]

/-- The features in the order in which they are applied. (`script-gujarati#features/10`) -/
def features : List ScriptFeature :=
  [⟨"locl", false, .required⟩, ⟨"nukt", false, .required⟩, ⟨"akhn", false, .required⟩, ⟨"rphf", false, .required⟩,
  ⟨"rkrf", false, .required⟩, ⟨"blwf", false, .required⟩, ⟨"half", false, .required⟩, ⟨"vatu", false, .required⟩,
  ⟨"cjct", false, .required⟩, ⟨"pres", false, .required⟩, ⟨"abvs", false, .required⟩, ⟨"blws", false, .required⟩,
  ⟨"psts", false, .required⟩, ⟨"haln", false, .required⟩, ⟨"calt", false, .on⟩, ⟨"kern", true, .required⟩,
  ⟨"dist", true, .required⟩, ⟨"abvm", true, .required⟩, ⟨"blwm", true, .required⟩]

/-- The tags of its script and languages, and their names. (`script-gujarati#appendix-a-writing-system-tags/9`) -/
def languages : List (String × String × String) :=
  [("gjr2", "dflt", "default script handling"), ("gjr2", "GUJ ", "Gujarati")]

end Gujarati

namespace Gurmukhi

/-- Where characters are put in a syllable. (`script-gurmukhi#character-reordering-classes-for-gurmukhi/1`) -/
def reordered : List Reordered :=
  [⟨.BeforeSubscript, [(0x0A30, 0x0A30)], true⟩, ⟨.BeforeHalf, [(0x0A3F, 0x0A3F)], false⟩,
  ⟨.AfterSubscript, [(0x0A47, 0x0A47), (0x0A48, 0x0A48), (0x0A4B, 0x0A4B), (0x0A4C, 0x0A4C)], false⟩,
  ⟨.AfterPostscript, [(0x0A41, 0x0A41), (0x0A42, 0x0A42)], false⟩,
  ⟨.AfterPostscript, [(0x0A3E, 0x0A3E), (0x0A40, 0x0A40)], false⟩,
  ⟨.AfterPostscript, [(0x0A01, 0x0A01), (0x0A02, 0x0A02), (0x0A70, 0x0A70), (0x0A71, 0x0A71)], false⟩]

/-- The stages in which features are applied, each with its features in their order. (`script-gurmukhi#shaping-features/1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21`) -/
def substitution : List (String × List String) :=
  [("Localized forms", ["locl"]), ("Basic Shaping forms", ["nukt", "akhn", "rphf", "blwf", "half", "pstf", "vatu", "cjct"]),
  ("Presentation forms", ["pres", "abvs", "blws", "psts", "haln", "calt"])]

/-- The stages in which features are applied, each with its features in their order. (`script-gurmukhi#positioning-features/1,2,3,4,5,6,7,8,9,10`) -/
def positioning : List (String × List String) :=
  [("Kerning", ["kern", "dist"]), ("Above-base marks", ["abvm"]), ("Bel0w-base marks", ["blwm"])]

/-- The features in the order in which they are applied. (`script-gurmukhi#features/10`) -/
def features : List ScriptFeature :=
  [⟨"locl", false, .required⟩, ⟨"nukt", false, .required⟩, ⟨"akhn", false, .required⟩, ⟨"rphf", false, .required⟩,
  ⟨"blwf", false, .required⟩, ⟨"half", false, .required⟩, ⟨"pstf", false, .required⟩, ⟨"vatu", false, .required⟩,
  ⟨"cjct", false, .required⟩, ⟨"pres", false, .required⟩, ⟨"abvs", false, .required⟩, ⟨"blws", false, .required⟩,
  ⟨"psts", false, .required⟩, ⟨"haln", false, .required⟩, ⟨"calt", false, .on⟩, ⟨"kern", true, .required⟩,
  ⟨"dist", true, .required⟩, ⟨"abvm", true, .required⟩, ⟨"blwm", true, .required⟩]

/-- The tags of its script and languages, and their names. (`script-gurmukhi#appendix-a-writing-system-tags/9`) -/
def languages : List (String × String × String) :=
  [("gur2", "dflt", "default script handling"), ("gur2", "PAN ", "Punjabi")]

end Gurmukhi

namespace Hangul

/-- The stages in which features are applied, each with its features in their order. (`script-hangul#shaping-features/1,2,3,4,5`) -/
def substitution : List (String × List String) :=
  [("Language forms", ["ccmp", "ljmo", "vjmo", "tjmo"])]

/-- The features in the order in which they are applied. (`script-hangul#features/7`) -/
def features : List ScriptFeature :=
  [⟨"ccmp", false, .optional⟩, ⟨"ljmo", false, .required⟩, ⟨"vjmo", false, .required⟩, ⟨"tjmo", false, .required⟩]

/-- The tags of its script and languages, and their names. (`script-hangul#appendix-a-writing-system-tags/9`) -/
def languages : List (String × String × String) :=
  [("hang", "dflt", "default script handling"), ("hang", "KOR ", "Korean")]

/-- The letters and the sequences of them that make one jamo. (`script-hangul#appendix-b-standard-composition-for-old-hangul-jamos/1,2,3`) -/
def jamos : List (String × List Nat) :=
  [("leading", [0x115F]), ("leading", [0x1100]), ("leading", [0x1101]), ("leading", [0x1102]), ("leading", [0x1113]), ("leading", [0x1114]),
  ("leading", [0x1115]), ("leading", [0x1116]), ("leading", [0x1102, 0x1109]), ("leading", [0x1102, 0x110C]),
  ("leading", [0x1102, 0x1112]), ("leading", [0x1103]), ("leading", [0x1117]), ("leading", [0x1104]), ("leading", [0x1103, 0x1105]),
  ("leading", [0x1103, 0x1106]), ("leading", [0x1103, 0x1107]), ("leading", [0x1103, 0x1109]), ("leading", [0x1103, 0x110C]),
  ("leading", [0x1105]), ("leading", [0x1105, 0x1100]), ("leading", [0x1105, 0x1100, 0x1100]), ("leading", [0x1118]),
  ("leading", [0x1105, 0x1103]), ("leading", [0x1105, 0x1103, 0x1103]), ("leading", [0x1119]), ("leading", [0x1105, 0x1106]),
  ("leading", [0x1105, 0x1107]), ("leading", [0x1105, 0x1107, 0x1107]), ("leading", [0x1105, 0x112B]), ("leading", [0x1105, 0x1109]),
  ("leading", [0x1105, 0x110C]), ("leading", [0x1105, 0x110F]), ("leading", [0x111A]), ("leading", [0x111B]), ("leading", [0x1106]),
  ("leading", [0x1106, 0x1100]), ("leading", [0x1106, 0x1103]), ("leading", [0x111C]), ("leading", [0x1106, 0x1109]),
  ("leading", [0x111D]), ("leading", [0x1107]), ("leading", [0x111E]), ("leading", [0x111F]), ("leading", [0x1120]),
  ("leading", [0x1108]), ("leading", [0x1121]), ("leading", [0x1122]), ("leading", [0x1123]), ("leading", [0x1124]),
  ("leading", [0x1125]), ("leading", [0x1126]), ("leading", [0x1107, 0x1109, 0x1110]), ("leading", [0x1127]), ("leading", [0x1128]),
  ("leading", [0x1107, 0x110F]), ("leading", [0x1129]), ("leading", [0x112A]), ("leading", [0x1107, 0x1112]), ("leading", [0x112B]),
  ("leading", [0x112C]), ("leading", [0x1109]), ("leading", [0x112D]), ("leading", [0x112E]), ("leading", [0x112F]),
  ("leading", [0x1130]), ("leading", [0x1131]), ("leading", [0x1132]), ("leading", [0x1133]), ("leading", [0x110A]),
  ("leading", [0x1109, 0x1109, 0x1107]), ("leading", [0x1134]), ("leading", [0x1135]), ("leading", [0x1136]), ("leading", [0x1137]),
  ("leading", [0x1138]), ("leading", [0x1139]), ("leading", [0x113A]), ("leading", [0x113B]), ("leading", [0x113C]),
  ("leading", [0x113D]), ("leading", [0x113E]), ("leading", [0x113F]), ("leading", [0x1140]), ("leading", [0x110B]),
  ("leading", [0x1141]), ("leading", [0x1142]), ("leading", [0x110B, 0x1105]), ("leading", [0x1143]), ("leading", [0x1144]),
  ("leading", [0x1145]), ("leading", [0x1146]), ("leading", [0x1147]), ("leading", [0x1148]), ("leading", [0x1149]),
  ("leading", [0x114A]), ("leading", [0x114B]), ("leading", [0x110B, 0x1112]), ("leading", [0x114C]), ("leading", [0x110C]),
  ("leading", [0x114D]), ("leading", [0x110D]), ("leading", [0x110C, 0x110C, 0x1112]), ("leading", [0x114E]), ("leading", [0x114F]),
  ("leading", [0x1150]), ("leading", [0x1151]), ("leading", [0x110E]), ("leading", [0x1152]), ("leading", [0x1153]),
  ("leading", [0x1154]), ("leading", [0x1155]), ("leading", [0x110F]), ("leading", [0x1110]), ("leading", [0x1110, 0x1110]),
  ("leading", [0x1111]), ("leading", [0x1156]), ("leading", [0x1111, 0x1112]), ("leading", [0x1157]), ("leading", [0x1112]),
  ("leading", [0x1112, 0x1109]), ("leading", [0x1158]), ("leading", [0x1159]), ("leading", [0x1159, 0x1159]), ("vowel", [0x1160]),
  ("vowel", [0x1161]), ("vowel", [0x1176]), ("vowel", [0x1177]), ("vowel", [0x1161, 0x1173]), ("vowel", [0x1162]), ("vowel", [0x1163]),
  ("vowel", [0x1178]), ("vowel", [0x1179]), ("vowel", [0x1163, 0x116E]), ("vowel", [0x1164]), ("vowel", [0x1165]), ("vowel", [0x117A]),
  ("vowel", [0x117B]), ("vowel", [0x117C]), ("vowel", [0x1166]), ("vowel", [0x1167]), ("vowel", [0x1167, 0x1163]), ("vowel", [0x117D]),
  ("vowel", [0x117E]), ("vowel", [0x1168]), ("vowel", [0x1169]), ("vowel", [0x116A]), ("vowel", [0x116B]), ("vowel", [0x1169, 0x1163]),
  ("vowel", [0x1169, 0x1163, 0x1175]), ("vowel", [0x117F]), ("vowel", [0x1180]), ("vowel", [0x1169, 0x1167]), ("vowel", [0x1181]),
  ("vowel", [0x1182]), ("vowel", [0x1169, 0x1169, 0x1175]), ("vowel", [0x1183]), ("vowel", [0x116C]), ("vowel", [0x116D]),
  ("vowel", [0x116D, 0x1161]), ("vowel", [0x116D, 0x1161, 0x1175]), ("vowel", [0x1184]), ("vowel", [0x1185]), ("vowel", [0x116D, 0x1165]),
  ("vowel", [0x1186]), ("vowel", [0x1187]), ("vowel", [0x1188]), ("vowel", [0x116E]), ("vowel", [0x1189]), ("vowel", [0x118A]),
  ("vowel", [0x116F]), ("vowel", [0x118B]), ("vowel", [0x1170]), ("vowel", [0x116E, 0x1167]), ("vowel", [0x118C]), ("vowel", [0x118D]),
  ("vowel", [0x1171]), ("vowel", [0x116E, 0x1175, 0x1175]), ("vowel", [0x1172]), ("vowel", [0x118E]), ("vowel", [0x1172, 0x1161, 0x1175]),
  ("vowel", [0x118F]), ("vowel", [0x1190]), ("vowel", [0x1191]), ("vowel", [0x1192]), ("vowel", [0x1172, 0x1169]), ("vowel", [0x1193]),
  ("vowel", [0x1194]), ("vowel", [0x1173]), ("vowel", [0x1173, 0x1161]), ("vowel", [0x1173, 0x1165]), ("vowel", [0x1173, 0x1165, 0x1175]),
  ("vowel", [0x1173, 0x1169]), ("vowel", [0x1195]), ("vowel", [0x1196]), ("vowel", [0x1174]), ("vowel", [0x1197]), ("vowel", [0x1175]),
  ("vowel", [0x1198]), ("vowel", [0x1199]), ("vowel", [0x1175, 0x1163, 0x1169]), ("vowel", [0x1175, 0x1163, 0x1175]),
  ("vowel", [0x1175, 0x1167]), ("vowel", [0x1175, 0x1167, 0x1175]), ("vowel", [0x119A]), ("vowel", [0x1175, 0x1169, 0x1175]),
  ("vowel", [0x1175, 0x116D]), ("vowel", [0x119B]), ("vowel", [0x1175, 0x1172]), ("vowel", [0x119C]), ("vowel", [0x1175, 0x1175]),
  ("vowel", [0x119D]), ("vowel", [0x119E]), ("vowel", [0x119E, 0x1161]), ("vowel", [0x119F]), ("vowel", [0x119E, 0x1165, 0x1175]),
  ("vowel", [0x11A0]), ("vowel", [0x11A1]), ("vowel", [0x11A2]), ("trailing", [0x11A8]), ("trailing", [0x11A9]),
  ("trailing", [0x11A8, 0x11AB]), ("trailing", [0x11C3]), ("trailing", [0x11A8, 0x11B8]), ("trailing", [0x11AA]), ("trailing", [0x11C4]),
  ("trailing", [0x11A8, 0x11BE]), ("trailing", [0x11A8, 0x11BF]), ("trailing", [0x11A8, 0x11C2]), ("trailing", [0x11AB]),
  ("trailing", [0x11C5]), ("trailing", [0x11AB, 0x11AB]), ("trailing", [0x11C6]), ("trailing", [0x11AB, 0x11AF]), ("trailing", [0x11C7]),
  ("trailing", [0x11C8]), ("trailing", [0x11AC]), ("trailing", [0x11AB, 0x11BE]), ("trailing", [0x11C9]), ("trailing", [0x11AD]),
  ("trailing", [0x11AE]), ("trailing", [0x11CA]), ("trailing", [0x11AE, 0x11AE]), ("trailing", [0x11AE, 0x11AE, 0x11B8]),
  ("trailing", [0x11CB]), ("trailing", [0x11AE, 0x11B8]), ("trailing", [0x11AE, 0x11BA]), ("trailing", [0x11AE, 0x11BA, 0x11A8]),
  ("trailing", [0x11AE, 0x11BD]), ("trailing", [0x11AE, 0x11BE]), ("trailing", [0x11AE, 0x11C0]), ("trailing", [0x11AF]),
  ("trailing", [0x11B0]), ("trailing", [0x11AF, 0x11A8, 0x11A8]), ("trailing", [0x11CC]), ("trailing", [0x11AF, 0x11A8, 0x11C2]),
  ("trailing", [0x11CD]), ("trailing", [0x11CE]), ("trailing", [0x11CF]), ("trailing", [0x11D0]), ("trailing", [0x11AF, 0x11AF, 0x11BF]),
  ("trailing", [0x11B1]), ("trailing", [0x11D1]), ("trailing", [0x11D2]), ("trailing", [0x11AF, 0x11B7, 0x11C2]), ("trailing", [0x11B2]),
  ("trailing", [0x11AF, 0x11B8, 0x11AE]), ("trailing", [0x11D3]), ("trailing", [0x11AF, 0x11B8, 0x11C1]), ("trailing", [0x11D4]),
  ("trailing", [0x11D5]), ("trailing", [0x11B3]), ("trailing", [0x11D6]), ("trailing", [0x11D7]), ("trailing", [0x11AF, 0x11F0]),
  ("trailing", [0x11D8]), ("trailing", [0x11B4]), ("trailing", [0x11B5]), ("trailing", [0x11B6]), ("trailing", [0x11D9]),
  ("trailing", [0x11AF, 0x11F9, 0x11C2]), ("trailing", [0x11AF, 0x11BC]), ("trailing", [0x11B7]), ("trailing", [0x11DA]),
  ("trailing", [0x11B7, 0x11AB]), ("trailing", [0x11B7, 0x11AB, 0x11AB]), ("trailing", [0x11DB]), ("trailing", [0x11B7, 0x11B7]),
  ("trailing", [0x11DC]), ("trailing", [0x11B7, 0x11B8, 0x11BA]), ("trailing", [0x11DD]), ("trailing", [0x11DE]), ("trailing", [0x11DF]),
  ("trailing", [0x11B7, 0x11BD]), ("trailing", [0x11E0]), ("trailing", [0x11E1]), ("trailing", [0x11E2]), ("trailing", [0x11B8]),
  ("trailing", [0x11B8, 0x11AE]), ("trailing", [0x11E3]), ("trailing", [0x11B8, 0x11AF, 0x11C1]), ("trailing", [0x11B8, 0x11B7]),
  ("trailing", [0x11B8, 0x11B8]), ("trailing", [0x11B9]), ("trailing", [0x11B8, 0x11BA, 0x11AE]), ("trailing", [0x11B8, 0x11BD]),
  ("trailing", [0x11B8, 0x11BE]), ("trailing", [0x11E4]), ("trailing", [0x11E5]), ("trailing", [0x11E6]), ("trailing", [0x11BA]),
  ("trailing", [0x11E7]), ("trailing", [0x11E8]), ("trailing", [0x11E9]), ("trailing", [0x11BA, 0x11B7]), ("trailing", [0x11EA]),
  ("trailing", [0x11BA, 0x11E6]), ("trailing", [0x11BB]), ("trailing", [0x11BA, 0x11BA, 0x11A8]), ("trailing", [0x11BA, 0x11BA, 0x11AE]),
  ("trailing", [0x11BA, 0x11EB]), ("trailing", [0x11BA, 0x11BD]), ("trailing", [0x11BA, 0x11BE]), ("trailing", [0x11BA, 0x11C0]),
  ("trailing", [0x11BA, 0x11C2]), ("trailing", [0x11EB]), ("trailing", [0x11EB, 0x11B8]), ("trailing", [0x11EB, 0x11E6]),
  ("trailing", [0x11BC]), ("trailing", [0x11EC]), ("trailing", [0x11ED]), ("trailing", [0x11BC, 0x11B7]), ("trailing", [0x11BC, 0x11BA]),
  ("trailing", [0x11EE]), ("trailing", [0x11EF]), ("trailing", [0x11BC, 0x11C2]), ("trailing", [0x11F0]), ("trailing", [0x11F0, 0x11A8]),
  ("trailing", [0x11F1]), ("trailing", [0x11F2]), ("trailing", [0x11F0, 0x11BF]), ("trailing", [0x11F0, 0x11C2]), ("trailing", [0x11BD]),
  ("trailing", [0x11BD, 0x11B8]), ("trailing", [0x11BD, 0x11B8, 0x11B8]), ("trailing", [0x11BD, 0x11BD]), ("trailing", [0x11BE]),
  ("trailing", [0x11BF]), ("trailing", [0x11C0]), ("trailing", [0x11C1]), ("trailing", [0x11F3]), ("trailing", [0x11C1, 0x11BA]),
  ("trailing", [0x11C1, 0x11C0]), ("trailing", [0x11F4]), ("trailing", [0x11C2]), ("trailing", [0x11F5]), ("trailing", [0x11F6]),
  ("trailing", [0x11F7]), ("trailing", [0x11F8]), ("trailing", [0x11F9])]

end Hangul

namespace Hebrew

/-- The stages in which features are applied, each with its features in their order. (`script-hebrew#shaping-features/1,2,3,4,5`) -/
def substitution : List (String × List String) :=
  [("Language forms", ["ccmp"]), ("Typographical forms", ["dlig"])]

/-- The stages in which features are applied, each with its features in their order. (`script-hebrew#positioning-features/1,2,3,4`) -/
def positioning : List (String × List String) :=
  [("Kerning", ["kern"]), ("Mark to base", ["mark"])]

/-- The classes of its characters. (`script-hebrew#handling-invalid-combining-marks/14`) -/
def classes : NamedClasses :=
  [("DIAC", [(0x05B0, 0x05B6), (0x05BB, 0x05BB)]), ("CANT1", [(0x0599, 0x0599), (0x05A1, 0x05A1), (0x05A9, 0x05A9), (0x05AE, 0x05AE)]),
  ("CANT2", [(0x0597, 0x0597), (0x05A8, 0x05A8), (0x05AC, 0x05AC)]), ("CANT3", [(0x0592, 0x0595), (0x05A7, 0x05A7), (0x05AB, 0x05AB)]),
  ("CANT4", [(0x0598, 0x0598), (0x059C, 0x059C), (0x059E, 0x059E), (0x059F, 0x059F)]), ("CANT5", [(0x059D, 0x059D), (0x05A0, 0x05A0)]),
  ("CANT6", [(0x059B, 0x059B), (0x05A5, 0x05A5)]), ("CANT7", [(0x0591, 0x0591), (0x05A3, 0x05A3), (0x05A6, 0x05A6)]),
  ("CANT8", [(0x0596, 0x0596), (0x05A4, 0x05A4), (0x05AA, 0x05AA)]), ("CANT9", [(0x059A, 0x059A), (0x05AD, 0x05AD)]),
  ("CANT10", [(0x05AF, 0x05AF)]), ("DAGESH", [(0x05BC, 0x05BC)]), ("DOTABV", [(0x05C4, 0x05C4)]), ("HOLAM", [(0x05B9, 0x05B9)]),
  ("METEG", [(0x05BD, 0x05BD)]), ("PATAH", [(0x05B7, 0x05B7)]), ("QAMATS", [(0x05B8, 0x05B8)]), ("RAFE", [(0x05BF, 0x05BF)]),
  ("SHINSIN", [(0x05C1, 0x05C1), (0x05C2, 0x05C2)])]

/-- The features in the order in which they are applied. (`script-hebrew#features/7`) -/
def features : List ScriptFeature :=
  [⟨"ccmp", false, .optional⟩, ⟨"dlig", false, .optional⟩, ⟨"kern", true, .optional⟩, ⟨"mark", true, .required⟩]

/-- The tags of its script and languages, and their names. (`script-hebrew#appendix-a-writing-system-tags/10`) -/
def languages : List (String × String × String) :=
  [("hebr", "dflt", "default script handling"), ("hebr", "IWR ", "Hebrew"), ("hebr", "JUD ", "Ladino"), ("hebr", "JII ", "Yiddish")]

end Hebrew

namespace Javanese

/-- The classes of its characters. (`script-javanese#analyzing-the-characters/6`) -/
def classes : NamedClasses :=
  [("C", [(0xA984, 0xA984), (0xA989, 0xA98B), (0xA98F, 0xA9B2)]), ("D", [(0xA9D0, 0xA9D9)]),
  ("GB", [(0x00A0, 0x00A0), (0x00D7, 0x00D7), (0x2012, 0x2015), (0x2022, 0x2022), (0x25CC, 0x25CC), (0x25FB, 0x25FE)]),
  ("H", [(0xA9C0, 0xA9C0)]), ("IV", [(0xA985, 0xA988), (0xA98C, 0xA98E)]), ("J", [(0x200C, 0x200C), (0x200D, 0x200D)]),
  ("M", [(0xA980, 0xA983)]), ("MR", [(0xA9BF, 0xA9BF)]), ("MY", [(0xA9BE, 0xA9BE)]), ("N", [(0xA9B3, 0xA9B3)]), ("P", [(0xA9C1, 0xA9CD)]),
  ("R", [(0xA9CE, 0xA9CE), (0xA9DA, 0xA9DD)]), ("S", [(0xA9CF, 0xA9CF), (0xA9DE, 0xA9DE), (0xA9DF, 0xA9DF)]),
  ("VAbv", [(0xA9B6, 0xA9B6), (0xA9B7, 0xA9B7), (0xA9BC, 0xA9BC)]), ("VBlw", [(0xA9B8, 0xA9B8), (0xA9B9, 0xA9B9)]),
  ("VPre", [(0xA9BA, 0xA9BA), (0xA9BB, 0xA9BB)]), ("VPst", [(0xA9B4, 0xA9B4), (0xA9B5, 0xA9B5), (0xA9BD, 0xA9BD)]),
  ("VS", [(0xFE00, 0xFE0F)]), ("WJ", [(0x2060, 0x2060)]), ("VPre", [(0x1031, 0x1031), (0x1084, 0x1084)]),
  ("VPst", [(0x102B, 0x102B), (0x102C, 0x102C), (0x1056, 0x1056), (0x1057, 0x1057), (0x1062, 0x1062), (0x1067, 0x1067), (0x1068, 0x1068), (0x1083, 0x1083)]),
  ("VS", [(0xFE00, 0xFE0F)]), ("WJ", [(0x2060, 0x2060)])]

/-- The stages in which features are applied, each with its features in their order. (`script-javanese#apply-opentype-gsub-features-for-localized-forms-and-basic-shaping-forms/4,5,6,7,8,9,10`) -/
def substitution : List (String × List String) :=
  [("Localized forms", ["locl"]), ("Basic Shaping forms", ["pref", "abvf", "blwf", "pstf"])]

/-- The stages in which features are applied, each with its features in their order. (`script-javanese#apply-opentype-gsub-features-for-presentation-forms/4,5,6,7,8,9,10,11,12,13`) -/
def presentation : List (String × List String) :=
  [("Presentation forms", ["pres", "abvs", "blws", "psts", "ccmp", "rlig", "liga", "clig", "calt"])]

/-- The stages in which features are applied, each with its features in their order. (`script-javanese#apply-opentype-gpos-features/4,5,6,7,8,9,10`) -/
def positioning : List (String × List String) :=
  [("Kerning", ["dist", "kern"]), ("Mark Placement", ["mark", "mkmk"])]

/-- The features in the order in which they are applied. (`script-javanese#features-of-the-javanese-script/7`) -/
def features : List ScriptFeature :=
  [⟨"locl", false, .optional⟩, ⟨"pref", false, .required⟩, ⟨"abvf", false, .required⟩, ⟨"blwf", false, .required⟩,
  ⟨"pstf", false, .required⟩, ⟨"pres", false, .required⟩, ⟨"abvs", false, .required⟩, ⟨"blws", false, .required⟩,
  ⟨"psts", false, .required⟩, ⟨"ccmp", false, .required⟩, ⟨"rlig", false, .required⟩, ⟨"liga", false, .optional⟩,
  ⟨"clig", false, .optional⟩, ⟨"calt", false, .optional⟩, ⟨"kern", true, .optional⟩, ⟨"dist", true, .required⟩,
  ⟨"mark", true, .optional⟩, ⟨"mkmk", true, .optional⟩]

/-- Characters that a font is to have. (`script-javanese#recommended-glyphs/2`) -/
def recommended : List (Nat × String) :=
  [(0x200B, "Zero Width Space"), (0x200C, "Zero Width Non-Joiner"), (0x200D, "Zero Width Joiner"), (0x25CC, "Dotted Circle"),
  (0x002D, "Hyphen-minus"), (0x00A0, "No-break space"), (0x00D7, "Multiplication sign"), (0x2012, "Figure dash"), (0x2013, "En dash"),
  (0x2014, "Em dash"), (0x2015, "Horizontal bar"), (0x2022, "Bullet"), (0x25FB, "White medium square"), (0x25FC, "Black medium square"),
  (0x25FD, "White medium small square"), (0x25FE, "Black medium small square")]

/-- The tags of its script and languages, and their names. (`script-javanese#writing-system-and-language-tags/12`) -/
def languages : List (String × String × String) :=
  [("java", "dflt", "default script handling"), ("java", "JAV ", "Javanese"), ("java", "SAN ", "Sanskrit"), ("java", "SUN ", "Sundanese"),
  ("java", "SAS ", "Sasak")]

end Javanese

namespace Kannada

/-- Where characters are put in a syllable. (`script-kannada#character-reordering-classes-for-kannada/1`) -/
def reordered : List Reordered :=
  [⟨.AfterPostscript, [(0x0CB0, 0x0CB0)], false⟩, ⟨.BeforeSubscript, [(0x0CBF, 0x0CBF), (0x0CC6, 0x0CC6), (0x0CCC, 0x0CCC)], false⟩,
  ⟨.BeforeSubscript, [(0x0CBE, 0x0CBE)], false⟩, ⟨.BeforeSubscript, [(0x0CE2, 0x0CE2), (0x0CE3, 0x0CE3)], false⟩,
  ⟨.BeforeSubscript, [(0x0CC1, 0x0CC1), (0x0CC2, 0x0CC2)], false⟩,
  ⟨.AfterSubscript, [(0x0CC3, 0x0CC3), (0x0CC4, 0x0CC4), (0x0CD5, 0x0CD5), (0x0CD6, 0x0CD6)], false⟩]

/-- The stages in which features are applied, each with its features in their order. (`script-kannada#shaping-features/1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20`) -/
def substitution : List (String × List String) :=
  [("Localized forms", ["locl"]), ("Basic Shaping forms", ["nukt", "akhn", "rphf", "pref", "blwf", "half", "pstf", "cjct"]),
  ("Presentation forms", ["pres", "abvs", "blws", "psts", "haln", "calt"])]

/-- The stages in which features are applied, each with its features in their order. (`script-kannada#positioning-features/1,2,3,4,5,6,7,8,9,10`) -/
def positioning : List (String × List String) :=
  [("Kerning", ["kern", "dist"]), ("Above-base marks", ["abvm"]), ("Below-base marks", ["blwm"])]

/-- The features in the order in which they are applied. (`script-kannada#features/10`) -/
def features : List ScriptFeature :=
  [⟨"locl", false, .required⟩, ⟨"nukt", false, .required⟩, ⟨"akhn", false, .required⟩, ⟨"rphf", false, .required⟩,
  ⟨"pref", false, .required⟩, ⟨"blwf", false, .required⟩, ⟨"half", false, .required⟩, ⟨"pstf", false, .required⟩,
  ⟨"cjct", false, .required⟩, ⟨"pres", false, .required⟩, ⟨"abvs", false, .required⟩, ⟨"blws", false, .required⟩,
  ⟨"psts", false, .required⟩, ⟨"haln", false, .required⟩, ⟨"calt", false, .on⟩, ⟨"kern", true, .required⟩,
  ⟨"dist", true, .required⟩, ⟨"abvm", true, .required⟩, ⟨"blwm", true, .required⟩]

/-- The tags of its script and languages, and their names. (`script-kannada#appendix-a-writing-system-tags/9`) -/
def languages : List (String × String × String) :=
  [("knd2", "dflt", "default script handling"), ("knd2", "KAN ", "Kannada")]

end Kannada

namespace Khmer

/-- The stages in which features are applied, each with its features in their order. (`script-khmer#shaping-features/1,2,3,4,5,6,7,8,9,10,11,12,13`) -/
def substitution : List (String × List String) :=
  [("Language forms", ["pref", "blwf", "abvf", "pstf"]), ("Conjuncts and Typographical forms", ["pres", "blws", "abvs", "psts", "clig"])]

/-- The stages in which features are applied, each with its features in their order. (`script-khmer#positioning-features/1,2,3,4,5,6,7,8`) -/
def positioning : List (String × List String) :=
  [("Distances", ["dist"]), ("Below-base marks", ["blwm"]), ("Above-base marks", ["abvm"]), ("Mark to mark", ["mkmk"])]

/-- The classes of its characters, each with the class inside of it. (`script-khmer#invalid-combining-marks/14`) -/
def classes : NamedClasses :=
  [("Consonant SubscriptType1", [(0x1780, 0x1782), (0x1784, 0x1787), (0x1789, 0x178C), (0x178E, 0x1793), (0x1795, 0x1798), (0x179B, 0x179D), (0x17A0, 0x17A0), (0x17A2, 0x17A2)]),
  ("Consonant SubscriptType2", [(0x179A, 0x179A)]),
  ("Consonant SubscriptType2", [(0x1783, 0x1783), (0x1788, 0x1788), (0x178D, 0x178D), (0x1794, 0x1794), (0x1799, 0x1799), (0x179E, 0x179F), (0x17A1, 0x17A1)]),
  ("Independent Vowel (No Subscript)", [(0x17B4, 0x17B5)]), ("Independent Vowel SubscriptType1", [(0x17A3, 0x17B3)]),
  ("Coeng", [(0x17D2, 0x17D2)]), ("Dependent Vowel Above-base", [(0x17B7, 0x17BA), (0x17BE, 0x17BE)]),
  ("Dependent Vowel Below-base", [(0x17BB, 0x17BD)]), ("Dependent Vowel Pre-base", [(0x17C1, 0x17C3)]),
  ("Dependent Vowel Post-base", [(0x17B6, 0x17B6), (0x17BF, 0x17C0), (0x17C4, 0x17C5)]), ("Register Shifter", [(0x17C9, 0x17CA)]),
  ("Robat", [(0x17CC, 0x17CC)]), ("Sign Above-base", [(0x17C6, 0x17C6), (0x17CB, 0x17CB), (0x17CD, 0x17D1), (0x17DD, 0x17DD)]),
  ("Sign Post-base", [(0x17C7, 0x17C8)]), ("Sign Above numbers", [(0x17D3, 0x17D3)]),
  ("Punctuation", [(0x17D4, 0x17DA), (0x17DC, 0x17DC), (0x19E0, 0x19FF)]), ("Currency", [(0x17DB, 0x17DB)]),
  ("Number", [(0x17E0, 0x17E9), (0x17F0, 0x17F9)]), ("Reserved", [(0x17DE, 0x17DF), (0x17EA, 0x17EF), (0x17FA, 0x17FF)])]

/-- The features in the order in which they are applied. (`script-khmer#features/7`) -/
def features : List ScriptFeature :=
  [⟨"pref", false, .required⟩, ⟨"blwf", false, .required⟩, ⟨"abvf", false, .required⟩, ⟨"pstf", false, .required⟩,
  ⟨"pres", false, .required⟩, ⟨"blws", false, .required⟩, ⟨"abvs", false, .required⟩, ⟨"psts", false, .required⟩,
  ⟨"clig", false, .required⟩, ⟨"dist", true, .optional⟩, ⟨"blwm", true, .optional⟩, ⟨"abvm", true, .optional⟩,
  ⟨"mkmk", true, .optional⟩]

/-- The tags of its script and languages, and their names. (`script-khmer#appendix-a-writing-system-tags/9`) -/
def languages : List (String × String × String) :=
  [("khmr", "dflt", "default script handling"), ("khmr", "KHM ", "Khmer")]

end Khmer

namespace Lao

/-- The stages in which features are applied, each with its features in their order. (`script-lao#shaping-features/1,2`) -/
def substitution : List (String × List String) :=
  [("Language forms", ["ccmp"])]

/-- The stages in which features are applied, each with its features in their order. (`script-lao#positioning-features/1,2,3,4,5,6`) -/
def positioning : List (String × List String) :=
  [("Kerning", ["kern"]), ("Mark to base", ["mark"]), ("Mark to Mark", ["mkmk"])]

/-- The classes of its characters. (`script-lao#invalid-combining-marks/15`) -/
def classes : NamedClasses :=
  [("ABOVE1", [(0x0EB1, 0x0EB1), (0x0EB4, 0x0EB4), (0x0EB5, 0x0EB5), (0x0EB6, 0x0EB6), (0x0EB7, 0x0EB7), (0x0EBB, 0x0EBB), (0x0ECD, 0x0ECD)]),
  ("ABOVE2", [(0x0EC8, 0x0EC8), (0x0EC9, 0x0EC9), (0x0ECA, 0x0ECA), (0x0ECB, 0x0ECB), (0x0ECC, 0x0ECC)]), ("BELOW1", [(0x0EBC, 0x0EBC)]),
  ("BELOW2", [(0x0EB8, 0x0EB8), (0x0EB9, 0x0EB9)]), ("AM", [(0x0EB3, 0x0EB3)])]

/-- The features in the order in which they are applied. (`script-lao#features/7`) -/
def features : List ScriptFeature :=
  [⟨"ccmp", false, .required⟩, ⟨"kern", true, .optional⟩, ⟨"mark", true, .required⟩, ⟨"mkmk", true, .required⟩]

/-- The tags of its script and languages, and their names. (`script-lao#appendix-a-writing-system-tags/9`) -/
def languages : List (String × String × String) :=
  [("lao ", "dflt", "default script handling"), ("lao ", "LAO ", "Lao")]

end Lao

namespace Malayalam

/-- Where characters are put in a syllable. (`script-malayalam#character-reordering-classes-for-malayalam/1`) -/
def reordered : List Reordered :=
  [⟨.AfterMain, [(0x0D30, 0x0D30)], false⟩, ⟨.BeforeMain, [(0x0D46, 0x0D46), (0x0D47, 0x0D47), (0x0D48, 0x0D48)], false⟩,
  ⟨.AfterPostscript, [(0x0D3E, 0x0D43), (0x0D57, 0x0D57)], false⟩]

/-- The stages in which features are applied, each with its features in their order. (`script-malayalam#shaping-features/1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20`) -/
def substitution : List (String × List String) :=
  [("Localized forms", ["locl"]), ("Basic Shaping forms", ["nukt", "akhn", "rphf", "pref", "blwf", "half", "pstf", "cjct"]),
  ("Presentation forms", ["pres", "abvs", "blws", "psts", "haln", "calt"])]

/-- The stages in which features are applied, each with its features in their order. (`script-malayalam#positioning-features/1,2,3,4,5,6,7,8,9,10`) -/
def positioning : List (String × List String) :=
  [("Kerning", ["kern", "dist"]), ("Above-base marks", ["abvm"]), ("Below-base marks", ["blwm"])]

/-- The features in the order in which they are applied. (`script-malayalam#features/10`) -/
def features : List ScriptFeature :=
  [⟨"locl", false, .required⟩, ⟨"nukt", false, .required⟩, ⟨"akhn", false, .required⟩, ⟨"rphf", false, .required⟩,
  ⟨"pref", false, .required⟩, ⟨"blwf", false, .required⟩, ⟨"half", false, .required⟩, ⟨"pstf", false, .required⟩,
  ⟨"cjct", false, .required⟩, ⟨"pres", false, .required⟩, ⟨"abvs", false, .required⟩, ⟨"blws", false, .required⟩,
  ⟨"psts", false, .required⟩, ⟨"haln", false, .required⟩, ⟨"calt", false, .on⟩, ⟨"kern", true, .required⟩,
  ⟨"dist", true, .required⟩, ⟨"abvm", true, .required⟩, ⟨"blwm", true, .required⟩]

/-- The tags of its script and languages, and their names. (`script-malayalam#appendix-a-writing-system-tags/9`) -/
def languages : List (String × String × String) :=
  [("mlm2", "dflt", "default script handling"), ("mlm2", "MAL ", "Malayalam"), ("mlm2", "MLR ", "Malayalam, reformed orthography")]

end Malayalam

namespace Myanmar

/-- The classes of its characters. (`script-myanmar#analyzing-the-characters/9`) -/
def classes : NamedClasses :=
  [("A", [(0x1032, 0x1032), (0x1036, 0x1036)]), ("As", [(0x103A, 0x103A)]),
  ("C", [(0x1000, 0x1020), (0x103F, 0x103F), (0x104E, 0x104E), (0x1050, 0x1050), (0x1051, 0x1051), (0x105A, 0x105D), (0x1061, 0x1061), (0x1065, 0x1065), (0x1066, 0x1066), (0x106E, 0x1070), (0x1075, 0x1081), (0x108E, 0x108E), (0xAA60, 0xAA6F), (0xAA71, 0xAA76), (0xAA7A, 0xAA7A)]),
  ("D", [(0x1041, 0x1049), (0x1090, 0x1099)]), ("D0", [(0x1040, 0x1040)]), ("DB", [(0x1037, 0x1037)]),
  ("GB", [(0x00A0, 0x00A0), (0x00D7, 0x00D7), (0x2012, 0x2015), (0x2022, 0x2022), (0x25CC, 0x25CC), (0x25FB, 0x25FE)]),
  ("H", [(0x1039, 0x1039)]), ("IV", [(0x1021, 0x102A), (0x1052, 0x1055)]), ("J", [(0x200C, 0x200C), (0x200D, 0x200D)]),
  ("MH", [(0x103E, 0x103E), (0x1060, 0x1060)]), ("MR", [(0x103C, 0x103C)]), ("MW", [(0x103D, 0x103D), (0x1082, 0x1082)]),
  ("MY", [(0x103B, 0x103B), (0x105E, 0x105E), (0x105F, 0x105F)]), ("P", [(0x104A, 0x104A), (0x104B, 0x104B)]),
  ("PT", [(0x1063, 0x1063), (0x1064, 0x1064), (0x1069, 0x106D), (0xAA7B, 0xAA7B)]), ("R", [(0xAA7C, 0xAA7F)]),
  ("S", [(0x104C, 0x104C), (0x104D, 0x104D), (0x104F, 0x104F), (0x109E, 0x109E), (0x109F, 0x109F), (0xAA70, 0xAA70), (0xAA77, 0xAA79)]),
  ("V", [(0x1038, 0x1038), (0x1087, 0x108D), (0x108F, 0x108F), (0x109A, 0x109C)]),
  ("VAbv", [(0x102D, 0x102D), (0x102E, 0x102E), (0x1033, 0x1035), (0x1071, 0x1074), (0x1085, 0x1085), (0x1086, 0x1086), (0x109D, 0x109D)]),
  ("VBlw", [(0x102F, 0x102F), (0x1030, 0x1030), (0x1058, 0x1058), (0x1059, 0x1059)]), ("VPre", [(0x1031, 0x1031), (0x1084, 0x1084)]),
  ("VPst", [(0x102B, 0x102B), (0x102C, 0x102C), (0x1056, 0x1056), (0x1057, 0x1057), (0x1062, 0x1062), (0x1067, 0x1067), (0x1068, 0x1068), (0x1083, 0x1083)]),
  ("VS", [(0xFE00, 0xFE0F)]), ("WJ", [(0x2060, 0x2060)])]

/-- The stages in which features are applied, each with its features in their order. (`script-myanmar#apply-opentype-gsub-features/9,10,11,12,13,14,15,16,17,18,19,20`) -/
def substitution : List (String × List String) :=
  [("Localized forms", ["locl"]), ("Basic shaping forms", ["rphf", "pref", "blwf", "pstf"]),
  ("Presentation forms", ["pres", "abvs", "blws", "psts"])]

/-- The stages in which features are applied, each with its features in their order. (`script-myanmar#apply-opentype-gpos-features/4,5,6,7,8,9,10`) -/
def positioning : List (String × List String) :=
  [("Kerning", ["kern", "dist"]), ("Mark placement", ["mark", "mkmk"])]

/-- The features in the order in which they are applied. (`script-myanmar#features/7`) -/
def features : List ScriptFeature :=
  [⟨"locl", false, .optional⟩, ⟨"rphf", false, .required⟩, ⟨"pref", false, .required⟩, ⟨"blwf", false, .required⟩,
  ⟨"pstf", false, .required⟩, ⟨"pres", false, .optional⟩, ⟨"abvs", false, .optional⟩, ⟨"blws", false, .optional⟩,
  ⟨"psts", false, .optional⟩, ⟨"kern", true, .optional⟩, ⟨"dist", true, .required⟩, ⟨"mark", true, .optional⟩,
  ⟨"mkmk", true, .optional⟩]

/-- Characters that a font is to have. (`script-myanmar#recommended-glyphs/2`) -/
def recommended : List (Nat × String) :=
  [(0x200B, "Zero Width Space"), (0x200C, "Zero Width Non-Joiner"), (0x200D, "Zero Width Joiner"), (0x25CC, "Dotted Circle"),
  (0x002D, "Hyphen-minus"), (0x00A0, "No-break space"), (0x00D7, "Multiplication sign"), (0x2012, "Figure dash"), (0x2013, "En dash"),
  (0x2014, "Em dash"), (0x2015, "Horizontal bar"), (0x2022, "Bullet"), (0x25FB, "White medium square"), (0x25FC, "Black medium square"),
  (0x25FD, "White medium small square"), (0x25FE, "Black medium small square")]

/-- The tags of its script and languages, and their names. (`script-myanmar#appendix-writing-system-and-language-tags/11`) -/
def languages : List (String × String × String) :=
  [("mym2", "dflt", "default script handling"), ("mym2", "ARK ", "Rakhine-Marma (Arakanese)"), ("mym2", "BRM ", "Burmese"),
  ("mym2", "MON ", "Mon"), ("mym2", "KRN ", "Karen"), ("mym2", "QIN ", "Chin"), ("mym2", "SHN ", "Shan"), ("mym2", "PLG ", "Palaung"),
  ("mym2", "SAN ", "Sanskrit"), ("mym2", "PAL ", "Pali")]

end Myanmar

namespace Oriya

/-- Where characters are put in a syllable. (`script-oriya#character-reordering-classes-for-odia/1`) -/
def reordered : List Reordered :=
  [⟨.AfterMain, [(0x0B30, 0x0B30)], true⟩, ⟨.BeforeHalf, [(0x0B47, 0x0B47)], false⟩,
  ⟨.AfterMain, [(0x0B3F, 0x0B3F), (0x0B56, 0x0B56)], false⟩, ⟨.AfterSubscript, [(0x0B41, 0x0B43)], false⟩,
  ⟨.AfterPostscript, [(0x0B3E, 0x0B3E), (0x0B40, 0x0B40)], false⟩, ⟨.AfterPostscript, [(0x0B57, 0x0B57)], false⟩,
  ⟨.BeforeSubscript, [(0x0B01, 0x0B01)], false⟩]

/-- The stages in which features are applied, each with its features in their order. (`script-oriya#shaping-features/1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18`) -/
def substitution : List (String × List String) :=
  [("Localized forms", ["locl"]), ("Basic Shaping forms", ["nukt", "akhn", "rphf", "blwf", "pstf", "cjct"]),
  ("Presentation forms", ["pres", "abvs", "blws", "psts", "haln", "calt"])]

/-- The stages in which features are applied, each with its features in their order. (`script-oriya#positioning-features/1,2,3,4,5,6,7,8,9,10`) -/
def positioning : List (String × List String) :=
  [("Kerning", ["kern", "dist"]), ("Above-base marks", ["abvm"]), ("Below-base marks", ["blwm"])]

/-- The features in the order in which they are applied. (`script-oriya#features/10`) -/
def features : List ScriptFeature :=
  [⟨"locl", false, .required⟩, ⟨"nukt", false, .required⟩, ⟨"akhn", false, .required⟩, ⟨"rphf", false, .required⟩,
  ⟨"blwf", false, .required⟩, ⟨"pstf", false, .required⟩, ⟨"cjct", false, .required⟩, ⟨"pres", false, .required⟩,
  ⟨"abvs", false, .required⟩, ⟨"blws", false, .required⟩, ⟨"psts", false, .required⟩, ⟨"haln", false, .required⟩,
  ⟨"calt", false, .on⟩, ⟨"kern", true, .required⟩, ⟨"dist", true, .required⟩, ⟨"abvm", true, .required⟩,
  ⟨"blwm", true, .required⟩]

/-- The tags of its script and languages, and their names. (`script-oriya#appendix-a-writing-system-tags/11`) -/
def languages : List (String × String × String) :=
  [("ory2", "dflt", "default script handling"), ("ory2", "SAT ", "Santali"), ("ory2", "KUI ", "Kui"), ("ory2", "SAN ", "Sanskrit")]

end Oriya

namespace Sinhala

/-- The classes of its characters. (`script-sinhala#analyzing-the-characters/8`) -/
def classes : NamedClasses :=
  [("C", [(0x0D9A, 0x0DB1), (0x0DB3, 0x0DBB), (0x0DBD, 0x0DBD), (0x0DC0, 0x0DC6)]), ("IV", [(0x0D85, 0x0D96)]), ("H", [(0x0DCA, 0x0DCA)]),
  ("VM", [(0x0D82, 0x0D82), (0x0D83, 0x0D83)]),
  ("DV", [(0x0DCF, 0x0DD1), (0x0DD4, 0x0DD4), (0x0DD6, 0x0DD6), (0x0DD8, 0x0DD8), (0x0DDF, 0x0DDF), (0x0DF2, 0x0DF3), (0x0DD9, 0x0DD9), (0x0DDB, 0x0DDB), (0x0DD2, 0x0DD3), (0x0DDA, 0x0DDA), (0x0DDC, 0x0DDE)]),
  ("ZWJ", [(0x200D, 0x200D)])]

/-- The stages in which features are applied, each with its features in their order. (`script-sinhala#shaping-features/1,2,3,4,5,6,7,8,9,10,11,12,13`) -/
def substitution : List (String × List String) :=
  [("Localized forms", ["locl"]), ("Basic shaping forms", ["ccmp", "akhn", "rphf", "vatu", "pstf"]),
  ("Presentation forms", ["pres", "abvs", "blws", "psts"])]

/-- The stages in which features are applied, each with its features in their order. (`script-sinhala#apply-opentype-gpos-features/4,5,6,7,8,9,10`) -/
def positioning : List (String × List String) :=
  [("Kerning", ["kern", "dist"]), ("Mark placement", ["abvm", "blwm"])]

/-- The features in the order in which they are applied. (`script-sinhala#features/7`) -/
def features : List ScriptFeature :=
  [⟨"locl", false, .optional⟩, ⟨"ccmp", false, .optional⟩, ⟨"akhn", false, .required⟩, ⟨"rphf", false, .required⟩,
  ⟨"vatu", false, .required⟩, ⟨"pstf", false, .required⟩, ⟨"pres", false, .optional⟩, ⟨"abvs", false, .optional⟩,
  ⟨"blws", false, .optional⟩, ⟨"psts", false, .optional⟩, ⟨"kern", true, .optional⟩, ⟨"dist", true, .optional⟩,
  ⟨"abvm", true, .optional⟩, ⟨"blwm", true, .optional⟩]

/-- Characters that a font is to have. (`script-sinhala#recommended-glyphs/2`) -/
def recommended : List (Nat × String) :=
  [(0x200B, "Zero Width Space"), (0x200C, "Zero Width Non-Joiner"), (0x200D, "Zero Width Joiner"), (0x25CC, "Dotted Circle")]

/-- The tags of its script and languages, and their names. (`script-sinhala#appendix-writing-system-and-language-tags/10`) -/
def languages : List (String × String × String) :=
  [("sinh", "dflt", "default script handling"), ("sinh", "SNH ", "Sinhala"), ("sinh", "PAL ", "Pali"), ("sinh", "SAN ", "Sanskrit")]

end Sinhala

namespace Standard

/-- The stages in which features are applied, each with its features in their order. (`script-standard#shaping-features/1,2,3,4,5`) -/
def substitution : List (String × List String) :=
  [("Language forms", ["ccmp"]), ("Typographical forms", ["liga", "clig"])]

/-- The stages in which features are applied, each with its features in their order. (`script-standard#positioning-features/1,2,3,4,5,6`) -/
def positioning : List (String × List String) :=
  [("Kerning", ["kern"]), ("Mark to base", ["mark"]), ("Mark to Mark", ["mkmk"])]

/-- The features in the order in which they are applied. (`script-standard#features/10`) -/
def features : List ScriptFeature :=
  [⟨"ccmp", false, .optional⟩, ⟨"liga", false, .optional⟩, ⟨"clig", false, .optional⟩, ⟨"dist", true, .required⟩,
  ⟨"kern", true, .optional⟩, ⟨"mark", true, .required⟩, ⟨"mkmk", true, .required⟩]

/-- The tags of its script and languages, and their names. (`script-standard#appendix-writing-system-tags/10`) -/
def languages : List (String × String × String) :=
  [("latn", "dflt", "default script handling"), ("latn", "DAN ", "Danish"), ("latn", "NLD ", "Dutch"), ("latn", "ENG ", "English"),
  ("latn", "FOS ", "Faroese"), ("latn", "FIN ", "Finnish"), ("latn", "FLE ", "Flemish"), ("latn", "DEU ", "German"),
  ("latn", "ISL ", "Icelandic"), ("latn", "IRI ", "Irish"), ("latn", "ITA ", "Italian"), ("latn", "NOR ", "Norwegian"),
  ("latn", "PTG ", "Portuguese"), ("latn", "ESP ", "Spanish"), ("latn", "SVE ", "Swedish"), ("latn", "AFK ", "Afrikaans"),
  ("latn", "EUQ ", "Basque"), ("latn", "BRE ", "Breton"), ("latn", "CAT ", "Catalan"), ("latn", "HRV ", "Croatian"),
  ("latn", "CSY ", "Czech"), ("latn", "NTO ", "Esperanto"), ("latn", "ETI ", "Estonian"), ("latn", "FRA ", "French"),
  ("latn", "FRI ", "Frisian"), ("latn", "GRN ", "Greenlandic"), ("latn", "HUN ", "Hungarian"), ("latn", "LAT ", "Latin"),
  ("latn", "LVI ", "Latvian"), ("latn", "LTH ", "Lithuanian"), ("latn", "MTS ", "Maltese"), ("latn", "PLK ", "Polish"),
  ("latn", "PRO ", "Provencal"), ("latn", "RMS ", "Romansh"), ("latn", "ROM ", "Romanian"), ("latn", "ROY ", "Romany"),
  ("latn", "SKY ", "Slovak"), ("latn", "SLV ", "Slovenian"), ("latn", "LSB ", "Sorbian (Lower)"), ("latn", "USB ", "Sorbian (Upper)"),
  ("latn", "TRK ", "Turkish"), ("latn", "WEL ", "Welsh"), ("latn", "VIT ", "Vietnamese"), ("cyrl", "dflt", "default script handling"),
  ("cyrl", "RUS ", "Russian"), ("grek", "dflt", "default script handling"), ("grek", "COP ", "Coptic"), ("grek", "ELL ", "Greek"),
  ("armn", "dflt", "default script handling"), ("armn", "HYE ", "Armenian"), ("geor", "dflt", "default script handling"),
  ("geor", "KAT ", "Georgian"), ("runr", "dflt", "default script handling"), ("ogam", "dflt", "default script handling")]

end Standard

namespace Syriac

/-- The stages in which features are applied, each with its features in their order. (`script-syriac#shaping-features/1,2,3,4,5,6,7,8,9,10,11,12,13,14,15`) -/
def substitution : List (String × List String) :=
  [("Language forms", ["ccmp", "isol", "fina", "fin2", "fin3", "medi", "med2", "init", "rlig", "calt"]),
  ("Typographical forms", ["liga", "dlig"])]

/-- The stages in which features are applied, each with its features in their order. (`script-syriac#positioning-features/1,2,3,4,5,6`) -/
def positioning : List (String × List String) :=
  [("Kerning", ["kern"]), ("Mark to base", ["mark"]), ("Mark to mark", ["mkmk"])]

/-- The classes of its characters. (`script-syriac#invalid-combining-marks/17`) -/
def classes : NamedClasses :=
  [("DIAC1", [(0x0730, 0x0730), (0x0733, 0x0733), (0x0736, 0x0736), (0x073A, 0x073A), (0x073D, 0x073D)]),
  ("DIAC2", [(0x0731, 0x0731), (0x0734, 0x0734), (0x0737, 0x0737), (0x073B, 0x073B), (0x073E, 0x073E)]),
  ("DIAC3", [(0x0740, 0x0740), (0x0749, 0x0749), (0x074A, 0x074A)]), ("DIAC4", [(0x0732, 0x0732), (0x0735, 0x0735), (0x073F, 0x073F)]),
  ("DIAC5", [(0x0738, 0x0738), (0x0739, 0x0739), (0x073C, 0x073C)]), ("DIAC6", [(0x0741, 0x0741), (0x030A, 0x030A)]),
  ("DIAC7", [(0x0742, 0x0742), (0x0325, 0x0325)]), ("DIAC8", [(0x0747, 0x0747), (0x0303, 0x0303), (0x0304, 0x0304)]),
  ("DIAC9", [(0x0748, 0x0748), (0x032D, 0x032D), (0x032E, 0x032E), (0x0330, 0x0330), (0x0331, 0x0331)]), ("DIAC10", [(0x0308, 0x0308)]),
  ("DIAC11", [(0x0304, 0x0304)]), ("DIAC12", [(0x0307, 0x0307)]), ("DIAC13", [(0x0323, 0x0323)]), ("DIAC14", [(0x0743, 0x0743)]),
  ("DIAC15", [(0x0744, 0x0744)]), ("DIAC16", [(0x0745, 0x0745)]), ("DIAC17", [(0x0746, 0x0746)])]

/-- The features in the order in which they are applied. (`script-syriac#features/7`) -/
def features : List ScriptFeature :=
  [⟨"stch", false, .required⟩, ⟨"ccmp", false, .optional⟩, ⟨"isol", false, .optional⟩, ⟨"fina", false, .required⟩,
  ⟨"fin2", false, .required⟩, ⟨"fin3", false, .required⟩, ⟨"medi", false, .required⟩, ⟨"med2", false, .required⟩,
  ⟨"init", false, .required⟩, ⟨"rlig", false, .required⟩, ⟨"calt", false, .optional⟩, ⟨"liga", false, .optional⟩,
  ⟨"dlig", false, .optional⟩, ⟨"kern", true, .optional⟩, ⟨"mark", true, .optional⟩, ⟨"mkmk", true, .optional⟩]

/-- The tags of its script and languages, and their names. (`script-syriac#appendix-a-writing-system-tags/9`) -/
def languages : List (String × String × String) :=
  [("syrc", "dflt", "default script handling"), ("syrc", "SYR ", "Syriac")]

end Syriac

namespace Tamil

/-- Where characters are put in a syllable. (`script-tamil#character-reordering-classes-for-tamil/1`) -/
def reordered : List Reordered :=
  [⟨.AfterPostscript, [(0x0BB0, 0x0BB0)], true⟩, ⟨.BeforeMain, [(0x0BC6, 0x0BC8)], false⟩,
  ⟨.AfterSubscript, [(0x0BC0, 0x0BC0)], false⟩, ⟨.AfterPostscript, [(0x0BBF, 0x0BBF)], false⟩,
  ⟨.AfterPostscript, [(0x0BC1, 0x0BC1), (0x0BC2, 0x0BC2)], false⟩,
  ⟨.AfterPostscript, [(0x0BBE, 0x0BBE), (0x0BD7, 0x0BD7)], false⟩]

/-- The stages in which features are applied, each with its features in their order. (`script-tamil#shaping-features/1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16`) -/
def substitution : List (String × List String) :=
  [("Localized forms", ["locl"]), ("Basic Shaping forms", ["nukt", "akhn", "rphf", "pref", "half"]),
  ("Presentation forms", ["pres", "abvs", "blws", "psts", "haln", "calt"])]

/-- The stages in which features are applied, each with its features in their order. (`script-tamil#positioning-features/1,2,3,4,5,6,7,8,9,10`) -/
def positioning : List (String × List String) :=
  [("Kerning", ["kern", "dist"]), ("Above-base marks", ["abvm"]), ("Below-base marks", ["blwm"])]

/-- The features in the order in which they are applied. (`script-tamil#features/10`) -/
def features : List ScriptFeature :=
  [⟨"locl", false, .required⟩, ⟨"nukt", false, .required⟩, ⟨"akhn", false, .required⟩, ⟨"rphf", false, .required⟩,
  ⟨"pref", false, .required⟩, ⟨"half", false, .required⟩, ⟨"pres", false, .required⟩, ⟨"abvs", false, .required⟩,
  ⟨"blws", false, .required⟩, ⟨"psts", false, .required⟩, ⟨"haln", false, .required⟩, ⟨"calt", false, .on⟩,
  ⟨"kern", true, .required⟩, ⟨"dist", true, .required⟩, ⟨"abvm", true, .required⟩, ⟨"blwm", true, .required⟩]

/-- The tags of its script and languages, and their names. (`script-tamil#appendix-a-writing-system-tags/10`) -/
def languages : List (String × String × String) :=
  [("tml2", "dflt", "default script handling"), ("tml2", "TAM ", "Tamil")]

end Tamil

namespace Telugu

/-- Where characters are put in a syllable. (`script-telugu#character-reordering-classes-for-telugu/1`) -/
def reordered : List Reordered :=
  [⟨.AfterPostscript, [(0x0C30, 0x0C30)], true⟩, ⟨.BeforeSubscript, [(0x0C3E, 0x0C3E)], false⟩,
  ⟨.BeforeSubscript, [(0x0C3F, 0x0C3F), (0x0C40, 0x0C40), (0x0C46, 0x0C46), (0x0C47, 0x0C47), (0x0C4A, 0x0C4C), (0x0C55, 0x0C55)], false⟩,
  ⟨.BeforeSubscript, [(0x0C56, 0x0C56)], false⟩, ⟨.BeforeSubscript, [(0x0C41, 0x0C41), (0x0C42, 0x0C42)], false⟩,
  ⟨.AfterSubscript, [(0x0C43, 0x0C43), (0x0C44, 0x0C44)], false⟩]

/-- The stages in which features are applied, each with its features in their order. (`script-telugu#shaping-features/1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20`) -/
def substitution : List (String × List String) :=
  [("Localized forms", ["locl"]), ("Basic Shaping forms", ["nukt", "akhn", "rphf", "pref", "blwf", "half", "pstf", "cjct"]),
  ("Presentation forms", ["pres", "abvs", "blws", "psts", "haln", "calt"])]

/-- The stages in which features are applied, each with its features in their order. (`script-telugu#positioning-features/1,2,3,4,5,6,7,8,9,10`) -/
def positioning : List (String × List String) :=
  [("Kerning", ["kern", "dist"]), ("Above-base marks", ["abvm"]), ("Below-base marks", ["blwm"])]

/-- The features in the order in which they are applied. (`script-telugu#features/10`) -/
def features : List ScriptFeature :=
  [⟨"locl", false, .required⟩, ⟨"nukt", false, .required⟩, ⟨"akhn", false, .required⟩, ⟨"rphf", false, .required⟩,
  ⟨"pref", false, .required⟩, ⟨"blwf", false, .required⟩, ⟨"half", false, .required⟩, ⟨"pstf", false, .required⟩,
  ⟨"cjct", false, .required⟩, ⟨"pres", false, .required⟩, ⟨"abvs", false, .required⟩, ⟨"blws", false, .required⟩,
  ⟨"psts", false, .required⟩, ⟨"haln", false, .required⟩, ⟨"calt", false, .on⟩, ⟨"kern", true, .required⟩,
  ⟨"dist", true, .required⟩, ⟨"abvm", true, .required⟩, ⟨"blwm", true, .required⟩]

/-- The tags of its script and languages, and their names. (`script-telugu#appendix-a-writing-system-tags/9`) -/
def languages : List (String × String × String) :=
  [("telu", "dflt", "default script handling"), ("telu", "TEL ", "Telugu")]

end Telugu

namespace Thaana

/-- The stages in which features are applied, each with its features in their order. (`script-thaana#positioning-features/1,2,3,4`) -/
def positioning : List (String × List String) :=
  [("Kerning", ["kern"]), ("Mark to base", ["mark"])]

/-- The features in the order in which they are applied. (`script-thaana#features/7`) -/
def features : List ScriptFeature :=
  [⟨"kern", true, .optional⟩, ⟨"mark", true, .required⟩]

/-- The tags of its script and languages, and their names. (`script-thaana#appendix-a-writing-system-tags/9`) -/
def languages : List (String × String × String) :=
  [("thaa", "dflt", "default script handling"), ("thaa", "DIV ", "Dhivehi")]

end Thaana

namespace Thai

/-- The stages in which features are applied, each with its features in their order. (`script-thai#shaping-features/1,2`) -/
def substitution : List (String × List String) :=
  [("Language forms", ["ccmp"])]

/-- The stages in which features are applied, each with its features in their order. (`script-thai#positioning-features/1,2,3,4,5,6`) -/
def positioning : List (String × List String) :=
  [("Kerning", ["kern"]), ("Mark to base", ["mark"]), ("Mark to mark", ["mkmk"])]

/-- The classes of its characters. (`script-thai#invalid-combining-marks/17`) -/
def classes : NamedClasses :=
  [("ABOVE1", [(0x0E31, 0x0E31), (0x0E34, 0x0E34), (0x0E35, 0x0E35), (0x0E36, 0x0E36), (0x0E37, 0x0E37)]),
  ("ABOVE2", [(0x0E47, 0x0E47), (0x0E4D, 0x0E4D)]), ("ABOVE3", [(0x0E48, 0x0E48), (0x0E49, 0x0E49), (0x0E4A, 0x0E4A), (0x0E4B, 0x0E4B)]),
  ("ABOVE4", [(0x0E4C, 0x0E4C), (0x0E4E, 0x0E4E)]), ("BELOW1", [(0x0E38, 0x0E38), (0x0E39, 0x0E39)]), ("BELOW2", [(0x0E3A, 0x0E3A)]),
  ("AM", [(0x0E33, 0x0E33)])]

/-- The features in the order in which they are applied. (`script-thai#features/7`) -/
def features : List ScriptFeature :=
  [⟨"ccmp", false, .optional⟩, ⟨"kern", true, .optional⟩, ⟨"mark", true, .required⟩, ⟨"mkmk", true, .required⟩]

/-- The tags of its script and languages, and their names. (`script-thai#appendix-a-writing-system-tags/10`) -/
def languages : List (String × String × String) :=
  [("thai", "dflt", "default script handling"), ("thai", "KUY ", "Kuy"), ("thai", "PAL ", "Pali"), ("thai", "SAN ", "Sanskrit"),
  ("thai", "THA ", "Thai")]

end Thai

namespace Tibetan

/-- The classes of its characters, each with the class inside of it. (`script-tibetan#character-classifications/2`) -/
def classes : NamedClasses :=
  [("Letters (L) Head letters (Lh)", [(0x0F40, 0x0F6C), (0x0F88, 0x0F8C)]),
  ("Letters (L) Subjoined letters (Ls)", [(0x0F8D, 0x0F8F), (0x0F90, 0x0FBC)]),
  ("Vowel marks (V) Above-base (Va)", [(0x0F72, 0x0F72), (0x0F7A, 0x0F7D), (0x0F80, 0x0F80)]),
  ("Vowel marks (V) Below-base (Vb)", [(0x0F71, 0x0F71), (0x0F74, 0x0F74)]),
  ("Vowel marks (V) Compound vowels (Vc)", [(0x0F73, 0x0F73), (0x0F75, 0x0F79), (0x0F81, 0x0F81)]),
  ("Tibetan Digits (D)", [(0x0F20, 0x0F33)]),
  ("Modifiers (M) Letter modifiers (Ml)", [(0x0F35, 0x0F35), (0x0F37, 0x0F37), (0x0F39, 0x0F39), (0x0F7E, 0x0F7F), (0x0F82, 0x0F84), (0x0F86, 0x0F87), (0x0FC6, 0x0FC6)]),
  ("Modifiers (M) Digit modifiers (Md)", [(0x0F18, 0x0F19), (0x0F3E, 0x0F3F)]),
  ("Syllable delimiter (SD)", [(0x0F0B, 0x0F0C), (0x0F34, 0x0F34), (0x0FD2, 0x0FD2)]), ("Brackets", [(0x0F3C, 0x0F3D)]),
  ("Generic base character (GB)", [(0x00A0, 0x00A0), (0x00D7, 0x00D7), (0x2012, 0x2012), (0x2013, 0x2013), (0x2014, 0x2014), (0x2022, 0x2022), (0x25CC, 0x25CC), (0x25FB, 0x25FE)]),
  ("ZWJ/ZWNJ (ZJ)", [(0x200C, 0x200C), (0x200D, 0x200D)]),
  ("Tibetan Other (O)", [(0x0F00, 0x0F0A), (0x0F0D, 0x0F17), (0x0F1A, 0x0F1F), (0x0F36, 0x0F36), (0x0F38, 0x0F38), (0x0F3A, 0x0F3B), (0x0FBE, 0x0FC5), (0x0FC7, 0x0FD1), (0x0FD3, 0x0FDA)])]

/-- The stages in which features are applied, each with its features in their order. (`script-tibetan#shaping-features/1,2,3,4,5,6,7,8`) -/
def substitution : List (String × List String) :=
  [("Language forms", ["locl", "ccmp"]), ("Conjuncts and Typographical forms", ["abvs", "blws", "calt", "liga"])]

/-- The stages in which features are applied, each with its features in their order. (`script-tibetan#positioning-features/1,2,3,4,5`) -/
def positioning : List (String × List String) :=
  [("Typographical positioning", ["kern", "abvm", "blwm", "mkmk"])]

/-- The features in the order in which they are applied. (`script-tibetan#features/7`) -/
def features : List ScriptFeature :=
  [⟨"ccmp", false, .optional⟩, ⟨"abvs", false, .required⟩, ⟨"blws", false, .required⟩, ⟨"calt", false, .optional⟩,
  ⟨"liga", false, .optional⟩, ⟨"kern", true, .optional⟩, ⟨"abvm", true, .required⟩, ⟨"blwm", true, .required⟩,
  ⟨"mkmk", true, .optional⟩]

/-- The tags of its script and languages, and their names. (`script-tibetan#appendix-writing-system-and-language-tags/8`) -/
def languages : List (String × String × String) :=
  [("tibt", "dflt", "default script handling"), ("tibt", "TIB ", "Tibetan"), ("tibt", "SAN ", "Sanskrit"), ("tibt", "TSJ ", "Tshangla"),
  ("tibt", "XKF ", "Khengkha"), ("tibt", "KJZ ", "Bumthangkha"), ("tibt", "BLT ", "Balti"), ("tibt", "DZN ", "Bhutanese")]

end Tibetan

namespace Use

/-- Classes by the properties of Unicode that they follow from: one of the conditions of a row holds. (`script-use#character-classification/19`) -/
def derivations : List (String × List Condition) :=
  [("B", [{ joining := ["C", "D", "L", "R"] }, { syllabic := ["Number"] }, { syllabic := ["Avagraha"], category := ["Lo"] }, { syllabic := ["Bindu"], category := ["Lo"] }, { syllabic := ["Consonant"] }, { syllabic := ["Consonant_Final"], category := ["Lo"] }, { syllabic := ["Consonant_Head_Letter"] }, { syllabic := ["Consonant_Medial"], category := ["Lo"] }, { syllabic := ["Consonant_Subjoined"], category := ["Lo"] }, { syllabic := ["Tone_Letter"] }, { syllabic := ["Vowel"], category := ["Lo"] }, { syllabic := ["Vowel_Independent"] }, { syllabic := ["Vowel_Dependent"], category := ["Lo"] }]),
  ("CGJ", [{ characters := [(0x034F, 0x034F)] }]),
  ("CM", [{ syllabic := ["Nukta"] }, { syllabic := ["Gemination_Mark"] }, { syllabic := ["Consonant_Killer"] }, { syllabic := ["Symbol_Modifier"] }]),
  ("CS", [{ syllabic := ["Consonant_With_Stacker"] }]),
  ("F", [{ syllabic := ["Consonant_Final"], notCategory := ["Lo"] }, { syllabic := ["Consonant_Succeeding_Repha"] }]),
  ("FM", [{ syllabic := ["Syllable_Modifier"] }]), ("G", [{ syllabic := ["Hieroglyph"] }]),
  ("GB", [{ syllabic := ["Consonant_Placeholder"] }, { characters := [(0x2015, 0x2015), (0x2022, 0x2022), (0x25FB, 0x25FE)] }]),
  ("H", [{ syllabic := ["Virama"] }, { syllabic := ["Invisible_Stacker"] }]), ("HM", [{ syllabic := ["Hieroglyph_Modifier"] }]),
  ("HN", [{ syllabic := ["Number_Joiner"] }]), ("HR", [{ syllabic := ["Hieroglyph_Mirror"] }]),
  ("IND", [{ syllabic := ["Consonant_Dead"] }, { syllabic := ["Modifying_Letter"] }, { syllabic := ["Other"] }, { category := ["Po"], except_ := [(0x104E, 0x104E), (0x2022, 0x2022)] }]),
  ("J", [{ syllabic := ["Hieroglyph_Joiner"] }]), ("M", [{ syllabic := ["Consonant_Medial"], notCategory := ["Lo"] }]),
  ("N", [{ syllabic := ["Brahmi_Joining_Number"] }]), ("O", []),
  ("R", [{ syllabic := ["Consonant_Preceding_Repha"] }, { syllabic := ["Consonant_Prefixed"] }]),
  ("RK", [{ syllabic := ["Reordering_Killer"] }]), ("Rsv", []),
  ("S", [{ category := ["So"], except_ := [(0x25CC, 0x25CC)] }, { category := ["Sc"] }]),
  ("SB", [{ syllabic := ["Hieroglyph_Mark_Begin"] }, { syllabic := ["Hieroglyph_Segment_Begin"] }]),
  ("SE", [{ syllabic := ["Hieroglyph_Mark_End"] }, { syllabic := ["Hieroglyph_Segment_End"] }]),
  ("SUB", [{ syllabic := ["Consonant_Subjoined"], notCategory := ["Lo"] }]),
  ("V", [{ syllabic := ["Vowel"], notCategory := ["Lo"] }, { syllabic := ["Vowel_Dependent"], notCategory := ["Lo"] }, { syllabic := ["Pure_Killer"] }]),
  ("VM", [{ syllabic := ["Bindu"], notCategory := ["Lo"] }, { syllabic := ["Tone_Mark"] }, { syllabic := ["Cantillation_Mark"] }, { syllabic := ["Register_Shifter"] }, { syllabic := ["Visarga"] }]),
  ("VS", [{ characters := [(0xFE00, 0xFE0F)] }]), ("WJ", [{ characters := [(0x2060, 0x2060)] }]), ("ZWJ", [{ syllabic := ["Joiner"] }]),
  ("ZWNJ", [{ syllabic := ["Non_Joiner"] }])]

/-- Classes by the properties of Unicode that they follow from: one of the conditions of a row holds. (`script-use#character-classification/30`) -/
def positions : List (String × List Condition) :=
  [("CMAbv", [{ positional := ["Top"] }]), ("CMBlw", [{ positional := ["Bottom"] }]), ("FAbv", [{ positional := ["Top"] }]),
  ("FBlw", [{ positional := ["Bottom"] }]), ("FPst", [{ positional := ["Right"] }]), ("MAbv", [{ positional := ["Top"] }]),
  ("MBlw", [{ positional := ["Bottom"] }]), ("MPre", [{ positional := ["Left"] }]), ("MPst", [{ positional := ["Right"] }]),
  ("VAbv", [{ positional := ["Top"] }]), ("VAbv", [{ positional := ["Top_And_Bottom"] }]),
  ("VAbv", [{ positional := ["Top_And_Bottom_And_Right"] }]), ("VAbv", [{ positional := ["Top_And_Right"] }]),
  ("VBlw", [{ positional := ["Bottom"] }, { positional := ["Overstruck"] }]), ("VBlw", [{ positional := ["Bottom_And_Right"] }]),
  ("VPre", [{ positional := ["Left"] }]), ("VPre", [{ positional := ["Top_And_Left"] }]),
  ("VPre", [{ positional := ["Top_And_Left_And_Right"] }]), ("VPre", [{ positional := ["Left_And_Right"] }]),
  ("VPst", [{ positional := ["Right"] }]), ("VMAbv", [{ positional := ["Top"] }]),
  ("VMBlw", [{ positional := ["Bottom"] }, { positional := ["Overstruck"] }]), ("VMPre", [{ positional := ["Left"] }]),
  ("VMPst", [{ positional := ["Right"] }])]

/-- Characters that a font is to have. (`script-use#recommended-glyphs/2`) -/
def recommended : List (Nat × String) :=
  [(0x200B, "Zero Width Space"), (0x200C, "Zero Width Non-Joiner"), (0x200D, "Zero Width Joiner"), (0x25CC, "Dotted Circle"),
  (0x00A0, "No-break space"), (0x00D7, "Multiplication sign"), (0x2012, "Figure dash"), (0x2013, "En dash"), (0x2014, "Em dash"),
  (0x2015, "Horizontal bar"), (0x2022, "Bullet"), (0x25FB, "White medium square"), (0x25FC, "Black medium square"),
  (0x25FD, "White medium small square"), (0x25FE, "Black medium small square")]

/-- The tags of its script and languages, and their names. (`script-use#writing-system-and-language-tags/10`) -/
def languages : List (String × String × String) :=
  [("adlm", "", "ADLaM"), ("ahom", "", "Ahom"), ("bali", "", "Balinese"), ("batk", "", "Batak"), ("berf", "", "Beria Erfe"),
  ("bhks", "", "Bhaiksuki"), ("brah", "", "Brahmi"), ("bugi", "", "Buginese"), ("buhd", "", "Buhid"), ("cakm", "", "Chakma"),
  ("cham", "", "Cham"), ("chrs", "", "Chorasmian"), ("cpmn", "", "Cypro Minoan"), ("diak", "", "Dives Akuru"), ("dogr", "", "Dogra"),
  ("dupl", "", "Duployan"), ("egyp", "", "Egyptian Hieroglyphs"), ("elym", "", "Elymaic"), ("gara", "", "Garay"), ("gran", "", "Grantha"),
  ("gong", "", "Gunjala Gondi"), ("gukh", "", "Gurung Khema"), ("rohg", "", "Hanifi Rohingya"), ("hano", "", "Hanunoo"),
  ("java", "", "Javanese"), ("jurc", "", "Jurchen"), ("kthi", "", "Kaithi"), ("kawi", "", "Kawi"), ("kali", "", "Kayah Li"),
  ("khar", "", "Kharoshthi"), ("kits", "", "Khitan Small Script"), ("khoj", "", "Khojki"), ("sind", "", "Khudawadi"),
  ("krai", "", "Kirat Rai"), ("lepc", "", "Lepcha"), ("limb", "", "Limbu"), ("mahj", "", "Mahajani"), ("maka", "", "Makasar"),
  ("mand", "", "Mandaic"), ("mani", "", "Manichaean"), ("marc", "", "Marchen"), ("gonm", "", "Masaram Gondi"),
  ("medf", "", "Medefaidrin"), ("mtei", "", "Meitei Mayek"), ("plrd", "", "Miao"), ("modi", "", "Modi"), ("mong", "", "Mongolian"),
  ("mult", "", "Multani"), ("nagm", "", "Nag Mundari"), ("nand", "", "Nandinagari"), ("newa", "", "Newa"), ("nko ", "", "N’Ko"),
  ("hmnp", "", "Nyiakeng Puachue Hmong"), ("sogo", "", "Old Sogdian"), ("ougr", "", "Old Uyghur"), ("onao", "", "Ol Onal"),
  ("hmng", "", "Pahawh Hmong"), ("phag", "", "Phags-pa"), ("pcun", "", "Proto-Cuneiform"), ("phlp", "", "Psalter Pahlavi"),
  ("rjng", "", "Rejang"), ("saur", "", "Saurashtra"), ("seal", "", "Seal (“Small Seal”)"), ("shrd", "", "Sharada"),
  ("sidd", "", "Siddham"), ("sidt", "", "Sidetic"), ("sinh", "", "Sinhala"), ("sogd", "", "Sogdian"), ("soyo", "", "Soyombo"),
  ("sunu", "", "Sunuwar"), ("sund", "", "Sundanese"), ("sylo", "", "Syloti Nagri"), ("tglg", "", "Tagalog"), ("tagb", "", "Tagbanwa"),
  ("tale", "", "Tai Le"), ("lana", "", "Tai Tham"), ("tavt", "", "Tai Viet"), ("tayo", "", "Tai Yo"), ("takr", "", "Takri"),
  ("tnsa", "", "Tangsa"), ("tibt", "", "Tibetan"), ("tfng", "", "Tifinagh"), ("tirh", "", "Tirhuta"), ("todr", "", "Todhri"),
  ("tols", "", "Tolong Siki"), ("toto", "", "Toto"), ("tutg", "", "Tulu Tigalari"), ("vith", "", "Vithkuqi"), ("wcho", "", "Wancho"),
  ("yezi", "", "Yezidi"), ("zanb", "", "Zanabazar Square")]

end Use

end Fonts.Scripts
