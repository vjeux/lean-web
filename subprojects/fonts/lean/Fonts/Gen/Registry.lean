-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Layout.Registry

/-!
# The registries of tags

What the pages of the OpenType specification register: scripts, languages, baselines, axes, metadata, metrics that change, and
features with what their pages say of them.
-/

namespace Fonts.Registry

/-- The tags of baselines. (`baselinetags#/11`) -/
def baselines : List (String) :=
  [("hang"), ("icfb"), ("icft"), ("ideo"), ("idtp"), ("math"), ("romn")]

/-- The registered axes and their names. (`dvaraxisreg#registered-axis-tags/3`) -/
def axes : List (String × String) :=
  [("ital", "Italic"), ("opsz", "Optical Size"), ("slnt", "Slant"), ("wdth", "Width"), ("wght", "Weight")]

/-- `features_ae#tag-aalt/1` -/
def Feature.aalt : RegisteredFeature where
  tags := ["aalt"]
  name := "Access All Alternates"
  activation := .free
  gsub := [3]

/-- `features_ae#tag-abvf/1,11` -/
def Feature.abvf : RegisteredFeature where
  tags := ["abvf"]
  name := "Above-base Forms"
  activation := .always
  gsub := [1]

/-- `features_ae#tag-abvm/1,10` -/
def Feature.abvm : RegisteredFeature where
  tags := ["abvm"]
  name := "Above-base Mark Positioning"
  activation := .always
  gpos := [4, 5]

/-- `features_ae#tag-abvs/1,9` -/
def Feature.abvs : RegisteredFeature where
  tags := ["abvs"]
  name := "Above-base Substitutions"
  activation := .always
  gsub := [4]

/-- `features_ae#tag-afrc/1,8` -/
def Feature.afrc : RegisteredFeature where
  tags := ["afrc"]
  name := "Alternative Fractions"
  activation := .off
  gsub := [4]

/-- `features_ae#tag-akhn/1,9` -/
def Feature.akhn : RegisteredFeature where
  tags := ["akhn"]
  name := "Akhand"
  activation := .always
  gsub := [4]

/-- `features_ae#tag-apkn/1,12` -/
def Feature.apkn : RegisteredFeature where
  tags := ["apkn"]
  name := "Kerning for Alternate Proportional Widths"
  activation := .off

/-- `features_ae#tag-blwf/1,9` -/
def Feature.blwf : RegisteredFeature where
  tags := ["blwf"]
  name := "Below-base Forms"
  activation := .always
  gsub := [4]

/-- `features_ae#tag-blwm/1,9` -/
def Feature.blwm : RegisteredFeature where
  tags := ["blwm"]
  name := "Below-base Mark Positioning"
  activation := .always
  gpos := [4, 5]

/-- `features_ae#tag-blws/1,9` -/
def Feature.blws : RegisteredFeature where
  tags := ["blws"]
  name := "Below-base Substitutions"
  activation := .always
  gsub := [4]

/-- `features_ae#tag-calt/1,8` -/
def Feature.calt : RegisteredFeature where
  tags := ["calt"]
  name := "Contextual Alternates"
  activation := .on
  gsub := [6]

/-- `features_ae#tag-case/1` -/
def Feature.case : RegisteredFeature where
  tags := ["case"]
  name := "Case-sensitive Forms"
  activation := .free
  gsub := [1]
  gpos := [1]

/-- `features_ae#tag-ccmp/1,14` -/
def Feature.ccmp : RegisteredFeature where
  tags := ["ccmp"]
  name := "Glyph Composition / Decomposition"
  activation := .always
  gsub := [2, 4]

/-- `features_ae#tag-cfar/1,14` -/
def Feature.cfar : RegisteredFeature where
  tags := ["cfar"]
  name := "Conjunct Form After Ro"
  activation := .always
  gsub := [1]

/-- `features_ae#tag-chws/1,25,26` -/
def Feature.chws : RegisteredFeature where
  tags := ["chws"]
  name := "Contextual Half-width Spacing"
  activation := .on
  gpos := [2, 8]
  excludes := ["apkn", "fwid", "halt", "hwid", "kern", "palt", "pkna", "pnum", "pwid", "qwid", "tnum", "twid"]

/-- `features_ae#tag-cjct/1,14` -/
def Feature.cjct : RegisteredFeature where
  tags := ["cjct"]
  name := "Conjunct Forms"
  activation := .always
  gsub := [4]

/-- `features_ae#tag-clig/1,12` -/
def Feature.clig : RegisteredFeature where
  tags := ["clig"]
  name := "Contextual Ligatures"
  activation := .on
  gsub := [8]

/-- `features_ae#tag-cpct/1,8,10` -/
def Feature.cpct : RegisteredFeature where
  tags := ["cpct"]
  name := "Centered CJK Punctuation"
  activation := .off
  gpos := [1]
  excludes := ["fwid", "halt", "hwid", "palt", "tnum", "twid"]

/-- `features_ae#tag-cpsp/1,11` -/
def Feature.cpsp : RegisteredFeature where
  tags := ["cpsp"]
  name := "Capital Spacing"
  activation := .on
  gpos := [1]

/-- `features_ae#tag-cswh/1,11` -/
def Feature.cswh : RegisteredFeature where
  tags := ["cswh"]
  name := "Contextual Swash"
  activation := .off
  gsub := [3, 8]

/-- `features_ae#tag-curs/1,8` -/
def Feature.curs : RegisteredFeature where
  tags := ["curs"]
  name := "Cursive Positioning"
  activation := .always
  gpos := [3]

/-- `features_ae#tag-cv01--cv99/1,56` -/
def Feature.cv01 : RegisteredFeature where
  tags := ["cv01", "cv99"]
  name := "Character Variant 1 – Character Variant 99"
  activation := .off
  gsub := [3]

/-- `features_ae#tag-c2pc/1,11` -/
def Feature.c2pc : RegisteredFeature where
  tags := ["c2pc"]
  name := "Petite Capitals From Capitals"
  activation := .off
  gsub := [1]

/-- `features_ae#tag-c2sc/1,10` -/
def Feature.c2sc : RegisteredFeature where
  tags := ["c2sc"]
  name := "Small Capitals From Capitals"
  activation := .off
  gsub := [1]

/-- `features_ae#tag-dist/1,10` -/
def Feature.dist : RegisteredFeature where
  tags := ["dist"]
  name := "Distances"
  activation := .always
  gpos := [1]

/-- `features_ae#tag-dlig/1,10` -/
def Feature.dlig : RegisteredFeature where
  tags := ["dlig"]
  name := "Discretionary Ligatures"
  activation := .off
  gsub := [4]

/-- `features_ae#tag-dnom/1,8` -/
def Feature.dnom : RegisteredFeature where
  tags := ["dnom"]
  name := "Denominators"
  activation := .always
  gsub := [1]

/-- `features_ae#tag-dtls/1,10` -/
def Feature.dtls : RegisteredFeature where
  tags := ["dtls"]
  name := "Dotless Forms"
  activation := .always
  gsub := [1]

/-- `features_ae#tag-expt/1,12,13` -/
def Feature.expt : RegisteredFeature where
  tags := ["expt"]
  name := "Expert Forms"
  activation := .free
  gsub := [1]
  excludes := ["*"]
  exceptions := ["palt", "vert", "vpal", "vrt2"]

/-- `features_fj#tag-falt/1` -/
def Feature.falt : RegisteredFeature where
  tags := ["falt"]
  name := "Final Glyph on Line Alternates"
  activation := .free
  gsub := [1]

/-- `features_fj#tag-fin2/1,9` -/
def Feature.fin2 : RegisteredFeature where
  tags := ["fin2"]
  name := "Terminal Forms #2"
  activation := .always
  gsub := [1]

/-- `features_fj#tag-fin3/1,9` -/
def Feature.fin3 : RegisteredFeature where
  tags := ["fin3"]
  name := "Terminal Forms #3"
  activation := .always
  gsub := [5]

/-- `features_fj#tag-fina/2,18` -/
def Feature.fina : RegisteredFeature where
  tags := ["fina"]
  name := "Terminal Forms"
  activation := .always

/-- `features_fj#tag-flac/1,13` -/
def Feature.flac : RegisteredFeature where
  tags := ["flac"]
  name := "Flattened Accent Forms"
  activation := .always

/-- `features_fj#tag-frac/1,9` -/
def Feature.frac : RegisteredFeature where
  tags := ["frac"]
  name := "Fractions"
  activation := .off
  gsub := [1, 4]

/-- `features_fj#tag-fwid/1,9,12,13` -/
def Feature.fwid : RegisteredFeature where
  tags := ["fwid"]
  name := "Full Widths"
  activation := .off
  gsub := [1]
  gpos := [1]
  excludes := ["apkn", "chws", "halt", "hwid", "kern", "palt", "pkna", "pnum", "pwid", "qwid", "tnum", "twid"]

/-- `features_fj#tag-half/1,8` -/
def Feature.half : RegisteredFeature where
  tags := ["half"]
  name := "Half Forms"
  activation := .always
  gsub := [4]

/-- `features_fj#tag-haln/1,8` -/
def Feature.haln : RegisteredFeature where
  tags := ["haln"]
  name := "Halant Forms"
  activation := .always
  gsub := [4]

/-- `features_fj#tag-halt/1,17,18` -/
def Feature.halt : RegisteredFeature where
  tags := ["halt"]
  name := "Alternate Half Widths"
  activation := .on
  gpos := [1]
  excludes := ["apkn", "chws", "fwid", "hwid", "kern", "palt", "pkna", "pnum", "pwid", "qwid", "tnum", "twid"]

/-- `features_fj#tag-hist/1,11` -/
def Feature.hist : RegisteredFeature where
  tags := ["hist"]
  name := "Historical Forms"
  activation := .off
  gsub := [1]

/-- `features_fj#tag-hkna/1,13` -/
def Feature.hkna : RegisteredFeature where
  tags := ["hkna"]
  name := "Horizontal Kana Alternates"
  activation := .off
  gsub := [1]

/-- `features_fj#tag-hlig/1,9` -/
def Feature.hlig : RegisteredFeature where
  tags := ["hlig"]
  name := "Historical Ligatures"
  activation := .off
  gsub := [4]

/-- `features_fj#tag-hngl-deprecated/1,13,17,18` -/
def Feature.hngl : RegisteredFeature where
  tags := ["hngl"]
  name := "Hangul"
  activation := .off
  gsub := [1, 3]
  excludes := ["*"]
  exceptions := ["palt", "vert", "vrt2"]

/-- `features_fj#tag-hojo/1,10,12` -/
def Feature.hojo : RegisteredFeature where
  tags := ["hojo"]
  name := "Hojo Kanji Forms (JIS X 0212-1990 Kanji Forms)"
  activation := .off
  gsub := [1]
  excludes := ["jp78", "jp83", "jp90", "nlck"]

/-- `features_fj#tag-hwid/1,9,12,13` -/
def Feature.hwid : RegisteredFeature where
  tags := ["hwid"]
  name := "Half Widths"
  activation := .off
  gsub := [1]
  gpos := [1]
  excludes := ["apkn", "chws", "fwid", "halt", "kern", "palt", "pkna", "pnum", "pwid", "qwid", "tnum", "twid"]

/-- `features_fj#tag-init/2,18` -/
def Feature.init : RegisteredFeature where
  tags := ["init"]
  name := "Initial Forms"
  activation := .always

/-- `features_fj#tag-isol/2,22` -/
def Feature.isol : RegisteredFeature where
  tags := ["isol"]
  name := "Isolated Forms"
  activation := .always

/-- `features_fj#tag-ital/1` -/
def Feature.ital : RegisteredFeature where
  tags := ["ital"]
  name := "Italics"
  activation := .free
  gsub := [1]

/-- `features_fj#tag-jalt/1` -/
def Feature.jalt : RegisteredFeature where
  tags := ["jalt"]
  name := "Justification Alternates"
  activation := .free
  gsub := [1]

/-- `features_fj#tag-jp78/1,13,15,16` -/
def Feature.jp78 : RegisteredFeature where
  tags := ["jp78"]
  name := "JIS78 Forms"
  activation := .off
  gsub := [1, 3]
  excludes := ["*"]
  exceptions := ["palt", "vert", "vpal", "vrt2"]

/-- `features_fj#tag-jp83/1,8,10,11` -/
def Feature.jp83 : RegisteredFeature where
  tags := ["jp83"]
  name := "JIS83 Forms"
  activation := .off
  gsub := [1]
  excludes := ["*"]
  exceptions := ["palt", "vert", "vpal", "vrt2"]

/-- `features_fj#tag-jp90/1,11,13,14` -/
def Feature.jp90 : RegisteredFeature where
  tags := ["jp90"]
  name := "JIS90 Forms"
  activation := .off
  gsub := [1]
  excludes := ["*"]
  exceptions := ["palt", "vert", "vpal", "vrt2"]

/-- `features_fj#tag-jp04/1,8,10` -/
def Feature.jp04 : RegisteredFeature where
  tags := ["jp04"]
  name := "JIS2004 Forms"
  activation := .off
  gsub := [1]
  excludes := ["jp78", "jp83", "jp90", "nlck"]

/-- `features_ko#tag-kern/1,25` -/
def Feature.kern : RegisteredFeature where
  tags := ["kern"]
  name := "Kerning"
  activation := .on
  gpos := [2, 8]

/-- `features_ko#tag-lfbd/1,8` -/
def Feature.lfbd : RegisteredFeature where
  tags := ["lfbd"]
  name := "Left Bounds"
  activation := .off
  gpos := [1]

/-- `features_ko#tag-liga/1,10` -/
def Feature.liga : RegisteredFeature where
  tags := ["liga"]
  name := "Standard Ligatures"
  activation := .on
  gsub := [4]

/-- `features_ko#tag-ljmo/1,9` -/
def Feature.ljmo : RegisteredFeature where
  tags := ["ljmo"]
  name := "Leading Jamo Forms"
  activation := .always
  gsub := [1]

/-- `features_ko#tag-lnum/1,10,15` -/
def Feature.lnum : RegisteredFeature where
  tags := ["lnum"]
  name := "Lining Figures"
  activation := .off
  gsub := [1]
  excludes := ["onum"]

/-- `features_ko#tag-locl/1,15` -/
def Feature.locl : RegisteredFeature where
  tags := ["locl"]
  name := "Localized Forms"
  activation := .always
  gsub := [1]

/-- `features_ko#tag-ltra/1,6` -/
def Feature.ltra : RegisteredFeature where
  tags := ["ltra"]
  name := "Left-to-right Alternates"
  activation := .always
  gsub := [1]

/-- `features_ko#tag-ltrm/1,8` -/
def Feature.ltrm : RegisteredFeature where
  tags := ["ltrm"]
  name := "Left-to-right Mirrored Forms"
  activation := .always
  gsub := [1]

/-- `features_ko#tag-mark/1,8` -/
def Feature.mark : RegisteredFeature where
  tags := ["mark"]
  name := "Mark Positioning"
  activation := .always

/-- `features_ko#tag-med2/1,9` -/
def Feature.med2 : RegisteredFeature where
  tags := ["med2"]
  name := "Medial Forms #2"
  activation := .always
  gsub := [1]

/-- `features_ko#tag-medi/2,15` -/
def Feature.medi : RegisteredFeature where
  tags := ["medi"]
  name := "Medial Forms"
  activation := .always

/-- `features_ko#tag-mgrk/1,9` -/
def Feature.mgrk : RegisteredFeature where
  tags := ["mgrk"]
  name := "Mathematical Greek"
  activation := .off
  gsub := [1]

/-- `features_ko#tag-mkmk/1,9` -/
def Feature.mkmk : RegisteredFeature where
  tags := ["mkmk"]
  name := "Mark to Mark Positioning"
  activation := .always
  gpos := [6]

/-- `features_ko#tag-mset/1,11` -/
def Feature.mset : RegisteredFeature where
  tags := ["mset"]
  name := "Mark Positioning via Substitution"
  activation := .always

/-- `features_ko#tag-nalt/1,12,17,18` -/
def Feature.nalt : RegisteredFeature where
  tags := ["nalt"]
  name := "Alternate Annotation Forms"
  activation := .off
  gsub := [1, 3]
  excludes := ["*"]
  exceptions := ["vert", "vrt2"]

/-- `features_ko#tag-nlck/1,8,10` -/
def Feature.nlck : RegisteredFeature where
  tags := ["nlck"]
  name := "NLC Kanji Forms"
  activation := .off
  gsub := [1]
  excludes := ["jp78", "jp83", "jp90"]

/-- `features_ko#tag-nukt/1,8` -/
def Feature.nukt : RegisteredFeature where
  tags := ["nukt"]
  name := "Nukta Forms"
  activation := .always
  gsub := [4]

/-- `features_ko#tag-numr/1,9` -/
def Feature.numr : RegisteredFeature where
  tags := ["numr"]
  name := "Numerators"
  activation := .always
  gsub := [1]

/-- `features_ko#tag-onum/1,9` -/
def Feature.onum : RegisteredFeature where
  tags := ["onum"]
  name := "Oldstyle Figures"
  activation := .off
  gsub := [1]

/-- `features_ko#tag-opbd-deprecated/1,12` -/
def Feature.opbd : RegisteredFeature where
  tags := ["opbd"]
  name := "Optical Bounds"
  activation := .on
  gpos := [1]

/-- `features_ko#tag-ordn/1,11` -/
def Feature.ordn : RegisteredFeature where
  tags := ["ordn"]
  name := "Ordinals"
  activation := .off
  gsub := [4, 6]

/-- `features_ko#tag-ornm/1,14,19` -/
def Feature.ornm : RegisteredFeature where
  tags := ["ornm"]
  name := "Ornaments"
  activation := .off
  gsub := [1, 3]
  excludes := ["GSUB"]

/-- `features_pt#tag-palt/1,12,15` -/
def Feature.palt : RegisteredFeature where
  tags := ["palt"]
  name := "Proportional Alternate Widths"
  activation := .off
  gpos := [1]
  excludes := ["chws", "fwid", "halt", "hwid", "pwid", "qwid", "twid"]

/-- `features_pt#tag-pcap/1,21` -/
def Feature.pcap : RegisteredFeature where
  tags := ["pcap"]
  name := "Petite Capitals"
  activation := .off
  gsub := [1]

/-- `features_pt#tag-pkna/1,8,11` -/
def Feature.pkna : RegisteredFeature where
  tags := ["pkna"]
  name := "Proportional Kana"
  activation := .off
  gsub := [1]
  excludes := ["chws", "fwid", "halt", "hwid", "palt", "pwid", "qwid", "twid"]

/-- `features_pt#tag-pnum/1,10` -/
def Feature.pnum : RegisteredFeature where
  tags := ["pnum"]
  name := "Proportional Figures"
  activation := .off
  gsub := [1]

/-- `features_pt#tag-pref/1,14` -/
def Feature.pref : RegisteredFeature where
  tags := ["pref"]
  name := "Pre-base Forms"
  activation := .always
  gsub := [4]

/-- `features_pt#tag-pres/1,12` -/
def Feature.pres : RegisteredFeature where
  tags := ["pres"]
  name := "Pre-base Substitutions"
  activation := .always
  gsub := [4, 5]

/-- `features_pt#tag-pstf/1,9` -/
def Feature.pstf : RegisteredFeature where
  tags := ["pstf"]
  name := "Post-base Forms"
  activation := .always
  gsub := [4]

/-- `features_pt#tag-psts/1,9` -/
def Feature.psts : RegisteredFeature where
  tags := ["psts"]
  name := "Post-base Substitutions"
  activation := .always
  gsub := [4]

/-- `features_pt#tag-pwid/1,12` -/
def Feature.pwid : RegisteredFeature where
  tags := ["pwid"]
  name := "Proportional Widths"
  activation := .free
  gsub := [1]
  excludes := ["chws", "fwid", "halt", "hwid", "palt", "pkna", "pnum", "qwid", "tnum", "twid"]

/-- `features_pt#tag-qwid/1,8,11,12` -/
def Feature.qwid : RegisteredFeature where
  tags := ["qwid"]
  name := "Quarter Widths"
  activation := .off
  gsub := [1]
  gpos := [1]
  excludes := ["apkn", "chws", "fwid", "halt", "hwid", "kern", "palt", "pkna", "pnum", "pwid", "tnum", "twid"]

/-- `features_pt#tag-rand/1,9` -/
def Feature.rand : RegisteredFeature where
  tags := ["rand"]
  name := "Randomize"
  activation := .on
  gsub := [3]

/-- `features_pt#tag-rclt/1,11` -/
def Feature.rclt : RegisteredFeature where
  tags := ["rclt"]
  name := "Required Contextual Alternates"
  activation := .always
  gsub := [6]

/-- `features_pt#tag-rkrf/1,13` -/
def Feature.rkrf : RegisteredFeature where
  tags := ["rkrf"]
  name := "Rakar Forms"
  activation := .always
  gsub := [4]

/-- `features_pt#tag-rlig/1,12` -/
def Feature.rlig : RegisteredFeature where
  tags := ["rlig"]
  name := "Required Ligatures"
  activation := .always
  gsub := [4]

/-- `features_pt#tag-rphf/1,9` -/
def Feature.rphf : RegisteredFeature where
  tags := ["rphf"]
  name := "Reph Form"
  activation := .always
  gsub := [4]

/-- `features_pt#tag-rtbd/1,8` -/
def Feature.rtbd : RegisteredFeature where
  tags := ["rtbd"]
  name := "Right Bounds"
  activation := .off
  gpos := [1]

/-- `features_pt#tag-rtla/1,7` -/
def Feature.rtla : RegisteredFeature where
  tags := ["rtla"]
  name := "Right-to-left Alternates"
  activation := .always
  gsub := [1]

/-- `features_pt#tag-rtlm/1,8` -/
def Feature.rtlm : RegisteredFeature where
  tags := ["rtlm"]
  name := "Right-to-left Mirrored Forms"
  activation := .always
  gsub := [1]

/-- `features_pt#tag-ruby/1,12` -/
def Feature.ruby : RegisteredFeature where
  tags := ["ruby"]
  name := "Ruby Notation Forms"
  activation := .off
  gsub := [1]

/-- `features_pt#tag-rvrn/1,32` -/
def Feature.rvrn : RegisteredFeature where
  tags := ["rvrn"]
  name := "Required Variation Alternates"
  activation := .always
  gsub := [1]

/-- `features_pt#tag-salt/1,13` -/
def Feature.salt : RegisteredFeature where
  tags := ["salt"]
  name := "Stylistic Alternates"
  activation := .off
  gsub := [1, 3]

/-- `features_pt#tag-sinf/1,8` -/
def Feature.sinf : RegisteredFeature where
  tags := ["sinf"]
  name := "Scientific Inferiors"
  activation := .off
  gsub := [1]

/-- `features_pt#tag-size/3,49` -/
def Feature.size : RegisteredFeature where
  tags := ["size"]
  name := "Optical size"
  activation := .on

/-- `features_pt#tag-smcp/1,19` -/
def Feature.smcp : RegisteredFeature where
  tags := ["smcp"]
  name := "Small Capitals"
  activation := .off
  gsub := [1]

/-- `features_pt#tag-smpl/1,10,12,13,14` -/
def Feature.smpl : RegisteredFeature where
  tags := ["smpl"]
  name := "Simplified Forms"
  activation := .off
  gsub := [1]
  excludes := ["*", "tnam", "trad"]
  exceptions := ["palt", "vert", "vrt2"]

/-- `features_pt#tag-ss01---ss20/1,23` -/
def Feature.ss01 : RegisteredFeature where
  tags := ["ss01", "ss20"]
  name := "Stylistic Set 1 - Stylistic Set 20"
  activation := .off
  gsub := [1]

/-- `features_pt#tag-ssty/1,19` -/
def Feature.ssty : RegisteredFeature where
  tags := ["ssty"]
  name := "Math Script-style Alternates"
  activation := .always
  gsub := [3]

/-- `features_pt#tag-stch/1,20` -/
def Feature.stch : RegisteredFeature where
  tags := ["stch"]
  name := "Stretching Glyph Decomposition"
  activation := .always
  gsub := [2]

/-- `features_pt#tag-subs/1,9` -/
def Feature.subs : RegisteredFeature where
  tags := ["subs"]
  name := "Subscript"
  activation := .off
  gsub := [1]
  gpos := [1]

/-- `features_pt#tag-sups/1,9` -/
def Feature.sups : RegisteredFeature where
  tags := ["sups"]
  name := "Superscript"
  activation := .off
  gsub := [1]

/-- `features_pt#tag-swsh/1,12` -/
def Feature.swsh : RegisteredFeature where
  tags := ["swsh"]
  name := "Swash"
  activation := .off
  gsub := [1, 3]

/-- `features_pt#tag-titl/1,8` -/
def Feature.titl : RegisteredFeature where
  tags := ["titl"]
  name := "Titling"
  activation := .off
  gsub := [1]

/-- `features_pt#tag-tjmo/1,9` -/
def Feature.tjmo : RegisteredFeature where
  tags := ["tjmo"]
  name := "Trailing Jamo Forms"
  activation := .always
  gsub := [1]

/-- `features_pt#tag-tnam/1,11,14` -/
def Feature.tnam : RegisteredFeature where
  tags := ["tnam"]
  name := "Traditional Name Forms"
  activation := .off
  gsub := [1]
  excludes := ["smpl", "trad"]

/-- `features_pt#tag-tnum/1,10` -/
def Feature.tnum : RegisteredFeature where
  tags := ["tnum"]
  name := "Tabular Figures"
  activation := .off
  gsub := [1]

/-- `features_pt#tag-trad/1,14,20` -/
def Feature.trad : RegisteredFeature where
  tags := ["trad"]
  name := "Traditional Forms"
  activation := .off
  gsub := [1, 3]
  excludes := ["smpl", "tnam"]

/-- `features_pt#tag-twid/1,8,11,12` -/
def Feature.twid : RegisteredFeature where
  tags := ["twid"]
  name := "Third Widths"
  activation := .off
  gsub := [1]
  gpos := [1]
  excludes := ["apkn", "chws", "fwid", "halt", "hwid", "kern", "palt", "pkna", "pnum", "pwid", "qwid", "tnum"]

/-- `features_uz#tag-unic/1,12` -/
def Feature.unic : RegisteredFeature where
  tags := ["unic"]
  name := "Unicase"
  activation := .off
  gsub := [1]

/-- `features_uz#tag-valt/1,11,13,14` -/
def Feature.valt : RegisteredFeature where
  tags := ["valt"]
  name := "Alternate Vertical Metrics"
  activation := .on
  gpos := [1]
  excludes := ["vapk", "vhal", "vkrn", "vpal"]

/-- `features_uz#tag-vapk/1,11` -/
def Feature.vapk : RegisteredFeature where
  tags := ["vapk"]
  name := "Kerning for Alternate Proportional Vertical Metrics"
  activation := .off

/-- `features_uz#tag-vatu/1,12` -/
def Feature.vatu : RegisteredFeature where
  tags := ["vatu"]
  name := "Vattu Variants"
  activation := .always
  gsub := [4]

/-- `features_uz#tag-vchw/1,24,25` -/
def Feature.vchw : RegisteredFeature where
  tags := ["vchw"]
  name := "Vertical Contextual Half-width Spacing"
  activation := .on
  gpos := [2, 8]
  excludes := ["valt", "vapk", "vhal", "vkrn", "vpal"]

/-- `features_uz#tag-vert/1,11` -/
def Feature.vert : RegisteredFeature where
  tags := ["vert"]
  name := "Vertical Alternates"
  activation := .on
  gsub := [1]

/-- `features_uz#tag-vhal/1,8,12,13` -/
def Feature.vhal : RegisteredFeature where
  tags := ["vhal"]
  name := "Alternate Vertical Half Metrics"
  activation := .off
  gpos := [1]
  excludes := ["valt", "vapk", "vkrn", "vpal"]

/-- `features_uz#tag-vjmo/1,9` -/
def Feature.vjmo : RegisteredFeature where
  tags := ["vjmo"]
  name := "Vowel Jamo Forms"
  activation := .always
  gsub := [1]

/-- `features_uz#tag-vkna/1,13` -/
def Feature.vkna : RegisteredFeature where
  tags := ["vkna"]
  name := "Vertical Kana Alternates"
  activation := .off
  gsub := [1]

/-- `features_uz#tag-vkrn/1,24` -/
def Feature.vkrn : RegisteredFeature where
  tags := ["vkrn"]
  name := "Vertical Kerning"
  activation := .on
  gpos := [2, 8]

/-- `features_uz#tag-vpal/1,11,14` -/
def Feature.vpal : RegisteredFeature where
  tags := ["vpal"]
  name := "Proportional Alternate Vertical Metrics"
  activation := .off
  gpos := [1]
  excludes := ["valt", "vchw", "vhal"]

/-- `features_uz#tag-vrt2/1,17` -/
def Feature.vrt2 : RegisteredFeature where
  tags := ["vrt2"]
  name := "Vertical Alternates and Rotation"
  activation := .on
  gsub := [1]

/-- `features_uz#tag-vrtr/1,10` -/
def Feature.vrtr : RegisteredFeature where
  tags := ["vrtr"]
  name := "Vertical Alternates for Rotation"
  activation := .on
  gsub := [1]

/-- `features_uz#tag-zero/1,12` -/
def Feature.zero : RegisteredFeature where
  tags := ["zero"]
  name := "Slashed Zero"
  activation := .free
  gsub := [1]
  excludes := ["onum"]

/-- The fields of the table that `MVAR` can change, each with its tag. (`hhea#hhea-table-and-opentype-font-variations/4`) -/
def hheaMetrics : List (String × String) :=
  [("hcof", "caretOffset"), ("hcrs", "caretSlopeRise"), ("hcrn", "caretSlopeRun")]

/-- The tag of each language system, its name, and the languages of ISO 639 that it is for, or what else the page says of it. (`languagetags#/35`) -/
def languages : List (String × String × String) :=
  [("AAQ ", "Eastern Abenaki", "aaq"), ("ABA ", "Abaza", "abq"), ("ABK ", "Abkhazian", "abk"), ("ACH ", "Acholi", "ach"),
  ("ACR ", "Achi", "acr"), ("ACY ", "Cypriot Arabic", "acy"), ("ADY ", "Adyghe", "ady"), ("AFK ", "Afrikaans", "afr"),
  ("AFR ", "Afar", "aar"), ("AGW ", "Agaw", "ahg"), ("AIO ", "Aiton", "aio"), ("AKA ", "Akan", "aka, fat, twi"),
  ("AKB ", "Batak Angkola", "akb"), ("ALS ", "Alsatian", "gsw"), ("ALT ", "Altai", "atv, alt"), ("AMH ", "Amharic", "amh"),
  ("ANG ", "Anglo-Saxon", "ang"),
  ("APPH", "Phonetic transcription—Americanist conventions", "Cf. BCP 47 variant subtag “fonnapa” (see https://www.iana.org/assignments/lang-subtags-templates/fonnapa.txt)"),
  ("ARA ", "Arabic", "ara"), ("ARG ", "Aragonese", "arg"), ("ARI ", "Aari", "aiw"), ("ARK ", "Rakhine", "mhv, rmz, rki"),
  ("ASM ", "Assamese", "asm"), ("AST ", "Asturian", "ast"),
  ("ATH ", "Athapaskan languages", "aht, apa, apk, apj, apl, apm, apw, ath, bea, sek, bcr, caf, chp, clc, coq, crx, ctc, den, dgr, gce, gwi, haa, hoi, hup, ing, kkz, koy, ktw, kuu, mvb, nav, qwt, scs, srs, taa, tau, tcb, tce, tfn, tgx, tht, tol, ttm, tuu, txc, wlk, xup, xsl"),
  ("ATS ", "Gros Ventre (Atsina)", "ats"), ("AVN ", "Avatime", "avn"), ("AVR ", "Avar", "ava"), ("AWA ", "Awadhi", "awa"),
  ("AYM ", "Aymara", "aym"), ("AZB ", "Torki", "azb"), ("AZE ", "Azerbaijani", "aze"), ("BAD ", "Badaga", "bfq"),
  ("BAD0", "Banda", "bad, bbp, bfl, bjo, bpd, bqk, gox, kuw, liy, lna, lnl, mnh, nue, nuu, tor, yaj, zmz"),
  ("BAG ", "Baghelkhandi", "bfy"), ("BAL ", "Balkar", "krc"), ("BAN ", "Balinese", "ban"), ("BAR ", "Bavarian", "bar"),
  ("BAU ", "Baulé", "bci"), ("BBC ", "Batak Toba", "bbc"),
  ("BBR ", "Berber", "auj, ber, cnu, gha, gho, grr, jbe, jbn, kab, mzb, oua, rif, sds, shi, shy, siz, sjs, swn, taq, tez, thv, thz, tia, tjo, tmh, ttq, tzm, zen, zgh"),
  ("BCH ", "Bench", "bcq"), ("BCR ", "Bible Cree", ""), ("BDC ", "Emberá-Baudó", "bdc"), ("BDY ", "Bandjalang", "bdy"),
  ("BEL ", "Belarusian", "bel"), ("BEM ", "Bemba", "bem"), ("BEN ", "Bangla", "ben"), ("BGC ", "Haryanvi", "bgc"),
  ("BGQ ", "Bagri", "bgq"), ("BGR ", "Bulgarian", "bul"), ("BHI ", "Bhili", "bhi, bhb"), ("BHO ", "Bhojpuri", "bho"),
  ("BIK ", "Bikol", "bik, bhk, bcl, bto, cts, bln, fbl, lbl, rbl, ubl"), ("BIL ", "Bilen", "byn"), ("BIS ", "Bislama", "bis"),
  ("BJJ ", "Kanauji", "bjj"), ("BKF ", "Blackfoot", "bla"), ("BLI ", "Baluchi", "bal"), ("BLK ", "Pa’o Karen", "blk"),
  ("BLN ", "Balante", "bjt, ble"), ("BLT ", "Balti", "bft"), ("BMB ", "Bambara (Bamanankan)", "bam"),
  ("BML ", "Bamileke", "bai, bbj, bko, byv, fmp, jgo, nla, nnh, nnz, nwe, xmg, ybb"), ("BOS ", "Bosnian", "bos"),
  ("BPY ", "Bishnupriya Manipuri", "bpy"), ("BRE ", "Breton", "bre"), ("BRH ", "Brahui", "brh"), ("BRI ", "Braj Bhasha", "bra"),
  ("BRM ", "Burmese", "mya"), ("BRX ", "Bodo", "brx"), ("BSH ", "Bashkir", "bak"), ("BSK ", "Burushaski", "bsk"),
  ("BTD ", "Batak Dairi (Pakpak)", "btd"), ("BTI ", "Beti", "btb, beb, bum, bxp, eto, ewo, mct"),
  ("BTK ", "Batak languages", "akb, bbc, btd, btk, btm, bts, btx, btz"), ("BTM ", "Batak Mandailing", "btm"),
  ("BTS ", "Batak Simalungun", "bts"), ("BTX ", "Batak Karo", "btx"), ("BTZ ", "Batak Alas-Kluet", "btz"), ("BUG ", "Bugis", "bug"),
  ("BYV ", "Medumba", "byv"), ("CAK ", "Kaqchikel", "cak"), ("CAT ", "Catalan", "cat"), ("CAY ", "Cayuga", "cay"),
  ("CBG ", "Chimila", "cbg"), ("CBK ", "Zamboanga Chavacano", "cbk"),
  ("CCHN", "Chinantec", "cco, chj, chq, chz, cle, cnl, cnt, cpa, csa, cso, cte, ctl, cuc, cvn"), ("CEB ", "Cebuano", "ceb"),
  ("CGG ", "Chiga", "cgg"), ("CHA ", "Chamorro", "cha"), ("CHE ", "Chechen", "che"), ("CHG ", "Chaha Gurage", "sgw"),
  ("CHH ", "Chattisgarhi", "hne"), ("CHI ", "Chichewa (Chewa, Nyanja)", "nya"), ("CHK ", "Chukchi", "ckt"), ("CHK0", "Chuukese", "chk"),
  ("CHO ", "Choctaw", "cho"), ("CHP ", "Chipewyan", "chp"), ("CHR ", "Cherokee", "chr"), ("CHU ", "Chuvash", "chv"),
  ("CHY ", "Cheyenne", "chy"), ("CJA ", "Western Cham", "cja"), ("CJM ", "Eastern Cham", "cjm"), ("CMI ", "Emberá-Chamí", "cmi"),
  ("CMR ", "Comorian", "swb, wlc, wni, zdj"), ("COO ", "Comox", "coo"), ("COP ", "Coptic", "cop"), ("COR ", "Cornish", "cor"),
  ("COS ", "Corsican", "cos"),
  ("CPP ", "Creoles", "abs, acf, afs, aig, aoa, bah, bew, bis, bjs, bpl, bpq, brc, bxo, bzj, bzk, cbk, ccl, ccm, chn, cks, cpe, cpf, cpi, cpp, cri, crp, crs, dcr, dep, djk, fab, fng, fpe, gac, gcf, gcl, gcr, gib, goq, gpe, gul, gyn, hat, hca, hmo, hwc, icr, idb, ihb, jam, jvd, kcn, kea, kmv, kri, kww, lir, lou, lrt, max, mbf, mcm, mfe, mfp, mkn, mod, msi, mud, mzs, nag, nef, ngm, njt, onx, oor, pap, pcm, pea, pey, pga, pih, pis, pln, pml, pmy, pov, pre, rcf, rop, scf, sci, skw, srm, srn, sta, svc, tas, tch, tcs, tgh, tmg, tpi, trf, tvy, uln, vic, vkp, wes, xmm, ycr"),
  ("CRE ", "Cree", "cre"), ("CRR ", "Carrier", "crx, caf"), ("CRT ", "Crimean Tatar", "crh"), ("CSB ", "Kashubian", "csb"),
  ("CSL ", "Church Slavonic", "chu"), ("CSY ", "Czech", "ces"), ("CTG ", "Chittagonian", "ctg"), ("CTO ", "Emberá-Catío", "cto"),
  ("CTT ", "Wayanad Chetti", "ctt"), ("CUK ", "San Blas Kuna", "cuk"), ("DAG ", "Dagbani", "dag"), ("DAN ", "Danish", "dan"),
  ("DAR ", "Dargwa", "dar"), ("DAX ", "Dayi", "dax"), ("DCR ", "Woods Cree", "cwd"), ("DEU ", "German", "deu"),
  ("DGO ", "Dogri (individual language)", "dgo"), ("DGR ", "Dogri (macrolanguage)", "doi"), ("DHG ", "Dhangu", "dhg"),
  ("DHV ", "Divehi (Dhivehi, Maldivian)", "div"), ("DIQ ", "Dimli", "diq"), ("DIV ", "Divehi (Dhivehi, Maldivian)", "div"),
  ("DJR ", "Zarma", "dje"), ("DJR0", "Djambarrpuyngu", "djr"), ("DNG ", "Dangme", "ada"), ("DNJ ", "Dan", "dnj"),
  ("DNK ", "Dinka", "din"), ("DRI ", "Dari", "prs"), ("DUJ ", "Dhuwal", "duj, dwu, dwy"), ("DUN ", "Dungan", "dng"),
  ("DZN ", "Dzongkha", "dzo"), ("EBI ", "Ebira", "igb"), ("ECR ", "Eastern Cree", "crj, crl"), ("EDO ", "Edo", "bin"),
  ("EFI ", "Efik", "efi"), ("ELL ", "Greek", "ell"), ("EMK ", "Eastern Maninkakan", "emk"), ("EMP ", "Northern Emberá", "emp"),
  ("ENG ", "English", "eng"), ("ERZ ", "Erzya", "myv"), ("ESP ", "Spanish", "spa"), ("ESU ", "Central Yupik", "esu"),
  ("ETI ", "Estonian", "est"), ("EUQ ", "Basque", "eus"), ("EVK ", "Evenki", "evn"), ("EVN ", "Even", "eve"), ("EWE ", "Ewe", "ewe"),
  ("FAN ", "French Antillean", "acf"), ("FAN0", "Fang", "fan"), ("FAR ", "Persian", "fas"), ("FAT ", "Fanti", "fat"),
  ("FIN ", "Finnish", "fin"), ("FJI ", "Fijian", "fij"), ("FLE ", "Dutch (Flemish)", "vls"), ("FMP ", "Fe’fe’", "fmp"),
  ("FNE ", "Forest Enets", "enf"), ("FON ", "Fon", "fon"), ("FOS ", "Faroese", "fao"), ("FRA ", "French", "fra"),
  ("FRC ", "Cajun French", "frc"), ("FRI ", "Frisian", "fry"), ("FRL ", "Friulian", "fur"), ("FRP ", "Arpitan", "frp"),
  ("FTA ", "Futa", "fuf"), ("FUL ", "Fulah", "ful"), ("FUV ", "Nigerian Fulfulde", "fuv"), ("GAD ", "Ga", "gaa"),
  ("GAE ", "Scottish Gaelic", "gla"), ("GAG ", "Gagauz", "gag"), ("GAL ", "Galician", "glg"), ("GAR ", "Garshuni", ""),
  ("GAW ", "Garhwali", "gbm"), ("GEZ ", "Geez", "gez"), ("GIH ", "Githabul", "gih"), ("GIL ", "Gilyak", "niv"),
  ("GIL0", "Kiribati (Gilbertese)", "gil"), ("GKP ", "Kpelle (Guinea)", "gkp"), ("GLK ", "Gilaki", "glk"), ("GMZ ", "Gumuz", "guk"),
  ("GNN ", "Gumatj", "gnn"), ("GOG ", "Gogo", "gog"), ("GON ", "Gondi", "gon"), ("GRN ", "Greenlandic", "kal"), ("GRO ", "Garo", "grt"),
  ("GUA ", "Guarani", "grn"), ("GUC ", "Wayuu", "guc"), ("GUF ", "Gupapuyngu", "guf"), ("GUJ ", "Gujarati", "guj"),
  ("GUZ ", "Gusii", "guz"), ("HAI ", "Haitian (Haitian Creole)", "hat"), ("HAI0", "Haida", "hai, hax, hdn"),
  ("HAL ", "Halam (Falam Chin)", "cfm"), ("HAR ", "Harauti", "hoj"), ("HAU ", "Hausa", "hau"), ("HAW ", "Hawaiian", "haw"),
  ("HAY ", "Haya", "hay"), ("HAZ ", "Hazaragi", "haz"), ("HBN ", "Hammer-Banna", "amf"), ("HEI ", "Heiltsuk", "hei"),
  ("HER ", "Herero", "her"), ("HIL ", "Hiligaynon", "hil"), ("HIN ", "Hindi", "hin"), ("HMA ", "High Mari", "mrj"),
  ("HMD ", "A-Hmao", "hmd"), ("HMN ", "Hmong", "hmn"), ("HMO ", "Hiri Motu", "hmo"), ("HMZ ", "Hmong Shuat", "hmz"),
  ("HND ", "Hindko", "hno, hnd"), ("HO  ", "Ho", "hoc"), ("HRI ", "Harari", "har"), ("HRV ", "Croatian", "hrv"),
  ("HUN ", "Hungarian", "hun"), ("HUR ", "Halkomelem", "hur"), ("HYE ", "Armenian", "hye, hyw"), ("HYE0", "Armenian East", "hye"),
  ("IBA ", "Iban", "iba"), ("IBB ", "Ibibio", "ibb"), ("IBO ", "Igbo", "ibo"), ("IDO ", "Ido", "ido"),
  ("IJO ", "Ijo languages", "iby, ijc, ije, ijn, ijo, ijs, nkx, okd, okr, orr"), ("ILE ", "Interlingue", "ile"),
  ("ILO ", "Ilokano", "ilo"), ("INA ", "Interlingua", "ina"), ("IND ", "Indonesian", "ind"), ("ING ", "Ingush", "inh"),
  ("INU ", "Inuktitut", "iku"), ("INUK", "Nunavik Inuktitut", "ike, iku"), ("IPK ", "Inupiat", "ipk"),
  ("IPPH", "Phonetic transcription—IPA conventions", "Cf. BCP 47 variant subtag “fonipa” (see https://www.iana.org/assignments/lang-subtags-templates/fonipa.txt)"),
  ("IRI ", "Irish", "gle"), ("IRT ", "Irish Traditional", "ghc, gle"), ("IRU ", "Irula", "iru"), ("ISL ", "Icelandic", "isl"),
  ("ISM ", "Inari Sami", "smn"), ("ITA ", "Italian", "ita"), ("IWR ", "Hebrew", "heb"), ("JAM ", "Jamaican Creole", "jam"),
  ("JAN ", "Japanese", "jpn"), ("JAV ", "Javanese", "jav"), ("JBO ", "Lojban", "jbo"), ("JCT ", "Krymchak", "jct"),
  ("JDT ", "Judeo-Tat", "jdt"), ("JII ", "Yiddish", "yid"), ("JUD ", "Ladino", "lad"), ("JUL ", "Jula", "dyu"),
  ("KAB ", "Kabardian", "kbd"), ("KAB0", "Kabyle", "kab"), ("KAC ", "Kachchi", "kfr"), ("KAL ", "Kalenjin", "kln"),
  ("KAN ", "Kannada", "kan"), ("KAR ", "Karachay", "krc"), ("KAT ", "Georgian", "kat"), ("KAW ", "Kawi (Old Javanese)", "kaw"),
  ("KAZ ", "Kazakh", "kaz"), ("KBC ", "Kadiwéu", "kbc"), ("KDE ", "Makonde", "kde"), ("KEA ", "Kabuverdianu (Crioulo)", "kea"),
  ("KEB ", "Kebena", "ktb"), ("KEK ", "Kekchi", "kek"), ("KGE ", "Khutsuri Georgian", "kat"), ("KGF ", "Kube", "kgf"),
  ("KHA ", "Khakass", "kjh"), ("KHK ", "Khanty-Kazim", "kca"), ("KHM ", "Khmer", "khm"), ("KHS ", "Khanty-Shurishkar", "kca"),
  ("KHT ", "Khamti Shan", "kht"), ("KHV ", "Khanty-Vakhi", "kca"), ("KHW ", "Khowar", "khw"), ("KIK ", "Kikuyu (Gikuyu)", "kik"),
  ("KIR ", "Kirghiz (Kyrgyz)", "kir"), ("KIS ", "Kisii", "kqs, kss"), ("KIU ", "Kirmanjki", "kiu"), ("KJD ", "Southern Kiwai", "kjd"),
  ("KJJ ", "Khinalug", "kjj"), ("KJP ", "Eastern Pwo Karen", "kjp"), ("KJZ ", "Bumthangkha", "kjz"), ("KKN ", "Kokni", "kex"),
  ("KLM ", "Kalmyk", "xal"), ("KMB ", "Kamba", "kam"), ("KMG ", "Kâte", "kmg"), ("KMN ", "Kumaoni", "kfy"), ("KMO ", "Komo", "kmw"),
  ("KMS ", "Komso", "kxc"), ("KMZ ", "Khorasani Turkic", "kmz"), ("KNR ", "Kanuri", "kau"), ("KOD ", "Kodagu", "kfa"),
  ("KOH ", "Korean Old Hangul", "kor, okm"), ("KOK ", "Konkani", "kok"), ("KOM ", "Komi", "kom"), ("KON ", "Kikongo", "ktu"),
  ("KON0", "Kongo", "kon"), ("KOP ", "Komi-Permyak", "koi"), ("KOR ", "Korean", "kor"), ("KOS ", "Kosraean", "kos"),
  ("KOZ ", "Komi-Zyrian", "kpv"), ("KPL ", "Kpelle", "kpe"), ("KRI ", "Krio", "kri"), ("KRK ", "Karakalpak", "kaa"),
  ("KRL ", "Karelian", "krl"), ("KRM ", "Karaim", "kdr"),
  ("KRN ", "Karen", "blk, bwe, eky, ghk, jkm, jkp, kar, kjp, kjt, ksw, kvl, kvq, kvt, kvu, kvy, kxf, kxk, kyu, pdu, pwo, pww, wea"),
  ("KRT ", "Koorete", "kqy"), ("KSH ", "Kashmiri", "kas"), ("KSH0", "Ripuarian", "ksh"), ("KSI ", "Khasi", "kha"),
  ("KSM ", "Kildin Sami", "sjd"), ("KSU ", "Khamyang", "ksu"), ("KSW ", "S’gaw Karen", "ksw"), ("KUA ", "Kuanyama", "kua"),
  ("KUI ", "Kui", "kxu"), ("KUL ", "Kulvi", "kfx"), ("KUM ", "Kumyk", "kum"), ("KUR ", "Kurdish", "kur"), ("KUU ", "Kurukh", "kru"),
  ("KUY ", "Kuy", "kdt"), ("KVQ ", "Geba Karen", "kvq"), ("KWK ", "Kwakʼwala", "kwk"), ("KYK ", "Koryak", "kpy"),
  ("KYU ", "Western Kayah", "kyu"), ("LAD ", "Ladin", "lld"), ("LAH ", "Lahuli", "bfu"), ("LAK ", "Lak", "lbe"),
  ("LAM ", "Lambani", "lmn"), ("LAO ", "Lao", "lao"), ("LAT ", "Latin", "lat"), ("LAZ ", "Laz", "lzz"), ("LCR ", "L-Cree", "crm"),
  ("LDK ", "Ladakhi", "lbj"), ("LEF ", "Lelemi", "lef"), ("LEZ ", "Lezgi", "lez"), ("LIJ ", "Ligurian", "lij"),
  ("LIM ", "Limburgish", "lim"), ("LIN ", "Lingala", "lin"), ("LIS ", "Lisu", "lis"), ("LIV ", "Liv", "liv"), ("LJP ", "Lampung", "ljp"),
  ("LKI ", "Laki", "lki"), ("LMA ", "Low Mari", "mhr"), ("LMB ", "Limbu", "lif"), ("LMO ", "Lombard", "lmo"), ("LMW ", "Lomwe", "ngl"),
  ("LOM ", "Loma", "lom"), ("LPO ", "Lipo", "lpo"), ("LRC ", "Luri", "lrc, luz, bqi, zum"), ("LSB ", "Lower Sorbian", "dsb"),
  ("LSM ", "Lule Sami", "smj"), ("LTH ", "Lithuanian", "lit"), ("LTZ ", "Luxembourgish", "ltz"), ("LUA ", "Luba-Lulua", "lua"),
  ("LUB ", "Luba-Katanga", "lub"), ("LUG ", "Ganda", "lug"), ("LUH ", "Luyia", "luy"), ("LUO ", "Luo", "luo"),
  ("LUT ", "Lushootseed", "lut"), ("LVI ", "Latvian", "lav"), ("MAD ", "Madura", "mad"), ("MAG ", "Magahi", "mag"),
  ("MAH ", "Marshallese", "mah"), ("MAJ ", "Majang", "mpe"), ("MAK ", "Makhuwa", "vmw"), ("MAL ", "Malayalam", "mal"),
  ("MAM ", "Mam", "mam"), ("MAN ", "Mansi", "mns"), ("MAP ", "Mapudungun", "arn"), ("MAR ", "Marathi", "mar"),
  ("MAW ", "Marwari", "mwr, dhd, rwr, mve, wry, mtr, swv"), ("MBN ", "Mbundu", "kmb"), ("MBO ", "Mbo", "mbo"), ("MCH ", "Manchu", "mnc"),
  ("MCR ", "Moose Cree", "crm"), ("MDE ", "Mende", "men"), ("MDR ", "Mandar", "mdr"), ("MEN ", "Me’en", "mym"), ("MER ", "Meru", "mer"),
  ("MEV ", "Mano", "mev"), ("MFA ", "Pattani Malay", "mfa"), ("MFE ", "Morisyen", "mfe"), ("MIN ", "Minangkabau", "min"),
  ("MIZ ", "Mizo", "lus"), ("MKD ", "Macedonian", "mkd"), ("MKR ", "Makasar", "mak"), ("MKW ", "Kituba", "mkw"), ("MLE ", "Male", "mdy"),
  ("MLG ", "Malagasy", "mlg"), ("MLN ", "Malinke", "mlq"), ("MLR ", "Malayalam Reformed", "mal"), ("MLY ", "Malay", "msa"),
  ("MND ", "Mandinka", "mnk"), ("MNG ", "Mongolian", "mon"), ("MNI ", "Manipuri", "mni"),
  ("MNK ", "Maninka", "man, mnk, myq, mku, msc, emk, mwk, mlq"), ("MNX ", "Manx", "glv"), ("MOH ", "Mohawk", "moh"),
  ("MOK ", "Moksha", "mdf"), ("MOL ", "Moldavian", "mol"), ("MON ", "Mon", "mnw"),
  ("MONT", "Thailand Mon", "mnwSee https://www.unicode.org/L2/L2020/20163-arakanese-mon.pdf"), ("MOR ", "Moroccan", ""),
  ("MOS ", "Mossi", "mos"), ("MRI ", "Maori", "mri"), ("MTH ", "Maithili", "mai"), ("MTS ", "Maltese", "mlt"), ("MUN ", "Mundari", "unr"),
  ("MUS ", "Muscogee", "mus"), ("MWL ", "Mirandese", "mwl"), ("MWW ", "Hmong Daw", "mww"),
  ("MYN ", "Mayan", "acr, agu, caa, cac, cak, chf, ckz, cob, ctu, emy, hus, itz, ixl, jac, kek, kjb, knj, lac, mam, mhc, mop, myn, poc, poh, quc, qum, quv, toj, ttc, tzh, tzj, tzo, usp, yua"),
  ("MZN ", "Mazanderani", "mzn"), ("NAG ", "Naga-Assamese", "nag"),
  ("NAH ", "Nahuatl", "azd, azn, azz, nah, naz, nch, nci, ncj, ncl, ncx, ngu, nhc, nhe, nhg, nhi, nhk, nhm, nhn, nhp, nhq, nht, nhv, nhw, nhx, nhy, nhz, nlv, npl, nsu, nuz"),
  ("NAN ", "Nanai", "gld"), ("NAP ", "Neapolitan", "nap"), ("NAS ", "Naskapi", "nsk"), ("NAU ", "Nauruan", "nau"),
  ("NAV ", "Navajo", "nav"), ("NCR ", "N-Cree", "csw"), ("NDB ", "Ndebele", "nbl, nde"), ("NDC ", "Ndau", "ndc"),
  ("NDG ", "Ndonga", "ndo"), ("NDS ", "Low Saxon", "nds"), ("NEP ", "Nepali", "nep"), ("NEW ", "Newari", "new"),
  ("NGA ", "Ngbaka", "nga"), ("NGR ", "Nagari", ""), ("NHC ", "Norway House Cree", "csw"), ("NIS ", "Nisi", "dap, njz, tgj"),
  ("NIU ", "Niuean", "niu"), ("NKL ", "Nyankole", "nyn"), ("NKO ", "N’Ko", "nqo"), ("NLD ", "Dutch", "nld"), ("NOE ", "Nimadi", "noe"),
  ("NOG ", "Nogai", "nog"), ("NOP ", "Numanggang", "nop"), ("NOR ", "Norwegian", "nob"), ("NOV ", "Novial", "nov"),
  ("NSM ", "Northern Sami", "sme"), ("NSO ", "Northern Sotho", "nso"), ("NTA ", "Northern Tai", "nod"), ("NTO ", "Esperanto", "epo"),
  ("NUK ", "Nuu-chah-nulth", "nuk"), ("NYM ", "Nyamwezi", "nym"), ("NYN ", "Norwegian Nynorsk (Nynorsk, Norwegian)", "nno"),
  ("NZA ", "Mbembe Tigon", "nza"), ("OCI ", "Occitan", "oci"), ("OCR ", "Oji-Cree", "ojs"), ("OJB ", "Ojibway", "oji"),
  ("ONE ", "Oneida", "one"), ("ONO ", "Onondaga", "ono"), ("ORI ", "Odia", "ori"), ("ORO ", "Oromo", "orm"), ("OSS ", "Ossetian", "oss"),
  ("PAA ", "Palestinian Aramaic", "sam"), ("PAG ", "Pangasinan", "pag"), ("PAL ", "Pali", "pli"), ("PAM ", "Pampangan", "pam"),
  ("PAN ", "Punjabi", "pan"), ("PAP ", "Palpa", "plp"), ("PAP0", "Papiamentu", "pap"), ("PAS ", "Pashto", "pus"),
  ("PAU ", "Palauan", "pau"), ("PCC ", "Bouyei", "pcc"), ("PCD ", "Picard", "pcd"), ("PDC ", "Pennsylvania German", "pdc"),
  ("PGR ", "Polytonic Greek", "ell"), ("PHK ", "Phake", "phk"), ("PIH ", "Norfolk", "pih"), ("PIL ", "Filipino", "fil"),
  ("PLG ", "Palaung", "pce, rbb, pll"), ("PLG0", "Pilagá", "plg"), ("PLK ", "Polish", "pol"), ("PMS ", "Piemontese", "pms"),
  ("PNB ", "Western Panjabi", "pnb"), ("POH ", "Pocomchi", "poh"), ("PON ", "Pohnpeian", "pon"),
  ("PRO ", "Provençal / Old Provençal", "pro"), ("PTG ", "Portuguese", "por"), ("PWO ", "Western Pwo Karen", "pwo"),
  ("QIN ", "Chin", "bgr, biu, cek, cey, cfm, cbl, cka, ckn, clj, clt, cmr, cnb, cnh, cnk, cnw, csh, csj, csv, csy, ctd, cth, czt, dao, gnb, hlt, hmr, hra, lus, mrh, mwq, pck, pkh, pub, ral, rtc, sch, sez, shl, smt, tcp, tcz, vap, weu, zom, zyp"),
  ("QUC ", "K’iche’", "quc"), ("QUH ", "Quechua (Bolivia)", "quh"), ("QUZ ", "Quechua", "quz"), ("QVI ", "Quechua (Ecuador)", "qvi"),
  ("QWH ", "Quechua (Peru)", "qwh"), ("RAJ ", "Rajasthani", "raj"), ("RAR ", "Rarotongan", "rar"), ("RBU ", "Russian Buriat", "bxr"),
  ("RCR ", "R-Cree", "atj"), ("REJ ", "Rejang", "rej"), ("RIA ", "Riang", "ria"), ("RHG ", "Rohingya", "rhg"), ("RIF ", "Tarifit", "rif"),
  ("RIT ", "Ritarungo", "rit"), ("RKW ", "Arakwal", "rkw"), ("RMS ", "Romansh", "roh"), ("RMY ", "Vlax Romani", "rmy"),
  ("ROM ", "Romanian", "ron"), ("ROY ", "Romany", "rom"), ("RSY ", "Rusyn", "rue"), ("RTM ", "Rotuman", "rtm"),
  ("RUA ", "Kinyarwanda", "kin"), ("RUN ", "Rundi", "run"), ("RUP ", "Aromanian", "rup"), ("RUS ", "Russian", "rus"),
  ("SAD ", "Sadri", "sck"), ("SAN ", "Sanskrit", "san"), ("SAS ", "Sasak", "sas"), ("SAT ", "Santali", "sat"), ("SAY ", "Sayisi", "chp"),
  ("SCN ", "Sicilian", "scn"), ("SCO ", "Scots", "sco"), ("SCS ", "North Slavey", "scs"), ("SEE ", "Seneca", "see"),
  ("SEK ", "Sekota", "xan"), ("SEL ", "Selkup", "sel"), ("SFM ", "Small Flowery Miao", "sfm"), ("SGA ", "Old Irish", "mga, sga"),
  ("SGO ", "Sango", "sag"), ("SGS ", "Samogitian", "sgs"), ("SHI ", "Tachelhit", "shi"), ("SHN ", "Shan", "shn"), ("SIB ", "Sibe", "sjo"),
  ("SID ", "Sidamo", "sid"), ("SIG ", "Silte Gurage", "xst, stv, wle"), ("SJA ", "Epena", "sja"), ("SJE ", "Pite Sami", "sje"),
  ("SJU ", "Ume Sami", "sju"), ("SKS ", "Skolt Sami", "sms"), ("SKY ", "Slovak", "slk"), ("SLA ", "Slavey", "den, scs, xsl"),
  ("SLV ", "Slovenian", "slv"), ("SML ", "Somali", "som"), ("SMO ", "Samoan", "smo"), ("SNA ", "Sena", "seh"), ("SNA0", "Shona", "sna"),
  ("SND ", "Sindhi", "snd"), ("SNH ", "Sinhala (Sinhalese)", "sin"), ("SNK ", "Soninke", "snk"), ("SOG ", "Sodo Gurage", "gru"),
  ("SOP ", "Songe", "sop"), ("SOT ", "Southern Sotho", "sot"), ("SQI ", "Albanian", "sqi"), ("SRB ", "Serbian", "cnr, srp"),
  ("SRD ", "Sardinian", "srd"), ("SRK ", "Saraiki", "skr"), ("SRR ", "Serer", "srr"), ("SSL ", "South Slavey", "xsl"),
  ("SSM ", "Southern Sami", "sma"), ("STR ", "Straits Salish", "str"), ("STQ ", "Saterland Frisian", "stq"), ("SUK ", "Sukuma", "suk"),
  ("SUN ", "Sundanese", "sun"), ("SUR ", "Suri", "suq"), ("SVA ", "Svan", "sva"), ("SVE ", "Swedish", "swe"),
  ("SWA ", "Swadaya Aramaic", "aii"), ("SWK ", "Swahili", "swa"), ("SWZ ", "Swati", "ssw"), ("SXT ", "Sutu", "ngo, xnj, xnq"),
  ("SXU ", "Upper Saxon", "sxu"), ("SYL ", "Sylheti", "syl"), ("SYR ", "Syriac", "aii, amw, cld, syc, syr, tru"),
  ("SYRE", "Syriac, Estrangela script-variant (equivalent to ISO 15924 'Syre')", "syc, syr"),
  ("SYRJ", "Syriac, Western script-variant (equivalent to ISO 15924 'Syrj')", "syc, syr"),
  ("SYRN", "Syriac, Eastern script-variant (equivalent to ISO 15924 'Syrn')", "syc, syr"), ("SZL ", "Silesian", "szl"),
  ("TAB ", "Tabasaran", "tab"), ("TAJ ", "Tajiki", "tgk"), ("TAM ", "Tamil", "tam"), ("TAQ ", "Tamasheq", "taqSee also 'TMH '"),
  ("TAT ", "Tatar", "tat"), ("TBV ", "Tobo", "tbv"), ("TCR ", "TH-Cree", "cwd"), ("TDC ", "Emberá-Tadó", "tdc"),
  ("TDD ", "Dehong Dai", "tdd"), ("TEL ", "Telugu", "tel"), ("TET ", "Tetum", "tet"), ("TGL ", "Tagalog", "tgl"),
  ("TGN ", "Tongan", "ton"), ("TGR ", "Tigre", "tig"), ("TGY ", "Tigrinya", "tir"), ("THA ", "Thai", "tha"), ("THT ", "Tahitian", "tah"),
  ("THP ", "Thompson", "thp"), ("THV ", "Tahaggart Tamahaq", "thvSee also 'TMH '"), ("THZ ", "Tayart Tamajeq", "thzSee also 'TMH '"),
  ("TIB ", "Tibetan", "bod"), ("TIV ", "Tiv", "tiv"), ("TJL ", "Tai Laing", "tjl"), ("TKM ", "Turkmen", "tuk"),
  ("TLI ", "Tlingit", "tli"), ("TMH ", "Tamashek", "taq, thv, thz, tmh, ttqSee also 'TAQ ', 'THV ', 'THZ ', 'TTQ '"),
  ("TLY ", "Talysh", "tly"), ("TMN ", "Temne", "tem"), ("TNA ", "Tswana", "tsn"), ("TNE ", "Tundra Enets", "enh"),
  ("TNG ", "Tonga", "toi"), ("TOD ", "Todo", "xal"), ("TOD0", "Toma", "tod"), ("TPI ", "Tok Pisin", "tpi"), ("TRK ", "Turkish", "tur"),
  ("TSG ", "Tsonga", "tso"), ("TSJ ", "Tshangla", "tsj"), ("TTQ ", "Tawallammat Tamajaq", "ttqSee also 'TMH '"),
  ("TUA ", "Turoyo Aramaic", "tru"), ("TUL ", "Tulu", "tcy"), ("TUM ", "Tumbuka", "tum"), ("TUS ", "Tuscarora", "tus"),
  ("TUV ", "Tuvin", "tyv"), ("TVL ", "Tuvalu", "tvl"), ("TWI ", "Twi", "twi"), ("TYZ ", "Tày", "tyz"), ("TZM ", "Tamazight", "tzm"),
  ("TZO ", "Tzotzil", "tzo"), ("UDI ", "Udi", "udi"), ("UDM ", "Udmurt", "udm"), ("UKR ", "Ukrainian", "ukr"), ("UMB ", "Umbundu", "umb"),
  ("UPPH", "Uralic Phonetic Alphabet", "Cf. BCP 47 variant subtag “fonupa” (see https://www.iana.org/assignments/lang-subtags-templates/fonupa.txt)"),
  ("URD ", "Urdu", "urd"), ("USB ", "Upper Sorbian", "hsb"), ("UYG ", "Uyghur", "uig"), ("UZB ", "Uzbek", "uzb"),
  ("VEC ", "Venetian", "vec"), ("VEN ", "Venda", "ven"), ("VIT ", "Vietnamese", "vie"), ("VOL ", "Volapük", "vol"),
  ("VRO ", "Võro", "vro"), ("WA  ", "Wa", "wbm"), ("WAG ", "Wagdi", "wbr"), ("WAR ", "Waray-Waray", "war"), ("WBL ", "Wakhi", "wbl"),
  ("WCI ", "Waci Gbe", "wci"), ("WCR ", "West-Cree", "crk"), ("WDT ", "Wendat", "wdt"), ("WEL ", "Welsh", "cym"),
  ("WLF ", "Wolof", "wol"), ("WLN ", "Walloon", "wln"), ("WTM ", "Mewati", "wtm"), ("WYN ", "Wyandot", "wyn"), ("XBD ", "Lü", "khb"),
  ("XHS ", "Xhosa", "xho"), ("XJB ", "Minjangbal", "xjb"), ("XKF ", "Khengkha", "xkf"), ("XOG ", "Soga", "xog"),
  ("XPE ", "Kpelle (Liberia)", "xpe"), ("XUB ", "Bette Kuruma", "xub"), ("XUJ ", "Jennu Kuruma", "xuj"), ("YAK ", "Sakha", "sah"),
  ("YAO ", "Yao", "yao"), ("YAP ", "Yapese", "yap"), ("YBA ", "Yoruba", "yor"), ("YCR ", "Y-Cree", "crj, crk, crl"),
  ("YGP ", "Gepo", "ygp"), ("YIC ", "Yi Classic", ""), ("YIM ", "Yi Modern", "iii"), ("YNA ", "Aluo", "yna"),
  ("YUF ", "Havasupai-Walapai-Yavapai", "yuf"), ("YWQ ", "Wuding-Luquan Yi", "ywq"), ("ZEA ", "Zealandic", "zea"),
  ("ZGH ", "Standard Moroccan Tamazight", "zgh"), ("ZHA ", "Zhuang", "zha"), ("ZHH ", "Chinese, Traditional, Hong Kong SAR", "zho"),
  ("ZHP ", "Chinese, Phonetic", "zho"), ("ZHS ", "Chinese, Simplified", "zho"), ("ZHT ", "Chinese, Traditional", "zho"),
  ("ZHTM", "Chinese, Traditional, Macao SAR", "zho"), ("ZND ", "Zande", "zne"), ("ZUL ", "Zulu", "zul"), ("ZZA ", "Zazaki", "zza")]

/-- The tags of metadata, with their names and what their data is. (`meta#metadata-tags/12`) -/
def metadata : List (String × String × String) :=
  [("appl", "(reserved)", ""), ("bild", "(reserved)", ""), ("dlng", "Design languages", "Text, using only Basic Latin (ASCII) characters."),
  ("slng", "Supported languages", "Text, using only Basic Latin (ASCII) characters.")]

/-- The tags of the values that `MVAR` can change, in the order of the values that they stand for. (`mvar#value-tags/14`) -/
def metrics : List (String × String × String) :=
  [("hasc", "horizontal ascender", "OS/2.sTypoAscender"), ("hdsc", "horizontal descender", "OS/2.sTypoDescender"),
  ("hlgp", "horizontal line gap", "OS/2.sTypoLineGap"), ("hcla", "horizontal clipping ascent", "OS/2.usWinAscent"),
  ("hcld", "horizontal clipping descent", "OS/2.usWinDescent"), ("vasc", "vertical ascender", "vhea.ascent"),
  ("vdsc", "vertical descender", "vhea.descent"), ("vlgp", "vertical line gap", "vhea.lineGap"),
  ("hcrs", "horizontal caret rise", "hhea.caretSlopeRise"), ("hcrn", "horizontal caret run", "hhea.caretSlopeRun"),
  ("hcof", "horizontal caret offset", "hhea.caretOffset"), ("vcrs", "vertical caret rise", "vhea.caretSlopeRise"),
  ("vcrn", "vertical caret run", "vhea.caretSlopeRun"), ("vcof", "vertical caret offset", "vhea.caretOffset"),
  ("xhgt", "x height", "OS/2.sxHeight"), ("cpht", "cap height", "OS/2.sCapHeight"),
  ("sbxs", "subscript em x size", "OS/2.ySubscriptXSize"), ("sbys", "subscript em y size", "OS/2.ySubscriptYSize"),
  ("sbxo", "subscript em x offset", "OS/2.ySubscriptXOffset"), ("sbyo", "subscript em y offset", "OS/2.ySubscriptYOffset"),
  ("spxs", "superscript em x size", "OS/2.ySuperscriptXSize"), ("spys", "superscript em y size", "OS/2.ySuperscriptYSize"),
  ("spxo", "superscript em x offset", "OS/2.ySuperscriptXOffset"), ("spyo", "superscript em y offset", "OS/2.ySuperscriptYOffset"),
  ("strs", "strikeout size", "OS/2.yStrikeoutSize"), ("stro", "strikeout offset", "OS/2.yStrikeoutPosition"),
  ("unds", "underline size", "post.underlineThickness"), ("undo", "underline offset", "post.underlinePosition"),
  ("gsp0", "gaspRange[0]", "gasp.gaspRange[0].rangeMaxPPEM"), ("gsp1", "gaspRange[1]", "gasp.gaspRange[1].rangeMaxPPEM"),
  ("gsp2", "gaspRange[2]", "gasp.gaspRange[2].rangeMaxPPEM"), ("gsp3", "gaspRange[3]", "gasp.gaspRange[3].rangeMaxPPEM"),
  ("gsp4", "gaspRange[4]", "gasp.gaspRange[4].rangeMaxPPEM"), ("gsp5", "gaspRange[5]", "gasp.gaspRange[5].rangeMaxPPEM"),
  ("gsp6", "gaspRange[6]", "gasp.gaspRange[6].rangeMaxPPEM"), ("gsp7", "gaspRange[7]", "gasp.gaspRange[7].rangeMaxPPEM"),
  ("gsp8", "gaspRange[8]", "gasp.gaspRange[8].rangeMaxPPEM"), ("gsp9", "gaspRange[9]", "gasp.gaspRange[9].rangeMaxPPEM")]

/-- The same in the order of the tags. (`mvar#value-tags/15`) -/
def metricsByTag : List (String × String × String) :=
  [("cpht", "cap height", "OS/2.sCapHeight"), ("gsp0", "gaspRange[0]", "gasp.gaspRange[0].rangeMaxPPEM"),
  ("gsp1", "gaspRange[1]", "gasp.gaspRange[1].rangeMaxPPEM"), ("gsp2", "gaspRange[2]", "gasp.gaspRange[2].rangeMaxPPEM"),
  ("gsp3", "gaspRange[3]", "gasp.gaspRange[3].rangeMaxPPEM"), ("gsp4", "gaspRange[4]", "gasp.gaspRange[4].rangeMaxPPEM"),
  ("gsp5", "gaspRange[5]", "gasp.gaspRange[5].rangeMaxPPEM"), ("gsp6", "gaspRange[6]", "gasp.gaspRange[6].rangeMaxPPEM"),
  ("gsp7", "gaspRange[7]", "gasp.gaspRange[7].rangeMaxPPEM"), ("gsp8", "gaspRange[8]", "gasp.gaspRange[8].rangeMaxPPEM"),
  ("gsp9", "gaspRange[9]", "gasp.gaspRange[9].rangeMaxPPEM"), ("hasc", "horizontal ascender", "OS/2.sTypoAscender"),
  ("hcla", "horizontal clipping ascent", "OS/2.usWinAscent"), ("hcld", "horizontal clipping descent", "OS/2.usWinDescent"),
  ("hcof", "horizontal caret offset", "hhea.caretOffset"), ("hcrn", "horizontal caret run", "hhea.caretSlopeRun"),
  ("hcrs", "horizontal caret rise", "hhea.caretSlopeRise"), ("hdsc", "horizontal descender", "OS/2.sTypoDescender"),
  ("hlgp", "horizontal line gap", "OS/2.sTypoLineGap"), ("sbxo", "subscript em x offset", "OS/2.ySubscriptXOffset"),
  ("sbxs", "subscript em x size", "OS/2.ySubscriptXSize"), ("sbyo", "subscript em y offset", "OS/2.ySubscriptYOffset"),
  ("sbys", "subscript em y size", "OS/2.ySubscriptYSize"), ("spxo", "superscript em x offset", "OS/2.ySuperscriptXOffset"),
  ("spxs", "superscript em x size", "OS/2.ySuperscriptXSize"), ("spyo", "superscript em y offset", "OS/2.ySuperscriptYOffset"),
  ("spys", "superscript em y size", "OS/2.ySuperscriptYSize"), ("stro", "strikeout offset", "OS/2.yStrikeoutPosition"),
  ("strs", "strikeout size", "OS/2.yStrikeoutSize"), ("undo", "underline offset", "post.underlinePosition"),
  ("unds", "underline size", "post.underlineThickness"), ("vasc", "vertical ascender", "vhea.ascent"),
  ("vcof", "vertical caret offset", "vhea.caretOffset"), ("vcrn", "vertical caret run", "vhea.caretSlopeRun"),
  ("vcrs", "vertical caret rise", "vhea.caretSlopeRise"), ("vdsc", "vertical descender", "vhea.descent"),
  ("vlgp", "vertical line gap", "vhea.lineGap"), ("xhgt", "x height", "OS/2.sxHeight")]

/-- The characters whose glyph is the mirror image of that of another character. (`ompl#/3`) -/
def mirrored : List (Nat × Nat) :=
  [(0x0028, 0x0029), (0x0029, 0x0028), (0x003C, 0x003E), (0x003E, 0x003C), (0x005B, 0x005D), (0x005D, 0x005B), (0x007B, 0x007D),
  (0x007D, 0x007B), (0x00AB, 0x00BB), (0x00BB, 0x00AB), (0x0F3A, 0x0F3B), (0x0F3B, 0x0F3A), (0x0F3C, 0x0F3D), (0x0F3D, 0x0F3C),
  (0x169B, 0x169C), (0x169C, 0x169B), (0x2039, 0x203A), (0x203A, 0x2039), (0x2045, 0x2046), (0x2046, 0x2045), (0x207D, 0x207E),
  (0x207E, 0x207D), (0x208D, 0x208E), (0x208E, 0x208D), (0x2208, 0x220B), (0x2209, 0x220C), (0x220A, 0x220D), (0x220B, 0x2208),
  (0x220C, 0x2209), (0x220D, 0x220A), (0x2215, 0x29F5), (0x223C, 0x223D), (0x223D, 0x223C), (0x2243, 0x22CD), (0x2252, 0x2253),
  (0x2253, 0x2252), (0x2254, 0x2255), (0x2255, 0x2254), (0x2264, 0x2265), (0x2265, 0x2264), (0x2266, 0x2267), (0x2267, 0x2266),
  (0x2268, 0x2269), (0x2269, 0x2268), (0x226A, 0x226B), (0x226B, 0x226A), (0x226E, 0x226F), (0x226F, 0x226E), (0x2270, 0x2271),
  (0x2271, 0x2270), (0x2272, 0x2273), (0x2273, 0x2272), (0x2274, 0x2275), (0x2275, 0x2274), (0x2276, 0x2277), (0x2277, 0x2276),
  (0x2278, 0x2279), (0x2279, 0x2278), (0x227A, 0x227B), (0x227B, 0x227A), (0x227C, 0x227D), (0x227D, 0x227C), (0x227E, 0x227F),
  (0x227F, 0x227E), (0x2280, 0x2281), (0x2281, 0x2280), (0x2282, 0x2283), (0x2283, 0x2282), (0x2284, 0x2285), (0x2285, 0x2284),
  (0x2286, 0x2287), (0x2287, 0x2286), (0x2288, 0x2289), (0x2289, 0x2288), (0x228A, 0x228B), (0x228B, 0x228A), (0x228F, 0x2290),
  (0x2290, 0x228F), (0x2291, 0x2292), (0x2292, 0x2291), (0x2298, 0x29B8), (0x22A2, 0x22A3), (0x22A3, 0x22A2), (0x22A6, 0x2ADE),
  (0x22A8, 0x2AE4), (0x22A9, 0x2AE3), (0x22AB, 0x2AE5), (0x22B0, 0x22B1), (0x22B1, 0x22B0), (0x22B2, 0x22B3), (0x22B3, 0x22B2),
  (0x22B4, 0x22B5), (0x22B5, 0x22B4), (0x22B6, 0x22B7), (0x22B7, 0x22B6), (0x22C9, 0x22CA), (0x22CA, 0x22C9), (0x22CB, 0x22CC),
  (0x22CC, 0x22CB), (0x22CD, 0x2243), (0x22D0, 0x22D1), (0x22D1, 0x22D0), (0x22D6, 0x22D7), (0x22D7, 0x22D6), (0x22D8, 0x22D9),
  (0x22D9, 0x22D8), (0x22DA, 0x22DB), (0x22DB, 0x22DA), (0x22DC, 0x22DD), (0x22DD, 0x22DC), (0x22DE, 0x22DF), (0x22DF, 0x22DE),
  (0x22E0, 0x22E1), (0x22E1, 0x22E0), (0x22E2, 0x22E3), (0x22E3, 0x22E2), (0x22E4, 0x22E5), (0x22E5, 0x22E4), (0x22E6, 0x22E7),
  (0x22E7, 0x22E6), (0x22E8, 0x22E9), (0x22E9, 0x22E8), (0x22EA, 0x22EB), (0x22EB, 0x22EA), (0x22EC, 0x22ED), (0x22ED, 0x22EC),
  (0x22F0, 0x22F1), (0x22F1, 0x22F0), (0x22F2, 0x22FA), (0x22F3, 0x22FB), (0x22F4, 0x22FC), (0x22F6, 0x22FD), (0x22F7, 0x22FE),
  (0x22FA, 0x22F2), (0x22FB, 0x22F3), (0x22FC, 0x22F4), (0x22FD, 0x22F6), (0x22FE, 0x22F7), (0x2308, 0x2309), (0x2309, 0x2308),
  (0x230A, 0x230B), (0x230B, 0x230A), (0x2329, 0x232A), (0x232A, 0x2329), (0x2768, 0x2769), (0x2769, 0x2768), (0x276A, 0x276B),
  (0x276B, 0x276A), (0x276C, 0x276D), (0x276D, 0x276C), (0x276E, 0x276F), (0x276F, 0x276E), (0x2770, 0x2771), (0x2771, 0x2770),
  (0x2772, 0x2773), (0x2773, 0x2772), (0x2774, 0x2775), (0x2775, 0x2774), (0x27C3, 0x27C4), (0x27C4, 0x27C3), (0x27C5, 0x27C6),
  (0x27C6, 0x27C5), (0x27C8, 0x27C9), (0x27C9, 0x27C8), (0x27D5, 0x27D6), (0x27D6, 0x27D5), (0x27DD, 0x27DE), (0x27DE, 0x27DD),
  (0x27E2, 0x27E3), (0x27E3, 0x27E2), (0x27E4, 0x27E5), (0x27E5, 0x27E4), (0x27E6, 0x27E7), (0x27E7, 0x27E6), (0x27E8, 0x27E9),
  (0x27E9, 0x27E8), (0x27EA, 0x27EB), (0x27EB, 0x27EA), (0x27EC, 0x27ED), (0x27ED, 0x27EC), (0x27EE, 0x27EF), (0x27EF, 0x27EE),
  (0x2983, 0x2984), (0x2984, 0x2983), (0x2985, 0x2986), (0x2986, 0x2985), (0x2987, 0x2988), (0x2988, 0x2987), (0x2989, 0x298A),
  (0x298A, 0x2989), (0x298B, 0x298C), (0x298C, 0x298B), (0x298D, 0x2990), (0x298E, 0x298F), (0x298F, 0x298E), (0x2990, 0x298D),
  (0x2991, 0x2992), (0x2992, 0x2991), (0x2993, 0x2994), (0x2994, 0x2993), (0x2995, 0x2996), (0x2996, 0x2995), (0x2997, 0x2998),
  (0x2998, 0x2997), (0x29B8, 0x2298), (0x29C0, 0x29C1), (0x29C1, 0x29C0), (0x29C4, 0x29C5), (0x29C5, 0x29C4), (0x29CF, 0x29D0),
  (0x29D0, 0x29CF), (0x29D1, 0x29D2), (0x29D2, 0x29D1), (0x29D4, 0x29D5), (0x29D5, 0x29D4), (0x29D8, 0x29D9), (0x29D9, 0x29D8),
  (0x29DA, 0x29DB), (0x29DB, 0x29DA), (0x29F5, 0x2215), (0x29F8, 0x29F9), (0x29F9, 0x29F8), (0x29FC, 0x29FD), (0x29FD, 0x29FC),
  (0x2A2B, 0x2A2C), (0x2A2C, 0x2A2B), (0x2A2D, 0x2A2E), (0x2A2E, 0x2A2D), (0x2A34, 0x2A35), (0x2A35, 0x2A34), (0x2A3C, 0x2A3D),
  (0x2A3D, 0x2A3C), (0x2A64, 0x2A65), (0x2A65, 0x2A64), (0x2A79, 0x2A7A), (0x2A7A, 0x2A79), (0x2A7D, 0x2A7E), (0x2A7E, 0x2A7D),
  (0x2A7F, 0x2A80), (0x2A80, 0x2A7F), (0x2A81, 0x2A82), (0x2A82, 0x2A81), (0x2A83, 0x2A84), (0x2A84, 0x2A83), (0x2A8B, 0x2A8C),
  (0x2A8C, 0x2A8B), (0x2A91, 0x2A92), (0x2A92, 0x2A91), (0x2A93, 0x2A94), (0x2A94, 0x2A93), (0x2A95, 0x2A96), (0x2A96, 0x2A95),
  (0x2A97, 0x2A98), (0x2A98, 0x2A97), (0x2A99, 0x2A9A), (0x2A9A, 0x2A99), (0x2A9B, 0x2A9C), (0x2A9C, 0x2A9B), (0x2AA1, 0x2AA2),
  (0x2AA2, 0x2AA1), (0x2AA6, 0x2AA7), (0x2AA7, 0x2AA6), (0x2AA8, 0x2AA9), (0x2AA9, 0x2AA8), (0x2AAA, 0x2AAB), (0x2AAB, 0x2AAA),
  (0x2AAC, 0x2AAD), (0x2AAD, 0x2AAC), (0x2AAF, 0x2AB0), (0x2AB0, 0x2AAF), (0x2AB3, 0x2AB4), (0x2AB4, 0x2AB3), (0x2ABB, 0x2ABC),
  (0x2ABC, 0x2ABB), (0x2ABD, 0x2ABE), (0x2ABE, 0x2ABD), (0x2ABF, 0x2AC0), (0x2AC0, 0x2ABF), (0x2AC1, 0x2AC2), (0x2AC2, 0x2AC1),
  (0x2AC3, 0x2AC4), (0x2AC4, 0x2AC3), (0x2AC5, 0x2AC6), (0x2AC6, 0x2AC5), (0x2ACD, 0x2ACE), (0x2ACE, 0x2ACD), (0x2ACF, 0x2AD0),
  (0x2AD0, 0x2ACF), (0x2AD1, 0x2AD2), (0x2AD2, 0x2AD1), (0x2AD3, 0x2AD4), (0x2AD4, 0x2AD3), (0x2AD5, 0x2AD6), (0x2AD6, 0x2AD5),
  (0x2ADE, 0x22A6), (0x2AE3, 0x22A9), (0x2AE4, 0x22A8), (0x2AE5, 0x22AB), (0x2AEC, 0x2AED), (0x2AED, 0x2AEC), (0x2AF7, 0x2AF8),
  (0x2AF8, 0x2AF7), (0x2AF9, 0x2AFA), (0x2AFA, 0x2AF9), (0x2E02, 0x2E03), (0x2E03, 0x2E02), (0x2E04, 0x2E05), (0x2E05, 0x2E04),
  (0x2E09, 0x2E0A), (0x2E0A, 0x2E09), (0x2E0C, 0x2E0D), (0x2E0D, 0x2E0C), (0x2E1C, 0x2E1D), (0x2E1D, 0x2E1C), (0x2E20, 0x2E21),
  (0x2E21, 0x2E20), (0x2E22, 0x2E23), (0x2E23, 0x2E22), (0x2E24, 0x2E25), (0x2E25, 0x2E24), (0x2E26, 0x2E27), (0x2E27, 0x2E26),
  (0x2E28, 0x2E29), (0x2E29, 0x2E28), (0x3008, 0x3009), (0x3009, 0x3008), (0x300A, 0x300B), (0x300B, 0x300A), (0x300C, 0x300D),
  (0x300D, 0x300C), (0x300E, 0x300F), (0x300F, 0x300E), (0x3010, 0x3011), (0x3011, 0x3010), (0x3014, 0x3015), (0x3015, 0x3014),
  (0x3016, 0x3017), (0x3017, 0x3016), (0x3018, 0x3019), (0x3019, 0x3018), (0x301A, 0x301B), (0x301B, 0x301A), (0xFE59, 0xFE5A),
  (0xFE5A, 0xFE59), (0xFE5B, 0xFE5C), (0xFE5C, 0xFE5B), (0xFE5D, 0xFE5E), (0xFE5E, 0xFE5D), (0xFE64, 0xFE65), (0xFE65, 0xFE64),
  (0xFF08, 0xFF09), (0xFF09, 0xFF08), (0xFF1C, 0xFF1E), (0xFF1E, 0xFF1C), (0xFF3B, 0xFF3D), (0xFF3D, 0xFF3B), (0xFF5B, 0xFF5D),
  (0xFF5D, 0xFF5B), (0xFF5F, 0xFF60), (0xFF60, 0xFF5F), (0xFF62, 0xFF63), (0xFF63, 0xFF62)]

/-- The fields of the table that `MVAR` can change, each with its tag. (`os2#os2-table-and-opentype-font-variations/7`) -/
def os2Metrics : List (String × String) :=
  [("cpht", "sCapHeight"), ("hasc", "sTypoAscender"), ("hdsc", "sTypoDescender"), ("hlgp", "sTypoLineGap"), ("xhgt", "sxHeight"),
  ("hcla", "usWinAscent"), ("hcld", "usWinDescent"), ("stro", "yStrikeoutPosition"), ("strs", "yStrikeoutSize"),
  ("sbxo", "ySubscriptXOffset"), ("sbxs", "ySubScriptXSize"), ("sbyo", "ySubscriptYOffset"), ("sbys", "ySubscriptYSize"),
  ("spxo", "ySuperscriptXOffset"), ("spxs", "ySuperscriptXSize"), ("spyo", "ySuperscriptYOffset"), ("spys", "ySuperscriptYSize")]

/-- The fields of the table that `MVAR` can change, each with its tag. (`post#post-table-and-opentype-font-variations/4`) -/
def postMetrics : List (String × String) :=
  [("undo", "underlinePosition"), ("unds", "underlineThickness")]

/-- The tag of each script, and its name. (`scripttags#/8`) -/
def scripts : List (String × String × String) :=
  [("adlm", "Adlam", ""), ("ahom", "Ahom", ""), ("hluw", "Anatolian Hieroglyphs", ""), ("arab", "Arabic", ""), ("armn", "Armenian", ""),
  ("avst", "Avestan", ""), ("bali", "Balinese", ""), ("bamu", "Bamum", ""), ("bass", "Bassa Vah", ""), ("batk", "Batak", ""),
  ("beng", "Bangla", ""), ("bng2", "Bangla v.2", ""), ("berf", "Beria Erfe", ""), ("bhks", "Bhaiksuki", ""), ("bopo", "Bopomofo", ""),
  ("brah", "Brahmi", ""), ("brai", "Braille", ""), ("bugi", "Buginese", ""), ("buhd", "Buhid", ""), ("byzm", "Byzantine Music", ""),
  ("cans", "Canadian Syllabics", ""), ("cari", "Carian", ""), ("aghb", "Caucasian Albanian", ""), ("cakm", "Chakma", ""),
  ("cham", "Cham", ""), ("cher", "Cherokee", ""), ("chrs", "Chorasmian", ""), ("hani", "CJK Ideographic", ""), ("copt", "Coptic", ""),
  ("cprt", "Cypriot Syllabary", ""), ("cpmn", "Cypro-Minoan", ""), ("cyrl", "Cyrillic", ""), ("DFLT", "Default", ""),
  ("dsrt", "Deseret", ""), ("deva", "Devanagari", ""), ("dev2", "Devanagari v.2", ""), ("diak", "Dives Akuru", ""), ("dogr", "Dogra", ""),
  ("dupl", "Duployan", ""), ("egyp", "Egyptian Hieroglyphs", ""), ("elba", "Elbasan", ""), ("elym", "Elymaic", ""),
  ("ethi", "Ethiopic", ""), ("gara", "Garay", ""), ("geor", "Georgian", ""), ("glag", "Glagolitic", ""), ("goth", "Gothic", ""),
  ("gran", "Grantha", ""), ("grek", "Greek", ""), ("gujr", "Gujarati", ""), ("gjr2", "Gujarati v.2", ""), ("gong", "Gunjala Gondi", ""),
  ("guru", "Gurmukhi", ""), ("gur2", "Gurmukhi v.2", ""), ("gukh", "Gurung Khema", ""), ("hang", "Hangul", ""),
  ("jamo", "Hangul Jamo", "Use of this tag is not recommended. Fonts supporting Unicode conjoining jamo characters should use 'hang' instead."),
  ("rohg", "Hanifi Rohingya", ""), ("hano", "Hanunoo", ""), ("hatr", "Hatran", ""), ("hebr", "Hebrew", ""), ("kana", "Hiragana", ""),
  ("armi", "Imperial Aramaic", ""), ("phli", "Inscriptional Pahlavi", ""), ("prti", "Inscriptional Parthian", ""),
  ("java", "Javanese", ""), ("jurc", "Jurchen", ""), ("kthi", "Kaithi", ""), ("knda", "Kannada", ""), ("knd2", "Kannada v.2", ""),
  ("kana", "Katakana", ""), ("kawi", "Kawi", ""), ("kali", "Kayah Li", ""), ("khar", "Kharosthi", ""),
  ("kits", "Khitan Small Script", ""), ("khmr", "Khmer", ""), ("khoj", "Khojki", ""), ("sind", "Khudawadi", ""),
  ("krai", "Kirat Rai", ""), ("lao ", "Lao", ""), ("latn", "Latin", ""), ("lepc", "Lepcha", ""), ("limb", "Limbu", ""),
  ("lina", "Linear A", ""), ("linb", "Linear B", ""), ("lisu", "Lisu (Fraser)", ""), ("lyci", "Lycian", ""), ("lydi", "Lydian", ""),
  ("mahj", "Mahajani", ""), ("maka", "Makasar", ""), ("mlym", "Malayalam", ""), ("mlm2", "Malayalam v.2", ""),
  ("mand", "Mandaic, Mandaean", ""), ("mani", "Manichaean", ""), ("marc", "Marchen", ""), ("gonm", "Masaram Gondi", ""),
  ("math", "Mathematical text layout", "This script tag is intended for use by math layout engines for features related to math layout—see OpenType Layout tags used with the MATH Table for more details."),
  ("medf", "Medefaidrin (Oberi Okaime, Oberi Ɔkaimɛ)", ""), ("mtei", "Meitei Mayek (Meithei, Meetei)", ""),
  ("mend", "Mende Kikakui", ""), ("merc", "Meroitic Cursive", ""), ("mero", "Meroitic Hieroglyphs", ""), ("plrd", "Miao", ""),
  ("modi", "Modi", ""), ("mong", "Mongolian", ""), ("mroo", "Mro", ""), ("mult", "Multani", ""), ("musc", "Musical Symbols", ""),
  ("mymr", "Myanmar", "Use of this tag is not recommended. Fonts supporting Unicode encoding of Myanmar script should use 'mym2' instead."),
  ("mym2", "Myanmar v.2", ""), ("nbat", "Nabataean", ""), ("nagm", "Nag Mundari", ""), ("nand", "Nandinagari", ""), ("newa", "Newa", ""),
  ("talu", "New Tai Lue", ""), ("nko ", "N'Ko", ""), ("nshu", "Nüshu", ""), ("hmnp", "Nyiakeng Puachue Hmong", ""), ("orya", "Odia", ""),
  ("ory2", "Odia v.2", ""), ("ogam", "Ogham", ""), ("olck", "Ol Chiki", ""), ("onao", "Ol Onal", ""), ("ital", "Old Italic", ""),
  ("hung", "Old Hungarian", ""), ("narb", "Old North Arabian", ""), ("perm", "Old Permic", ""), ("xpeo", "Old Persian Cuneiform", ""),
  ("sogo", "Old Sogdian", ""), ("sarb", "Old South Arabian", ""), ("orkh", "Old Turkic, Orkhon Runic", ""), ("ougr", "Old Uyghur", ""),
  ("osge", "Osage", ""), ("osma", "Osmanya", ""), ("hmng", "Pahawh Hmong", ""), ("palm", "Palmyrene", ""), ("pauc", "Pau Cin Hau", ""),
  ("phag", "Phags-pa", ""), ("phnx", "Phoenician", ""), ("pcun", "Proto-Cuneiform", ""), ("phlp", "Psalter Pahlavi", ""),
  ("rjng", "Rejang", ""), ("runr", "Runic", ""), ("samr", "Samaritan", ""), ("saur", "Saurashtra", ""),
  ("seal", "Seal (“Small Seal”)", ""), ("shrd", "Sharada", ""), ("shaw", "Shavian", ""), ("sidd", "Siddham", ""),
  ("sidt", "Sidetic", ""), ("sgnw", "Sign Writing", ""), ("sinh", "Sinhala", ""), ("sogd", "Sogdian", ""), ("sora", "Sora Sompeng", ""),
  ("soyo", "Soyombo", ""), ("xsux", "Sumero-Akkadian Cuneiform", ""), ("sund", "Sundanese", ""), ("sunu", "Sunuwar", ""),
  ("sylo", "Syloti Nagri", ""), ("syrc", "Syriac", ""), ("tglg", "Tagalog", ""), ("tagb", "Tagbanwa", ""), ("tale", "Tai Le", ""),
  ("lana", "Tai Tham (Lanna)", ""), ("tavt", "Tai Viet", ""), ("tayo", "Tai Yo", ""), ("takr", "Takri", ""), ("taml", "Tamil", ""),
  ("tml2", "Tamil v.2", ""), ("tnsa", "Tangsa", ""), ("tang", "Tangut", ""), ("telu", "Telugu", ""), ("tel2", "Telugu v.2", ""),
  ("thaa", "Thaana", ""), ("thai", "Thai", ""), ("tibt", "Tibetan", ""), ("tfng", "Tifinagh", ""), ("tirh", "Tirhuta", ""),
  ("todr", "Todhri", ""), ("tols", "Tolong Siki", ""), ("toto", "Toto", ""), ("tutg", "Tulu-Tigalari", ""),
  ("ugar", "Ugaritic Cuneiform", ""), ("vai ", "Vai", ""), ("vith", "Vithkuqi", ""), ("wcho", "Wancho", ""), ("wara", "Warang Citi", ""),
  ("yezi", "Yezidi", ""),
  ("yi  ", "Yi", "For this tag value, NO-BREAK SPACE characters are used in this table rather than SPACE to ensure that two space characters are displayed. The actual tag byte sequence is 0x79 0x69 0x20 0x20."),
  ("zanb", "Zanabazar Square (Zanabazarin Dörböljin Useg, Xewtee Dörböljin Bicig, Horizontal Square Script)", "")]

/-- The fields of the table that `MVAR` can change, each with its tag. (`vhea#vhea-table-and-opentype-font-variations/4`) -/
def vheaMetrics : List (String × String) :=
  [("vasc", "ascent, vertTypoAscender"), ("vcof", "caretOffset"), ("vcrn", "caretSlopeRun"), ("vcrs", "caretSlopeRise"),
  ("vdsc", "descent, vertTypoDescender"), ("vlgp", "lineGap, vertTypoLineGap")]

/-- All registered features, in the order of their tags. -/
def features : List RegisteredFeature :=
  [Feature.aalt, Feature.abvf, Feature.abvm, Feature.abvs, Feature.afrc, Feature.akhn, Feature.apkn, Feature.blwf, Feature.blwm,
  Feature.blws, Feature.calt, Feature.case, Feature.ccmp, Feature.cfar, Feature.chws, Feature.cjct, Feature.clig, Feature.cpct,
  Feature.cpsp, Feature.cswh, Feature.curs, Feature.cv01, Feature.c2pc, Feature.c2sc, Feature.dist, Feature.dlig, Feature.dnom,
  Feature.dtls, Feature.expt, Feature.falt, Feature.fin2, Feature.fin3, Feature.fina, Feature.flac, Feature.frac, Feature.fwid,
  Feature.half, Feature.haln, Feature.halt, Feature.hist, Feature.hkna, Feature.hlig, Feature.hngl, Feature.hojo, Feature.hwid,
  Feature.init, Feature.isol, Feature.ital, Feature.jalt, Feature.jp78, Feature.jp83, Feature.jp90, Feature.jp04, Feature.kern,
  Feature.lfbd, Feature.liga, Feature.ljmo, Feature.lnum, Feature.locl, Feature.ltra, Feature.ltrm, Feature.mark, Feature.med2,
  Feature.medi, Feature.mgrk, Feature.mkmk, Feature.mset, Feature.nalt, Feature.nlck, Feature.nukt, Feature.numr, Feature.onum,
  Feature.opbd, Feature.ordn, Feature.ornm, Feature.palt, Feature.pcap, Feature.pkna, Feature.pnum, Feature.pref, Feature.pres,
  Feature.pstf, Feature.psts, Feature.pwid, Feature.qwid, Feature.rand, Feature.rclt, Feature.rkrf, Feature.rlig, Feature.rphf,
  Feature.rtbd, Feature.rtla, Feature.rtlm, Feature.ruby, Feature.rvrn, Feature.salt, Feature.sinf, Feature.size, Feature.smcp,
  Feature.smpl, Feature.ss01, Feature.ssty, Feature.stch, Feature.subs, Feature.sups, Feature.swsh, Feature.titl, Feature.tjmo,
  Feature.tnam, Feature.tnum, Feature.trad, Feature.twid, Feature.unic, Feature.valt, Feature.vapk, Feature.vatu, Feature.vchw,
  Feature.vert, Feature.vhal, Feature.vjmo, Feature.vkna, Feature.vkrn, Feature.vpal, Feature.vrt2, Feature.vrtr, Feature.zero]

end Fonts.Registry
