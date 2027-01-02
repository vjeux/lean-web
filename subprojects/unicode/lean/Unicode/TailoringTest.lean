import Unicode.Collation.Tailored
import Unicode.Gen.Roots

/-!
# Tests of tailorings

The rules of UTS #35 Part 5 on small examples: how each kind of them changes the order, prefixes beside contractions, and the settings.
The kernel cannot run hash maps in reasonable time, so these are checked by compiled code, as the suites are.
-/

namespace Unicode.Collation

open Tailored

/-- The latest root collation. -/
def latestRoot : RootData := root49_1

def pointsOfText (s : String) : List Nat := s.toList.map Char.toNat

/-- A collator for a text with rules, on the latest root. -/
def collator (rules : String) : Except String TailoredCollator := do
  let some db := latestRoot.database? | throw "no database"
  let rules ← (Rules.read db rules).mapError (·.why)
  let (table, options) ← tailoring latestRoot { rulesOf := fun tag => .error s!"nothing is called {tag}" } rules
  return { table, options }

/-- Strings with the relation between each two of them, at which level they differ: `a <₁ b` is `[("a", none), ("b", some .primary)]`. -/
def levelOf (c : TailoredCollator) (a b : String) : Option (Nat × Ordering) :=
  let (a, b) := (c.keyLevels (pointsOfText a), c.keyLevels (pointsOfText b))
  ((List.range a.length).zip (a.zip b)).findSome? fun (n, a, b) => if a == b then none else some (n + 1, Ord.compare a b)

/-- Whether strings are in this order by some rules, each two of them different at the level that stands between them; 0 is for two that are the same. -/
def isInOrder (rules : String) (first : String) (rest : List (Nat × String)) : Bool :=
  match collator rules with
  | .error _ => false
  | .ok c => (rest.foldl (init := (true, first)) fun (isRight, before) (level, own) =>
      (isRight && (match levelOf c before own with | none => level == 0 | some (n, o) => n == level && o == .lt), own)).1

/-- Whether a text with rules is refused. -/
def isRefused (rules : String) : Bool := !(collator rules).toBool

/-- spec 061 FR5 (UTS #35 Part 5, `#Orderings`): each operator puts a string behind another one with a difference at its level, `=` with none, and a later rule finds what the ones before it
have made. -/
def eachOperator : Bool :=
  isInOrder "&a<b2" "a" [(1, "b2"), (1, "b")] && isInOrder "&a<<z2" "a" [(2, "z2")] && isInOrder "&a<<<z2" "a" [(3, "z2")] &&
  isInOrder "&v=w" "v" [(0, "w"), (1, "x")] && isInOrder "[strength 4]&k<<<<q" "k" [(4, "q"), (1, "l")] &&
  isInOrder "&a<g &a<h<k" "a" [(1, "h"), (1, "k"), (1, "g"), (1, "b")] && isInOrder "&a<g &a<h<k &h<<g" "a" [(1, "h"), (2, "g"), (1, "k"), (1, "b")] &&
  isInOrder "&b<q<<<Q &a<x<<<X<<q<<<Q<z" "a" [(1, "x"), (3, "X"), (2, "q"), (3, "Q"), (1, "z"), (1, "b")] &&
  isInOrder "&b<q &q<<<Q &a<x &x<<<X &X<<q &q<<<Q &Q<z" "a" [(1, "x"), (3, "X"), (2, "q"), (3, "Q"), (1, "z"), (1, "b")]

/-- spec 061 FR5 (`#Orderings`, `#Contractions`, `#Expansions`): lists with `*`, ranges in them, strings of more than one character, and expansions both ways. -/
def listsAndStrings : Bool :=
  isInOrder "&a<*q-sxy" "a" [(1, "q"), (1, "r"), (1, "s"), (1, "x"), (1, "y"), (1, "b")] && isRefused "&a<*b-d-g" && isRefused "&a<*ä" &&
  isInOrder "&k<ch" "k" [(1, "ch"), (1, "l")] && isInOrder "&k<ch" "cg" [(1, "ci")] &&
  isInOrder "&ae<x" "ae" [(1, "x"), (1, "af")] && isInOrder "&a<z/e" "ae" [(1, "ay"), (1, "z"), (1, "b")] &&
  isInOrder "&ae=x &x<w" "ae" [(0, "x"), (1, "w"), (1, "af")]

/-- spec 061 FR5 (`#Context_Sensitive_Mappings`): a prefix counts what was read already, the longest one that has a string for what comes is taken, and without one the mapping without a prefix. -/
def prefixes : Bool :=
  let rules := "&d=ch &u=p|c &v=p|ci &w=p|c\u0302 &x=op|ck"
  isInOrder rules "ch" [(0, "d")] && isInOrder rules "pc" [(0, "pu")] && isInOrder rules "pci" [(0, "pv")] && isInOrder rules "pch" [(0, "puh")] &&
  isInOrder rules "pc\u0302" [(0, "pw")] && isInOrder rules "pc\u0323\u0302" [(0, "pw\u0323")] && isInOrder rules "opck" [(0, "opx")] && isInOrder rules "opch" [(0, "opuh")] &&
  -- Without the mapping for `p|c`, the contraction comes again.
  isInOrder "&d=ch &v=p|ci" "pch" [(0, "pd")] &&
  -- What is read as a contraction is a prefix, too.
  isInOrder "&y=op &z=p|x" "opx" [(0, "yz")] && isInOrder "&y=op &z=px" "opx" [(0, "yx")] &&
  isInOrder "&a<<<a|'-' &e<<<e|'-'" "aa" [(3, "a-")]

/-- spec 061 FR5 (`#Placing_Characters_Before_Others`, `#Logical_Reset_Positions`): the place in front of a string, and those that have names. -/
def positions : Bool :=
  isInOrder "&[before 1]b<z2" "az" [(1, "z2"), (1, "b")] && isInOrder "&[before 2]b<<z2" "a" [(1, "z2"), (2, "b")] && isInOrder "&[before 3]b<<<z2" "a" [(1, "z2"), (3, "b")] &&
  isRefused "&[before 2]b<z2" && isRefused "&a" && isRefused "<a" &&
  isInOrder "&[last regular]<z2" "z" [(1, "z2"), (1, "一")] && isInOrder "&[first regular]<z2" "!" [(1, "z2"), (1, "a")] &&
  isInOrder "&[last tertiary ignorable]=z2" "a" [(0, "az2")] && isRefused "&[last trailing]<z2" && isRefused "&[no such position]<z2"

/-- spec 061 FR5 (`#Setting_Options`, `#Case_Parameters`, `#Script_Reordering`): the settings, and what an unknown one is. -/
def settings : Bool :=
  isInOrder "[strength 1]" "a" [(0, "Ä"), (1, "b")] && isInOrder "[strength 1][caseLevel on]" "a" [(0, "ä"), (2, "A"), (1, "b")] && isInOrder "[strength 2]" "a" [(0, "A"), (2, "ä")] &&
  isInOrder "[alternate shifted]" "ab" [(0, "a-b"), (0, "a b")] && isInOrder "[alternate shifted][strength 4]" "a b" [(4, "a-b"), (4, "ab")] &&
  isInOrder "[backwards 2]" "côte" [(2, "coté")] && isInOrder "" "coté" [(2, "côte")] && isInOrder "[caseFirst upper]" "A" [(3, "a")] && isInOrder "[caseFirst lower]" "a" [(3, "A")] &&
  isInOrder "[numericOrdering on]" "a2" [(1, "a10"), (1, "a010b")] && isInOrder "" "a10" [(1, "a2")] &&
  isInOrder "[reorder Grek Latn digit]" "α" [(1, "a"), (1, "1"), (1, "я")] && isInOrder "[reorder Zzzz digit]" "я" [(1, "1")] &&
  isInOrder "[alternate shifted][maxVariable space]" "ab" [(0, "a b"), ] && isInOrder "[alternate shifted][maxVariable space]" "a-b" [(1, "ab")] &&
  isRefused "[reorder Grek Grek]" && isRefused "[reorder]" && isRefused "[strength 7]" && isRefused "[maxVariable digit]" && isRefused "[noSuchSetting on]"

/-- spec 061 FR5 (`#Rules`): white space, comments, apostrophes and escapes. -/
def syntaxOfRules : Bool :=
  isInOrder "# a comment\n& a < z2 # and another one\n < z3" "a" [(1, "z2"), (1, "z3"), (1, "b")] && isInOrder "&a<'z 2'" "a" [(1, "z 2")] && isInOrder "&''<a" "'" [(1, "a")] &&
  isInOrder "&\\u0061<\\U0000007A2" "a" [(1, "z2"), (1, "b")] && isRefused "&a<z2]" && isRefused "&a<'z" && isRefused "&A < \uFFFE"

/-- spec 061 FR5 (`#Special_Purpose_Commands`): contractions that are turned off, and rules that are taken from elsewhere. -/
def commands : Bool :=
  isInOrder "&k<ch [suppressContractions [c]]" "cg" [(1, "ch"), (1, "ci")] && isRefused "[import de-u-co-phonebk]" &&
  ((do
    let some db := latestRoot.database? | throw "no database"
    let read (s : String) : Except String (List Rule) := (Rules.read db s).mapError RuleError.why
    let (table, options) ← tailoring latestRoot { rulesOf := fun tag => if tag == "x" then read "&a<z2" else .error "no" } (← read "[import x]&z2<z3")
    let c : TailoredCollator := { table, options }
    return levelOf c "a" "z2" == some (1, Ordering.lt) && levelOf c "z2" "z3" == some (1, Ordering.lt) && levelOf c "z3" "b" == some (1, Ordering.lt)).toOption.getD false)

/-- Rules, two strings, and how these compare by ICU 78.3 (in Node 26.15.1, by its sort keys): the level at which they differ, 0 for none. `none` stands for rules that ICU refuses. They were written for what a reader had found wrong here: the middle dot
behind an L, what stands behind ignored characters and behind positions, characters that no rule can have, marks between the parts of a contraction, and codes and settings that there are not. ICU also refuses `&[last implicit]<z2`, which the text allows, and takes
U+0387, which is canonically a middle dot, for another character in `[suppressContractions …]`. -/
def asIcuHasThem : List (String × String × String × Option (Nat × Ordering)) := [
  ("&l<ll<<<Ll<<<LL", "ll\\u00B7z", "lla", some (1, .gt)),
  ("&l<ll<<<Ll<<<LL", "ll\\u00B7", "ll", some (2, .gt)),
  ("&k<cl", "cl\\u00B7z", "cla", some (1, .gt)),
  ("&x=l|\\u00B7", "l\\u00B7", "lx", some (0, .eq)),
  ("[suppressContractions [\\u00B7]]", "l\\u00B7z", "la", some (1, .lt)),
  ("[suppressContractions [\\u00B7]]", "l\\u00B7", "l", some (1, .gt)),
  ("[suppressContractions [l]]", "l\\u00B7z", "la", some (1, .gt)),
  ("&[first tertiary ignorable]<<\\u00E0", "\\u00E0b", "b", some (2, .gt)),
  ("&[last tertiary ignorable]<<<x2", "x2b", "b", some (3, .gt)),
  ("[reorder Arab]&[last tertiary ignorable]<<<\\u0610<<<\\u0611", "\\u0627\\u0610\\u0628", "\\u0627\\u0628", some (3, .gt)),
  ("&[first secondary ignorable]=\\u0487<<\\u0485<<\\u0486", "\\u0430\\u0485\\u0431", "\\u0430\\u0431", some (2, .gt)),
  ("&[last variable]<<x2 &[last variable]<<y2", "x2", "y2", some (2, .lt)),
  ("&[last variable]<<<x2 &[last variable]<<<y2", "x2", "y2", some (3, .lt)),
  ("&[last variable]<<<<x2 &[last variable]<<<<y2", "x2", "y2", some (4, .lt)),
  ("&[last variable]<<x2 &[last variable]<<<y2", "x2", "y2", some (3, .lt)),
  ("&[last variable]<<<x2 &[last variable]<<y2", "x2", "y2", some (2, .lt)),
  ("&[last variable]<x2 &[last variable]<<y2", "x2", "y2", some (2, .lt)),
  ("&[last primary ignorable]<<<x2 &[last primary ignorable]<<<y2", "ax2", "ay2", some (3, .lt)),
  ("&[last primary ignorable]<<x2<<<y2 &[last primary ignorable]<<<w2", "ay2", "aw2", some (3, .lt)),
  ("&[last secondary ignorable]<<<x2 &[last secondary ignorable]<<<y2", "ax2", "ay2", some (3, .lt)),
  ("&[first variable]<<x2 &[first variable]<<y2", "x2", "y2", some (2, .gt)),
  ("&[before 1][first regular]<x2 &[first regular]<<y2", "x2", "y2", some (2, .lt)),
  ("&[before 1][first regular]<x2 &[first regular]<y2", "y2", "`", some (1, .lt)),
  ("&[first trailing]<z2", "a", "z2", some (1, .lt)),
  ("&[first trailing]<z2", "z2", "\\uFFFD", some (1, .gt)),
  ("&[last trailing]<z2", "", "", none),
  ("&a<\\u4E00 &[first implicit]<z2", "z2", "b", some (1, .gt)),
  ("&a<\\u4E00 &[first implicit]<z2", "z2", "\\u4E01", some (1, .lt)),
  ("&a<*\\uFFFE", "", "", none),
  ("&a<*\\uFFFD", "", "", none),
  ("&a<*x\\uFFFFy", "", "", none),
  ("&a<x\\uFFFFy", "", "", none),
  ("&a<x\\uDC00", "", "", none),
  ("&a<\\uD83D\\uDE00", "\\uD83D\\uDE00", "b", some (1, .lt)),
  ("&d=c\\u0302 &q=c\\u0323\\u0302|x", "c\\u0323\\u0302x", "d\\u0323q", some (0, .eq)),
  ("&a<一\\u0345", "一\\u0345\\u0323b", "b", some (1, .lt)),
  ("&a<一\\u0345", "一\\u0323\\u0345b", "b", some (1, .lt)),
  ("[reorder Abcd]", "", "", none),
  ("[reorder Chis]", "", "", none),
  ("[reorder Hira Kana]", "", "", none),
  ("[reorder Hani Hans]", "", "", none),
  ("[reorder Aran]", "a", "1", some (1, .gt)),
  ("[reorder Jpan]", "a", "1", some (1, .gt)),
  ("[hiraganaQ off]", "a", "b", some (1, .lt)),
  ("&[before 2]a<<x2<<<y2", "y2", "a", some (2, .lt)),
  ("&[before 3]a<<<x2<<<<y2", "y2", "a", some (3, .lt))]

/-- Whether two strings compare here as such a line says. -/
def isSoHere : String × String × String × Option (Nat × Ordering) → Bool
  | (rules, a, b, relation) => match collator s!"{rules}[strength 4]", relation with
    | .error _, none => true
    | .ok c, some (level, sign) =>
      let keys (s : String) : List (List Nat) := c.keyLevels (((Rules.unescape (pointsOfText s)).toOption).getD [])
      let (a, b) := (keys a, keys b)
      (((List.range a.length).zip (a.zip b)).findSome? fun (n, a, b) => if a == b then none else some (n + 1, Ord.compare a b)).getD (0, .eq) == (level, sign)
    | _, _ => false

/-- spec 061 FR5 (UTS #35 Part 5, `#Context_Sensitive_Mappings`, `#Logical_Reset_Positions`, `#tailored_noncharacter_weights`, `#Script_Reordering`, `#Special_Purpose_Commands`): the same relations here. -/
def likeIcu : Bool := asIcuHasThem.all isSoHere

/-- spec 061 FR5 (UTS #35 Part 5, `#Orderings`, `#Setting_Options`, `#Interpretation_reordering`): what the text has and ICU 78.3 refuses. A letter behind a mark stands in front of all others, and behind U+FFFE; a fourth weight behind what is ignored is above
those of all letters; Hiragana can be in front at the fourth level; and `[first Hani]` is the edge in front of the ideographs. -/
def beyondIcu : Bool := [
  ("&\\u0301<x2<y2", "\\u0301", "x2", some (1, Ordering.lt)), ("&\\u0301<x2<y2", "x2", "y2", some (1, .lt)), ("&\\u0301<x2<y2", "y2", "\\u0009", some (1, .lt)), ("&\\u0301<x2", "\\uFFFE", "x2", some (1, .lt)),
  ("&\\u0001<<<<x2<<<<y2", "ab", "ax2b", some (4, .lt)), ("&\\u0001<<<<x2<<<<y2", "ax2b", "ay2b", some (4, .lt)), ("&\\u0001<<<<x2", "ab", "ax2", some (1, .gt)),
  ("&か=カ[alternate shifted][hiraganaQ on]", "か", "カ", some (4, .lt)), ("&か=カ[alternate shifted][hiraganaQ on]", "-", "か", some (1, .lt)), ("&か=カ[alternate shifted]", "か", "カ", some (0, .eq)),
  ("&[first Hani]<x2", "x2", "\\u4E00", some (1, .lt)), ("&[first Hani]<x2", "x2", "z", some (1, .gt)), ("&[first Hani]<x2[reorder Hani]", "x2", "a", some (1, .lt))].all isSoHere &&
  isRefused "&[first Latn]<x2" && isRefused "&[last Hani]<x2"

/-- spec 061 FR5 (UTS #35 Part 5, `#Setting_Options`): the variable top goes up to the end of the group that it is in, and a letter is none. -/
def variableTops : Bool :=
  isInOrder "[alternate shifted]&' '<[variable top]" "a" [(0, "a "), (1, "a-")] && isInOrder "[alternate shifted]&'!'<[variable top]" "a" [(0, "a-"), (1, "a`")] && isInOrder "[alternate shifted]&'$'<[variable top]" "a" [(0, "a$"), (1, "a1")] &&
    isInOrder "[alternate shifted]&' '<z2&z2<[variable top]" "a" [(0, "a "), (1, "a-")] && isRefused "&a<[variable top]" && isRefused "&1<[variable top]" && isRefused "&\\u0301<[variable top]" && isRefused "&' '<<[variable top]" && isRefused "&' '<[last variable]"

/-- spec 061 FR5 (UTS #35 Part 5, `#Setting_Options`): the keys of a language tag set what the rules with the same meaning set, and what is no value of a key is refused. -/
def keysOfTags : Bool :=
  let by_ (keys : List (String × String)) (a b : String) : Option (Nat × Ordering) := ((tailoring latestRoot { rulesOf := .error } (keys.map fun (name, value) => .key name value)).toOption.map fun (table, options) =>
    (levelOf { table, options } a b).getD (0, .eq))
  by_ [("ks", "level1")] "a" "á" == some (0, .eq) && by_ [("ks", "level1"), ("kc", "")] "a" "A" == some (2, .lt) && by_ [("kf", "upper")] "a" "A" == some (3, .gt) && by_ [("kf", "upper"), ("kf", "false")] "a" "A" == some (3, .lt) &&
    by_ [("kb", "true")] "côte" "coté" == some (2, .lt) && by_ [("kb", "true"), ("kb", "false")] "côte" "coté" == some (2, .gt) && by_ [("kn", "")] "a2" "a10" == some (1, .lt) && by_ [("kr", "grek-latn")] "a" "α" == some (1, .gt) &&
    by_ [("ka", "shifted"), ("kv", "space")] "a" "a " == some (0, .eq) && by_ [("ka", "shifted"), ("vt", "0020")] "a" "a-" == some (1, .lt) && by_ [("ka", "shifted"), ("vt", "0020-0021")] "a" "a-" == some (0, .eq) &&
    [("ks", "level5"), ("ka", "true"), ("kn", "maybe"), ("kr", ""), ("kr", "grek-grek"), ("kv", "digit"), ("vt", "0061"), ("vt", "xyz"), ("vt", ""), ("zz", "true")].all fun key => (by_ [key] "a" "b").isNone

/-- spec 061 FR5 (UTS #35 Part 5, `#Logical_Reset_Positions`): a position goes with the rules before it, also `[first implicit]`: what stands in front of the first ideograph at a weaker level is the first one for the next reset. At the first level it is not, for its
weight is none that is made from a code point. ICU 78.3 says the same of each line. -/
def positionsGoWithTheRules : Bool := [
  ("&[before 2][first implicit]<<x2 &[first implicit]<<y2", "x2", "y2", some (2, Ordering.lt)), ("&[before 2][first implicit]<<x2 &[first implicit]<<y2", "y2", "\\u4E00", some (2, .lt)),
  ("&[before 2][first implicit]<<x2 &[first implicit]<y2", "y2", "\\u4E00", some (1, .gt)), ("&[before 3][first implicit]<<<x2 &[first implicit]<<<y2", "y2", "\\u4E00", some (3, .lt)),
  ("&[before 1][first implicit]<x2 &[first implicit]<<y2", "\\u4E00", "y2", some (2, .lt))].all isSoHere

/-- spec 061 FR5 (`#Rules`, which goes to ICU's `UnicodeString::unescape()`): every kind of escape, and those that are none. -/
def escapes : Bool :=
  let of (s : String) : Option (List Nat) := (Rules.unescape (pointsOfText s)).toOption
  [("\\x41", [0x41]), ("\\x{1F600}", [0x1F600]), ("\\x4z", [4, 0x7A]), ("\\x414", [0x41, 0x34]), ("\\a\\b\\e\\f\\v\\n\\r\\t", [7, 8, 0x1B, 0xC, 0xB, 0xA, 0xD, 9]), ("\\101", [0x41]), ("\\1012", [0x41, 0x32]), ("\\19", [1, 0x39]), ("\\8", [0x38]), ("\\400", [0x100]),
    ("\\u0041z", [0x41, 0x7A]), ("\\U0001F600", [0x1F600]), ("\\uD83D\\uDE00\\uDE00", [0x1F600, 0xDE00]), ("\\uD83Dx", [0xD83D, 0x78]), ("\\cA\\c?", [1, 0x1F]), ("\\N\\\\\\\"\\'", [0x4E, 0x5C, 0x22, 0x27])].all (fun (s, points) => of s == some points) &&
    ["\\x{}", "\\x{110000}", "\\x{41", "\\xz", "\\u41", "\\U00110000", "\\U1F600", "a\\"].all fun s => of s == none

/-- spec 061 FR5 (`#File_Format_FractionalUCA_txt`): by radical and stroke ideographs keep their order whatever the rules are, for the numbers of new weights are above those of all ideographs in every root. U+2CDC5 to U+2CDC7 have three places in a row
in the list of CLDR 49.1, the first of which was once the number of the first new weight. -/
def ideographsStay : Bool :=
  let highest (root : RootData) : Nat := (List.range 0x34000).foldl (fun most c => max most (root.ideographs.get c)) 0
  let made (rules : String) : Except String (TailoredTable × Options) := do
    let some db := latestRoot.database? | throw "no database"
    let rules ← (Rules.read db rules).mapError RuleError.why
    tailoring latestRoot { rulesOf := .error } rules (isByRadical := true)
  let inOrder (rules : String) : Bool := match made rules with
    | .error _ => false
    | .ok (table, options) =>
      let c : TailoredCollator := { table, options }
      let all := [0x4E00, 0x2CDC5, 0x2CDC6, 0x2CDC7, 0x2A6D6]
      (all.zip (all.drop 1)).all fun (a, b) => c.compare [a] [b] == .lt
  roots.all (fun root => 100000 < highest root && 2 * (0x8000 + highest root) < tailored) && inOrder "" && inOrder "&a<b2<b3<b4"

/-- spec 061 FR5 (`#Script_Reordering`): a code is that of a script in the release itself. Small Seal is one in CLDR 49 and none in 48; `Latf` is a code of the locale data alone; the long name of a script, one for private use and what stands for no script of its own are none.
The codes of the core groups and `others` are words of their own, and `Zzzz` is `others`. -/
def codesOfScripts : Bool :=
  let takes (root : RootData) (words : List String) : List Bool := words.map fun word => (Options.reorderCode? root word).isSome
  takes root48_2 ["Seal", "Latf", "Latn", "latn", "Latin", "Qaaa", "Zyyy", "Zinh", "Abcd", "Lat", ""] == [false, true, true, true, false, false, false, false, false, false, false] &&
    takes latestRoot ["Seal", "Latf", "Latn", "Zyyy", "Zinh"] == [true, true, true, false, false] &&
    ["Zzzz", "others", "digit", "Grek"].map (Options.reorderCode? root48_2) == [some .others, some .others, some (.group .digit), some (.script "grek")]

/-- spec 061 FR5 (`#File_Format_FractionalUCA_txt`, contractions of U+FDD1): a group begins at a place of its own, behind all of the group before it. So the emoji of CLDR's collation for them stand between the symbols and the currencies, and go with the symbols when these are
moved. Alone, or with a character that stands for no group, U+FDD1 is what is not assigned. -/
def edgesOfGroups : Bool :=
  isInOrder "" "+" [(1, "\uFDD1€"), (1, "¤"), (1, "$"), (1, "\uFDD14"), (1, "0"), (1, "9"), (1, "\uFDD1L"), (1, "a"), (1, "z"), (1, "\uFDD1字"), (1, "一"), (1, "\uFDD1\uFDD0"), (1, "\uFDD1"), (1, "\uFDD1a")] &&
    isInOrder "&[before 1]\uFDD1€<😀<😃" "+" [(1, "😀"), (1, "😃"), (1, "$"), (1, "0")] &&
    isInOrder "[reorder digit symbol]&[before 1]\uFDD1€<😀<😃" "$" [(1, "0"), (1, "+"), (1, "😀"), (1, "😃"), (1, "a")] &&
    -- What rules put at an edge itself is the first one of the group, and what stands in front of it belongs to the group before.
    isInOrder "&[before 2]\uFDD1☺<<x2 &[before 3][first regular]<<<y2 &[before 1][first regular]<z2 &[last variable]<w2" "𞗿" [(1, "z2"), (1, "w2"), (1, "y2"), (3, "x2"), (1, "`")] &&
    isInOrder "&\uFDD1☺<<x2 &[first regular]<<<y2" "𞗿" [(1, "x2"), (3, "y2"), (1, "`")] &&
    -- The place of Hangul is found by the parts of its syllable, and a number that counts by its value stands behind the edge of the digits and what a rule has put there.
    isInOrder "" "𐴉" [(1, "\uFDD1가"), (1, "가"), (1, "\uFDD1か")] && isInOrder "[numericOrdering on]&\uFDD14<z2" "\uFDD14" [(1, "z2"), (1, "0"), (1, "9"), (1, "10"), (1, "a")]

/-- spec 061 FR5 (`#File_Format_FractionalUCA_txt`): what tells `æ`, `ſ` and `ꝺ` from `ae`, `s` and `d` is a part of the letter, above the letter itself and what rules put behind it, and below every letter with a mark behind it. `ŀ` has a middle dot by itself, the highest
mark of all. -/
def variantsOfLetters : Bool :=
  isInOrder "" "ae" [(2, "aé"), (2, "áe"), (2, "æ")] && isInOrder "[backwards 2]" "ae" [(2, "æ"), (2, "áe"), (2, "aé")] && isInOrder "[backwards 2]" "ss" [(2, "ſs"), (2, "šs"), (2, "sſ"), (2, "sš")] &&
    isInOrder "&d<<đ<<<Đ" "dd" [(2, "dđ"), (3, "dĐ"), (2, "dꝺ"), (2, "ḋd")] && isInOrder "&[before 2]ſ<<x2&s<<y2" "s" [(2, "ṡ"), (2, "y2"), (2, "x2"), (2, "ſ")] &&
    isInOrder "" "l" [(2, "ĺ"), (2, "ŀ"), (0, "l·")] && isInOrder "&[last primary ignorable]<<x2" "ŀ" [(2, "lx2")] &&
    -- The radicals of U+4E36, which have its weight in two halves.
    isInOrder "" "丶" [(3, "⼂"), (2, "⼂\u0301"), (2, "⺀"), (2, "⺀\u0301"), (1, "丷")]

#guard variantsOfLetters
#guard edgesOfGroups
#guard codesOfScripts
#guard ideographsStay
#guard likeIcu
#guard beyondIcu
#guard variableTops
#guard keysOfTags
#guard positionsGoWithTheRules
#guard escapes
#guard eachOperator
#guard listsAndStrings
#guard prefixes
#guard positions
#guard settings
#guard syntaxOfRules
#guard commands

end Unicode.Collation
