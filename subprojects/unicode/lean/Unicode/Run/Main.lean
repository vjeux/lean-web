import Protocol.Batch
import Unicode.Bidi.Display
import Unicode.Casing.Mappings
import Unicode.Collation.Tailored
import Unicode.Emoji.Sequences
import Unicode.Encoding.Schemes
import Unicode.Gen.Roots
import Unicode.Idna.Derivation
import Unicode.Idna.Idna2008
import Unicode.Run.Kinds
import Unicode.Segmentation.CssLines
import Unicode.Segmentation.Lines
import Unicode.Text

/-!
# The program for the suites (spec 061 FR17)

`lean-web-unicode` answers a line of JSON for each line of JSON. A request has the `"version"` of the standard, and `"ask"`
says what is asked. Values are written as the files of the Character Database write them:

* `property`, with its `"name"`: `{"runs": [[0, "Cc"], [32, "Zs"], …]}`, from which code point on it has which value. A code
  point that a mapping has as itself is `#`, and where there is no value it is empty;
* `domains`: the same for the status, the mapping and the note of `IdnaMappingTable.txt`, with semicolons between them, and `derivedDomains`: the same rows as other properties make
  them (UTS #46 §6, RFC 5892 §3);
* `collation`, `emoji` and `variations`, each with `"strings"`: `{"of": […], "strings": […], "count": …}`: what every code
  point has by itself, then each of the strings, and how many strings are in the tree;
* `names`: every property with its names, and those of its values;
* `lists`: what the other files say that is about a few characters;
* `normalize`, with `"texts"`: `{"texts": [[…], …]}`: of each text its NFC, NFD, NFKC and NFKD;
* `changed`: `{"changed": […]}`: every code point that one of these forms changes;
* `cases`, with a `"language"` where there is one: for every code point its upper, lower and title case, its folding, the one
  of Turkic languages, and the simple forms of the first four, with semicolons between them, as `property` has it;
* `sortKeys`, with `"texts"` and `"variables"` that is `shifted` or `non-ignorable`: `{"keys": […], "orders": "<=>…"}`, the
  key of each text by the default table with four levels and the text itself, and how each one after the first compares with
  the one before it;
* `rootKeys`, with the `"release"` of the locale data, `"texts"` and `"variables"`: the same by the root collation of this release, and `"tailored"`, the orders once more by the collator that a locale without rules gets;
* `convert`, with `"texts"` and `"to"` that is `upper` or `lower`, and a `"language"`: `{"texts": […]}` in that case;
* `kinds`: `{"runs": …, "derived": …}`, the kinds of each code point that chapter 3 and UAX #15 define, by letters (`Unicode.Run.kindsOf`), and whether
  the core properties of each follow from the others (UAX #44, 5.5);
* `texts`, with `"texts"`: `{"texts": […]}`, what each text is by the definitions of chapter 3 and UAX #15 (`Unicode.Run.ofText`);
* `decode`, with `"strings"` of code units and `"form"` that is `utf-8`, `utf-16` or `utf-32`: `{"texts": [{"text", "isWellFormed", "isSame"}, …]}`: what each sequence is decoded to, whether it is well-formed, and whether a well-formed text is encoded to the same units again;
  With it, its units in each encoding form, whether each unit is one of this form, and how many pairs of surrogates there are;
* `serialize`, with `"texts"`, `"scheme"`, `"order"` and `"hasMark"`, and `parse`, with `"strings"` of bytes: `{"texts": [bytes, …]}` and `{"texts": [[units, how many bytes are left, text], …]}`;
* `ages`: `{"groups": [[name, runs], …], "ages": [[name, runs], …]}`: which code points are in each group of categories, and which were assigned in each version;
* `emojiCodes`, with `"texts"` and the `"codes"` of regions and of parts of countries: `{"texts": [{"isValidFlag", "isValidTagged", "style"}, …]}`;
* `emojiForms`, with `"texts"`: `{"texts": [{"form", "status"}, …]}`: whether each text is an emoji, by the grammar of UTS #51 §1.4, and how it is qualified, by the names of `emoji-test.txt`;
* `clusters`, with `"texts"` of code points in hexadecimal digits: `{"texts": [[0, 2, …], …]}`: where the grapheme clusters of each text begin and where it ends, counted in characters (UAX #29 §3.1.1): the extended ones, or with `"variant": "legacy"` the others;
* `breaks`, with `"of"` that is `lines`, and a `"text"` or its `"units"` of UTF-16: `{"breaks": ["× LB2", …, "! LB3"]}`: what stands at every place of the text, from its start to its end, and the rule that decides there (UAX #14 §6); with `"example"`
  for a tailoring by its number in §8.2, `"context"` that is `east asian`, and `"classes"`, `{"1": "GL"}`, for the classes that somebody else gives to some characters;
* `pair`, with a `"text"` of two characters: `{"pair": …}`: whether a break between their classes is `direct`, `indirect` or `prohibited` (UAX #14 §2);
* `bidi levels`, with a `"text"` or the names of `"types"`, and a `"direction"`, which is `left`, `right`, `auto` or `auto, else right`: `{"paragraphs": [0], "levels": [0, null, 1]}`, the level of each paragraph and of each character, with
  nothing for one that UAX #9 removes, on `"lines"` with so many characters each. `"digits"`, `"spans"`, `"before"` and `"after"` are what a higher-level protocol has otherwise, and with `"capitals": true` the letters A to Z go to the left;
* `bidi texts` of many, `"texts"`, each with what `bidi levels` asks for: `{"texts": [{"paragraphs": …, "levels": …, "order": [1, 0]}]}`, the same for each on one line, with the order of its places from left to right;
* `bidi matches` of a `"text"` or of `"types"`: `{"matches": [2, null, null]}`, for each character the place of the PDI or the PDF that it matches, for whoever makes markup of formatting characters;
* `bidi runs` of the same: `{"sequences": [{"places": …, "level": …, "start": "L", "end": "R"}]}`, the isolating run sequences of a paragraph;
* `bidi display` of a `"text"`: `{"lines": ["…"]}`, what somebody sees from left to right, with mirrored characters in the place of others, and those of `"mirrors"`, which has them in pairs; with `"marks": "behind"` marks stand behind
  their letters, and `"segments"` are divided from each other;
* `bidi forms` of a `"text"`: `{"forms": ["initial", …]}`, the forms of letters that join others;
* `css lines`, with a `"text"`, its `"language"`, and the values of `"line-break"` and `"word-break"`: `{"behind": ["prohibited", "allowed", …]}`, what is behind each character by CSS Text 4; and with `"rules": true` also what decided
  each, and whether somebody with a dictionary would know better;
* `number`, with a `"text"`: `{"number": …}`: whether its classes have the form of a number that no line should divide (UAX #14 §6.2);
* `lines`, with a `"text"`, its `"room"`, and `"emergency"`: `{"lines": […]}`: the text on lines with so many characters each (UAX #14 §3);
* `offsets`, with `"pairs"`, each `[x, p, y, q]`: whether x and y are canonically equivalent at those places;
* `domainNames`, with `"domains"`, `"to"` that is `ascii` or `text`, and `"transitional"`: `{"results": [{"domain", "errors"}, …]}`, each domain with all other flags of UTS #46 as
  `IdnaTestV2.txt` has them, and what is wrong with it by the names of that file.
-/

namespace Unicode.Run

open Protocol (Json)

/-- A number in hexadecimal digits, four at least. -/
def hex (n : Nat) : String :=
  let digits := (Nat.toDigits 16 n).map Char.toUpper
  "".pushn '0' (4 - digits.length) ++ String.ofList digits

def spaced (parts : List String) : String := " ".intercalate parts

/-- What a value is called. -/
def shown (p : Property) : PropertyValue → String
  | .binary b => if b then "Y" else "N"
  | .named place => nameAt place
  | .set places => spaced (places.map nameAt)
  | .number none => "NaN"
  | .number (some n) => if n.den = 1 then s!"{n.num}" else s!"{n.num}/{n.den}"
  | .points none => ""
  | .points (some text) => spaced (text.map hex)
where
  nameAt (place : Nat) : String := (p.values[place]?.bind List.head?).getD s!"value {place}"

/-- A property of all code points. Nothing stands for the code point itself. -/
def ofProperty (db : Database) (p : Property) : Json :=
  let value (c : Nat) : Option PropertyValue := match p.value db c with
    | .points (some [other]) => if other = c then none else some (.points (some [other]))
    | value => some value
  runs value fun | none => "#" | some value => shown p value

def nameOfStatus : IdnaStatus → String
  | .valid => "valid"
  | .ignored => "ignored"
  | .mapped => "mapped"
  | .deviation => "deviation"
  | .disallowed => "disallowed"

def shownDomain (status : IdnaStatus) (mapping : Option (List Nat)) (note : Idna2008) : String :=
  ";".intercalate [nameOfStatus status, spaced ((mapping.getD []).map hex), match note with | .allowed => "" | .nv8 => "NV8" | .xv8 => "XV8"]

def ofDomains (db : Database) : Json :=
  runs (fun c => (db.idnaStatus c, db.idnaMapping c, db.idna2008 c)) fun (status, mapping, note) => shownDomain status mapping note

/-- The table for domain names, made of other properties. What is valid and not in IDNA2008 has a note: `XV8` when only a later version of Unicode has taken it away there, which has happened to U+19DA
alone (RFC 6452 §2), and `NV8` else. The full stop is in no label, and the file has no note for it. -/
def ofDerivedDomains (db : Database) : Json :=
  let note (c : Nat) (status : IdnaStatus) : Idna2008 := match status, Idna.Idna2008.status db c with
    | .valid, .disallowed | .valid, .unassigned => if c = 0x2E then .allowed else if c = 0x19DA then .xv8 else .nv8
    | _, _ => .allowed
  runs (fun c => let (status, mapping) := Idna.derived db c; (status, mapping, note c status)) fun (status, mapping, note) => shownDomain status mapping note

/-- `[.1C47.0020.0002]`, and a star for a variable element. -/
def shownElement (e : CollationElement) : String :=
  s!"[{if e.isVariable then "*" else "."}{hex e.primary}.{hex e.secondary}.{hex e.tertiary}]"

def nameOfEmoji : EmojiSequence → String
  | .basicEmoji => "Basic_Emoji"
  | .keycap => "Emoji_Keycap_Sequence"
  | .modifier => "RGI_Emoji_Modifier_Sequence"
  | .flag => "RGI_Emoji_Flag_Sequence"
  | .tag => "RGI_Emoji_Tag_Sequence"
  | .zwj => "RGI_Emoji_ZWJ_Sequence"

def shownVariation : Variation → String
  | .textStyle => "text style"
  | .emojiStyle => "emoji style"
  | .glyph none => "glyph"
  | .glyph (some s) => spaced ("glyph" :: [(s.isolate, "isolate"), (s.initial, "initial"), (s.medial, "medial"),
      (s.final, "final")].filterMap fun (is, name) => if is then some name else none)

/-- What the strings with one code point have, and then those that are asked. -/
def ofStrings (f : List Nat → Option String) (count : Nat) (strings : List (List Nat)) : Json :=
  let one := (List.range codePoints).filterMap fun c => (f [c]).map fun text => Json.arr [.num c, .str text]
  .obj [("of", .arr one), ("strings", .arr (strings.map fun s => .str ((f s).getD ""))), ("count", .num count)]

def nameOfContext : CaseContext → String
  | .finalSigma => "Final_Sigma"
  | .afterSoftDotted => "After_Soft_Dotted"
  | .moreAbove => "More_Above"
  | .notBeforeDot => "Not_Before_Dot"
  | .afterI => "After_I"

def ofLists (db : Database) : Json :=
  let points (text : List Nat) := spaced (text.map hex)
  let line (fields : List String) : Json := .str ("; ".intercalate fields)
  .obj [
    ("SpecialCasing", .arr (db.specialCases.map fun s => line [hex s.point, points s.lower, points s.title, points s.upper,
      spaced (s.language.toList ++ (s.context.map nameOfContext).toList)])),
    ("CaseFolding", .arr (db.turkicFoldings.map fun (c, text) => line [hex c, "T", points text])),
    ("BidiMirroring", .arr (db.bestFits.map fun c => .str (hex c))),
    ("NormalizationCorrections", .arr (db.corrections.map fun n =>
      line [hex n.point, points n.original, points n.corrected, n.version])),
    ("allkeys", .arr (db.implicitWeights.map fun (first, last, base) => line [s!"{hex first}..{hex last}", hex base]))]

/-- What some code units are (chapter 3, §3.9). -/
def ofUnits (form : EncodingForm) (units : List Nat) : Json :=
  let numbers (all : List Nat) : Json := .arr (all.map fun (c : Nat) => .num c)
  .obj [("text", numbers (form.decode units)), ("isWellFormed", .bool (form.isWellFormed units)), ("isSame", .bool ((form.decode? units).any fun text => form.encode? text == some units)),
    -- D93, in each of the three forms; D80 to D83; and D75, how many units are the first one of a surrogate pair, of a well-formed text in UTF-16.
    ("forms", .arr ([EncodingForm.utf8, .utf16, .utf32].map fun target => match form.convert? target units with | some own => numbers own | none => .null)), ("isString", .bool (form.isString units)),
    ("pairs", .num ((units.zip units.tail).filter fun (high, low) => isSurrogatePair high low).length)]

/-- The encoding schemes by their names, and the orders. -/
def schemes : List (String × EncodingScheme) := [("utf-8", .utf8), ("utf-16be", .utf16be), ("utf-16le", .utf16le), ("utf-16", .utf16), ("utf-32be", .utf32be), ("utf-32le", .utf32le), ("utf-32", .utf32)]

def orders : List (String × ByteOrder) := [("big", .bigEndian), ("little", .littleEndian)]

def nameOfForm : EmojiForm → String
  | .character => "character"
  | .presentation => "presentation"
  | .keycap => "keycap"
  | .modifier => "modifier"
  | .flag => "flag"
  | .tag => "tag"
  | .zwj => "zwj"

/-- As `emoji-test.txt` has it (UTS #51 §1.4.6/prose-15). -/
def nameOfQualification : EmojiQualification → String
  | .component => "component"
  | .full => "fully-qualified"
  | .minimal => "minimally-qualified"
  | .none => "unqualified"

def ofEmoji (db : Database) (text : List Nat) : Json :=
  let named {α : Type} (name : α → String) (value : Option α) : Json := match value with
    | some value => .str (name value)
    | none => .null
  .obj [("form", named nameOfForm (db.emojiForm? text)), ("status", named nameOfQualification (db.emojiQualification? text)),
    -- §1.4.3 and §4.2: whether it is one of the two presentation sequences, and whether it is shown as an emoji by default, and where emoji or text is asked for.
    ("selected", .arr ([textPresentationSelector, emojiPresentationSelector].map fun s => .bool (db.isPresentationSequence s text))),
    ("shown", .arr (["default", "emoji", "text"].map fun key => .bool ((EmojiStyle.ofKey? key).any (db.isShownAsEmoji · text))))]

/-- `emojiCodes`: whether a flag of two letters and one by tags are valid, when the regions and the parts of countries that there are are some texts (UTS #51, annexes B and C), and what style some code of a script asks for (§4.3). -/
def ofEmojiCodes (db : Database) (codes : List (List Nat)) (text : List Nat) : Json :=
  .obj [("isValidFlag", .bool (db.isValidFlag codes.contains text)), ("isValidTagged", .bool (db.isValidTagged codes.contains text)),
    ("style", match EmojiStyle.ofScript? (ofCodePoints text) with | some .emoji => .str "emoji" | some .text => .str "text" | _ => .null)]

def ofNames : Json :=
  let line (names : List String) : Json := .str ("; ".intercalate names)
  -- And for each name of a value, whether the place that `Property.place?` finds for it is that value's, of the values that have names.
  let isFound (p : Property) : Bool := (List.range p.values.length).all fun i => p.values[i]!.all fun name => p.place? name = some i
  .obj [("of", .arr (properties.map fun p => .arr [line p.names, .arr ((p.values.filter (!·.isEmpty)).map line)])),
    ("found", .arr (properties.filter (!isFound ·) |>.map fun p => line p.names))]

/-- The forms in the order of the columns of `NormalizationTest.txt`. -/
def forms : List Form := [.nfc, .nfd, .nfkc, .nfkd]

/-- What the suite for `NormalizationTest.txt` asks of each text: its four forms, in the order of `forms`. [UAX #15: 4/requirement-3/2, requirement-4/2] -/
def ofTexts (db : Database) (texts : List (List Nat)) : Json :=
  let all (text : List Nat) : Json := .arr (forms.map fun form => .arr ((db.normalize form text).map fun (c : Nat) => .num c))
  .obj [("texts", .arr (texts.map all))]

/-- The code points below `n` that some form changes, before those in `found`. -/
def changedBelow (db : Database) : (n : Nat) → (found : List Json) → List Json
  | 0, found => found
  | n + 1, found => changedBelow db n (if forms.all fun form => db.normalize form [n] = [n] then found else .num n :: found)

def ofCases (db : Database) (language : Option String) : Json :=
  let own (c : Nat) : List (List Nat) := [db.toUppercase [c] language, db.toLowercase [c] language,
    db.titlecaseWords [[c]] language, db.toCasefold [c], db.toCasefold [c] true, [db.simpleMapping .upper c],
    [db.simpleMapping .lower c], [db.simpleMapping .title c], [db.simpleFolding c]]
  -- A character that has no case is itself nine times, and `#` stands for that.
  let value (c : Nat) : Option (List (List Nat)) := let own := own c; if own.all (· = [c]) then none else some own
  runs value fun | none => "#" | some texts => ";".intercalate (texts.map fun text => spaced (text.map hex))

/-- How each text after the first compares with the one before it. -/
def ordersOf (compare : List Nat → List Nat → Ordering) (texts : List (List Nat)) : Json :=
  let sign (a b : List Nat) : Char := match compare a b with
    | .lt => '<'
    | .eq => '='
    | .gt => '>'
  .str (.ofList (List.zipWith sign (texts.drop 1) texts))

/-- The keys of texts by a table, with four levels and the text itself, and their orders. -/
def ofSortKeys (table : Collation.ElementTable) (variables : Collation.VariableWeighting) (texts : List (List Nat)) : List (String × Json) :=
  let collator : Collation.Collator := { table, settings := { variables, strength := 4, isIdentical := true } }
  let key (text : List Nat) : Json := .arr ((Collation.sortKey collator.table collator.settings text).map fun (n : Nat) => .num n)
  [("keys", .arr (texts.map key)), ("orders", ordersOf collator.compare texts)]

/-- The same by the root collation of some locale data, and the orders by the collator that a locale without rules gets, whose table has room between the weights. -/
def ofRootKeys (root : Collation.RootData) (db : Database) (variables : Collation.VariableWeighting) (texts : List (List Nat)) : Except String Json := do
  let (table, options) ← Collation.tailoring root { rulesOf := .error } []
  let collator : Collation.TailoredCollator := { table, options := { options with isShifted := variables matches .shifted, strength := .identical } }
  return .obj (ofSortKeys (root.table db) variables texts ++ [("tailored", ordersOf collator.compare texts)])

/-- What some domains become by UTS #46. ToUnicode has the note of the test file on empty labels, which is no step (`Idna.emptyLabelErrors`). -/
def ofDomainNames (db : Database) (isAscii isTransitional : Bool) (domains : List (List Nat)) : Json :=
  let flags : Idna.Flags := { transitionalProcessing := isTransitional }
  let result (domain : List Nat) : Json :=
    let r := if isAscii then Idna.toAsciiWithErrors db flags domain else Idna.toUnicode db flags domain
    let errors := r.errors ++ if isAscii then [] else Idna.emptyLabelErrors r.domain
    .obj [("domain", .arr (r.domain.map fun (c : Nat) => .num c)), ("errors", .arr (errors.map fun e => .str e.name))]
  .obj [("results", .arr (domains.map result))]

/-- A number of hexadecimal digits. -/
def hexadecimal? (digits : String) : Option Nat := if digits.isEmpty then none else digits.toList.foldlM (fun n c => (Protocol.Json.hexValue? c).map (16 * n + ·)) 0

/-- What decides at a place, as the annexes write it: the sign and the name of the rule. -/
def shownDecision : Option Segmentation.Decision → String
  | some ⟨"cluster", .no⟩ => "× example 6"
  | some ⟨rule, .no⟩ => "× " ++ rule
  | some ⟨rule, .allowed⟩ => "÷ " ++ rule
  | some ⟨rule, .mandatory⟩ => "! " ++ rule
  | none => "nothing"

/-- The tailorings of UAX #14 by their numbers in §8.2. -/
def examplesOfLines : List (Nat × Segmentation.Tailoring) :=
  [(3, Segmentation.koreanBySpaces), (4, Segmentation.lettersAnywhere), (5, Segmentation.smallKana), (6, Segmentation.wholeClusters), (8, Segmentation.brahmicWords)]

def shownPair : Segmentation.Pair → String
  | .direct => "direct"
  | .indirect => "indirect"
  | .prohibited => "prohibited"

/-- The characters of a text with their types, for the examples of UAX #9, in which capital letters stand for letters that go to the left. -/
def bidiTypes (db : Database) (hasCapitals : Bool) (text : List Nat) : List Bidi.Piece :=
  if hasCapitals then text.map fun c => .character c (if 0x41 ≤ c && c ≤ 0x5A then .R else db.bidiClass c) else Bidi.piecesOf db text

/-- A text with spans, each a format with the places where it begins and ends, those around others in front of them. -/
def bidiSpans (spans : List (Bidi.Format × Nat × Nat)) (text : List Bidi.Piece) : List Bidi.Piece :=
  let marks (i : Nat) : List Bidi.Piece := (spans.reverse.filter (·.2.2 = i)).map (.last ·.1) ++ (spans.filter (·.2.1 = i)).map (.first ·.1)
  (text.zipIdx.flatMap fun (c, i) => marks i ++ [c]) ++ marks text.length

/-- What a request says of a text in two directions: its characters with their types, or only these, and what a higher-level protocol has otherwise. -/
def bidiText (db : Database) (request : Json) : Except String (Bidi.Protocol × List Bidi.Piece) := do
  let type? (name : String) : Option BidiClass := (Named.all (α := BidiClass)).findSome? fun (value, names) => if names.contains name then some value else none
  let text ← match request.field? "types" with
    | some types => match types.str?.bind fun names => ((names.splitOn " ").filter (· != "")).mapM type? with
      | some types => .ok (types.map (.character 0))
      | none => .error "`types` are names of bidirectional types"
    | none => .ok (bidiTypes db (← request.getD "capitals" Json.bool? false) (← request.get "text" fun own => own.arr?.bind (·.mapM Json.nat?)))
  let formats := [("LRE", Bidi.Format.lre), ("RLE", .rle), ("LRO", .lro), ("RLO", .rlo), ("LRI", .lri), ("RLI", .rli), ("FSI", .fsi)]
  let span (own : Json) : Option (Bidi.Format × Nat × Nat) := do match ← own.arr? with
    | [format, first, stop] => some (← formats.lookup (← format.str?), ← first.nat?, ← stop.nat?)
    | _ => none
  let spans ← match request.field? "spans" with
    | none => .ok []
    | some all => (all.arr?.bind (·.mapM span)).elim (.error "a span is [format, place, place]") .ok
  return (← protocol type?, bidiSpans spans text)
where
  /-- The protocol of a request. -/
  protocol (type? : String → Option BidiClass) : Except String Bidi.Protocol := do
    let base ← match ← request.getD "direction" Json.str? "auto" with
      | "left" => .ok (Bidi.Base.is .left)
      | "right" => .ok (.is .right)
      | "auto" => .ok (.auto)
      | "auto, else right" => .ok (.auto .right)
      | _ => .error "no such direction"
    let typeOf (name : String) : Except String (Option BidiClass) := match (request.field? name).bind Json.str? with
      | none => .ok none
      | some own => (type? own).elim (.error s!"`{name}` is no type") (.ok ∘ some)
    return { base, digits := ← typeOf "digits", before := ← typeOf "before", after := ← typeOf "after" }

/-- The answer to a request. -/
def respond (request : Json) : Except String (IO Json) := do
  let version ← request.get "version" Json.str?
  let some db := edition? version | .error s!"no version {version}"
  let numbersOf (string : Json) : Option (List Nat) := string.arr?.bind (·.mapM Json.nat?)
  let strings (name : String := "strings") : Except String (List (List Nat)) := do
    (← request.get name Json.arr?).mapM fun string => match numbersOf string with
      | some string => .ok string
      | none => .error "a string is a list of numbers"
  let variables : Except String Collation.VariableWeighting := do match ← request.get "variables" Json.str? with
    | "shifted" => .ok .shifted
    | "non-ignorable" => .ok .nonIgnorable
    | other => .error s!"no way to weigh variable elements `{other}`"
  match ← request.get "ask" Json.str? with
  | "property" =>
    let name ← request.get "name" Json.str?
    let some p := property? name | .error s!"no property {name}"
    pure (pure (ofProperty db p))
  | "domains" => pure (pure (ofDomains db))
  | "derivedDomains" => pure (pure (ofDerivedDomains db))
  | "names" => pure (pure ofNames)
  | "collation" =>
    let entry (s : List Nat) := (db.collationEntry? s).map fun elements => String.join (elements.map shownElement)
    return pure (ofStrings entry db.contractions.toList.length (← strings))
  | "emoji" => return pure (ofStrings (fun s => (db.emojiSequence? s).map nameOfEmoji) db.emoji.toList.length (← strings))
  | "variations" =>
    let own (s : List Nat) := match s with
      | [c, selector] => (db.variation? c selector).map shownVariation
      | _ => none
    return pure (ofStrings own db.variations.toList.length (← strings))
  | "lists" => pure (pure (ofLists db))
  | "kinds" => pure (pure (ofKinds db))
  | "texts" => return pure (.obj [("texts", .arr ((← strings "texts").map (ofText db)))])
  | "decode" =>
    let some form := [("utf-8", EncodingForm.utf8), ("utf-16", .utf16), ("utf-32", .utf32)].lookup (← request.get "form" Json.str?) | .error "no such form"
    return pure (.obj [("texts", .arr ((← strings).map (ofUnits form)))])
  | "serialize" | "parse" =>
    let some scheme := schemes.lookup (← request.get "scheme" Json.str?) | .error "no such scheme"
    let some order := orders.lookup (← request.get "order" Json.str?) | .error "no such order"
    let numbers (all : List Nat) : Json := .arr (all.map fun (c : Nat) => .num c)
    if (← request.get "ask" Json.str?) == "serialize" then
      let hasMark ← request.get "hasMark" Json.bool?
      let written (text : List Nat) : Json := match scheme.form.encode? text with | some units => numbers (scheme.serialize units order hasMark) | none => .null
      return pure (.obj [("texts", .arr ((← strings "texts").map written))])
    else
      let read (bytes : List Nat) : Json := let (units, left) := scheme.parse bytes order; .arr [numbers units, .num left, numbers (scheme.decode bytes order)]
      return pure (.obj [("texts", .arr ((← strings).map read))])
  | "ages" =>
    -- UAX #44, 5.7.1 and 5.14: what is in a group of General_Category, and what was assigned in a version, each as runs of code points.
    let of (isIn : Nat → Bool) : Json := runs isIn fun b => if b then "Y" else "N"
    let groups := (Named.all (α := GeneralCategory)).filter fun (value, _) => value.members != [value]
    return pure (.obj [
      ("groups", .arr (groups.map fun (value, names) => .arr [.str (names.headD ""), of fun c => value.members.contains (db.generalCategory c)])),
      ("ages", .arr ((Named.all (α := Age)).map fun (value, names) => .arr [.str (names.headD ""), of (db.wasAssignedIn value)]))])
  | "clusters" =>
    -- The code points are in hexadecimal digits, as in `GraphemeBreakTest.txt`.
    let codes (text : Json) : Option (List Nat) := do (← text.arr?).mapM fun code => code.str?.bind hexadecimal?
    let some texts := (← request.get "texts" Json.arr?).mapM codes | .error "`texts` has lists of numbers in hexadecimal digits"
    let some variant := [("extended", Segmentation.ClusterVariant.extended), ("legacy", .legacy)].lookup (← request.getD "variant" Json.str? "extended") | .error "`variant` is `extended` or `legacy`"
    return pure (.obj [("texts", .arr (texts.map fun text => .arr ((Segmentation.boundaries db text variant).map fun (n : Nat) => .num n)))])
  | "breaks" =>
    let "lines" ← request.get "of" Json.str? | .error "only the breaks of lines are here"
    let text ← match request.field? "units" with
      | some units => (Segmentation.characters16 <$> numbersOf units).getDM (.error "the units are numbers")
      | none => request.get "text" numbersOf
    let tailoring ← match request.field? "example", request.field? "context" with
      | none, none => pure {}
      | none, some (.str "east asian") => pure (Segmentation.inContext .eastAsian)
      | some number, none => ((number.nat?).bind fun n => (examplesOfLines.find? (·.1 = n)).map (·.2)).getDM (.error "no example with this number has a tailoring")
      | _, _ => .error "an example, or the context `east asian`"
    let others ← match request.field? "classes" with
      | none => pure []
      | some (.obj all) =>
        let one : String × Json → Option (Nat × LineBreak) := fun (place, name) => do return (← place.toNat?, (← (Named.all (α := LineBreak)).find? fun (_, names) => name.str?.any names.contains).1)
        let some all := all.mapM one | .error "classes by their places"
        pure ((List.range text.length).map fun i => (all.find? (·.1 = i)).map (·.2))
      | some _ => .error "classes by their places"
    return pure (.obj [("breaks", .arr ((Segmentation.lineBreaks db text tailoring others).map (.str <| shownDecision ·)))])
  | "pair" =>
    let [c, d] ← request.get "text" numbersOf | .error "two characters"
    return pure (.obj [("pair", .str (shownPair (Segmentation.pair db c d)))])
  | "bidi levels" =>
    let (protocol, text) ← bidiText db request
    let own := Bidi.levelsOf db protocol text
    let places := (text.filter Bidi.Piece.isCharacter).zip (own.levels.zip own.bases)
    let lengths ← match request.field? "lines" with
      | some given => (given.arr?.bind fun all => all.mapM Json.nat?).elim (.error "`lines` are numbers") .ok
      | none => .ok []
    let levels := (Bidi.partsOf lengths places).flatMap fun line => Bidi.lineLevels (line.map fun (c, level, base) => (c.own.2, level, base))
    return pure (.obj [("paragraphs", .arr (own.paragraphs.map fun (n : Nat) => .num n)), ("levels", .arr (levels.map fun level => level.elim .null fun (n : Nat) => .num n))])
  | "bidi texts" =>
    let texts ← (← request.get "texts" Json.arr?).mapM (bidiText db)
    return pure (.obj [("texts", .arr (texts.map fun (protocol, text) =>
      let own := Bidi.levelsOf db protocol text
      let line := (text.filter Bidi.Piece.isCharacter).zip (own.levels.zip own.bases) |>.map fun (c, level, base) => (c.own.2, level, base)
      .obj [("paragraphs", .arr (own.paragraphs.map fun (n : Nat) => .num n)), ("levels", .arr ((Bidi.lineLevels line).map fun level => level.elim .null fun (n : Nat) => .num n)),
        ("order", .arr ((Bidi.orderOf line).map fun (n : Nat) => .num n))]))])
  | "bidi matches" =>
    let (_, text) ← bidiText db request
    return pure (.obj [("matches", .arr ((Bidi.matchesFrom 0 (text.map (·.own.2))).map fun place => place.elim .null fun (n : Nat) => .num n))])
  | "bidi runs" =>
    let (protocol, text) ← bidiText db request
    let text := text.map Bidi.Piece.own
    let level := match protocol.base with
      | .is direction => direction.level
      | .auto default => Bidi.paragraphLevel (text.map (·.2)) default.level
    let items := Bidi.itemsOf text (Bidi.explicitLevels level [] (.start level) (text.map (·.2)))
    let side : Bidi.Direction → Json | .left => .str "L" | .right => .str "R"
    -- In the order of their first characters, as the annex lists them.
    let first (s : Bidi.Sequence) : Nat := (s.items.head?.map (·.place)).getD 0
    return pure (.obj [("sequences", .arr (((Bidi.sequences level items).mergeSort fun a b => first a ≤ first b).map fun s => .obj [("places", .arr (s.items.map fun item => .num item.place)), ("level", .num s.level), ("start", side s.start), ("end", side s.stop)]))])
  | "bidi display" =>
    let (protocol, _) ← bidiText db request
    let text ← request.get "text" numbersOf
    let hasCapitals ← request.getD "capitals" Json.bool? false
    let db' := db
    let segments ← match request.field? "segments" with
      | some given => (given.arr?.bind fun all => all.mapM Json.nat?).elim (.error "`segments` are numbers") .ok
      | none => .ok []
    let lengths ← match request.field? "lines" with
      | some given => (given.arr?.bind fun all => all.mapM Json.nat?).elim (.error "`lines` are numbers") .ok
      | none => .ok []
    let mirrors := (((request.field? "mirrors").bind Json.str?).getD "").toList.map Char.toNat
    let behind := ((request.field? "marks").bind Json.str?) == some "behind"
    let shown (text : List Nat) (lengths : List Nat) : List (List Nat) :=
      let line (own : List Bidi.Shown) : List Nat := own.map fun s =>
        if s.isMirrored then (if let some i := mirrors.idxOf? s.point then mirrors.getD (if i % 2 = 0 then i + 1 else i - 1) s.point else Bidi.mirrored db' s.point) else s.point
      (Bidi.linesOf db' protocol (bidiTypes db hasCapitals text) lengths behind mirrors.contains).map line
    let lines := if segments.isEmpty then shown text lengths else [(Bidi.partsOf segments text).flatMap fun segment => (shown segment []).flatten]
    return pure (.obj [("lines", .arr (lines.map fun line => .str (String.ofList (line.map Char.ofNat))))])
  | "bidi forms" =>
    let (protocol, text) ← bidiText db request
    let forms := Bidi.joinedForms db ((text.filter Bidi.Piece.isCharacter).map (·.own.1)) (Bidi.levelsOf db protocol text).levels
    return pure (.obj [("forms", .arr (forms.map fun
      | none => .null
      | some .isolated => .str "isolated"
      | some .initial => .str "initial"
      | some .medial => .str "medial"
      | some .final => .str "final"))])
  | "css lines" =>
    let some lineBreak := [("auto", Segmentation.CssLineBreak.auto), ("loose", .loose), ("normal", .normal), ("strict", .strict), ("anywhere", .anywhere)].lookup (← request.getD "line-break" Json.str? "auto") | .error "no value of `line-break`"
    let some wordBreak := [("normal", Segmentation.CssWordBreak.normal), ("break-all", .breakAll), ("keep-all", .keepAll), ("manual", .manual), ("auto-phrase", .autoPhrase), ("break-word", .breakWord)].lookup (← request.getD "word-break" Json.str? "normal") | .error "no value of `word-break`"
    let language ← request.getD "language" Json.str? ""
    let text := (← request.get "text" numbersOf).map fun point => { point, language, lineBreak, wordBreak : Segmentation.CssCharacter }
    let decisions := Segmentation.cssDecisions db text
    let behind := ("behind", Json.arr ((Segmentation.cssLineBreaks db text).map fun
      | .no => .str "prohibited"
      | .allowed => .str "allowed"
      | .mandatory => .str "mandatory"))
    if ← request.getD "rules" Json.bool? false then
      return pure (.obj [behind, ("rules", .arr (decisions.map (.str ·.rule))), ("words", .bool (Segmentation.cssNeedsDictionary db text))])
    else return pure (.obj [behind])
  | "number" => return pure (.obj [("number", .bool (Segmentation.isNumber ((← request.get "text" numbersOf).map (Segmentation.traits db · |>.lineBreak))))])
  | "lines" =>
    let m : Segmentation.Measure := { db, room := ← request.get "room" Json.nat?, isEmergency := ← request.getD "emergency" Json.bool? false }
    return pure (.obj [("lines", .arr ((m.lines (← request.get "text" numbersOf)).map fun line => .str (String.ofList (line.map Char.ofNat))))])
  | "emojiForms" => return pure (.obj [("texts", .arr ((← strings "texts").map (ofEmoji db)))])
  | "emojiCodes" => let codes ← strings "codes"; return pure (.obj [("texts", .arr ((← strings "texts").map (ofEmojiCodes db codes)))])
  | "offsets" =>
    let pair (j : Json) : Option (List Nat × Nat × List Nat × Nat) := do
      let [x, p, y, q] ← j.arr? | none
      return (← x.arr? >>= (·.mapM Json.nat?), ← p.nat?, ← y.arr? >>= (·.mapM Json.nat?), ← q.nat?)
    let some pairs := (← request.get "pairs" Json.arr?).mapM pair | .error "a pair is [text, place, text, place]"
    return pure (ofOffsets db pairs)
  | "normalize" => return pure (ofTexts db (← strings "texts"))
  | "changed" => pure (pure (.obj [("changed", .arr (changedBelow db codePoints []))]))
  | "cases" => pure (pure (ofCases db ((request.field? "language").bind Json.str?)))
  | "sortKeys" => return pure (.obj (ofSortKeys (Collation.ofDatabase db) (← variables) (← strings "texts")))
  | "rootKeys" =>
    let release ← request.get "release" Json.str?
    let some root := Collation.roots.find? (·.release == release) | .error s!"no root collation of {release}"
    if root.unicode != version then .error s!"the root collation of {release} is made of Unicode {root.unicode}"
    else return pure (← ofRootKeys root db (← variables) (← strings "texts"))
  | "convert" =>
    let language := (request.field? "language").bind Json.str?
    let to ← request.get "to" Json.str?
    let texts ← strings "texts"
    let convert (f : List Nat → List Nat) : IO Json :=
      pure (.obj [("texts", .arr (texts.map fun text => .arr ((f text).map fun (c : Nat) => .num c)))])
    match to with
    | "upper" => return convert (db.toUppercase · language)
    | "lower" => return convert (db.toLowercase · language)
    | _ => .error s!"no case `{to}`"
  | "domainNames" =>
    let domains ← strings "domains"
    let isTransitional ← request.get "transitional" Json.bool?
    match ← request.get "to" Json.str? with
    | "ascii" => return pure (ofDomainNames db true isTransitional domains)
    | "text" => return pure (ofDomainNames db false isTransitional domains)
    | other => .error s!"no form of domains `{other}`"
  | other => return pure (Protocol.unsupported other)

end Unicode.Run

def main : IO UInt32 := Protocol.serve Unicode.Run.respond
