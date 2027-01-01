import Protocol.Batch
import Unicode.Casing.Mappings
import Unicode.Collation.Tailored
import Unicode.Gen.Roots
import Unicode.Idna.Derivation
import Unicode.Idna.Idna2008
import Unicode.Run.Kinds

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

def ofNames : Json :=
  let line (names : List String) : Json := .str ("; ".intercalate names)
  -- And for each name of a value, whether the place that `Property.place?` finds for it is that value's, of the values that have names.
  let isFound (p : Property) : Bool := (List.range p.values.length).all fun i => p.values[i]!.all fun name => p.place? name = some i
  .obj [("of", .arr (properties.map fun p => .arr [line p.names, .arr ((p.values.filter (!·.isEmpty)).map line)])),
    ("found", .arr (properties.filter (!isFound ·) |>.map fun p => line p.names))]

/-- The forms in the order of the columns of `NormalizationTest.txt`. -/
def forms : List Form := [.nfc, .nfd, .nfkc, .nfkd]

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

/-- The answer to a request. -/
def respond (request : Json) : Except String (IO Json) := do
  let version ← request.get "version" Json.str?
  let some db := edition? version | .error s!"no version {version}"
  let strings (name : String := "strings") : Except String (List (List Nat)) := do
    (← request.get name Json.arr?).mapM fun string => match string.arr?.bind (·.mapM Json.nat?) with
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
