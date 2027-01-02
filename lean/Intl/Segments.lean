import Intl.Syntax.CharSets
import Intl.Syntax.Texts
import Intl.Locales

/-!
# Rules for segments

How a locale breaks a text into characters, words, sentences and lines (UTS #35 Part 2, `#Segmentations`): the rules of `segments/`, those of `root` with those of a language, as regular
expressions about what stands before and behind a place. The rules are those of UAX #29 and UAX #14, and a language can have others, such as a question mark in Greek that is a semicolon.
-/

namespace Intl.Segments

open Syntax (CharSet Grammar Reading Meaning)
open Data (Element Release)

/-! ## The expressions of rules -/

/-- An expression of a rule. -/
inductive Expr where
  | set (s : CharSet)
  | empty
  /-- `^`: only at the beginning of the text. -/
  | start
  /-- `(?!.)`: only at the end of the text. -/
  | finish
  | sequence (a b : Expr)
  | choice (a b : Expr)
  /-- `a?`, `a*` and `a+`: how often at least, and whether more than once. -/
  | repeated (a : Expr) (isMust isMore : Bool)

/-- What a variable stands for: an expression, and the set if it is one, since a set can be a part of others. -/
structure Variable where
  name : String
  expr : Expr
  set : Option CharSet

/-- What a rule is read with. -/
structure Known where
  sets : Grammar
  database : Unicode.Database
  variables : List Variable := []

/-- The last variable of a name: one that is defined again stands for something else from there on. -/
def Known.find? (k : Known) (name : String) : Option Variable := k.variables.find? (·.name == name)

/-- A set in brackets or a property at the beginning of a text, up to its end, with what follows. -/
def takeSet (cs : List Char) : List Char × List Char :=
  let rec go : (depth : Nat) → List Char → List Char × List Char
    | _, [] => ([], [])
    | depth, '\\' :: c :: cs => let (a, b) := go depth cs; ('\\' :: c :: a, b)
    | depth, c :: cs =>
      let depth := if c == '[' || c == '{' then depth + 1 else if c == ']' || c == '}' then depth - 1 else depth
      if depth == 0 && (c == ']' || c == '}') then ([c], cs) else let (a, b) := go depth cs; (c :: a, b)
  go 0 cs

/-- The set that a text is, with what variables stand for. -/
def Known.readSet (k : Known) (cs : List Char) : Option CharSet :=
  Syntax.readSet k.sets { database := k.database, variables := fun name => (k.find? name).bind fun v => v.set.map .set } (cs.map (·.toNat))

mutual

/-- Alternatives, up to a `)` or the end. -/
def readChoice (k : Known) : (fuel : Nat) → List Char → Option (Expr × List Char)
  | 0, _ => none
  | fuel + 1, cs => do
    let (a, rest) ← readSequence k fuel cs
    match rest with
    | '|' :: rest => do let (b, rest) ← readChoice k fuel rest; some (.choice a b, rest)
    | _ => some (a, rest)

/-- What stands one after the other. -/
def readSequence (k : Known) : (fuel : Nat) → List Char → Option (Expr × List Char)
  | 0, _ => none
  | fuel + 1, cs => match cs.dropWhile Char.isWhitespace with
    | [] => some (.empty, [])
    | '|' :: rest => some (.empty, '|' :: rest)
    | ')' :: rest => some (.empty, ')' :: rest)
    | cs => do
      let (a, rest) ← readOne k fuel cs
      let (a, rest) : Expr × List Char := match rest with
        | '*' :: rest => (.repeated a false true, rest)
        | '+' :: rest => (.repeated a true true, rest)
        | '?' :: rest => (.repeated a false false, rest)
        | _ => (a, rest)
      let (b, rest) ← readSequence k fuel rest
      some (match b with | .empty => a | _ => .sequence a b, rest)

/-- One thing: a variable, a set, a property, a group, `.` or `^`. -/
def readOne (k : Known) : (fuel : Nat) → List Char → Option (Expr × List Char)
  | 0, _ => none
  | fuel + 1, cs => match cs with
    | '^' :: rest => some (.start, rest)
    | '.' :: rest => some (.set { has := fun _ => true }, rest)
    | '(' :: '?' :: '!' :: '.' :: ')' :: rest => some (.finish, rest)
    | '(' :: rest => do
      let (a, rest) ← readChoice k fuel rest
      match rest with
      | ')' :: rest => some (a, rest)
      | _ => none
    | '$' :: rest => do
      let isNameChar (c : Char) : Bool := k.database.isXidContinue c.toNat
      let name := String.ofList (rest.takeWhile isNameChar)
      some ((← k.find? name).expr, rest.dropWhile isNameChar)
    | '[' :: _ | '\\' :: _ =>
      let (own, rest) := takeSet cs
      (k.readSet own).map fun s => (.set s, rest)
    | _ => none

end

/-- An expression that is all of a text. -/
def Known.read (k : Known) (s : String) : Option Expr := do
  let cs := s.toList
  match ← readChoice k (4 * cs.length + 4) cs with
  | (e, []) => some e
  | _ => none

/-- The variables of a list behind others. A later one of the same name counts, and one that cannot be read is no variable: a rule that has it is an error. -/
def Known.add (k : Known) (variables : List (String × String)) : Known :=
  variables.foldl (init := k) fun k (name, text) =>
    let name := (name.drop 1).toString
    let trimmed := text.trimAscii.toString
    match k.read trimmed with
    | none => k
    | some expr => { k with variables := { name, expr, set := match expr with | .set s => some s | _ => none } :: k.variables }

/-! ## Matching -/

/-- The places at which a match can end that begins at a place. `forward` is false for a match that ends at a place, and is looked for from there back. -/
def ends (text : Array Nat) (forward : Bool) : (fuel : Nat) → Expr → Nat → List Nat
  | 0, _, _ => []
  | _ + 1, .set s, i =>
    if forward then (if (text[i]?).any s.has then [i + 1] else [])
    else if 0 < i && (text[i - 1]?).any s.has then [i - 1] else []
  | _ + 1, .empty, i => [i]
  | _ + 1, .start, i => if i == 0 then [i] else []
  | _ + 1, .finish, i => if i == text.size then [i] else []
  | fuel + 1, .sequence a b, i =>
    let (first, second) := if forward then (a, b) else (b, a)
    ((ends text forward fuel first i).flatMap (ends text forward fuel second)).eraseDups
  | fuel + 1, .choice a b, i => (ends text forward fuel a i ++ ends text forward fuel b i).eraseDups
  | fuel + 1, .repeated a isMust isMore, i =>
    let once := (ends text forward fuel a i).filter (· != i)
    let more := if isMore then once ++ once.flatMap (ends text forward fuel (.repeated a false true)) else once
    (if isMust then more else i :: more).eraseDups

/-! ## Rules -/

/-- What a rule says of a place where it matches. -/
inductive Verdict where
  /-- `÷` -/
  | breaks
  /-- `×` -/
  | joins
  /-- `→ ${X}`: what stands behind the first character of the match goes with it, and is not seen by the rules after this one. -/
  | absorbs
deriving DecidableEq, Repr, Inhabited

/-- A rule: its number, what stands before the place, and what behind it. -/
structure Rule where
  /-- `10.1` is 10100, so that a rule can be put between two others. -/
  id : Nat
  before : Expr
  after : Expr
  verdict : Verdict

/-- The number of a rule, in thousandths. -/
def readId (s : String) : Option Nat :=
  match s.splitOn "." with
  | [whole] => whole.toNat?.map (· * 1000)
  | [whole, fraction] => do some ((← whole.toNat?) * 1000 + (← (fraction ++ "00".take (3 - fraction.length)).toNat?))
  | _ => none

/-- A rule from its text. It has exactly one `÷`, `×` or `→`; what has none, or a variable that is not defined, is an error. -/
def Known.readRule (k : Known) (id text : String) : Option Rule := do
  let id ← readId id
  let split (sign : String) : Option (String × String) := match text.splitOn sign with
    | [a, b] => some (a.trimAscii.toString, b.trimAscii.toString)
    | _ => none
  match split "÷", split "×", split "→" with
  | some (a, b), none, none => some { id, before := ← k.read a, after := ← k.read b, verdict := .breaks }
  | none, some (a, b), none => some { id, before := ← k.read a, after := ← k.read b, verdict := .joins }
  | none, none, some (a, _) =>
    -- `(?<X>first) rest → ${X}`: the name of the group stands for the first character.
    some { id, before := ← k.read (a.replace "(?<X>" "("), after := .empty, verdict := .absorbs }
  | _, _, _ => none

/-- The rules of a locale for one kind of segments, in the order of their numbers. -/
structure Rules where
  rules : List Rule

/-- What the documents of `segments/` have of one kind, each with its variables and rules: `root` first, and then the locale's own (`#Segmentation_Inheritance`). -/
def kindOf (documents : List Element) (kind : String) : List Element :=
  documents.flatMap fun e => (e.path ["segmentations", "segmentation"]).filter fun s => s.attribute? "type" == some kind

/-- The rules of some documents for a kind. The variables are read one after the other, those of `root` first; a rule of a number that an earlier document has takes its place, and one without a text
takes it away. -/
def Known.rules (k : Known) (documents : List Element) (kind : String) : Rules :=
  let own := kindOf documents kind
  let k := k.add (own.flatMap fun e => (e.path ["variables", "variable"]).filterMap fun v => (v.attribute? "id").map (·, v.text))
  let texts := (own.flatMap (·.path ["segmentRules", "rule"])).foldl (init := ([] : List (String × String))) fun all e => match e.attribute? "id" with
    | some id => all.filter (·.1 != id) ++ [(id, e.text)]
    | none => all
  { rules := ((texts.filter fun (_, text) => text.trimAscii.toString != "").filterMap fun (id, text) => k.readRule id text).mergeSort fun a b => a.id ≤ b.id }

/-- What `Source.rules` asks: the documents of `segments/` and the parents of locales. -/
structure Source where
  document : String → Option Element
  parents : Data.Parents
  likely : Locale.LikelySubtags
  known : Known

/-- The rules of a locale for `GraphemeClusterBreak`, `WordBreak`, `SentenceBreak` or `LineBreak`. -/
def Source.rules (d : Source) (locale kind : String) : Rules :=
  d.known.rules (((Data.chain d.parents d.likely 16 locale).filterMap d.document).reverse) kind

/-! ## Where a text breaks -/

/-- Which characters a rule with `→` takes together: for each place of the text, whether the character there goes with the one before it. -/
def absorbed (rules : Rules) (text : Array Nat) : Array Bool :=
  let fuel := 4 * text.size + 64
  (rules.rules.filter (·.verdict == .absorbs)).foldl (init := Array.replicate text.size false) fun gone r =>
    let rec go : (n i : Nat) → Array Bool → Array Bool
      | 0, _, gone => gone
      | n + 1, i, gone =>
        if text.size ≤ i then gone
        else match (ends text true fuel r.before i).foldl max i with
          | last => if last ≤ i + 1 then go n (i + 1) gone else go n last ((List.range (last - i - 1)).foldl (fun gone j => gone.set! (i + 1 + j) true) gone)
    go text.size 0 gone

/-- Whether a text has a boundary at a place: the first rule that matches says it, and a place where none does is one. The beginning and the end of a text are boundaries, and a text of nothing has
none. Rules after one with `→` do not see the characters that it takes away. -/
def Rules.isBoundary (rules : Rules) (text : Array Nat) (i : Nat) : Bool :=
  if text.size == 0 || text.size < i then false
  else if i == 0 || i == text.size then true
  else
    let fuel := 4 * text.size + 64
    let matches_ (r : Rule) (text : Array Nat) (i : Nat) : Bool := !(ends text false fuel r.before i).isEmpty && !(ends text true fuel r.after i).isEmpty
    match rules.rules.find? (·.verdict == .absorbs) with
    | none => match rules.rules.find? fun r => matches_ r text i with
      | some r => r.verdict == .breaks
      | none => true
    | some first =>
      let gone := absorbed rules text
      let early := rules.rules.filter fun r => r.id < first.id
      match early.find? fun r => matches_ r text i with
      | some r => r.verdict == .breaks
      | none =>
        if gone[i]?.getD false then false
        else
          -- The text without what has been taken away, and where the place is there.
          let kept := (List.range text.size).filter fun j => !(gone[j]?.getD false)
          let short := (kept.filterMap fun j => text[j]?).toArray
          let place := (kept.filter (· < i)).length
          match (rules.rules.filter fun r => first.id < r.id && r.verdict != .absorbs).find? fun r => matches_ r short place with
          | some r => r.verdict == .breaks
          | none => true

/-- The boundaries of a text, from its beginning to its end. -/
def Rules.boundaries (rules : Rules) (text : Array Nat) : List Nat := (List.range (text.size + 1)).filter (rules.isBoundary text)

/-- spec 017 FR23: a text that has something in it has a boundary at each of its ends, whatever the rules are. -/
theorem Rules.isBoundary_ends (rules : Rules) {text : Array Nat} (h : text.size ≠ 0) : rules.isBoundary text 0 = true ∧ rules.isBoundary text text.size = true := by
  constructor
  · simp [Rules.isBoundary, h]
  · simp [Rules.isBoundary, h]

/-! ## Quotation marks (`#Delimiter_Elements`) -/

/-- The marks of a locale around quotations: the outer ones, and those inside of others. -/
structure Quotes where
  first : String
  last : String
  innerFirst : String
  innerLast : String
deriving DecidableEq, Repr, Inhabited

def quotesOf (I : Locales) (name : String) : Quotes :=
  let get (which : String) : String := (I.text? name ["delimiters", which]).getD ""
  { first := get "quotationStart", last := get "quotationEnd", innerFirst := get "alternateQuotationStart", innerLast := get "alternateQuotationEnd" }

/-- A text in quotation marks; one that is in another quotation has the inner ones, and so on by turns. -/
def Quotes.around (q : Quotes) (depth : Nat) (s : String) : String := if depth % 2 == 0 then q.first ++ s ++ q.last else q.innerFirst ++ s ++ q.innerLast

/-! ## What the keys of an identifier ask of lines (`#Segmentations`) -/

/-- How strictly the places are chosen where a line can end (the key `lb`). -/
inductive LineStyle where
  | strict
  | normal
  | loose
deriving DecidableEq, Repr, Inhabited

/-- Whether a line can end inside of words (the key `lw`): by the script, everywhere, nowhere but by a dictionary, or not inside of a phrase. -/
inductive WordStyle where
  | normal
  | breakAll
  | keepAll
  | phrase
deriving DecidableEq, Repr, Inhabited

/-- What an identifier says of lines, as the `lang` of an element can. -/
structure Keys where
  /-- `none` where the locale's own style holds. -/
  lines : Option LineStyle := none
  words : Option WordStyle := none
deriving DecidableEq, Repr, Inhabited

def Keys.of (id : Locale.Id) : Keys :=
  let get (key : String) : Option String := id.extensions.findSome? fun extension => match extension.meant with
    | .unicode _ fields => fields.lookup key
    | _ => none
  { lines := (get "lb").bind fun | "strict" => some .strict | "normal" => some .normal | "loose" => some .loose | _ => none
    words := (get "lw").bind fun | "normal" => some .normal | "breakall" => some .breakAll | "keepall" => some .keepAll | "phrase" => some .phrase | _ => none }

/-- The class of a character for a style of lines: a small Kana letter begins no line in the strict one, and is like other characters of its script in the others. -/
def LineStyle.classOf (style : LineStyle) (db : Unicode.Database) (c : Nat) : Unicode.LineBreak :=
  match db.lineBreak c with
  | .CJ => if style == .strict then .NS else .ID
  | own => own

/-- Can a line end in front of a character in Chinese and Japanese, where it could not elsewhere? With any style but the strict one it can in front of the two signs that are like a hyphen there, `〜` and `゠` (CSS Text 3,
`line-break`). -/
def LineStyle.isFreeHyphen (style : LineStyle) (language : String) (c : Nat) : Bool :=
  style != .strict && (language == "ja" || language == "zh") && (c == 0x301C || c == 0x30A0)

end Intl.Segments
