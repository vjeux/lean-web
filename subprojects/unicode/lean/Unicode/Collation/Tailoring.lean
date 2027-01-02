import Std.Data.HashMap
import Unicode.Collation.Options
import Unicode.Collation.Root
import Unicode.Collation.TailoredElements

/-!
# Tailorings

UTS #35 Part 5, `#Orderings` to `#Special_Purpose_Commands`: rules change the root collation one after the other, each on what
the ones before it made.

A weight of the root stays a number below `tailored`. One that a rule makes has the number `tailored + n` while rules are read, and
stands in a chain: the chain of a root weight has all that were put behind it and in front of the next one, in order. So there
is always room for another one. At the end every weight becomes a number that says where it stands, `place`.
-/

namespace Unicode.Collation

/-- The number that new weights begin with. It is above every weight of a root, also when ideographs are sorted by radical and stroke, whose weights go on behind 0x8000 for more than a hundred thousand of them. -/
def tailored : Nat := 0x100000000

/-- What a chain hangs on: a level, the weights at the levels before it, and a weight of the root. -/
structure Chain where
  level : Strength
  above : List Nat
  root : Nat
deriving DecidableEq, Hashable, Repr

/-- A new weight: its chain, and the ones before and after it there. -/
structure Link where
  chain : Chain
  before : Option Nat
  after : Option Nat
deriving Repr

/-- What the rules so far made of the root collation. -/
structure Tailored where
  root : RootData
  db : Database
  isByRadical : Bool := false
  options : Options := {}
  links : Array Link := #[]
  /-- The first weight of each chain, and the last one. -/
  ends : Std.HashMap Chain (Nat × Nat) := {}
  /-- What strings are mapped to behind a prefix, both in NFD. -/
  own : Std.HashMap (List Nat × List Nat) (List TailoredElement) := {}
  /-- The characters whose contractions and prefixes in the root are turned off. -/
  isSuppressed : Nat → Bool := fun _ => false
  longest : Nat := 3
  longestPrefix : Nat := 0
  /-- The elements that the next relation begins with. -/
  current : List TailoredElement := []

namespace Tailored

/-- The case of an element of the root, by its third weight (`#Case_Untailored`). [Case_Untailored/prose-1/1, 2; Case_Untailored/prose-3; Case_Untailored/prose-4] -/
def caseOf (tertiary : Nat) : Nat :=
  if (Nat.ble 8 tertiary && Nat.ble tertiary 0xC) || [0xE, 0x11, 0x12, 0x1D].contains tertiary then 2 else 0

/-- What is added to the second weight of a mark, so that it is above those of all letters with their variants (UTS #10 §6.1.1, WF2). -/
def aboveLetters : Nat := 0x200

/-- An element of the root with its weights doubled, and with its case. -/
def doubled (e : CollationElement) : TailoredElement :=
  let secondary := if e.primary == 0 && e.secondary != 0 then aboveLetters + e.secondary else e.secondary
  { isVariable := e.isVariable, primary := 2 * e.primary, secondary := 2 * secondary, tertiary := 2 * e.tertiary, letterCase := caseOf e.tertiary }

/-- Elements of the root where what tells a variant of a letter from it is a part of the letter: it has the second weight of the element behind it. A radical of an ideograph has a first weight in two halves, and its second weight is that of the first one. -/
def joined (variants : Nat) (elements : List CollationElement) : List TailoredElement :=
  let isVariant (e : CollationElement) : Bool := e.primary == 0 && Nat.ble variants e.secondary
  let isHalf (e : CollationElement) : Bool := e.primary != 0 && e.secondary == 0
  let rec go (isBehindLetter : Bool) : List CollationElement → List TailoredElement
    | [] => []
    | e :: rest =>
      let own := match rest.dropWhile isHalf with
        | next :: _ => if e.primary != 0 && !isHalf e && isVariant next then { doubled e with secondary := 2 * next.secondary } else doubled e
        | [] => doubled e
      if isBehindLetter && isVariant e then go false rest else own :: go (e.primary != 0) rest
  go false elements

/-- The elements that a string of the root has in `FractionalUCA.txt`, with their weights doubled. In the default table `æ` is an `a`, a mark and an `e`; there it is a variant of `a` and an `e`, and so it stands in front of every `a` with a mark, where a rule or
accents that are compared from the end ask for that. -/
def ofRoot (root : RootData) (string : List Nat) (elements : List CollationElement) : List TailoredElement :=
  if root.apart.contains string then elements.map doubled else joined root.variants elements

/-- Where a group of characters begins: U+FDD1 and the character that stands for the group are a contraction with a weight in front of all that the group has (`#File_Format_FractionalUCA_txt`), so a rule can put something at the edge of a group. With U+FDD0 it is
the group of what is not assigned. The string is normalized, so that of Hangul has the two parts of its syllable. -/
def boundary? (db : Database) (root : RootData) : List Nat → Option (List TailoredElement)
  | 0xFDD1 :: string => (if string == [0xFDD0] then some 0xFBC0 else (root.groups.find? fun (c, _) => db.normalize .nfd [c] == string).map (·.2)).map fun weight => [⟨false, 2 * weight - 1, 0x40, 4, 0, 0, false⟩]
  | _ => none

/-- The table so far. Its new weights are only told apart here, and not ordered yet. -/
def table (t : Tailored) : TailoredTable :=
  let root := t.root.table t.db t.isByRadical
  { db := t.db
    longest := t.longest
    longestPrefix := t.longestPrefix
    separator := root.separator
    implicit := fun c => (root.implicit c).map doubled
    find? := fun before string => match t.own[(before, string)]?, before, string with
      | some elements, _, _ => some elements
      | none, _ :: _, c :: _ => if t.isSuppressed c then none else (t.root.behind? before string).map (·.map doubled)
      | none, [], c :: _ :: _ => if t.isSuppressed c || t.root.isByPrefix string then none else (root.find? string).map (ofRoot t.root string) <|> boundary? t.db t.root string
      | none, _, _ => (root.find? string).map (ofRoot t.root string) }

/-! ## Weights -/

/-- How strong an element is: the first level at which it counts. -/
def strengthOf (e : TailoredElement) : Strength := match e.primary, e.secondary, e.tertiary with
  | 0, 0, 0 => if e.quaternary == 0 then .identical else .quaternary
  | 0, 0, _ => .tertiary
  | 0, _, _ => .secondary
  | _, _, _ => .primary

def rank : Strength → Nat
  | .primary => 1
  | .secondary => 2
  | .tertiary => 3
  | .quaternary => 4
  | .identical => 5

/-- Whether an element is the second one of derived weights, which has a first weight and no other (UTS #10 §10.1.3). It goes
with the one before it, which has the other weights of both. -/
def isSecondHalf (e : TailoredElement) : Bool := e.primary != 0 && e.secondary == 0 && e.tertiary == 0

/-- What a relation changes: the elements before the last one that is as strong as it is, and that one, with the half before
it if it is a second one. What is behind it does not count any more. [Orderings/requirement-2/1 to 4] -/
def lastOf (level : Strength) (elements : List TailoredElement) : List TailoredElement × List TailoredElement :=
  match elements.reverse.dropWhile fun e => rank level < rank (strengthOf e) with
  | [] => ([], [⟨false, 0, 0, 0, 0, 0, false⟩])
  | e :: rest => match isSecondHalf e, rest with
    | true, first :: rest => (rest.reverse, [first, e])
    | _, _ => (rest.reverse, [e])

/-- The weight at a level of one element or of two halves, and the weights of the levels before. -/
def weightAt (level : Strength) (own : List TailoredElement) : Nat × List Nat :=
  let (primaries, e) := match own with
    | [first, second] => ([first.primary, second.primary], first)
    | e :: _ => ([e.primary], e)
    | [] => ([], ⟨false, 0, 0, 0, 0, 0, false⟩)
  match level with
  | .primary => (primaries.getLast?.getD 0, primaries.dropLast)
  | .secondary => (e.secondary, primaries)
  | .tertiary => (e.tertiary, primaries ++ [e.secondary])
  | _ => (e.quaternary, primaries ++ [e.secondary, e.tertiary])

/-- The same with another weight there. The levels below have what is usual, 20 and 2, doubled here. [Orderings/requirement-5] -/
def withWeight (level : Strength) (weight : Nat) : List TailoredElement → List TailoredElement
  | [] => []
  | e :: rest => match level, rest with
    | .primary, second :: _ => [{ e with secondary := 0x40, tertiary := 4, quaternary := 0 }, { second with primary := weight }]
    | .primary, [] => [⟨false, weight, 0x40, 4, 0, 0, false⟩]
    | .secondary, _ => { e with secondary := weight, tertiary := 4, quaternary := 0 } :: rest
    | .tertiary, _ => { e with tertiary := weight, quaternary := 0 } :: rest
    | _, _ => { e with quaternary := weight } :: rest

/-- Where the weights begin that are made behind what has none at a level. What has no first weight is above all others at the second level, and what has neither a first nor a second one at the third (UTS #10 §6.1.1, WF2): so these stand
in front of the first mark of the root, and in front of the position that stands for elements with a third weight alone. [Orderings/requirement-4] -/
def behindIgnored (t : Tailored) : Strength → Nat
  -- A letter there is in front of all others, and behind U+FFFE, whose first weight is the lowest one (`#tailored_noncharacter_weights`).
  | .primary => 2 * t.root.separator t.db
  | .secondary => 2 * (aboveLetters + t.root.marks.1) - 1
  | .tertiary => 0x3F
  | _ => 0

/-- A new weight right behind a weight of the root, in front of all others of its chain. -/
def insertFirst (t : Tailored) (chain : Chain) : Tailored × Nat :=
  let links := t.links
  let t := { t with links := #[] }
  let new := tailored + links.size
  match t.ends[chain]? with
  | some (after, last) =>
    let links := links.modify (after - tailored) ({ · with before := some new })
    ({ t with links := links.push { chain, before := none, after := some after }, ends := t.ends.insert chain (new, last) }, new)
  | none =>
    ({ t with links := links.push { chain, before := none, after := none }, ends := t.ends.insert chain (new, new) }, new)

/-- A new weight right behind another one of the same level. [Orderings/prose-8/1, 2; Orderings/requirement-3] -/
def insertAfter (t : Tailored) (level : Strength) (above : List Nat) (weight : Nat) : Tailored × Nat :=
  match if weight < tailored then none else t.links[weight - tailored]? with
  | none => t.insertFirst { level, above, root := if weight == 0 then t.behindIgnored level else weight }
  | some link =>
    let links := t.links
    let t := { t with links := #[] }
    let new := tailored + links.size
    let links := links.modify (weight - tailored) ({ · with after := some new })
    let links := match link.after with
      | some after => links.modify (after - tailored) ({ · with before := some new })
      | none => links
    let ends := match link.after, t.ends[link.chain]? with
      | none, some (first, _) => t.ends.insert link.chain (first, new)
      | _, _ => t.ends
    ({ t with links := links.push { chain := link.chain, before := some weight, after := link.after }, ends }, new)

/-- The weight that is right in front of another one: the one before it in its chain, the root weight of the chain, or the
last one behind the root weight below. [Placing_Characters_Before_Others/prose-2] -/
def weightBefore (t : Tailored) (level : Strength) (above : List Nat) (weight : Nat) : Nat :=
  match if weight < tailored then none else t.links[weight - tailored]? with
  | some link => link.before.getD link.chain.root
  | none => match t.ends[({ level, above, root := weight - 1 } : Chain)]? with
    | some (_, last) => last
    | none => weight - 1

/-! ## Rules -/

/-- The element of a position with what rules have put there so far: for a last one what stands behind it, as far as no stronger difference than that of its own level begins, and for a first one what stands in front of it. -/
def adjusted (t : Tailored) (isLast : Bool) (level : Strength) (own : List TailoredElement) : List TailoredElement :=
  let levels : List Strength := if isLast then [.primary, .secondary, .tertiary, .quaternary] else [.primary, .secondary, .tertiary]
  (levels.dropWhile (rank · < rank level)).foldl (init := own) fun own at_ =>
    let (weight, above) := weightAt at_ own
    let found : Option Nat := match isLast with
      | false => (t.ends[({ level := at_, above, root := weight - 1 } : Chain)]?).map (·.1)
      | true => if at_ == level then (t.ends[({ level, above, root := weight } : Chain)]?).map (·.2)
        -- The differences that are weaker than the position's own can hang on any weight of the root from this one on.
        else (t.ends.fold (init := (weight, none)) fun (root, last) chain (_, own) =>
          if chain.level == at_ && chain.above == above && root ≤ chain.root then (chain.root, some own) else (root, last)).2
    match found with
    | some weight => withWeight at_ weight own
    | none => own

/-- The first element of a group, whose first weight in the root is given. The edge in front of it is no such element, but what rules have put beside the edge is (`#Logical_Reset_Positions`): in front of it at a weaker level than the first, and else the nearest one behind it. -/
def firstOfGroup (t : Tailored) (weight : Nat) : List TailoredElement :=
  let edge : List TailoredElement := [⟨false, 2 * weight - 1, 0x40, 4, 0, 0, false⟩]
  let before (level : Strength) : Bool := let (own, above) := weightAt level edge; t.ends.contains ({ level, above, root := own - 1 } : Chain)
  let behind (level : Strength) : Option (List TailoredElement) :=
    let (own, above) := weightAt level edge
    (t.ends[({ level, above, root := own } : Chain)]?).map fun (first, _) => withWeight level first edge
  let first := if before .secondary || before .tertiary then edge else ([.quaternary, .tertiary, .secondary, .primary].findSome? behind).getD [⟨false, 2 * weight, 0x40, 4, 0, 0, false⟩]
  t.adjusted false .secondary first

/-- What a position stands for (`#Logical_Reset_Positions`), with what the rules before put there. -/
def positionElement (t : Tailored) (isLast : Bool) (position : Position) : Except String (List TailoredElement) :=
  let primary (weight : Nat) : Except String (List TailoredElement) := .ok (t.adjusted isLast .primary [⟨false, weight, 0x40, 4, 0, 0, false⟩])
  let beginningOf (c : Nat) : Except String Nat := match t.root.groups.find? (·.1 == c) with
    | some (_, weight) => .ok weight
    | none => .error "a group has no beginning"
  match position, isLast with
  | .tertiaryIgnorable, _ => .ok [⟨false, 0, 0, 0, 0, 0, false⟩]
  -- No element of the root has only a third weight, so the two positions are one: above the third weights of all others (WF2).
  | .secondaryIgnorable, _ => .ok (t.adjusted isLast .tertiary [⟨false, 0, 0, 0x40, 0, 0, false⟩])
  | .primaryIgnorable, _ => .ok (t.adjusted isLast .secondary [⟨false, 0, 2 * (aboveLetters + if isLast then t.root.marks.2 else t.root.marks.1), 4, 0, 0, false⟩])
  | .variable, true => primary (2 * t.root.lastVariable)
  | .variable, false => t.firstOfGroup <$> beginningOf 0xA0
  | .regular, false => t.firstOfGroup <$> beginningOf 0x263A
  -- The edge in front of the ideographs, where long lists of them are put.
  | .regular, true => do primary (2 * (← beginningOf 0x5B57) - 1)
  -- The first ideograph as the root has it, wherever rules have put it. What rules put in front of it has a weight that is made from a code point only where a weaker level makes the difference: so that is the first one then.
  | .implicit, false => .ok (t.adjusted false .secondary (((t.root.table t.db t.isByRadical).elements [0x4E00]).map doubled))
  -- Behind the weights of the last code point that is not assigned, U+10FFFF (UTS #10 §10.1.3).
  | .implicit, true => primary (2 * (0xFBC0 + 0x10FFFF / 0x8000) + 1)
  | .trailing, false => primary (2 * 0xFFFD)
  | .trailing, true => .error "nothing can be put behind U+FFFF"

/-- `&`: what the next relation begins with. [Orderings/prose-1/2] -/
def reset (t : Tailored) (before : Option Strength) (anchor : Anchor) : Except String Tailored := do
  let elements ← match anchor with
    | .text string => pure (t.table.elements string)
    | .position isLast position => t.positionElement isLast position
  match before with
  | none => return { t with current := elements }
  | some level =>
    let (front, own) := lastOf level elements
    let (weight, above) := weightAt level own
    if weight == 0 then throw "nothing is in front of what is ignored"
    return { t with current := front ++ withWeight level (t.weightBefore level above weight) own }

/-- `#Case_Tailored`: the cases of the elements that a string is mapped to, by those that it has in the root. Each element
with a first weight gets that of the one at its place; the last of them stands for all that are left, and has both cases when
these differ. [Case_Tailored/1/item-1/1 to 3; Case_Tailored/1/item-2/1, 2; Case_Tailored/1/item-3/1 to 3; Case_Tailored/1/item-4/1 to 4; Case_Tailored/1/item-5; Case_Tailored/1/item-6; Case_Tailored/1/item-7; Orderings/prose-9/1, 2; Expansions/prose-5/1 to 3] -/
def withCases (roots elements : List TailoredElement) : List TailoredElement :=
  let isLetter (e : TailoredElement) : Bool := e.primary != 0 && !isSecondHalf e
  let cases := (roots.filter isLetter).map (·.letterCase)
  let count := (elements.filter isLetter).length
  (elements.foldl (init := ([], 0)) fun (found, i) e => match isLetter e with
    | false => ({ e with letterCase := if strengthOf e = .tertiary then 2 else 0 } :: found, i)
    | true =>
      let rest := cases.drop i
      let own := match rest with
        | [] => 0
        | own :: others => if i + 1 < count || others.all (· == own) then own else 1
      ({ e with letterCase := own } :: found, i + 1)).1.reverse

/-- A relation: its string gets the elements so far, with one weight more. [Orderings/prose-1/3; Orderings/table-1; Orderings/prose-7/1, 2; Orderings/prose-10/1 to 5; Contractions/prose-1; Contractions/table-1; Expansions/prose-1/1, 2; Expansions/prose-2/1 to 4; Expansions/prose-3/1 to 3; Expansions/prose-4/1 to 3; Context_Before/prose-1/1, 2] -/
def relation (t : Tailored) (strength : Strength) (before string extension : List Nat) : Except String Tailored := do
  let t ← match strength with
    | .identical => pure t
    | level =>
      let (front, own) := lastOf level t.current
      let (weight, above) := weightAt level own
      let (t, new) := t.insertAfter level above weight
      pure { t with current := front ++ withWeight level new own }
  let own := withCases (((t.root.table t.db t.isByRadical).elements string).map doubled) t.current
  let elements := match extension with
    | [] => own
    | _ => own ++ t.table.elements extension
  let key := (t.db.normalize .nfd before, t.db.normalize .nfd string)
  return { t with
    own := t.own.insert key elements
    longest := max t.longest key.2.length
    longestPrefix := max t.longestPrefix key.1.length }

/-- The character that stands for the group behind one that can be variable, where the characters end that are variable with it. -/
def behindGroup : CoreGroup → Nat
  | .space => 0x201C
  | .punctuation => 0x263A
  | .symbol => 0x20AC
  | _ => 0x34

/-- The settings with a variable top, which is the first weight of the last of these elements that has one. It is rounded up to the end of the group that it is in. [Setting_Options/table-1] -/
def withVariableTop (t : Tailored) (elements : List TailoredElement) : Except String Options := do
  let some own := (elements.filter (·.primary != 0)).getLast? | throw "what is ignored is no variable top"
  let weight := match if own.primary < tailored then none else t.links[own.primary - tailored]? with
    | some link => link.chain.root
    | none => own.primary
  let isIn (group : CoreGroup) : Bool := (t.root.groups.lookup (behindGroup group)).any fun next => weight < 2 * next - 1
  let some lastVariable := [CoreGroup.space, .punctuation, .symbol, .currency].find? isIn | throw "the variable top is a digit or a letter"
  return { t.options with lastVariable }

/-- The characters of `vt`, each by its number in hexadecimal digits. -/
def charactersOfKey (value : String) : Except String (List Nat) := (value.splitOn "-").mapM fun word =>
  match Rules.digitsFrom 16 word.length (word.toList.map Char.toNat) 0 with
  | (c, _ + 1, []) => if c ≤ 0x10FFFF then .ok c else .error s!"`{word}` is no character"
  | _ => .error s!"`{word}` is no character"

/-- The characters of a set that is a list of characters and ranges and nothing else. -/
def charactersOf : (fuel : Nat) → (last : Option Nat) → List Nat → Option (List Nat)
  | 0, _, _ | _, _, [] => some []
  | fuel + 1, last, c :: rest => match c, last, rest with
    | 0x5B, _, _ | 0x5D, _, _ | 0x20, _, _ => charactersOf fuel last rest
    | 0x2D, some low, high :: rest => (charactersOf fuel none rest).map ((List.range (high - low)).map (low + 1 + ·) ++ ·)
    | 0x2D, _, _ | 0x26, _, _ | 0x5E, _, _ | 0x3A, _, _ | 0x7B, _, _ => none
    | c, _, rest => (charactersOf fuel (some c) rest).map (c :: ·)

/-- What rules ask of whoever has them: the rules that a language tag names, for `[import …]`, and what a set of characters has, for `[suppressContractions …]`. The syntax of sets is that of UTS #35 Part 1, and without somebody who reads all of it
a set is a list of characters and ranges. -/
structure Sources where
  rulesOf : String → Except String (List Rule)
  setOf? : List Nat → Option (Nat → Bool) := fun set => (charactersOf set.length none set).map fun all => all.contains

/-- One rule after the others. [Orderings/requirement-1/1 to 4; Orderings/table-2; Orderings/prose-3; Orderings/prose-4/1, 2; Orderings/table-3; Special_Purpose_Commands/table-1; Special_Purpose_Commands/prose-4/1 to 3; Special_Purpose_Commands/prose-5/1, 2] -/
def apply (sources : Sources) : (depth : Nat) → Tailored → List Rule → Except String Tailored
  | _, t, [] => .ok t
  | depth, t, rule :: rest => do
    let t ← match rule, depth with
      | .reset before anchor, _ => t.reset before anchor
      | .relation strength before string extension, _ => t.relation strength before string extension
      | .setting words, _ => match t.options.set? t.root words with
        | some options => pure { t with options }
        | none => throw s!"no setting `{" ".intercalate words}`"
      | .key "vt" value, _ => pure { t with options := ← t.withVariableTop (t.table.elements (← charactersOfKey value)) }
      | .key name value, _ => match t.options.setKey? t.root name value with
        | some options => pure { t with options }
        | none => throw s!"no key `{name}` has the value `{value}`"
      | .variableTop, _ => pure { t with options := ← t.withVariableTop t.current }
      | .importing tag, depth + 1 => apply sources depth t (← sources.rulesOf tag)
      | .importing tag, 0 => throw s!"`{tag}` is imported too deep"
      | .suppressContractions set, _ => match sources.setOf? set with
        | some has => pure { t with
          isSuppressed := fun c => has c || t.isSuppressed c
          own := t.own.filter fun (before, string) _ => !((string.head?.any has) && (string.length > 1 || !before.isEmpty)) }
        | none => throw "no set of characters is written like this"
      | .optimize _, _ => pure t
    apply sources depth t rest
termination_by depth _ rules => (depth, rules.length)

/-! ## Reordering (`#Script_Reordering`) -/

/-- The four letters of the script that a character is in, in small ones. -/
def scriptCode (db : Database) (c : Nat) : String :=
  let names := match property? "sc" with
    | some p => (p.values[(db.script c).ctorIdx]?).getD []
    | none => []
  ((names.head?).getD "").toLower

/-- The first weights of the groups that can be moved, the last of which is that of code points that are not assigned, and
where they end: U+FFFD and what is behind it stay. [tailored_noncharacter_weights/prose-2/1, 2; tailored_noncharacter_weights/prose-4; Interpretation_reordering/prose-5/1, 3, 4] -/
def beginnings (t : Tailored) : List Nat := (t.root.groups.map (·.2)).eraseDups ++ [0xFBC0]

/-- The beginning of the group that a code of a list names. Scripts that sort alike have one together, so that they are moved
together; those of Han and of Kana have more codes than one. [Script_Reordering/prose-6/1, 2; Interpretation_reordering/prose-4; Interpretation_reordering/prose-5/2] -/
def beginning? (t : Tailored) (code : ReorderCode) : Option Nat :=
  let of (c : Nat) : Option Nat := t.root.groups.lookup c
  match code with
  | .group .space => of 0xA0
  | .group .punctuation => of 0x201C
  | .group .symbol => of 0x263A
  | .group .currency => of 0x20AC
  | .group .digit => of 0x34
  | .others => none
  | .script own =>
    let own := match own with
      | "hans" | "hant" => "hani"
      | "hrkt" => "hira"
      | own => own
    (t.root.groups.find? fun (c, _) => scriptCode t.db c == own).map (·.2)

/-- `#Interpretation_reordering`: the beginnings of all groups in the new order. The core groups that are not named come
first, in their own order, and all else that is not named where `others` stands, or at the end. [Interpretation_reordering/1/item-1; Interpretation_reordering/1/item-2; Interpretation_reordering/1/item-3; Interpretation_reordering/1/item-4; Interpretation_reordering/table-1; Interpretation_reordering/prose-8/1, 2; grouping_classes_of_characters/prose-2/1 to 4] -/
def newOrder (t : Tailored) (codes : List ReorderCode) : List Nat :=
  let core : List ReorderCode := [.group .space, .group .punctuation, .group .symbol, .group .currency, .group .digit]
  let codes := core.filter (!codes.contains ·) ++ codes
  let codes := if codes.contains .others then codes else codes ++ [.others]
  let named := codes.filterMap t.beginning?
  let rest := t.beginnings.filter (!named.contains ·)
  (codes.flatMap fun
    | .others => rest
    | code => (t.beginning? code).toList).eraseDups

/-! ## The finished table -/

/-- Where each new weight stands in its chain, counted from 1. -/
def places (t : Tailored) : Array Nat := t.ends.fold (init := Array.replicate t.links.size 0) fun found _ (first, _) => Id.run do
  let mut found := found
  let mut next := some first
  let mut n := 0
  for _ in [0:t.links.size] do
    let some own := next | break
    n := n + 1
    found := found.set! (own - tailored) n
    next := (t.links[own - tailored]?).bind (·.after)
  return found

/-- The table with weights that are ordered: that of a root weight, and right behind it those of its chain. [Script_Reordering/prose-1/1 to 4; Script_Reordering/prose-8/1, 2; Interpretation_reordering/prose-6; Variable_Top_Settings/requirement-1/1 to 6] -/
def finished (t : Tailored) : TailoredTable :=
  let places := t.places
  -- Each weight of the root has room behind it for all that rules have made, and for one more.
  let step := t.links.size + 2
  let place (weight : Nat) : Nat := match if weight < tailored then none else t.links[weight - tailored]? with
    | some link => link.chain.root * step + (places[weight - tailored]?.getD 0)
    | none => weight * step
  -- What is variable ends where the group behind the last variable one begins.
  let limit := (t.root.groups.lookup (behindGroup t.options.lastVariable)).map fun weight => place (2 * weight - 1)
  let separator := place (2 * t.root.separator t.db)
  let digits := t.root.groups.lookup 0x34
  -- Where each group begins now, and how far it is moved. The place in front of a weight belongs to the group that begins
  -- with it.
  let edge (weight : Nat) : Nat := place (2 * weight - 1)
  let last := edge 0xFFFD
  let sizeOf (weight : Nat) : Nat := edge ((t.beginnings.find? (weight < ·)).getD 0xFFFD) - edge weight
  let moved : List (Nat × Nat) := match t.options.reorder with
    | [] => []
    | codes => ((t.newOrder codes).foldl (init := (edge (t.beginnings.headD 0), [])) fun (next, found) weight =>
      (next + sizeOf weight, (edge weight, next) :: found)).2
  let ends := t.beginnings.map edge
  let move (own : Nat) : Nat := match moved, Nat.blt own (ends.headD 0) || Nat.ble last own with
    | [], _ | _, true => own
    | _, false => match (ends.filter (· ≤ own)).getLast? with
      | some begin => (moved.lookup begin).getD begin + (own - begin)
      | none => own
  let ordered (e : TailoredElement) : TailoredElement :=
    let primary := place e.primary
    { primary := if isSecondHalf e then primary else move primary
      secondary := place e.secondary
      tertiary := place e.tertiary
      quaternary := place e.quaternary
      letterCase := e.letterCase
      isVariable := Nat.blt separator primary && limit.any (Nat.blt primary ·) }
  let table := t.table
  { table with
    find? := fun before string => (table.find? before string).map (·.map ordered)
    implicit := fun c => (table.implicit c).map ordered
    separator := some separator
    -- Whether numbers count by their value is a setting, which a collator can have otherwise than its rules (`TailoredCollator.keyLevels`). They stand behind the edge of the digits and all that rules have put there, and in front of every digit.
    numbers := digits.map fun weight => let edge := ordered ⟨false, 2 * weight - 1, 0x40, 4, 0, 0, false⟩; { edge with primary := edge.primary + t.links.size + 1 } }

end Tailored

/-- The table of a rule text on top of a root collation, with its settings. A list for reordering names no group twice, also not by two codes: those of Hiragana and Katakana are one. -/
def tailoring (root : RootData) (sources : Tailored.Sources) (rules : List Rule) (isByRadical : Bool := false) : Except String (TailoredTable × Options) := do
  let some db := root.database? | throw s!"no Unicode {root.unicode}"
  let t ← Tailored.apply sources 8 { root, db, isByRadical, longestPrefix := (root.prefixes.map (·.1.length)).foldl max 0 } rules
  let named := t.options.reorder.filterMap t.beginning?
  if named.eraseDups.length != named.length then throw "a group is named twice"
  return (t.finished, t.options)

end Unicode.Collation
