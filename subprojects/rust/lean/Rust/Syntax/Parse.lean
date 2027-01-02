import Rust.Syntax.Ready

/-!
# Reading tokens by the grammar (spec 073 FR7)

"The grammar uses ordered alternation: the parser tries alternatives left to right and takes the first that matches. If an alternative fails partway through a sequence, the parser normally
backtracks and tries the next alternative." (notation.grammar.cut) So a part of a production gives all places that it can end at, in the order in which the parser would come to them, each
with what it has matched, and what stands behind it is tried at each. Of two ways to the same place only the first counts, for whatever comes behind can't tell them apart. What a production
gives at a place is kept, so that it's found once.
-/

namespace Rust.Syntax

open Grammar Grammar.Reference Lexer

abbrev Node := Tree Name Word

/-- A place between tokens, or in one that is taken apart: how many tokens are in front of it, 64 for each, and how many characters of the next one. -/
abbrev Spot := Nat

/-- The word at a place, and the place behind it. -/
def wordAt (classes : Classes) (words : Array Word) (spot : Spot) : Option (Word × Spot) :=
  let i := spot / 64
  let taken := spot % 64
  match words[i]? with
  | none => none
  | some word =>
    if taken == 0 then some (word, (i + 1) * 64)
    else match word with
      | .token whole _ mark =>
        let rest := (whole.body.drop taken).copy
        if whole.is == .FLOAT_LITERAL then
          if rest.startsWith "." then
            let token : Token := { is := .PUNCTUATION, body := ".", offset := whole.offset + taken }
            some (classes.word token mark, if rest.length == 1 then (i + 1) * 64 else spot + 1)
          else some (classes.word { is := .INTEGER_LITERAL, body := rest, offset := whole.offset + taken } mark, (i + 1) * 64)
        else some (classes.word { whole with body := rest, offset := whole.offset + taken } mark, (i + 1) * 64)
      | .fragment .. => none

/-- What a part of a production has matched: the trees, the last first, and the place behind them. -/
structure Found where
  trees : List Node
  to : Spot
  /-- If it ends with an operand, the line of the weakest operator that this operand ends with an operand of, or 1. -/
  right : Nat := 0

/-- What a production matches at a place. -/
structure Parsed where
  tree : Node
  to : Spot
  isBlock : Bool := false
  /-- The line of the operator that an expression is made with. -/
  level : Nat := 0
  /-- Whether it begins with an operand. -/
  isBehind : Bool := false
  right : Nat := 0

/-- What has been found so far, by the token that it begins at, each with the furthest place that was looked at for it. -/
structure Memo where
  known : Array (List (Nat × Array Parsed × Spot))
  /-- The furthest place that a token was looked at, which is where a program that is refused goes wrong. -/
  furthest : Spot := 0

/-- What the place of an expression says about braces. -/
inductive Mode where
  | free
  /-- "Struct expressions can't be used directly in a loop or if expression's head, or in the scrutinee of an if let or match expression." (expr.struct.brace-restricted-positions) -/
  | head
  /-- A block here ends its statement, or its arm. -/
  | statement
  deriving DecidableEq, Repr

structure Ask where
  name : Name
  mode : Mode
  spot : Spot

/-- The one behind the other. Of two that end at the same place the first stays, for "the parser tries alternatives left to right and takes the first that matches" (notation.grammar.cut): the first by which
everything behind it matches, too (`docs/spec-issues/rust-ordered-alternation.md`). -/
def join (all more : Array Found) : Array Found :=
  if all.isEmpty then more
  else if more.isEmpty then all
  else more.foldl (fun all one => if all.any (·.to == one.to) then all else all.push one) all

/-- As often as a step goes on, the longest first: places to begin at, and those that come out behind all that begin there. -/
def repeated (step : Found → Memo → Array Found × Memo) :
    (most : Nat) → (todo : List (Bool × Found)) → (seen : Std.HashSet Spot) → (out : Array Found) → Memo → Array Found × Memo
  | 0, _, _, out, memo | _, [], _, out, memo => (out, memo)
  | most + 1, (true, found) :: todo, seen, out, memo => repeated step most todo seen (out.push found) memo
  | most + 1, (false, found) :: todo, seen, out, memo =>
    if seen.contains found.to then repeated step most todo seen out memo
    else
      let (more, memo) := step found memo
      let todo := more.foldr (fun one todo => if one.to == found.to then todo else (false, one) :: todo) ((true, found) :: todo)
      repeated step most todo (seen.insert found.to) out memo

/-- Whether a tree is one of these productions: it, or the only one that it consists of. -/
def isOneOf (names : List Name) : Node → Bool
  | .leaf _ => false
  | .node n [one] => names.contains n || isOneOf names one
  | .node n _ => names.contains n

def Word.hasText (word : Word) (signs : String) : Bool :=
  match word with
  | .token own _ _ => own.suffix.isEmpty && own.body == signs
  | .fragment .. => false

def lastWord? (tree : Node) : Option Word := tree.leaves.getLast?

section
variable (grammar : Ready.Grammar) (words : Array Word) (parse : Ask → Memo → Array Parsed × Memo)

def Memo.at' (memo : Memo) (spot : Spot) : Memo := if memo.furthest < spot then { memo with furthest := spot } else memo

mutual
/-- All ways in which a part goes on behind `found`. An operand that begins with one itself has to be of a stronger line than `limit`. -/
def run (mode : Mode) (limit : Nat) : Ready → Found → Memo → Array Found × Memo
  | .text signs canBreak, found, memo =>
    let memo := memo.at' found.to
    match wordAt grammar.classes words found.to with
    | some (word, next) =>
      if word.hasText signs then (#[{ trees := .leaf word :: found.trees, to := next }], memo)
      else if canBreak then
        match word with
        | .token token _ mark =>
          if token.is == .PUNCTUATION && token.body.startsWith signs then
            (#[{ trees := .leaf (grammar.classes.word { token with body := signs } mark) :: found.trees, to := found.to + signs.length }], memo)
          else (#[], memo)
        | _ => (#[], memo)
      else (#[], memo)
    | none => (#[], memo)
  | .lexical n, found, memo =>
    let memo := memo.at' found.to
    match wordAt grammar.classes words found.to with
    | some (word, next) =>
      if (grammar.lexical.getD word.cls []).contains n then (#[{ trees := .leaf word :: found.trees, to := next }], memo)
      else match n, word with
        /- `x.0.1` has the number `0.1` in it, which stands for two indices here. -/
        | .TUPLE_INDEX, .token token _ mark =>
          if token.is == .FLOAT_LITERAL && token.suffix.isEmpty then
            let index := (token.body.takeWhile Char.isDigit).copy
            if (token.body.drop index.length).startsWith "." then
              (#[{ trees := .leaf (grammar.classes.word { is := .INTEGER_LITERAL, body := index, offset := token.offset } mark) :: found.trees, to := found.to + index.length }], memo)
            else (#[], memo)
          else (#[], memo)
        | _, _ => (#[], memo)
    | none => (#[], memo)
  | .name n isInside, found, memo =>
    let (all, memo) := parse ⟨n, if isInside then .free else mode, found.to⟩ memo
    (all.map fun one => { trees := one.tree :: found.trees, to := one.to }, memo)
  | .operand, found, memo =>
    let (all, memo) := parse ⟨.Expression, if mode == Mode.head then .head else .free, found.to⟩ memo
    (all.filterMap fun one =>
      if !one.isBehind || one.level < limit then some { trees := one.tree :: found.trees, to := one.to, right := max one.right 1 } else none, memo)
  | .seq parts, found, memo => runAll mode limit parts #[found] memo
  | .choice ways, found, memo => runAny mode limit ways found #[] memo
  | .optional what, found, memo =>
    let (all, memo) := run mode limit what found memo
    (join all #[found], memo)
  | .many what, found, memo =>
    let (first, memo) := run mode limit what found memo
    if first.isEmpty then (#[found], memo)
    else
      let todo := first.foldr (fun one todo => if one.to == found.to then todo else (false, one) :: todo) [(true, found)]
      repeated (fun found memo => run mode limit what found memo) (16 * (words.size + 4) ^ 2) todo (Std.HashSet.emptyWithCapacity.insert found.to) #[] memo
  | .except what names texts orEndsInBrace, found, memo =>
    let (all, memo) := run mode limit what found memo
    let isNone (one : Found) := match one.trees with
      | tree :: _ =>
        !isOneOf names tree && !(match tree with | .leaf word => texts.any word.hasText | _ => false)
          && !(orEndsInBrace && ((lastWord? tree).any (·.hasText "}")))
      | [] => true
    (all.filter isNone, memo)
  | .guarded starts what, found, memo =>
    match wordAt grammar.classes words found.to with
    | some (word, _) => if starts.has word.cls then run mode limit what found memo else (#[], memo.at' found.to)
    | none => (#[], memo.at' found.to)
  | .head what, found, memo => run .head limit what found memo
  | .statement what, found, memo => run .statement limit what found memo
  | .noBrace what, found, memo =>
    if mode == Mode.head && (wordAt grammar.classes words found.to).any (·.1.hasText "{") then (#[], memo) else run mode limit what found memo
  /- "Without consuming any input": what was looked at is not where a reading ends. -/
  | .isNext what, found, memo =>
    let (all, after) := run mode limit what found memo
    (if all.isEmpty then #[] else #[found], { after with furthest := memo.furthest }.at' found.to)
  | .notNext what, found, memo =>
    let (all, after) := run mode limit what found memo
    (if all.isEmpty then #[found] else #[], { after with furthest := memo.furthest }.at' found.to)
  | .cut, found, memo => (#[found], memo)
  | .never, _, memo => (#[], memo)

def runAll (mode : Mode) (limit : Nat) : List Ready → (all : Array Found) → Memo → Array Found × Memo
  | [], all, memo => (all, memo)
  | part :: parts, all, memo =>
    let (all, memo) := match all with
      | #[one] => run mode limit part one memo
      | all => all.foldl (fun (out, memo) one => let (more, memo) := run mode limit part one memo; (join out more, memo)) (#[], memo)
    if all.isEmpty then (#[], memo) else runAll mode limit parts all memo

def runAny (mode : Mode) (limit : Nat) : List Ready → Found → (out : Array Found) → Memo → Array Found × Memo
  | [], _, out, memo => (out, memo)
  | way :: ways, found, out, memo =>
    let (more, memo) := run mode limit way found memo
    runAny mode limit ways found (join out more) memo
end

/-- A tree of these names, each in the one before it. -/
def below (path : List Name) (trees : List Node) : Node :=
  match path with
  | [] => .node .Expression trees
  | [n] => .node n trees
  | n :: path => .node n [below path trees]

/-- The last line of the table that has only what stands behind its operand: `?`. -/
def lastBehind : Nat := ((lineOf "?" "expr.try").map (·.1)).getD 0

/-- The line of the weakest operator that stands open in an expression in front of another operator. -/
def Parsed.weakest (own : Parsed) : Nat := max own.level own.right

/-- An expression that one of the forms makes. -/
def Form.parsed (form : Form) (found : Found) (isBehind : Bool) : Parsed :=
  { tree := below form.path found.trees.reverse, to := found.to, isBlock := form.isBlock, level := form.level, isBehind
    right := if found.right == 0 then 0 else max form.level found.right }

/-- An expression as an operand: without attributes, in the names that the text has around it. -/
def asExpression (isBlock : Bool) (attributes : List Node) (tree : Node) : Node :=
  .node .Expression [.node (if isBlock then .ExpressionWithBlock else .ExpressionWithoutBlock) (attributes ++ [tree])]

/-- Whether it's a struct expression, which a head can't begin with. -/
def Form.isStruct (form : Form) : Bool :=
  match form.rest with
  | .name .StructExpression _ => true
  | _ => false

/-- Whether an operand may stand in front of an operator: one that is made with a stronger operator, or one of the same line that groups from the left. What only stands behind its operand, as
fields, calls and `?` do, has a single way to group, whatever its line. -/
def Form.allows (form : Form) (weakest : Nat) : Bool :=
  weakest < form.level || (weakest == form.level && form.associates == .left) || weakest <= lastBehind

/-- Every operator that can go on behind the expressions that were found, one after the other. -/
def grow (mode : Mode) : (most : Nat) → (i : Nat) → (all : Array Parsed) → Memo → Array Parsed × Memo
  | 0, _, all, memo => (all, memo)
  | most + 1, i, all, memo =>
    match all[i]? with
    | none => (all, memo)
    | some own =>
      let forms : List Form := match wordAt grammar.classes words own.to with
        | some (word, _) => if mode == Mode.statement && own.isBlock && !(word.hasText "." || word.hasText "?") then [] else grammar.operators.getD word.cls []
        | none => []
      let (all, memo) := forms.foldl (fun (all, memo) form =>
        /- A field that is called needs parentheses, for a method is called so (expr.method, expr.tuple-index.result). -/
        let isMethod := form.path.contains .CallExpression && isOneOf [.FieldExpression] own.tree
        if !isMethod && form.allows own.weakest then
          let limit := if form.associates == .right then form.level + 1 else form.level
          let (found, memo) := run grammar words parse mode limit form.rest { trees := [asExpression own.isBlock [] own.tree], to := own.to } memo
          (found.foldl (fun all one => if all.any (·.to == one.to) then all else all.push (form.parsed one true)) all, memo)
        else (all, memo)) (all, memo)
      grow mode most (i + 1) all memo

/-- All expressions without attributes from a place on, the longest first. -/
def expressions (mode : Mode) (spot : Spot) (memo : Memo) : Array Parsed × Memo :=
  match wordAt grammar.classes words spot with
  | none => (#[], memo.at' spot)
  | some (word, _) =>
    let forms := grammar.seeds.getD word.cls []
    let (all, memo) := forms.foldl (fun (all, memo) form =>
      if mode == Mode.head && form.isStruct then (all, memo)
      else
        let (found, memo) := run grammar words parse mode form.level form.rest { trees := [], to := spot } memo
        (found.foldl (fun all one => if all.any (·.to == one.to) then all else all.push (form.parsed one false)) all, memo)) (#[], memo.at' spot)
    let (all, memo) := grow grammar words parse mode (16 * (words.size + 4)) 0 all memo
    (if all.size < 2 then all else all.qsort fun one other => other.to < one.to, memo)

/-- What attributes "are never allowed before": "Range expressions", "Binary operator expressions" (expr.attr.never-before). Where these aren't compiled, `rustc` minds it in front of a range
without its first bound alone, so the grammar reads the others (`docs/spec-issues/rust-what-is-not-compiled.md`). -/
def noAttributes : List Name :=
  [.RangeExpression, .ArithmeticOrLogicalExpression, .ComparisonExpression, .LazyBooleanExpression, .TypeCastExpression, .AssignmentExpression, .CompoundAssignmentExpression]

def openRanges : List Name := [.RangeToExpr, .RangeFullExpr, .RangeToInclusiveExpr]
end

/-- What a production has found, under its name. -/
def Found.parsed (found : Found) (n : Name) : Parsed := { tree := .node n found.trees.reverse, to := found.to }

/-- An expression under the name that it's asked for by, with the attributes in front of it. -/
def Parsed.under (own : Parsed) (n : Name) (attributes : List Node) : Parsed :=
  { own with tree := if n == .Expression then asExpression own.isBlock attributes own.tree else .node n (attributes ++ [own.tree]) }

/-- The number by which the expressions of a place are kept. -/
def keyOfExpressions : Nat := 1000

def Memo.find? (memo : Memo) (key : Nat) (spot : Spot) : Option (Array Parsed × Spot) := (memo.known.getD (spot / 64) []).lookup key
def Memo.keep (memo : Memo) (key : Nat) (spot : Spot) (all : Array Parsed) : Memo := { memo with known := memo.known.modify (spot / 64) ((key, all, memo.furthest) :: ·) }

/-- What a macro has matched as an item or a statement, behind attributes that stand at a place. "Item -> OuterAttribute* ( VisItem | MacroItem )" (items.syntax): one that was matched is the same item with
these in front of its own, and so is a statement. Nothing else goes in front of it, no `pub` either (`docs/spec-issues/rust-attributes-before-what-was-matched.md`). -/
def matchedBehind (grammar : Ready.Grammar) (words : Array Word) (parse : Ask → Memo → Array Parsed × Memo) (n : Name) (spot : Spot) (memo : Memo) : Option Parsed :=
  let (attributes, _) := run grammar words parse .free 0 (.many (.name .OuterAttribute true)) { trees := [], to := spot } memo
  attributes[0]?.bind fun found =>
    match words[found.to / 64]?, found.to % 64 with
    | some (.fragment is tree), 0 => if takes n is tree then some { tree := .node n [.leaf (.fragment is (withAttributes found.trees.reverse tree))], to := found.to + 64 } else none
    | _, _ => none

/-- Whether a statement that was matched is whole behind attributes: one with `let` needs its semicolon there, and so does an expression if it isn't the last. -/
def isWholeBehind (words : Array Word) (own : Parsed) : Bool :=
  let next := words[own.to / 64]?
  match matched own.tree with
  | .node .LetStatement _ => next.any (·.hasText ";")
  | .node .Expression one => endsInBlock one || next.all fun word => word.hasText ";" || word.hasText "}"
  | _ => true
where
  /-- The statement itself, which can have come through several macros. -/
  matched : Node → Node
    | .node .Statement [one] => matched one
    | .leaf (.fragment .Statement tree) => matched tree
    | other => other
  /-- Whether the expression that was matched, and is an operand behind its attributes now, has a block, which ends its statement. -/
  endsInBlock : List Node → Bool
    | [.node _ parts] => match parts.getLast? with
      | some (.node _ [.node _ [.leaf (.fragment _ (.node _ [.node kind _]))]]) => kind == .ExpressionWithBlock
      | _ => false
    | _ => false

/-- All ways in which a production matches from a place on, in the order in which the parser comes to them. `depth` says how deep it may go. -/
def parse (grammar : Ready.Grammar) (words : Array Word) : (depth : Nat) → Ask → Memo → Array Parsed × Memo
  | 0, _, memo => (#[], memo)
  | depth + 1, ⟨n, mode, spot⟩, memo =>
    let keyOf (name : Nat) := (name * 64 + spot % 64) * 4 + mode.ctorIdx
    let key := keyOf n.ctorIdx
    match memo.find? key spot with
    | some (all, furthest) => (all, memo.at' furthest)
    | none =>
      let before := memo.furthest
      let memo := { memo with furthest := spot }
      let plain (spot : Spot) (memo : Memo) : Array Parsed × Memo :=
        let key := (keyOfExpressions * 64 + spot % 64) * 4 + mode.ctorIdx
        match memo.find? key spot with
        | some (all, furthest) => (all, memo.at' furthest)
        | none =>
          let before := memo.furthest
          let (all, memo) := expressions grammar words (parse grammar words depth) mode spot { memo with furthest := spot }
          (all, (memo.keep key spot all).at' before)
      let (attributes, memo) := match n with
        | .Expression | .ExpressionWithoutBlock | .ExpressionWithBlock =>
          match wordAt grammar.classes words spot with
          | some (word, _) =>
            if word.hasText "#" then
              run grammar words (parse grammar words depth) .free 0 (.many (.name .OuterAttribute true)) { trees := [], to := spot } memo
            else (#[], memo)
          | none => (#[], memo)
        | _ => (#[], memo)
      let (trees, behind) := match attributes[0]? with
        | some found => (found.trees.reverse, found.to)
        | none => ([], spot)
      let allowed (all : Array Parsed) : Array Parsed := if trees.isEmpty then all else all.filter fun own => !isOneOf openRanges own.tree
      let others (memo : Memo) : Array Parsed × Memo :=
        let (found, memo) := run grammar words (parse grammar words depth) mode 1000 (grammar.rules[n.ctorIdx]!) { trees := [], to := spot } memo
        (found.map (·.parsed n), memo)
      let (all, memo) := match n with
        | .Expression =>
          let (all, memo) := plain behind memo
          ((allowed all).map fun (own : Parsed) => own.under n trees, memo)
        | .ExpressionWithoutBlock =>
          let (all, memo) := plain behind memo
          (((allowed all).filter fun (own : Parsed) => !own.isBlock).map fun (own : Parsed) => own.under n trees, memo)
        | .ExpressionWithBlock =>
          let (all, memo) := plain behind memo
          (((allowed all).filter fun (own : Parsed) => own.isBlock).map fun (own : Parsed) => own.under n trees, memo)
        | .ExpressionWithoutBlockNoAttrs =>
          let (all, memo) := plain spot memo
          (all.filter fun (own : Parsed) => !own.isBlock, memo)
        | .ExpressionWithBlockNoAttrs =>
          let (all, memo) := plain spot memo
          (all.filter fun (own : Parsed) => own.isBlock, memo)
        | _ =>
          match words[spot / 64]?, spot % 64 with
          | some (.fragment is tree), 0 =>
            if takes n is tree then (#[{ tree := .node n [.leaf (.fragment is tree)], to := spot + 64 }], memo) else others memo
          | some word, 0 =>
            let hasAttributes := match n with
              | .Item | .AssociatedItem | .ExternalItem | .Statement => word.hasText "#"
              | _ => false
            if hasAttributes then
              let (all, memo) := others memo
              if !all.isEmpty then (all, memo) else
                match matchedBehind grammar words (parse grammar words depth) n spot memo with
                | some own => if isWholeBehind words own then (#[own], memo.at' own.to) else (all, memo)
                | none => (all, memo)
            else others memo
          | _, _ => others memo
      (all, (memo.keep key spot all).at' before)

/-- All ways in which a production matches at the beginning of some words, in their order, and the furthest place that was looked at. -/
def parseFrom (grammar : Ready.Grammar) (n : Name) (words : Array Word) (mode : Mode := .free) : Array Parsed × Spot :=
  let (all, memo) := parse grammar words ((words.size + 1) * 400) ⟨n, mode, 0⟩ { known := Array.replicate (words.size + 1) [] }
  (all, memo.furthest)

/-- Read all of these words as one production: the first way in which it matches them all, or the number of the word where it goes wrong. -/
def parseAll (grammar : Ready.Grammar) (n : Name) (words : Array Word) : Except Nat Node :=
  let (all, furthest) := parseFrom grammar n words
  match all.find? (·.to == words.size * 64) with
  | some own => .ok own.tree
  | none => .error (furthest / 64)

end Rust.Syntax
