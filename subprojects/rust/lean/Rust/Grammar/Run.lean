import Rust.Grammar.Notation

/-!
# Running a grammar (spec 073 FR6, FR7)

The Reference says what its productions do when more than one way fits: "the parser tries alternatives left to right and takes the first that matches" (notation.grammar.cut). So they are
a program already, and this runs it: over the characters of a file for tokens, and over tokens for syntax.
-/

namespace Rust.Grammar

/-- What was matched, with the names of the productions that matched it. -/
inductive Tree (N α : Type) where
  /-- A character, or a token. -/
  | leaf (item : α)
  | node (name : N) (parts : List (Tree N α))

section
variable {N α : Type}

mutual
/-- What a tree was made from, in its order. -/
def Tree.leaves : Tree N α → List α
  | .leaf item => [item]
  | .node _ parts => leaves parts

/-- What these trees were made from, in its order. -/
def leaves : List (Tree N α) → List α
  | [] => []
  | tree :: rest => tree.leaves ++ leaves rest
end

mutual
/-- Write what a tree was made from behind `done`. -/
def Tree.write : Tree N α → (done : Array α) → Array α
  | .leaf item, done => done.push item
  | .node _ parts, done => writeAll parts done

def writeAll : List (Tree N α) → (done : Array α) → Array α
  | [], done => done
  | tree :: rest, done => writeAll rest (tree.write done)
end

mutual
theorem Tree.write_toList (tree : Tree N α) (done : Array α) : (tree.write done).toList = done.toList ++ tree.leaves := by
  cases tree with
  | leaf item => simp [Tree.write, Tree.leaves]
  | node _ parts => simp [Tree.write, Tree.leaves, writeAll_toList parts done]

theorem writeAll_toList (trees : List (Tree N α)) (done : Array α) : (writeAll trees done).toList = done.toList ++ leaves trees := by
  cases trees with
  | nil => simp [writeAll, leaves]
  | cons tree rest => simp [writeAll, leaves, writeAll_toList rest, tree.write_toList]
end

/-- The same without a call for each of a thousand characters inside of the next one's. -/
def leavesAtOnce (trees : List (Tree N α)) : List α := (writeAll trees #[]).toList

@[csimp] theorem leaves_eq_leavesAtOnce : @leaves = @leavesAtOnce := by
  funext N α trees
  simp [leavesAtOnce, writeAll_toList]

/-- What becomes of a try to match. -/
inductive Match (N α : Type) where
  /-- This was matched, and that is left. -/
  | ok (trees : List (Tree N α)) (rest : List α)
  /-- "If an alternative fails partway through a sequence, the parser normally backtracks and tries the next alternative." -/
  | no
  /-- "The rest of the sequence must match or parsing fails unconditionally": it failed behind a cut, where this was left, and the production with that cut. -/
  | never (of : Option N) (rest : List α)
  /-- There are more names inside of each other, or more of one thing behind each other, than the run was prepared for. -/
  | deep

/-- A match behind another one. -/
def Match.behind (trees : List (Tree N α)) : Match N α → Match N α
  | .ok more rest => .ok (trees ++ more) rest
  | other => other

/-- How a grammar meets what it reads: characters, or tokens. -/
structure Reads (α : Type) where
  /-- "The exact character(s)": what these signs are at the start of the input, and what is left. -/
  signs : String → List α → Option (List α × List α)
  /-- Whether an item is a character from the first to the last of a range. -/
  isBetween : Char → Char → α → Bool
  /-- Whether an item is a character that Unicode gives this property. -/
  has : Property → α → Bool
  /-- A number in decimal digits from the first to the last, at the start of the input. -/
  number : Nat → Nat → List α → Option (List α × List α)
  /-- Whether what was matched ends with the sign `}`. -/
  endsInBrace : List α → Bool
  /-- Whether what was matched is a keyword that an identifier can't be, which depends on the edition. -/
  isKeyword : List α → Bool
  /-- Whether the hexadecimal digits that were matched are the number of a character that is no surrogate. -/
  isScalarValue : List α → Bool

/-- As often as `one` matches, at most `most` times: what was matched, in the other direction, how often that was, and what is left. One that takes nothing ends it, since it would go on for
ever, and so does `bound`, which nobody should reach. -/
def repeated (one : List α → Match N α) (most : Option Nat) :
    (bound : Nat) → (count : Nat) → (done : List (Tree N α)) → List α → Match N α × Nat
  | 0, count, _, _ => (.deep, count)
  | bound + 1, count, done, input =>
    if most.any (· ≤ count) then (.ok done.reverse input, count)
    else match one input with
      | .ok [] _ | .no => (.ok done.reverse input, count)
      | .ok trees rest => repeated one most bound (count + 1) (trees.reverseAux done) rest
      | .never of rest => (.never of rest, count)
      | .deep => (.deep, count)

/-- The same, where fewer than `least` are none at all. -/
def atLeast (least : Nat) : Match N α × Nat → Match N α
  | (.ok trees rest, count) => if least ≤ count then .ok trees rest else .no
  | (other, _) => other

variable (reads : Reads α) (bound : Nat) (call : N → List (String × Nat) → List α → Match N α)

mutual
/-- Match what a part of a production says at the start of the input. `call` runs another production, `counts` has the numbers that were given names, and `bound` is how often something
can come behind itself. -/
def run : Expr N → (counts : List (String × Nat)) → List α → Match N α
  | .name n, counts, input => call n counts input
  | .text signs, _, input => match reads.signs signs input with
    | some (items, rest) => .ok (items.map .leaf) rest
    | none => .no
  | .range first last, _, input => match input with
    | item :: rest => if reads.isBetween first last item then .ok [.leaf item] rest else .no
    | [] => .no
  | .number first last, _, input => match reads.number first last input with
    | some (items, rest) => .ok (items.map .leaf) rest
    | none => .no
  | .property p, _, input => match input with
    | item :: rest => if reads.has p item then .ok [.leaf item] rest else .no
    | [] => .no
  | .except what, counts, input => match run what counts input, input with
    | .never of rest, _ => .never of rest
    | .deep, _ => .deep
    | .ok _ _, _ | .no, [] => .no
    | .no, item :: rest => .ok [.leaf item] rest
  | .seq parts, counts, input => runAll parts counts input
  | .choice ways, counts, input => runFirst ways counts input
  | .times what least most, counts, input => atLeast least (repeated (run what counts) most bound 0 [] input)
  | .counted _ what least most, counts, input => atLeast least (repeated (run what counts) most bound 0 [] input)
  | .again number what, counts, input => match counts.lookup number with
    | some count => atLeast count (repeated (run what counts) (some count) bound 0 [] input)
    | none => .no
  | .isNext what, counts, input => match run what counts input with
    | .ok _ _ => .ok [] input
    | other => other
  | .notNext what, counts, input => match run what counts input with
    | .ok _ _ => .no
    | .no => .ok [] input
    | other => other
  | .cut, _, input => .ok [] input
  | .such what that these, counts, input => match run what counts input with
    | .ok trees rest =>
      let items := leaves trees
      let holds := match that with
        | .except => !isOneOf these counts items
        | .exceptOrEndsInBrace => !isOneOf these counts items && !reads.endsInBrace items
        | .noKeyword => !reads.isKeyword items
        | .scalarValue => reads.isScalarValue items
      if holds then .ok trees rest else .no
    | other => other

/-- "Sequence of rules in order". Behind a cut nothing may fail any more. -/
def runAll : List (Expr N) → List (String × Nat) → List α → Match N α
  | [], _, input => .ok [] input
  | .cut :: parts, counts, input => match runAll parts counts input with
    | .no => .never none input
    | other => other
  | .counted number what least most :: parts, counts, input =>
    match repeated (run what counts) most bound 0 [] input with
    | (.ok trees rest, count) =>
      if least ≤ count then (runAll parts ((number, count) :: counts) rest).behind trees else .no
    | (other, _) => other
  | part :: parts, counts, input => match run part counts input with
    | .ok trees rest => (runAll parts counts rest).behind trees
    | other => other

/-- "The grammar uses ordered alternation: the parser tries alternatives left to right and takes the first that matches. If an alternative fails partway through a sequence, the parser normally backtracks and
tries the next alternative." (notation.grammar.cut) -/
def runFirst : List (Expr N) → List (String × Nat) → List α → Match N α
  | [], _, _ => .no
  | way :: ways, counts, input => match run way counts input with
    | .no => runFirst ways counts input
    | other => other

/-- Whether one of these matches all of these items. -/
def isOneOf : List (Expr N) → List (String × Nat) → List α → Bool
  | [], _, _ => false
  | one :: others, counts, items => match run one counts items with
    | .ok _ [] => true
    | _ => isOneOf others counts items
end

/-- What the production `n` matches at the start of the input. `depth` is how many names can be inside of each other, and `may` says of a production without a try that it can't match there. -/
def parse (reads : Reads α) (bound : Nat) (rule : N → Expr N) (may : N → List α → Bool) : (depth : Nat) → N → List (String × Nat) → List α → Match N α
  | 0, _, _, _ => .deep
  | depth + 1, n, counts, input =>
    if !may n input then .no
    else match run reads bound (parse reads bound rule may depth) (rule n) counts input with
      | .ok trees rest => .ok [.node n trees] rest
      | .never none rest => .never (some n) rest
      | other => other

end
end Rust.Grammar
