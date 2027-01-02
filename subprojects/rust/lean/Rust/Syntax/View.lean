import Rust.Syntax.Input

/-!
# Looking into trees

A tree of the grammar has all that a program says, under the names of the Reference's productions. These functions find parts of it, and everything behind the parser uses them.
-/

namespace Rust.Syntax

open Grammar Grammar.Reference Lexer

/-- The production of a node. A token has none. -/
def nameOf : Node → Option Name
  | .node n _ => some n
  | .leaf _ => none

def partsOf : Node → List Node
  | .node _ parts => parts
  | .leaf _ => []

def isA (n : Name) (tree : Node) : Bool := nameOf tree == some n

/-- The first part with this name. -/
def part? (n : Name) (tree : Node) : Option Node := (partsOf tree).find? (isA n)

/-- All parts with this name. -/
def partsNamed (n : Name) (tree : Node) : List Node := (partsOf tree).filter (isA n)

def Word.token? : Word → Option Token
  | .token own _ _ => some own
  | .fragment .. => none

def Word.mark : Word → Nat
  | .token _ _ mark => mark
  | .fragment .. => 0

def Word.withMark (mark : Nat) : Word → Word
  | .token own cls _ => .token own cls mark
  | other => other

/-- The text of a word. A fragment has none. -/
def Word.text : Word → String
  | .token own _ _ => own.text
  | .fragment .. => ""

def wordOf? : Node → Option Word
  | .leaf word => some word
  | .node .. => none

/-- Whether a sign or a keyword stands directly in a node. -/
def hasSign (signs : String) (tree : Node) : Bool := (partsOf tree).any fun part => match part with
  | .leaf word => word.hasText signs
  | _ => false

/-- The place of a tree: that of its first token. -/
def offsetOf : Node → Nat
  | .leaf (.token own _ _) => own.offset
  | .leaf (.fragment _ tree) => match firstToken? tree with
    | some own => own.offset
    | none => 0
  | tree => match firstToken? tree with
    | some own => own.offset
    | none => 0
where
  firstToken? (tree : Node) : Option Token := tree.leaves.findSome? Word.token?

/-- A name as it stands in a program: what it's called, without `r#` and normalized, the expansion that it comes from, and its place. -/
structure Ident where
  name : String
  mark : Nat := 0
  offset : Nat := 0
  isRaw : Bool := false
  deriving BEq, Hashable, Repr, Inhabited

/-- Whether a name is this keyword. -/
def Ident.isWord (own : Ident) (word : String) : Bool := own.name == word && !own.isRaw

/-- The name that a word is, if it is one: an identifier, or a keyword such as `self`. -/
def Word.ident? : Word → Option Ident
  | .token own _ mark =>
    match own.is with
    | .IDENTIFIER_OR_KEYWORD | .RAW_IDENTIFIER | .LIFETIME_TOKEN => some ⟨own.name, mark, own.offset, own.is == .RAW_IDENTIFIER⟩
    | _ => if own.body == "$crate" then some ⟨"$crate", mark, own.offset, false⟩ else none
  | .fragment .. => none

/-- The keywords of the first edition, none of which is an identifier in any. -/
def firstKeywords : Std.HashSet String := Std.HashSet.ofList (keywords .e2015)

/-- The words that are no strict or reserved keywords, and still can stand in front of the name that a production has: "`union` is used to declare a union and is only a keyword when used in a union
declaration" (lex.keywords.weak.union), "`macro_rules` is used to create custom macros" (lex.keywords.weak.macro_rules), and "`safe` is used for functions and statics" (lex.keywords.weak.safe). The
library has `auto`, too, by its feature `auto_traits`. -/
def wordsInFront : List String := "auto" :: weakKeywords

/-- The first `IDENTIFIER` that a production has directly in it: what an item, a field or a parameter is called. -/
def ident? (tree : Node) : Option Ident :=
  let names := (partsOf tree).filterMap fun part => match part with
    | .leaf (.token own _ mark) => match own.is with
      | .RAW_IDENTIFIER => some ⟨own.name, mark, own.offset, true⟩
      | .IDENTIFIER_OR_KEYWORD => if firstKeywords.contains own.body then none else some ⟨own.name, mark, own.offset, false⟩
      | _ => none
    | _ => none
  match names with
  | [] => none
  | [name] => some name
  | one :: name :: _ => some (if !one.isRaw && wordsInFront.contains one.name then name else one)

/-- What stands between the outer brackets of a `DelimTokenTree` and such productions. -/
def insideBrackets (tree : Node) : List Word := (tree.leaves.drop 1).dropLast

end Rust.Syntax
