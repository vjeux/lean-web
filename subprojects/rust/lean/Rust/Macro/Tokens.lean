import Rust.Macro.Rules

/-!
# Token trees as procedural macros have them (macro.proc.token)

"Declarative `macro_rules` macros and procedural macros use similar, but different definitions for tokens (or rather `TokenTree`s.)" (macro.proc.token.intro/1) The words of a file are those of the
first. What a procedural macro gets and gives are the trees here, and "mismatches between these two definitions are accounted for when token streams are passed to and from procedural macros"
(macro.proc.token.conversion.intro/1).
-/

namespace Rust.Macro

open Grammar Grammar.Reference Lexer Syntax

/-- "Delimited groups (`(...)`, `{...}`, etc)" (macro.proc.token.tree/2). -/
inductive Delimiter where
  | parenthesis
  | brace
  | bracket
  /-- "Implicit delimiters (`Delimiter::None`)" (macro.proc.token.conversion.to-proc_macro/6) -/
  | none
  deriving DecidableEq, Repr, Inhabited

/-- "Token trees in procedural macros are defined as" one of these (macro.proc.token.tree/1). Each has the mark of who wrote it, by which its names are resolved: "All tokens have an associated `Span`"
(macro.proc.proc_macro-crate.span/1). -/
inductive TokenTree where
  /-- `whole` is what a metavariable stood for, if these are its tokens and no others. -/
  | group (delimiter : Delimiter) (inside : List TokenTree) (whole : Option Word) (offset mark : Nat)
  /-- "Identifiers, including keywords (`ident`, `r#ident`, `fn`)" (macro.proc.token.tree/6) -/
  | ident (token : Token) (mark : Nat)
  /-- "All punctuation characters used in operators supported by the language (`+`, but not `+=`), and also the single quote `'` character" (macro.proc.token.tree/3). `isJoint` says that the next
  character belongs to the same operator or lifetime, or stands right behind it. -/
  | punct (sign : Char) (isJoint : Bool) (offset mark : Nat)
  /-- "Literals (`"string"`, `1`, etc)" (macro.proc.token.tree/4) "Negation (e.g. `-1`) is supported as a part of integer and floating point literals." (macro.proc.token.tree/5) -/
  | literal (isNegative : Bool) (token : Token) (mark : Nat)
  deriving Inhabited

/-- The brackets of a group. -/
def Delimiter.opening? : String → Option Delimiter
  | "(" => some .parenthesis
  | "{" => some .brace
  | "[" => some .bracket
  | _ => .none

def Delimiter.signs : Delimiter → Option (String × String)
  | .parenthesis => some ("(", ")")
  | .brace => some ("{", "}")
  | .bracket => some ("[", "]")
  | .none => Option.none

/-! ## "When passed to a proc-macro" (macro.proc.token.conversion.to-proc_macro/1) -/

/-- "All multi-character operators are broken into single characters." (macro.proc.token.conversion.to-proc_macro/2) -/
def broken (isJoint : Bool) (offset mark : Nat) : List Char → List TokenTree
  | [] => []
  | [sign] => [.punct sign isJoint offset mark]
  | sign :: rest => .punct sign true offset mark :: broken isJoint offset mark rest

/-- Whether a word is an operator, or one of its characters. -/
def isSign : Word → Bool
  | .token own _ _ => own.is == .PUNCTUATION && own.body != "$crate" && !["(", ")", "{", "}", "[", "]"].contains own.body
  | .fragment .. => false

/-- Whether a word stands right in front of the next one, and both are signs. What a macro has written has no places, and stands apart. -/
def isNextTo (own : Token) : List Word → Bool
  | next@(.token other _ _) :: _ => isSign next && own.offset != 0 && own.offset + own.body.length == other.offset
  | _ => false

/-- A token that is no bracket. -/
def treesOfToken (own : Token) (mark : Nat) (rest : List Word) : List TokenTree :=
  match own.is with
  | .IDENTIFIER_OR_KEYWORD | .RAW_IDENTIFIER => [.ident own mark]
  /- "Lifetimes are broken into a `'` character and an identifier." (macro.proc.token.conversion.to-proc_macro/3) -/
  | .LIFETIME_TOKEN =>
    let name := (own.body.drop 1).copy
    [.punct '\'' true own.offset mark, .ident { own with is := if name.startsWith "r#" then .RAW_IDENTIFIER else .IDENTIFIER_OR_KEYWORD, body := name } mark]
  | .PUNCTUATION =>
    /- "The keyword metavariable `$crate` is passed as a single identifier." (macro.proc.token.conversion.to-proc_macro/4) -/
    if own.body == "$crate" then [.ident own mark] else broken (isNextTo own rest) own.offset mark own.body.toList
  | _ => [.literal false own mark]

/-- A group that isn't closed yet: its brackets, what stands in front of it in the other direction, and where it begins. -/
structure Opened where
  delimiter : Delimiter
  before : List TokenTree
  offset : Nat
  mark : Nat

section
/- What a whole fragment gives. -/
variable (ofFragment : Name → Node → List TokenTree)

/-- The words of a stream as trees. `opened` are the groups around a place, and `done` is what stands in front of it in the other direction. -/
def treesWith : (opened : List Opened) → (done : List TokenTree) → List Word → List TokenTree
  | _, done, [] => done.reverse
  | opened, done, .token own _ mark :: rest =>
    match if own.is == .PUNCTUATION then Delimiter.opening? own.body else none, opened with
    | some delimiter, _ => treesWith (⟨delimiter, done, own.offset, mark⟩ :: opened) [] rest
    | none, group :: around =>
      if own.is == .PUNCTUATION && [")", "}", "]"].contains own.body then treesWith around (.group group.delimiter done.reverse none group.offset group.mark :: group.before) rest
      else treesWith opened ((treesOfToken own mark rest).reverse ++ done) rest
    | none, [] => treesWith [] ((treesOfToken own mark rest).reverse ++ done) rest
  | opened, done, .fragment is tree :: rest => treesWith opened ((ofFragment is tree).reverse ++ done) rest
end

mutual
/-- The tokens of a tree, with those of what other macros have matched. -/
def tokensIn : Node → List Word
  | .leaf (.fragment _ tree) => tokensIn tree
  | .leaf word => [word]
  | .node _ parts => tokensInAll parts

def tokensInAll : List Node → List Word
  | [] => []
  | part :: parts => tokensIn part ++ tokensInAll parts
end

/-- "All other metavariable substitutions are represented as their underlying token streams." (macro.proc.token.conversion.to-proc_macro/5) "Such token streams may be wrapped into delimited groups
(`Group`) with implicit delimiters (`Delimiter::None`) when it's necessary for preserving parsing priorities" (macro.proc.token.conversion.to-proc_macro/6), and `rustc` does it with each of them
(`docs/spec-issues/rust-procedural-macros.md`). "`tt` and `ident` substitutions are never wrapped into such groups and always represented as their underlying token trees"
(macro.proc.token.conversion.to-proc_macro/7): these are tokens here, too, and so are lifetimes. -/
def treesOfFragment (is : Name) (tree : Node) : List TokenTree :=
  [.group .none (treesWith (fun _ _ => []) [] [] (tokensIn tree)) (some (.fragment is tree)) 0 0]

/-- The words that a macro is given as the trees that its function gets: "When passed to a proc-macro" (macro.proc.token.conversion.to-proc_macro/1). "Mismatches between these two definitions are accounted for when token streams
are passed to and from procedural macros." (macro.proc.token.conversion.intro/1) Comments are attributes before, whichever kind of macro it is:
"neither declarative nor procedural macros support doc comment tokens (e.g. `/// Doc`), so they are always converted to token streams representing their equivalent `#[doc = r"str"]` attributes" (macro.proc.token.doc-comment/1;
macros.fls_nNrs4EC3ff5T/1, macros.fls_vqIZaEl4EKu5/1, macros.fls_AJmPrhHfZo6J/1, `Rust.Syntax.undocumented`). -/
def treesOf (words : List Word) : List TokenTree := treesWith treesOfFragment [] [] words

/-! ## "When emitted from a proc macro" (macro.proc.token.conversion.from-proc_macro/1) -/

/-- The operators of more than one character, from the production of them all (lex.token.punct.syntax). -/
def operators : List String := (textsOf (Syntax.ruleOf .e2024 false Name.PUNCTUATION)).filter (1 < ·.length)

/-- "Punctuation characters are glued into multi-character operators when applicable." (macro.proc.token.conversion.from-proc_macro/2) They are where each but the last is joined with the next one, and the
longest operator counts, as when a file is read. -/
def glued (first : Char) (isJoint : Bool) (rest : List TokenTree) : String × List TokenTree :=
  let of (signs : List Char) : Option String := let text := String.ofList signs; if operators.contains text then some text else none
  let two : Option (String × List TokenTree) := match isJoint, rest with
    | true, .punct second _ _ _ :: behind => (of [first, second]).map (·, behind)
    | _, _ => none
  let three : Option (String × List TokenTree) := match isJoint, rest with
    | true, .punct second true _ _ :: .punct third _ _ _ :: behind => (of [first, second, third]).map (·, behind)
    | _, _ => none
  (three.or two).getD (String.singleton first, rest)

section
variable (classes : Classes)

def signWord (text : String) (offset mark : Nat) : Word := classes.word { is := .PUNCTUATION, body := text, offset } mark

/-- What a macro has written as the words that the grammar reads. The trees are as many as `most` at most. -/
def wordsOfTrees : (most : Nat) → List TokenTree → List Word
  | 0, _ | _, [] => []
  | most + 1, tree :: rest =>
    match tree with
    | .ident own mark => (if own.body == "$crate" then crateWord (classes.word own mark) else classes.word own mark) :: wordsOfTrees most rest
    | .punct sign isJoint offset mark =>
      match sign, isJoint, rest with
      /- "Single quotes `'` joined with identifiers are glued into lifetimes." (macro.proc.token.conversion.from-proc_macro/3) -/
      | '\'', true, .ident own _ :: behind => classes.word { own with is := .LIFETIME_TOKEN, body := "'" ++ own.body } mark :: wordsOfTrees most behind
      | _, _, _ =>
        let (text, behind) := glued sign isJoint rest
        signWord classes text offset mark :: wordsOfTrees most behind
    /- "Negative literals are converted into two tokens (the `-` and the literal)" (macro.proc.token.conversion.from-proc_macro/4). -/
    | .literal isNegative own mark => (if isNegative then [signWord classes "-" own.offset mark] else []) ++ classes.word own mark :: wordsOfTrees most rest
    | .group delimiter inside whole offset mark =>
      let own := match whole, delimiter.signs with
        | some word, _ => [word]
        | none, some (opening, closing) => signWord classes opening offset mark :: wordsOfTrees most inside ++ [signWord classes closing offset mark]
        | none, none => wordsOfTrees most inside
      own ++ wordsOfTrees most rest

mutual
def TokenTree.size : TokenTree → Nat
  | .group _ inside .. => 2 + sizeOfAll inside
  | _ => 1

def sizeOfAll : List TokenTree → Nat
  | [] => 1
  | tree :: rest => tree.size + sizeOfAll rest
end

def wordsOf (trees : List TokenTree) : List Word := wordsOfTrees classes (2 * sizeOfAll trees) trees
end

/-- Whether an operator comes back from its characters as it was. -/
def comesBack (text : String) : Bool :=
  match broken false 0 0 text.toList with
  | .punct sign isJoint _ _ :: rest => (glued sign isJoint rest).1 == text && (glued sign isJoint rest).2.isEmpty
  | _ => false

/-- No operator is lost on the way through a procedural macro: what glues them is the inverse of what breaks them. -/
theorem operators_come_back : operators.all comesBack = true := by decide +kernel

/-! ## Running one -/

/-- "Procedural macros come in one of three flavors" (macro.proc.intro/2). "Procedural macros consume one or more streams of tokens and produce a stream of tokens." (macros.fls_ejbddhggstd2/2) -/
inductive Flavor where
  /-- "Function-like macros - `custom!(...)`" (macro.proc.intro/3), among the macros "Function-like procedural macros" (names.namespaces.kinds/30) -/
  | function
  /-- "Derive macros - `#[derive(CustomDerive)]`" (macro.proc.intro/4) -/
  | derive
  /-- "Attribute macros - `#[CustomAttribute]`" (macro.proc.intro/5), which are "Proc macro attributes" and "Attribute macros" (attributes.kind/3, names.namespaces.kinds/33) -/
  | attribute
  deriving DecidableEq, Repr, Inhabited

/-- What became of a call: "As functions, they must either return syntax, panic, or loop endlessly." (macro.proc.result/1) "Endless loops are not caught by the compiler which hangs the compiler" (macro.proc.result/4):
one says nothing here, and so does what isn't written yet. -/
inductive Ran where
  | returned (trees : List TokenTree)
  | panicked
  | isOpen
  deriving Inhabited

end Rust.Macro
