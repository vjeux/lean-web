import Rust.Lexer.Begins
import Rust.Lexer.Source
import Unicode.Text

/-!
# The tokens of a file (input.tokenization)

"The resulting sequence of characters is then converted into tokens as described in the remainder of this chapter." What stands between them is whitespace and comments.
-/

namespace Rust.Lexer

open Grammar Grammar.Reference Unicode

/-- What a file is made of. "Whitespace is any non-empty string containing only characters that have the `Pattern_White_Space` Unicode property" (lex.whitespace.intro): the production has those characters
(`whitespace_is_the_property`). "Non-doc comments are interpreted as a form of whitespace" (comments.normal.tokenization), and a comment is looked for before a token, for `/` is one too. -/
def piece : Expr Name := .choice [.some (.name .WHITESPACE), .name .COMMENT, .name .Token]

/-- The pieces of a file, and what is left of it where none begins. -/
structure Pieces where
  all : List (List (Tree Name Char))
  left : List Char := []
  /-- Where it breaks behind a cut: the production with the cut, and what is left from there. -/
  broken : Option (Option Name × List Char) := none

/-- The pieces of an input, as many as `most`, behind those of `done`, which are in the other direction. -/
def pieces (reads : Reads Char) (rule : Name → Expr Name) (may : Name → List Char → Bool) (bound : Nat) :
    (most : Nat) → (done : List (List (Tree Name Char))) → List Char → Pieces
  | _, done, [] => { all := done.reverse }
  | 0, done, input => { all := done.reverse, left := input }
  | most + 1, done, input => match run reads bound (parse reads bound rule may bound) piece [] input with
    | .ok trees rest => pieces reads rule may bound most (trees :: done) rest
    | .never of rest => { all := done.reverse, left := input, broken := some (of, rest) }
    | .no | .deep => { all := done.reverse, left := input }

/-- A token: which production of `Token` it is, or which of `COMMENT` for a doc comment, what it is made of, and how many characters stand in front of it. -/
structure Token where
  is : Name
  /-- "The sequence of characters from the input which matched the token's production" (expr.literal.string-representation), without a suffix. -/
  body : String
  /-- "A suffix is a sequence of characters following (without intervening whitespace) the primary part of a literal" (lex.token.literal.literal.suffix.intro). -/
  suffix : String := ""
  offset : Nat
  deriving Repr

def Token.text (token : Token) : String := token.body ++ token.suffix

/-- The parts of a literal, and those of its suffix. -/
def divided : List (Tree Name Char) → List Char × List Char
  | [] => ([], [])
  | .node .SUFFIX parts :: rest => ((divided rest).1, leaves parts ++ (divided rest).2)
  | tree :: rest => (tree.leaves ++ (divided rest).1, (divided rest).2)

/-- "Several token forms are reserved for future use or to avoid confusion. It is an error for the source input to match one of these forms." (lex.token.reserved.intro) Each has a rule of
its own: "It is an error to use the RESERVED_RAW_IDENTIFIER token" (ident.raw.reserved), "It is an error to use the RESERVED_RAW_LIFETIME token" (lex.token.life.raw.reserved), and "The reserved guards are
syntax reserved for future use, and will generate a compile error if used" (lex.token.reserved-guards.intro). -/
def ruleOfReserved : Name → String
  | .RESERVED_GUARDED_STRING_LITERAL => "lex.token.reserved-guards.string-literal"
  | .RESERVED_POUNDS => "lex.token.reserved-guards.pounds"
  | .RESERVED_RAW_IDENTIFIER => "ident.raw.reserved"
  | .RESERVED_RAW_LIFETIME => "lex.token.life.raw.reserved"
  | .RESERVED_TOKEN_LIFETIME => "lex.token.reserved-prefix.life"
  | _ => "lex.token.reserved-prefix.id"

/-- The token that a piece is, if it is one. "Non-doc comments are interpreted as a form of whitespace" (comments.normal.tokenization), and whitespace is none, for "all forms of whitespace serve only to separate tokens in the grammar, and have no semantic
significance" (lex.whitespace.token-sep). "A Rust program has identical meaning if each whitespace element is replaced with any other legal whitespace element" (lex.whitespace.replacement): a token
only keeps its place, for who asks where it stands (`docs/spec-issues/rust-whitespace-that-counts.md`). -/
def tokenOf (offset : Nat) : List (Tree Name Char) → Checked (Option Token)
  | [.node .Token [.node .RESERVED_TOKEN (.node n _ :: _)]] => .refuse (ruleOfReserved n) ⟨0, offset⟩
  | [.node .Token [.node n parts]] =>
    let (body, suffix) := divided parts
    .ok (some ⟨n, String.ofList body, String.ofList suffix, offset⟩)
  | [.node .COMMENT [.node n parts]] => .ok (if n matches .LINE_COMMENT | .BLOCK_COMMENT then none else some ⟨n, String.ofList (leaves parts), "", offset⟩)
  | _ => .ok none

/-- The tokens of these pieces, in the other direction behind `done`. -/
def tokensOf : (offset : Nat) → (done : List Token) → List (List (Tree Name Char)) → Checked (List Token)
  | _, done, [] => .ok done.reverse
  | offset, done, trees :: rest => match tokenOf offset trees with
    | .ok (some token) => tokensOf (offset + (leaves trees).length) (token :: done) rest
    | .ok none => tokensOf (offset + (leaves trees).length) done rest
    | .refused why => .refused why
    | .undecided what place => .undecided what place
    | .unsupported rule place => .unsupported rule place

/-- The rule that a file breaks where no token goes on. -/
def ruleOfBroken : Option Name → String
  | some .OUTER_LINE_DOC | some .INNER_LINE_DOC | some .OUTER_BLOCK_DOC | some .INNER_BLOCK_DOC => "comments.doc.syntax"
  | some .BLOCK_COMMENT => "comments.syntax"
  | some .INTEGER_LITERAL | some .BIN_LITERAL | some .OCT_LITERAL | some .HEX_LITERAL => "lex.token.literal.int.invalid.intro"
  | some .FLOAT_EXPONENT => "lex.token.literal.float.invalid-exponent"
  | some .SUFFIX => "lex.token.literal.suffix.syntax"
  | some .BYTE_LITERAL => "lex.token.byte.syntax"
  | some .BYTE_STRING_LITERAL => "lex.token.str-byte.syntax"
  | some .RAW_STRING_LITERAL => "lex.token.literal.str-raw.syntax"
  | some .RAW_BYTE_STRING_LITERAL => "lex.token.str-byte-raw.syntax"
  | some .C_STRING_LITERAL => "lex.token.str-c.syntax"
  | some .RAW_C_STRING_LITERAL => "lex.token.str-c-raw.syntax"
  | some .RAW_LIFETIME => "lex.token.life.syntax"
  | _ => "lex.token.syntax"

/-- What the productions of an edition can begin with. -/
def beginsOfFiles (edition : Edition) (isLibrary : Bool) (reads : Reads Char) : Array Begins :=
  beginsRounds reads (fun n => ruleOf edition n isLibrary) names.size (names.map fun _ => {})

/-- "The resulting sequence of characters is then converted into tokens as described in the remainder of this chapter." (input.tokenization) What stands in front of the place where no token begins is
looked at first, for a reserved token is refused before. -/
def tokens (edition : Edition) (unicode : Unicode.Database) (input : List Char) (isLibrary : Bool := false)
    (begins : Array Begins := beginsOfFiles edition isLibrary (characters edition unicode)) : Checked (List Token) :=
  let bound := boundOf input
  let reads := characters edition unicode
  let found := pieces reads (fun n => ruleOf edition n isLibrary) (mayMatch reads begins) bound bound [] input
  tokensOf 0 [] found.all >>= fun all =>
    match found.broken, found.left with
    | some (of, rest), _ => .refuse (ruleOfBroken of) ⟨0, input.length - rest.length⟩
    | none, [] => .ok all
    | none, left => .refuse (ruleOfBroken none) ⟨0, input.length - left.length⟩

/-- "A token produced by the lexer" (notation.grammar.syntax): whether a token is one of a production, by one of its alternatives that matches all of it. The order of the alternatives says nothing
here: `r` alone would be an identifier in front of `r#true`, but the token is there already. -/
def isWhole (reads : Reads Char) (rule : Name → Expr Name) (bound : Nat) (text : List Char) : (depth : Nat) → Expr Name → Bool
  | 0, _ => false
  | depth + 1, .choice ways => ways.any (isWhole reads rule bound text depth)
  | depth + 1, .name n => match rule n with
    | .choice ways => ways.any (isWhole reads rule bound text depth)
    | _ => matchesAll (.name n)
  | _, other => matchesAll other
where
  matchesAll (e : Expr Name) : Bool := match run reads bound (parse reads bound rule (fun _ _ => true) bound) e [] text with
    | .ok _ [] => true
    | _ => false

def Token.isOne (edition : Edition) (unicode : Unicode.Database) (n : Name) (token : Token) : Bool :=
  isWhole (characters edition unicode) (fun n => ruleOf edition n) (boundOf token.text.toList) token.text.toList 16 (.name n)

/-- The name that an identifier or a lifetime has. "Note that the `r#` prefix is not included as part of the actual identifier" (ident.raw.intro), and "Identifiers are normalized using
Normalization Form C (NFC)" (ident.normalization). -/
def Token.name (token : Token) : String :=
  let plain := match token.is with
    | .RAW_IDENTIFIER => token.body.drop 2
    | .LIFETIME_TOKEN => if token.body.startsWith "'r#" then token.body.drop 3 else token.body.drop 1
    | _ => token.body.toSlice
  plain.copy.normalize .nfc

/-- What a macro gets of a token: "Procedural and declarative macros receive normalized identifiers in their input." (ident.normalization, lexical-elements.fls_jejt5z8m1yew) -/
def Token.normalized (token : Token) : String :=
  match token.is with
  | .IDENTIFIER_OR_KEYWORD | .RAW_IDENTIFIER | .LIFETIME_TOKEN => token.text.normalize .nfc
  | _ => token.text

/-- "`/// Foo` turns into `#[doc=" Foo"]` and `/** Bar */` turns into `#[doc=" Bar "]`" (comments.doc.attributes): the words of a doc comment, and whether it's an inner one.
"Line doc comments beginning with exactly three slashes (`///`), and block doc comments (`/** ... */`), both outer doc comments, are interpreted as a special syntax for `doc` attributes"
(comments.doc.syntax), and "line comments beginning with `//!` and block comments `/*! ... */` are doc comments that apply to the parent of the comment, rather than the item that follows"
(comments.doc.inner-syntax). -/
def Token.doc? (token : Token) : Option (Bool × String) :=
  let inside := (token.body.drop 3).copy
  let ofLine := if inside.endsWith "\n" then (inside.dropEnd 1).copy else inside
  match token.is with
  | .OUTER_LINE_DOC => some (false, ofLine)
  | .INNER_LINE_DOC => some (true, ofLine)
  | .OUTER_BLOCK_DOC => some (false, (inside.dropEnd 2).copy)
  | .INNER_BLOCK_DOC => some (true, (inside.dropEnd 2).copy)
  | _ => none

end Rust.Lexer
