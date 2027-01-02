import Rust.Grammar.Run
import Rust.Syntax.Library
import Rust.Lexer.Tokens
import Rust.Gen.Reference.Precedence
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# What the syntax reads

The productions of syntax are about tokens: a sign between backticks is a token that is written so, and a name of the lexer is a token of that kind (notation.grammar.syntax). To see soon which
productions can begin at a token at all, each token has the number of its class: one for each text that the productions have, and one for each kind of all others.
-/

namespace Rust.Syntax

open Grammar Grammar.Reference Lexer

/-- Whether a name is one of the lexer: "A token produced by the lexer". -/
def isLexical (n : Name) : Bool := part n == "lexer"

/-- What stands behind `dyn` where it's a keyword before the 2018 edition: "In the 2015 edition, `dyn` is a keyword when used in a type position followed by a path that does not start with `::` or `<`, a
lifetime, a question mark, a `for` keyword or an opening parenthesis." (lex.keywords.weak.dyn.edition2018) -/
def behindDyn : Expr Name :=
  .choice [.seq [.notNext (.choice [.text "::", .text "<"]), .name .TypePath], .name .LIFETIME_TOKEN, .text "?", .text "for", .text "("]

/-- What a production says in an edition, where a footnote or a rule says that it depends on that. `isLibrary` is for the library's own source, which has features that are not stable. -/
def ruleOf (edition : Edition) (isLibrary : Bool) (n : Name) : Expr Name :=
  let plain := ((if isLibrary then libraryRule n else unstableRule (edition.isFrom .e2018) n)).getD (rule n)
  match n with
  | .TraitObjectType => if edition.isFrom .e2018 then plain else ofDyn (.name .Bounds) (.name .Bounds)
  | .TraitObjectTypeOneBound => if edition.isFrom .e2018 then plain else ofDyn (.name .TraitBound) (.seq [anyBound, noPlus])
  /- "`dyn` must be followed by PathIdentSegment, LIFETIME_TOKEN, `for`, `(` or `?` to be interpreted as a keyword instead of a regular identifier" (type.trait-object.syntax-edition2018), and there it's no
  name of a type. -/
  | .TypePath => if edition.isFrom .e2018 then plain else .seq [.notNext (.seq [.text "dyn", behindDyn]), plain]
  /- "Function parameters with only a type are only allowed in an associated function of a trait item in the 2015 edition." (items.fn.params.syntax) -/
  | .FunctionParam => if edition.isFrom .e2018 then .seq [.any (.name .OuterAttribute), .choice [.name .FunctionParamPattern, .text "..."]] else plain
  /- "The `async` qualifier is not allowed in the 2015 edition" (expr.closure.syntax), and both "async blocks" and "await expressions are only available beginning with Rust 2018"
  (expr.block.async.edition2018, expr.await.edition2018). Before that these two words are names: `async || x` has two operands, and `x.await` is a field. -/
  | .ClosureExpression => if edition.isFrom .e2018 then plain else match plain with
    | .seq (_ :: rest) => .seq rest
    | other => other
  | .AsyncBlockExpression | .AwaitExpression => if edition.isFrom .e2018 then plain else .choice []
  /- A definition only has to be a tree of tokens, and what its rules say is looked at when it's compiled (`docs/spec-issues/rust-what-is-not-compiled.md`). -/
  | .MacroRulesDef => if isLibrary then plain else match plain with
    | .choice ways => .choice (ways ++ [("(", ")", [.text ";"]), ("[", "]", [.text ";"]), ("{", "}", [])].map fun (opening, closing, rest) =>
      .seq ([.text opening, .any (.name .TokenTree), .text closing] ++ rest))
    | other => other
  /- No production of a matcher has a `$` by itself. `rustc` takes one that is the last token of its tree, and it matches a `$` (`docs/spec-issues/rust-dollars-in-macros.md`). -/
  /- Nor has it a repetition of nothing, or `$crate`. `rustc` takes the first where there is a separator, and the second is a token like others (`docs/spec-issues/rust-repetitions-in-macros.md`). -/
  | .MacroMatch => match plain with
    | .choice ways => .choice (ways ++ [.seq [.text "$", .isNext (.choice [.text ")", .text "]", .text "}"])],
        .seq [.text "$", .text "(", .text ")", .name .MacroRepSep, .name .MacroRepOp], .seq [.text "$", .text "crate"]])
    | other => other
  /- "Structs of assignee expressions" can end with `..` alone, which this production doesn't have (`docs/spec-issues/rust-rest-in-a-struct-assignment.md`). -/
  | .StructBase => .seq [.text "..", .optional (.name .Expression)]
  /- Behind the name of a type, `<` opens its generic arguments (`docs/spec-issues/rust-less-than-behind-a-cast.md`). -/
  | .TypePathSegment => .seq [.name .PathIdentSegment, .choice [.seq [.optional (.text "::"), .name .GenericArgs], .notNext (.choice [.text "<", .text "<<"])]]
  | _ => plain
where
  /-- `dyn` before the 2018 edition. Alone it's a name: "`dyn`, `dyn::T` and `dyn<T>` will all be treated as type paths" (type.trait-object.syntax-edition2018). -/
  ofDyn (bare bounds : Expr Name) : Expr Name := .choice [bare, .seq [.text "dyn", .isNext behindDyn, bounds]]

mutual
/-- The texts that a part of a production has. -/
def textsOf : Expr Name → List String
  | .text signs => [signs]
  | .seq parts | .choice parts => textsOfAll parts
  | .times what _ _ | .counted _ what _ _ | .again _ what | .isNext what | .notNext what | .except what => textsOf what
  | .such what _ these => textsOf what ++ textsOfAll these
  | _ => []

def textsOfAll : List (Expr Name) → List String
  | [] => []
  | part :: rest => textsOf part ++ textsOfAll rest
end

/-- The productions of syntax. -/
def syntaxNames : Array Name := names.filter (!isLexical ·)

/-- The texts of all productions of syntax, each once: "Within this documentation's grammar, 'simple' tokens are given in string table production form" (lex.token.intro). "These cases form a subset of the
rules regarding the token rule, and are assumed to be the result of a lexical-analysis phase feeding the parser" (notation.grammar.string-tables), so each is one token of the lexer, and has a class here
(`Classes.clsOf`). -/
def texts : Array String :=
  syntaxNames.foldl (fun all n => (textsOf (rule n) ++ ((libraryRule n).map textsOf).getD []).foldl (fun all text => if all.contains text then all else all.push text) all) #[]

/-- The kinds of tokens that no production has the text of. -/
inductive Kind where
  | identifier
  | keyword
  | rawIdentifier
  | lifetime
  | lifetimeOfKeyword
  | index
  | integer
  | other (n : Name)

/-- The names of the lexer that a token of a kind is one of. "Unlike a normal identifier, a raw identifier may be any strict or reserved keyword" (ident.raw.allowed): with `r#` it's an `IDENTIFIER` whatever
its word is, and without it a keyword is none. -/
def Kind.names : Kind → List Name
  | .identifier => [.IDENTIFIER, .NON_KEYWORD_IDENTIFIER, .IDENTIFIER_OR_KEYWORD, .Token]
  | .keyword => [.IDENTIFIER_OR_KEYWORD, .Token]
  | .rawIdentifier => [.IDENTIFIER, .RAW_IDENTIFIER, .Token]
  | .lifetime => [.LIFETIME_OR_LABEL, .LIFETIME_TOKEN, .Token]
  | .lifetimeOfKeyword => [.LIFETIME_TOKEN, .Token]
  | .index => [.TUPLE_INDEX, .INTEGER_LITERAL, .Token]
  | .integer => [.INTEGER_LITERAL, .Token]
  | .other n => [n, .Token]

/-- The kinds of tokens that have a class of their own, by what the lexer calls them. -/
def otherKinds : Array Name :=
  #[.CHAR_LITERAL, .STRING_LITERAL, .RAW_STRING_LITERAL, .BYTE_LITERAL, .BYTE_STRING_LITERAL, .RAW_BYTE_STRING_LITERAL, .C_STRING_LITERAL, .RAW_C_STRING_LITERAL, .FLOAT_LITERAL, .PUNCTUATION]

def kinds : Array Kind :=
  #[.identifier, .keyword, .rawIdentifier, .lifetime, .lifetimeOfKeyword, .index, .integer] ++ otherKinds.map .other

/-- The number of the kind of a token. -/
def kindOf (isKeyword : String → Bool) (token : Token) : Nat :=
  match token.is with
  | .IDENTIFIER_OR_KEYWORD => if isKeyword token.body then 1 else 0
  | .RAW_IDENTIFIER => 2
  | .LIFETIME_TOKEN => if !token.body.startsWith "'r#" && isKeyword (token.body.drop 1).copy then 4 else 3
  | .INTEGER_LITERAL => if token.suffix.isEmpty then 5 else 6
  | n => 7 + (otherKinds.findIdx? (· == n)).getD otherKinds.size

/-- What a macro can have matched as a whole. -/
def fragmentKinds : Array Name :=
  #[.Expression, .«Type», .Pattern, .PatternNoTopAlt, .Statement, .Item, .BlockExpression, .LiteralExpression, .TypePath, .Attr, .Visibility]

/-- As what a production can take such a fragment: an expression as if it stood in parentheses, and so a type and a pattern. -/
def mayTake : (n fragment : Name) → Bool
  | .GroupedExpression, .Expression | .ParenthesizedType, .«Type» | .GroupedPattern, .Pattern | .GroupedPattern, .PatternNoTopAlt
  | .Statement, .Statement | .Item, .Item | .BlockExpression, .BlockExpression | .BlockExpressionNoInnerAttributes, .BlockExpression | .LiteralExpression, .LiteralExpression
  | .LiteralPattern, .Expression | .TypePath, .«Type» | .TypePath, .TypePath | .PathInExpression, .TypePath | .SimplePath, .TypePath | .Attr, .Attr | .Visibility, .Visibility => true
  /- "Token except delimiters": among the tokens that a macro gets, each fragment is one. -/
  | .TokenTree, _ | .MacroMatch, _ => true
  /- No text says so: `rustc` takes a type that is a path in an attribute, and a string as an ABI (`docs/spec-issues/rust-fragments-that-are-passed-on.md`). -/
  | .SimplePath, .«Type» | .Abi, .Expression | .Abi, .LiteralExpression => true
  | .AssociatedItem, .Item | .ExternalItem, .Item => true
  | _, _ => false

/-- What a production reads at one place: a token with the number of its class and the expansion that it's from, or what a macro has matched as a whole. "When forwarding a matched fragment to another
macro-by-example, matchers in the second macro will see an opaque AST of the fragment type." (macro.decl.transcription.fragment) -/
inductive Word where
  | token (token : Token) (cls : Nat) (mark : Nat)
  | fragment (is : Name) (tree : Tree Name Word)

instance : Inhabited Word := ⟨.fragment .Item (.node .Item [])⟩

/-- The node of this production, if a tree is one: itself, or the only one that it consists of. -/
def below? (n : Name) : Tree Name Word → Option (Tree Name Word)
  | .leaf _ => none
  | .node m [one] => if m == n then some (.node m [one]) else below? n one
  | .node m parts => if m == n then some (.node m parts) else none

/-- Whether an expression is a literal, which can have a minus in front. -/
def isLiteral (tree : Tree Name Word) : Bool :=
  (below? .LiteralExpression tree).isSome || match below? .NegationExpression tree with
    | some (.node _ [.leaf (.token sign _ _), operand]) => sign.body == "-" && (below? .LiteralExpression operand).isSome
    | _ => false

mutual
/-- Whether there's a node of this production in a tree. -/
def hasBelow (n : Name) : Tree Name Word → Bool
  | .leaf (.fragment _ tree) => hasBelow n tree
  | .leaf _ => false
  | .node m parts => m == n || hasBelowAny n parts

def hasBelowAny (n : Name) : List (Tree Name Word) → Bool
  | [] => false
  | part :: parts => hasBelow n part || hasBelowAny n parts
end

/-- An item that a macro has matched, where an associated or external one stands. These have no `VisItem` around their parts, and only some kinds of items can be one (items.associated.syntax,
items.extern.syntax). -/
def itemAs? (n : Name) : Tree Name Word → Option (Tree Name Word)
  | .node .Item [.leaf (.fragment _ inside)] => itemAs? n inside
  | .node .Item parts =>
    let parts := parts.flatMap fun part => match part with
      | .node .VisItem inside | .node .MacroItem inside => inside
      | other => [other]
    let isOne := parts.any fun part => match part with
      | .node .Function _ | .node .TypeAlias _ | .node .MacroInvocationSemi _ => true
      | .node .ConstantItem _ => n == .AssociatedItem
      | .node .StaticItem _ => n == .ExternalItem
      | _ => false
    if isOne then some (.node n parts) else none
  | _ => none

/-- An item or a statement that a macro has matched, with these attributes in front of its own. An expression stays one operand behind them, and an invocation is one that stands as a statement. -/
def withAttributes (attributes : List (Tree Name Word)) : Tree Name Word → Tree Name Word
  | .node n [.leaf (.fragment is tree)] => .node n [.leaf (.fragment is (withAttributes attributes tree))]
  | .node .Statement [one] => .node .Statement [withAttributes attributes one]
  | .node .Expression [.node n parts] =>
    let before := attributes ++ parts.dropLast
    match (parts.getLast?).bind (below? .MacroInvocation) with
    | some (.node _ invocation) => .node .Item (before ++ [.node .MacroItem [.node .MacroInvocationSemi invocation]])
    | _ =>
      let operand : Tree Name Word := .node .Expression [.node n (parts.drop (parts.length - 1))]
      .node .Expression [.node .ExpressionWithoutBlock (before ++ [.node .ExpressionWithoutBlockNoAttrs [.node .GroupedExpression [.leaf (.fragment .Expression operand)]]])]
  | .node n parts => .node n (attributes ++ parts)
  | .leaf word => .leaf word

/-- Whether a production takes a whole fragment. A pattern takes an expression if it's a literal, for no other is one (patterns.literal.syntax), and a path takes a type that is one
(`docs/spec-issues/rust-fragments-that-are-passed-on.md`). -/
def takes (n is : Name) (tree : Tree Name Word) : Bool :=
  mayTake n is && match n, is with
    | .LiteralPattern, .Expression => isLiteral tree
    | .TypePath, .«Type» => (below? .TypePath tree).isSome
    /- `SimplePathSegment` has no generic arguments (paths.simple.syntax). -/
    | .SimplePath, .TypePath => !hasBelow .GenericArgs tree
    | .SimplePath, .«Type» => (below? .TypePath tree).any (!hasBelow .GenericArgs ·)
    | .AssociatedItem, _ | .ExternalItem, _ => (itemAs? n tree).isSome
    | .Abi, _ => match below? .LiteralExpression tree with
      | some (.node _ [.leaf (.token own _ _)]) => own.is == .STRING_LITERAL || own.is == .RAW_STRING_LITERAL
      | _ => false
    | _, _ => true

/-- The words that become keywords in a later edition and stand in productions: who writes one before that writes a name. "The `try` keyword was added as a reserved keyword in the 2018 edition."
(lex.keywords.reserved.edition2018) So each has a class as a name, too, for words of several editions come together where a macro of one crate is used in another. -/
def earlyNames : Array String := texts.filter fun text => (keywords .e2024).contains text && !(keywords .e2015).contains text

def classCount : Nat := texts.size + kinds.size + fragmentKinds.size + earlyNames.size

def Word.cls : Word → Nat
  | .token _ cls _ => cls
  | .fragment is _ => texts.size + kinds.size + (fragmentKinds.findIdx? (· == is)).getD 0

structure Classes where
  ofText : Std.HashMap String Nat
  keywords : Std.HashSet String

def classes (edition : Edition) : Classes where
  ofText := (texts.foldl (fun (map, i) text => (map.insert text i, i + 1)) (∅, 0)).1
  keywords := Std.HashSet.ofList (keywords edition)

def Classes.clsOf (classes : Classes) (token : Token) : Nat :=
  match classes.ofText[token.text]? with
  | some own => if classes.keywords.contains token.body then own else match earlyNames.findIdx? (· == token.text) with
    | some i => texts.size + kinds.size + fragmentKinds.size + i
    | none => own
  | none => texts.size + kindOf classes.keywords.contains token

def Classes.word (classes : Classes) (token : Token) (mark : Nat := 0) : Word := .token token (classes.clsOf token) mark

/-- The names of the lexer that a token with a text of the productions is one of: `union` is an identifier, for it's no strict or reserved keyword (lex.keywords.weak.intro). -/
def namesOfText (text : String) : List Name :=
  /- What a macro has written for `$crate` is one token, which no file has. -/
  if text == "$crate" then [.Token] else
  match tokens .e2024 identifiers text.toList with
  | .ok [token] => (kinds[kindOf (keywords .e2024).contains token]?.map Kind.names).getD []
  | _ => []

/-- For each class the names of the lexer that its tokens are one of. -/
def namesOfClass : Array (List Name) :=
  texts.map namesOfText ++ kinds.map Kind.names ++ (fragmentKinds.map fun _ => []) ++ earlyNames.map fun _ => Kind.identifier.names

end Rust.Syntax
