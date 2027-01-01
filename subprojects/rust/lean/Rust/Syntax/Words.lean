import Rust.Grammar.Run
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

/-- What a production says in an edition, where a footnote or a rule says that it depends on that. -/
def ruleOf (edition : Edition) (n : Name) : Expr Name :=
  match n with
  /- "Before the 2021 edition, the `dyn` keyword may be omitted." (type.trait-object.syntax-edition2021) -/
  | .TraitObjectType => if edition.isFrom .e2021 then .seq [.text "dyn", .optional (.name .Bounds)] else rule n
  | .TraitObjectTypeOneBound => if edition.isFrom .e2021 then .seq [.text "dyn", .optional (.name .TraitBound)] else rule n
  /- "Function parameters with only a type are only allowed in an associated function of a trait item in the 2015 edition." (items.fn.params.syntax) -/
  | .FunctionParam => if edition.isFrom .e2018 then .seq [.any (.name .OuterAttribute), .choice [.name .FunctionParamPattern, .text "..."]] else rule n
  /- "Before the 2021 edition, range patterns with both a lower and upper bound may also be written using `...` in place of `..=`, with the same meaning." (patterns.range.edition2021) -/
  | .ObsoleteRangePattern => if edition.isFrom .e2021 then .choice [] else rule n
  /- Behind the name of a type, `<` opens its generic arguments (`docs/spec-issues/rust-less-than-behind-a-cast.md`). -/
  | .TypePathSegment => .seq [.name .PathIdentSegment, .choice [.seq [.optional (.text "::"), .name .GenericArgs], .notNext (.choice [.text "<", .text "<<"])]]
  | _ => rule n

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

/-- The texts of all productions of syntax, each once. -/
def texts : Array String :=
  syntaxNames.foldl (fun all n => (textsOf (rule n)).foldl (fun all text => if all.contains text then all else all.push text) all) #[]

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

/-- The names of the lexer that a token of a kind is one of. -/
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

/-- What a macro has matched as one of these "is an opaque AST of the fragment type" for whoever reads it again (macro.decl.meta.forwarding). -/
def fragmentKinds : Array Name :=
  #[.Expression, .«Type», .Pattern, .PatternNoTopAlt, .Statement, .Item, .BlockExpression, .LiteralExpression, .TypePath, .Attr, .Visibility]

/-- As what a production takes such a fragment: an expression as if it stood in parentheses, and so a type and a pattern. -/
def takes : (n fragment : Name) → Bool
  | .GroupedExpression, .Expression | .ParenthesizedType, .«Type» | .GroupedPattern, .Pattern | .GroupedPattern, .PatternNoTopAlt
  | .Statement, .Statement | .Item, .Item | .BlockExpression, .BlockExpression | .LiteralExpression, .LiteralExpression
  | .TypePath, .TypePath | .PathInExpression, .TypePath | .SimplePath, .TypePath | .Attr, .Attr | .Visibility, .Visibility => true
  | _, _ => false

/-- What a production reads at one place: a token with the number of its class and the expansion that it's from, or what a macro has matched as a whole. -/
inductive Word where
  | token (token : Token) (cls : Nat) (mark : Nat)
  | fragment (is : Name) (tree : Tree Name Word)

instance : Inhabited Word := ⟨.fragment .Item (.node .Item [])⟩

def classCount : Nat := texts.size + kinds.size + fragmentKinds.size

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
  (classes.ofText[token.text]?).getD (texts.size + kindOf classes.keywords.contains token)

def Classes.word (classes : Classes) (token : Token) (mark : Nat := 0) : Word := .token token (classes.clsOf token) mark

/-- The names of the lexer that a token with a text of the productions is one of. -/
def namesOfText (edition : Edition) (isKeyword : String → Bool) (text : String) : List Name :=
  match tokens edition identifiers text.toList with
  | .ok [token] => (kinds[kindOf isKeyword token]?.map Kind.names).getD []
  | _ => []

/-- For each class the names of the lexer that its tokens are one of. -/
def namesOfClass (edition : Edition) (classes : Classes) : Array (List Name) :=
  texts.map (namesOfText edition classes.keywords.contains) ++ kinds.map Kind.names ++ fragmentKinds.map fun _ => []

end Rust.Syntax
