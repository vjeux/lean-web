/-!
# What a grammar says (spec 073 FR7)

The Reference and the FLS each write their grammar in a notation of their own, and a program reads both into these terms (`crates/rust-texts`). A term
says what it matches from some place of a text on. The Reference's table of its notation (notation.grammar.syntax) has a line for each of them, and says
what to do when more than one way fits: "the parser tries alternatives left to right and takes the first that matches" (notation.grammar.cut).
-/

namespace Rust.Grammar

/-- A property of characters that Unicode defines, by which the Reference says what an identifier is (ident.syntax). -/
inductive Property where
  | xidStart
  | xidContinue
  deriving DecidableEq, Repr

/-- What the Reference says in words behind a part of a production: "A modification to the previous rule" (notation.grammar.syntax). -/
inductive Condition where
  /-- `_except [StructExpression]_`: what was matched is none of these. -/
  | except
  /-- `` _except [LazyBooleanExpression] or end with a `}`_ ``: nor does it end with this brace. -/
  | exceptOrEndsInBrace
  /-- `_except a strict or reserved keyword_`, which depends on the edition. -/
  | noKeyword
  /-- `_valid hex char value_`: its digits are the number of a character that stands for itself. -/
  | scalarValue
  deriving DecidableEq, Repr

/-- What a part of a production matches, over the names `N` of the productions. The guide for authors has a table of the same (notation-of-the-grammar.grammar-syntax), with "matches anything except the given
Charset, Terminal, or Nonterminal", "matches if Expr does not follow" and "once the expressions preceding `^` in the sequence match, the rest of the sequence must match" among its lines. -/
inductive Expr (N : Type) where
  /-- What another production says. -/
  | name (n : N)
  /-- "The exact character(s)". -/
  | text (signs : String)
  /-- One character from the first of these to the last. -/
  | range (first last : Char)
  /-- A number in decimal digits, from the first of these to the last: the FLS writes the names of registers so. -/
  | number (first last : Nat)
  /-- One character that has the property. -/
  | property (of : Property)
  /-- "Any characters, except those listed": one character where `what` does not match. -/
  | except (what : Expr N)
  /-- "Sequence of rules in order". -/
  | seq (parts : List (Expr N))
  /-- "Either one or another": the first that matches. -/
  | choice (ways : List (Expr N))
  /-- As often as it matches, at least and at most so many times. -/
  | times (what : Expr N) (least : Nat) (most : Option Nat)
  /-- The same, "with the count bound to the name". -/
  | counted (number : String) (what : Expr N) (least : Nat) (most : Option Nat)
  /-- "x repeated the number of times bound to n by a previous labeled repetition": of raw strings, "the number of `#`s on each side of the same literal must be equivalent" (tokens.characters-and-strings). -/
  | again (number : String) (what : Expr N)
  /-- That `what` follows, "without consuming any input". -/
  | isNext (what : Expr N)
  /-- "Matches if the expression does not follow, without consuming any input". -/
  | notNext (what : Expr N)
  /-- "The rest of the sequence must match or parsing fails unconditionally". -/
  | cut
  /-- What `what` matches, when the condition holds of it, which can be about others. -/
  | such (what : Expr N) (that : Condition) (these : List (Expr N))
  deriving Repr

/-- What comes once or not at all. -/
def Expr.optional {N : Type} (what : Expr N) : Expr N := .times what 0 (some 1)

/-- What comes any number of times. -/
def Expr.any {N : Type} (what : Expr N) : Expr N := .times what 0 none

/-- What comes at least once. -/
def Expr.some {N : Type} (what : Expr N) : Expr N := .times what 1 none

end Rust.Grammar
