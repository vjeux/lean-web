import Rust.Macro.Tokens

/-!
# Token trees of procedural macros, by what the Reference says of them

Each block is about the rules that are named in front of it. The same programs stand among the examples, where a macro says what it got: it takes strings, iterators and closures to say that.
-/

namespace Rust.Macro.Test

open Grammar Grammar.Reference Lexer Syntax

/-- The words of a text, each with the place that it has there. -/
def words (text : String) : List Word :=
  match charactersOf .e2024 identifiers text.toUTF8 >>= tokens .e2024 identifiers with
  | .ok all => (all.flatMap undocumented).map fun token => (classes .e2024).word token
  | _ => []

/-- A sign for each tree: `g` a group, `o` one without delimiters, `i` an identifier, `l` a literal, `a` a sign that stands alone and `j` one that is joined with the next. -/
def kind : TokenTree → Char
  | .group .none .. => 'o'
  | .group .. => 'g'
  | .ident .. => 'i'
  | .literal .. => 'l'
  | .punct _ isJoint _ _ => if isJoint then 'j' else 'a'

def kinds (text : String) : String := String.ofList ((treesOf (words text)).map kind)

/-- The text that comes back of a macro which gives what it got, each token apart. -/
def backOf (trees : List TokenTree) : List String := (Macro.wordsOf (classes .e2024) trees).map fun word => match word with
  | .token own _ _ => own.text
  | .fragment .. => "?"

def same (text : String) : List String := backOf (treesOf (words text))

-- macro.proc.token.tree/2, macro.proc.token.tree/3
#guard kinds "(a b) [c] { d e f }" == "ggg"
#guard kinds "+ -" == "aa"
#guard kinds "+ += <<=" == "ajajja"
-- macro.proc.token.tree/4, macro.proc.token.tree/6
#guard kinds "\"a\" 1 'c' b\"d\" 1.5 r#\"e\"#" == "llllll"
#guard kinds "a r#b fn self _" == "iiiii"
-- macro.proc.token.conversion.to-proc_macro/2, macro.proc.token.conversion.to-proc_macro/3
#guard kinds "a += b" == "ijai"
#guard kinds "a ..= b" == "ijjai"
#guard kinds "'a 'b" == "jiji"
#guard kinds "-1" == "al"
-- macro.proc.token.doc-comment/1
#guard kinds "/// a\n" == "ag"
#guard kinds "/** a */ b" == "agi"
-- macro.proc.token.conversion.from-proc_macro/2, macro.proc.token.conversion.from-proc_macro/3
#guard same "a += b <<= c ..= d 'e (f) [] { -> }" == ["a", "+=", "b", "<<=", "c", "..=", "d", "'e", "(", "f", ")", "[", "]", "{", "->", "}"]
#guard same "a + = b" == ["a", "+", "=", "b"]
#guard backOf [.punct '+' true 0 0, .punct '=' false 0 0] == ["+="]
#guard backOf [.punct '+' false 0 0, .punct '=' false 0 0] == ["+", "="]
#guard backOf [.punct '\'' true 0 0, .ident { is := .IDENTIFIER_OR_KEYWORD, body := "a", offset := 0 } 0] == ["'a"]
-- macro.proc.token.conversion.from-proc_macro/4
#guard backOf [.literal true { is := .INTEGER_LITERAL, body := "1", offset := 0 } 0] == ["-", "1"]

end Rust.Macro.Test
