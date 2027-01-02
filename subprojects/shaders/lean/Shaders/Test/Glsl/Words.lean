import Shaders.Glsl.Parse

/-!
# Tests of GLSL ES 3.00's words

What the preprocessor leaves of a text (§3.1 to §3.7), and the tree of its grammar (§9).
-/

namespace Shaders.Test.Glsl.Words

open Shaders.Glsl

/-- The tokens of a shader behind its version, with the line of each, or what is wrong. -/
def words (text : String) : Except String (List (Token × Int)) := match prepare [] [("#version 300 es\n" ++ text).toUTF8] with
  | .ok p => .ok (p.words.map fun w => (w.token, w.place.line))
  | .error e => .error e.what

def tokens (text : String) : Option (List Token) := (words text).toOption.map fun all => all.map (·.1)

/-- spec 067 FR4: a comment is one space, a joined line goes on, and two signs are the longest one that is there (GLSL ES 3.00 §3.1, §3.6, §3.7). -/
def comments_and_lines_are_gone : Bool :=
  tokens "a/* b */c" = some [.IDENTIFIER, .IDENTIFIER] && tokens "a\\\nc" = some [.IDENTIFIER] && tokens "a// b\\\nc\nd" = some [.IDENTIFIER, .IDENTIFIER] &&
  tokens "a+++b" = some [.IDENTIFIER, .INC_OP, .PLUS, .IDENTIFIER] && tokens "a >>= b" = some [.IDENTIFIER, .RIGHT_ASSIGN, .IDENTIFIER] && (tokens "a /* b").isNone

#guard comments_and_lines_are_gone

/-- spec 067 FR4: each way of writing a number (GLSL ES 3.00 §4.1.3, §4.1.4). An octal number has no 8, and a name can't stand right behind a number. -/
def numbers_are_read : Bool :=
  integerConstant "0" = some (0, false) && integerConstant "017" = some (15, false) && integerConstant "0xfFu" = some (255, true) && integerConstant "42U" = some (42, true) &&
  integerConstant "08" = none && integerConstant "0x" = none && integerConstant "1a" = none &&
  floatConstant "1." = some (1, 0) && floatConstant ".5" = some (5, -1) && floatConstant "1e3" = some (1, 3) && floatConstant "1.25E-2f" = some (125, -4) && floatConstant "1e" = none &&
  tokens "1.0.x" = none

#guard numbers_are_read

/-- spec 067 FR4: macros with and without arguments, each put in once where it has its own name, and what `#` and `##` would do in C is not there (GLSL ES 3.00 §3.5). -/
def macros_are_put_in : Bool :=
  tokens "#define a b + b\na" = some [.IDENTIFIER, .PLUS, .IDENTIFIER] && tokens "#define a a + 1\na" = some [.IDENTIFIER, .PLUS, .INTCONSTANT] &&
  tokens "#define f(x, y) x - y\nf((1, 2), 3)" = some [.LEFT_PAREN, .INTCONSTANT, .COMMA, .INTCONSTANT, .RIGHT_PAREN, .DASH, .INTCONSTANT] &&
  tokens "#define f(x) x\nf" = some [.IDENTIFIER] &&
  ["#define f(x) x\nf(1, 2)", "#define GL_a 1", "#define a 1\n#define a 2"].all fun text => (tokens text).isNone

#guard macros_are_put_in

/-- spec 067 FR4: what stands between conditions (GLSL ES 3.00 §3.5): an unknown name in one that decides is an error, and one that is not asked for is none. -/
def conditions_decide : Bool :=
  tokens "#if 1 + 1 == 2\na\n#else\n1\n#endif" = some [.IDENTIFIER] && tokens "#if defined(a) || 0\n1\n#elif __VERSION__ == 300\na\n#endif" = some [.IDENTIFIER] && tokens "#ifdef GL_ES\na\n#endif" = some [.IDENTIFIER] &&
  (tokens "#if a\n#endif").isNone && tokens "#if 0 && a\n#endif" = some [] && tokens "#if 1 || a\nb\n#endif" = some [.IDENTIFIER] && (tokens "#if 1").isNone && (tokens "#error no").isNone

#guard conditions_decide

/-- spec 067 FR4: each token has its line, and `#line` gives the next one a number (GLSL ES 3.00 §3.3, §3.5). -/
def tokens_have_their_lines : Bool :=
  let lines (text : String) := (words text).toOption.map fun all => all.map (·.2)
  lines "a\nb\n\nc" = some [2, 3, 5] && lines "#line 7\na\nb" = some [7, 8] && lines "a /*\n*/ b" = some [2, 3]

#guard tokens_have_their_lines

/-- spec 067 FR4: what the grammar has and what it has not (GLSL ES 3.00 §9). A name is a type where a structure has it, and stays one where a variable hides it no more. -/
def trees_are_of_the_grammar : Bool :=
  let isShader (text : String) : Bool := match prepare [] [("#version 300 es\n" ++ text).toUTF8] with
    | .ok p => (parse .es300 p.words).isOk
    | .error _ => false
  isShader "void main() { }" && isShader "struct a { int b; }; a c; void f() { int a; a = 1; } a d;" && isShader "void f() { for (int i = 0; i < 3; i++) if (true) ; else { } }" &&
  !isShader "void main() {" && !isShader "int a b;" && !isShader "void f() { struct a { int b; }; int a; a c; }" && !isShader "a b;"

#guard trees_are_of_the_grammar

end Shaders.Test.Glsl.Words
