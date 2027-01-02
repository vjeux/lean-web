import Web.CssValuesRun

/-!
# The grammars and the math functions of CSS Values 4, run

- `grammars`: a grammar, a text, and the value that comes of it, in the short form of `CssValuesRun.lean`. Nobody but the text was asked for these.
- `asked`: one question for each thing that decides what a math function gives. The other answers of Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 are the suite `css`, `values/…`.
-/

namespace Web.CssValues

open Ecma Web.InfraTest

def grammars : List (String × String × String) := [
  -- §2.1 to §2.5
  ("auto | <length>{2}", "1em 2PX", "[1em, 2px]"), ("<'margin-top'>", "AUTO", "~auto~"), ("[ a | b ] && c", "c b", "[~b~, ~c~]"), ("a || b || c", "c a", "[~a~, ~c~]"), ("a || b", "a a", "~failure~"),
  ("a b? , c", "a, c", "[~a~, ~c~]"), ("a? , b", "b", "[~b~]"), ("a? , b?, c", "a, c", "[~a~, ~c~]"), ("a? , b?, c", "a,, c", "~failure~"), ("a , b?", "a,", "~failure~"),
  ("<integer>#{1,2}", "1, 2", "[1, 2]"), ("<integer>#{1,2}", "1, 2, 3", "~failure~"), ("<integer>{2,}", "1 2 3", "[1, 2, 3]"), ("<integer>{2,}", "1", "~failure~"), ("a*", "", "[]"),
  ("[ a? b? ]!", "", "~failure~"), ("[ a? b? ]!", "b", "[~b~]"), ("a b | c && d || e", "e d c", "[~c~, ~d~, ~e~]"), ("'+' a", "+ a", "[~a~]"), ("'[' <custom-ident>* ']' a", "[b c] a", "[[\"b\", \"c\"], ~a~]"), ("<number>? / <number>", "/ 2", "[2]"),
  ("<bg-size>", "50% auto", "[50%, ~auto~]"), ("<'border-width'>", "1px thin 2px", "[1px, ~thin~, 2px]"), ("<'background-size'>", "cover", "[~cover~]"), ("translate( <length> , <length>? )", "translate(1px)", "translate(1px)"),
  ("f( a? )", "F( )", "f()"), ("( <number> )", "(3)", "[3]"), ("<position>", "right 10px top 20%", "[~right~, 10px, ~top~, 20%]"), ("<position>", "top left", "[~left~, ~top~]"), ("<position>", "1px left", "~failure~"),
  -- §4 and §5
  ("<custom-ident>", "inherit", "~failure~"), ("<custom-ident>", "Default", "~failure~"), ("<custom-ident>", "Ab", "\"Ab\""), ("<dashed-ident>", "--x", "\"--x\""), ("<dashed-ident>", "x", "~failure~"),
  ("<string>", "'a b'", "{CSS string: string \"a b\"}"), ("<url>", "URL('a b' c)", "url(a b)"), ("<url>", "url(a)", "url(a)"), ("<url>", "src('a')", "src(a)"), ("<url>", "src(a)", "~failure~"),
  ("<integer>", "1.0", "~failure~"), ("<integer>", "+2", "2"), ("<number>", "1e3", "1000"), ("<number [0,1]>", "2", "~failure~"), ("<percentage>", "5%", "5%"), ("<zero>", "0.0", "0"), ("<zero>", "1", "~failure~"),
  ("<length>", "0", "0px"), ("<length>", "1", "~failure~"), ("<length [0,∞]>", "-1px", "~failure~"), ("<length>", "1s", "~failure~"), ("<length-percentage>", "5%", "5%"), ("<number> | <length>", "0", "0"),
  ("<angle>", "0.5TURN", "0.5turn"), ("<angle [0,180deg]>", "0.6turn", "~failure~"), ("<angle>", "0", "~failure~"), ("<time>", "1S", "1s"), ("<frequency>", "2KHZ", "2khz"), ("<resolution>", "-1dpi", "~failure~"),
  ("<resolution>", "2x", "2x"), ("<ratio>", "16 / 9", "[16, 9]"), ("<ratio>", "2", "[2]"), ("<ratio>", "-1/2", "~failure~"), ("<dimension>", "3foo", "3foo"), ("<flex>", "1fr", "1fr")]

/-- A question of the page `tests/profiles/css/values`, and what the three browsers answer alike. -/
def asked : List (List String × String) := [
  -- §10.9.1: a sum that is subtracted changes the sign of each of its values, and the units stand in their order (§10.13).
  (["specified", "calc(1px - (2em - 3px))"], "calc(-2em + 4px)"),
  -- §10.9: `infinity` is a number, and is written as one.
  (["specified", "calc(1px / 0)"], "calc(infinity * 1px)"),
  -- §10.9.1: what can't be computed yet stays, with its parts simplified.
  (["specified", "calc(1px * sign(-5em))"], "calc(1px * sign(-5em))"), (["computed", "calc(1px * sign(-5em))"], "-1px"),
  -- §10.2: types that can't be added.
  (["specified", "calc(1px + 2s)"], ""),
  -- §10.3.1: a step of zero.
  (["specified", "round(5px, 0px)"], "calc(NaN * 1px)"),
  -- §10.12: an integer is the nearest one.
  (["numbers", "calc(1.5)", "0"], "calc(1.5)"), (["numbers", "calc(1.5)", "1"], "2"),
  -- §10.12 and §10.9.1: zero and NaN are clamped to the range, too, and a zero that is subtracted keeps its sign apart. §10.5.1: a base below 1.
  (["range", "calc(0)", "<integer [1,∞]>"], "1"), (["range", "calc(NaN)", "<integer [1,∞]>"], "1"), (["range", "calc(1 / (-1 * 0 - 0))", "<integer>"], "-2147483648"), (["range", "calc(1 / (0 - 0))", "<integer>"], "2147483647"),
  (["range", "log(0, .5)", "<integer>"], "2147483647"), (["range", "log(infinity, .5)", "<integer>"], "-2147483648"), (["range", "calc(1 / log(1, .5))", "<integer>"], "2147483647"), (["range", "calc(-1dppx)", "<resolution>"], "0dppx"),
  -- §3.2: a length and a percentage between two others.
  (["between", "textIndent: 10px to 50% at 0.25"], "calc(12.5% + 7.5px)")]

/-- What goes wrong, with what comes out. -/
def wrong : List (String × String) :=
  let differs (question given expected : String) : Option (String × String) := if given == expected then none else some (question, given)
  grammars.filterMap (fun (g, css, expected) => differs s!"{g}: {css}" (matched g css) expected) ++
  asked.filterMap fun (question, expected) => match answer question with
    | .ok given => differs (" ¦ ".intercalate question) given expected
    | .error what => some (" ¦ ".intercalate question, what)

/-- spec 022 FR1: what matches a grammar, and what a math function is, by the text and by what the three browsers answer alike. -/
def nothing_is_wrong : Bool := wrong.isEmpty

#guard nothing_is_wrong

end Web.CssValues
