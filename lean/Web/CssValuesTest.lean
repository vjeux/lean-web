import Web.CssValuesRun

/-!
# The grammars and the math functions of CSS Values 4, run

- `grammars`: a grammar, a text, and the value that comes of it, in the short form of `CssValuesRun.lean`. Nobody but the text was asked for these.
- `specified`, `computed`, `factors`, `numbers`, `interpolated`: what Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 answer alike (`tests/profiles/css/values`): a math function in `text-indent` as
  it is written again and as a computed value, one that a length is multiplied with, one where a number or an integer stands, and a value between two others. Where they differ, `docs/disagreements.md` says how.
-/

namespace Web.CssValues

open Ecma Web.InfraTest

def grammars : List (String × String × String) := [
  -- §2.1 to §2.5
  ("auto | <length>{2}", "1em 2PX", "[1em, 2px]"), ("<'margin-top'>", "AUTO", "~auto~"), ("[ a | b ] && c", "c b", "[~c~, ~b~]"), ("a || b || c", "c a", "[~c~, ~a~]"), ("a || b", "a a", "~failure~"),
  ("a b? , c", "a, c", "[~a~, ~c~]"), ("a? , b", "b", "[~b~]"), ("a? , b?, c", "a, c", "[~a~, ~c~]"), ("a? , b?, c", "a,, c", "~failure~"), ("a , b?", "a,", "~failure~"),
  ("<integer>#{1,2}", "1, 2", "[1, 2]"), ("<integer>#{1,2}", "1, 2, 3", "~failure~"), ("<integer>{2,}", "1 2 3", "[1, 2, 3]"), ("<integer>{2,}", "1", "~failure~"), ("a*", "", "[]"),
  ("[ a? b? ]!", "", "~failure~"), ("[ a? b? ]!", "b", "[~b~]"), ("a b | c && d || e", "e d c", "[~e~, ~d~, ~c~]"), ("'+' a", "+ a", "[~a~]"), ("<number>? / <number>", "/ 2", "[2]"),
  ("<bg-size>", "50% auto", "[50%, ~auto~]"), ("<'border-width'>", "1px thin 2px", "[1px, ~thin~, 2px]"), ("<'background-size'>", "cover", "[~cover~]"), ("translate( <length> , <length>? )", "translate(1px)", "translate(1px)"),
  ("f( a? )", "F( )", "f()"), ("( <number> )", "(3)", "[3]"), ("<position>", "right 10px top 20%", "[~right~, 10px, ~top~, 20%]"), ("<position>", "top left", "[~top~, ~left~]"), ("<position>", "1px left", "~failure~"),
  -- §4 and §5
  ("<custom-ident>", "inherit", "~failure~"), ("<custom-ident>", "Default", "~failure~"), ("<custom-ident>", "Ab", "\"Ab\""), ("<dashed-ident>", "--x", "\"--x\""), ("<dashed-ident>", "x", "~failure~"),
  ("<string>", "'a b'", "\"a b\""), ("<url>", "URL('a b' c)", "url(a b)"), ("<url>", "url(a)", "url(a)"), ("<url>", "src('a')", "src(a)"), ("<url>", "src(a)", "~failure~"),
  ("<integer>", "1.0", "~failure~"), ("<integer>", "+2", "2"), ("<number>", "1e3", "1000"), ("<number [0,1]>", "2", "~failure~"), ("<percentage>", "5%", "5%"), ("<zero>", "0.0", "0"), ("<zero>", "1", "~failure~"),
  ("<length>", "0", "0px"), ("<length>", "1", "~failure~"), ("<length [0,∞]>", "-1px", "~failure~"), ("<length>", "1s", "~failure~"), ("<length-percentage>", "5%", "5%"), ("<number> | <length>", "0", "0"),
  ("<angle>", "0.5TURN", "0.5turn"), ("<angle [0,180deg]>", "0.6turn", "~failure~"), ("<angle>", "0", "~failure~"), ("<time>", "1S", "1s"), ("<frequency>", "2KHZ", "2khz"), ("<resolution>", "-1dpi", "~failure~"),
  ("<resolution>", "2x", "2x"), ("<ratio>", "16 / 9", "[16, 9]"), ("<ratio>", "2", "[2]"), ("<ratio>", "-1/2", "~failure~"), ("<dimension>", "3foo", "3foo"), ("<flex>", "1fr", "1fr")]

def specified : List (String × String) := [
  ("CALC(1PX + 2EM)", "calc(2em + 1px)"), ("abs(-5px)", "calc(5px)"), ("abs(1px - 5%)", "abs(-5% + 1px)"), ("calc((((1em))))", "calc(1em)"), ("calc((1% + 1em) / 4)", "calc(0.25% + 0.25em)"),
  ("calc((1% + 1px) * 2)", "calc(2% + 2px)"), ("calc((1px + 2em) / 2)", "calc(1em + 0.5px)"), ("calc()", ""), ("calc(-1 * (1em - 1px))", "calc(-1em + 1px)"),
  ("calc(-1 * 5px)", "calc(-5px)"), ("calc(-1 * min(1em, 1px))", "calc(-1 * min(1em, 1px))"), ("calc(-infinity * 1px)", "calc(-infinity * 1px)"), ("calc(0 + 2px)", ""),
  ("calc(0% + 0px + 0em)", "calc(0% + 0em + 0px)"), ("calc(0%)", "calc(0%)"), ("calc(0.1px + 0.2px)", "calc(0.3px)"), ("calc(1 + 2px)", ""),
  ("calc(1% + 1px * infinity)", "calc(1% + infinity * 1px)"), ("calc(10% + 0px)", "calc(10% + 0px)"), ("calc(100% - 100% + 1px)", "calc(0% + 1px)"), ("calc(1e3px)", "calc(1000px)"),
  ("calc(1em * 2 / 4)", "calc(0.5em)"), ("calc(1em * infinity)", "calc(infinity * 1em)"), ("calc(1em + 1ex + 1ch)", "calc(1ch + 1em + 1ex)"),
  ("calc(1em - infinity * 1px)", "calc(1em - infinity * 1px)"), ("calc(1px * 2px)", ""), ("calc(1px * infinity)", "calc(infinity * 1px)"), ("calc(1px * log(8, 2))", "calc(3px)"),
  ("calc(1px * pow(2, 3))", "calc(8px)"), ("calc(1px * sign(-5%))", "calc(1px * sign(-5%))"), ("calc(1px * sign(-5em))", "calc(1px * sign(-5em))"), ("calc(1px * sin(30deg))", "calc(0.5px)"),
  ("calc(1px + 0em)", "calc(0em + 1px)"), ("calc(1px + 1px + 1%)", "calc(1% + 2px)"), ("calc(1px + 2em + 3% + 4vw)", "calc(3% + 2em + 1px + 4vw)"), ("calc(1px + 2s)", ""),
  ("calc(1px + calc(2em - calc(3px)))", "calc(2em - 2px)"), ("calc(1px +2px)", ""), ("calc(1px - (1em + 1px) / 2)", "calc(-0.5em + 0.5px)"),
  ("calc(1px - (1em - (1px - 2em)))", "calc(-3em + 2px)"), ("calc(1px - (2em - 3px))", "calc(-2em + 4px)"), ("calc(1px - 2 * (1em + 1px))", "calc(-2em - 1px)"),
  ("calc(1px - 2em)", "calc(-2em + 1px)"), ("calc(1px / 0)", "calc(infinity * 1px)"), ("calc(1px / 3)", "calc(0.333333px)"), ("calc(1px 2px)", ""), ("calc(1px)", "calc(1px)"),
  ("calc(1px*2)", "calc(2px)"), ("calc(1px+2px)", ""), ("calc(1px,2px)", ""), ("calc(1vw + 1em + 1% + 1px + 1in)", "calc(1% + 1em + 97px + 1vw)"),
  ("calc(2 * (1px + 2em))", "calc(4em + 2px)"), ("calc(2 * min(1em, 1px))", "calc(2 * min(1em, 1px))"), ("calc(2 / 1px)", ""), ("calc(20px + 0%)", "calc(0% + 20px)"),
  ("calc(20px + 2em)", "calc(2em + 20px)"), ("calc(20px + 30px)", "calc(50px)"), ("calc(5px * -0)", "calc(0px)"), ("calc(NaN * 1px)", "calc(NaN * 1px)"),
  ("calc(calc(1px) + calc(2em))", "calc(2em + 1px)"), ("calc(min(1em, 1px) / 2)", "calc(0.5 * min(1em, 1px))"), ("calc(min(1px, 2em) + 3px)", "calc(3px + min(1px, 2em))"),
  ("clamp(1px, 2em, 3px)", "clamp(1px, 2em, 3px)"), ("clamp(1px, 2px, none)", "calc(2px)"), ("clamp(none, 5px, 3px)", "calc(3px)"), ("hypot(3px, 4em)", "hypot(3px, 4em)"),
  ("hypot(3px, 4px)", "calc(5px)"), ("max(1%, 2%, 3px)", "max(1%, 2%, 3px)"), ("max(10%, 20%)", "max(10%, 20%)"), ("max(10%, 5px)", "max(10%, 5px)"), ("min(1em)", "calc(1em)"),
  ("min(1em, infinity * 1px)", "min(1em, infinity * 1px)"), ("min(1px)", "calc(1px)"), ("min(1px, 2em)", "min(1px, 2em)"), ("min(1px, 2px)", "calc(1px)"), ("mod(-5px, 3px)", "calc(1px)"),
  ("mod(5px, -infinity * 1px)", "calc(NaN * 1px)"), ("mod(5px, 3em)", "mod(5px, 3em)"), ("rem(-5px, 3px)", "calc(-2px)"), ("round(5.5px, 2px)", "calc(6px)"),
  ("round(5px, 0px)", "calc(NaN * 1px)"), ("round(down, -5px, 3px)", "calc(-6px)"), ("round(to-zero, -5px, 3px)", "calc(-3px)"), ("round(up, 5em, 2px)", "round(up, 5em, 2px)")]

def computed : List (String × String) := [
  ("CALC(1PX + 2EM)", "33px"), ("abs(-5em)", "80px"), ("abs(-5px)", "5px"), ("abs(1px - 5%)", "abs(-5% + 1px)"), ("calc((((1em))))", "16px"), ("calc((1% + 1em) / 4)", "calc(0.25% + 4px)"),
  ("calc((1% + 1px) * 2)", "calc(2% + 2px)"), ("calc((1px + 2em) / 2)", "16.5px"), ("calc()", "0px"), ("calc(-1 * (1em - 1px))", "-15px"), ("calc(-1 * 5px)", "-5px"),
  ("calc(-1 * min(1em, 1px))", "-1px"), ("calc(0 + 2px)", "0px"), ("calc(0% + 0px + 0em)", "0%"), ("calc(0%)", "0%"), ("calc(0.1px + 0.2px)", "0.3px"), ("calc(1 + 2px)", "0px"),
  ("calc(10% + 0px)", "10%"), ("calc(100% - 100% + 1px)", "calc(0% + 1px)"), ("calc(1e3px)", "1000px"), ("calc(1em * 2 / 4)", "8px"), ("calc(1em / 1px * 1px)", "16px"),
  ("calc(1px * (2em / 1px))", "32px"), ("calc(1px * 2 * sign(1em))", "2px"), ("calc(1px * 2px / 1px)", "2px"), ("calc(1px * 2px)", "0px"), ("calc(1px * log(8, 2))", "3px"),
  ("calc(1px * pow(2, 3))", "8px"), ("calc(1px * sign(-5%))", "calc(1px * sign(-5%))"), ("calc(1px * sign(-5em))", "-1px"), ("calc(1px * sin(30deg))", "0.5px"), ("calc(1px + 0em)", "1px"),
  ("calc(1px + 1px + 1%)", "calc(1% + 2px)"), ("calc(1px + 2s)", "0px"), ("calc(1px + calc(2em - calc(3px)))", "30px"), ("calc(1px +2px)", "0px"), ("calc(1px - (1em + 1px) / 2)", "-7.5px"),
  ("calc(1px - (1em - (1px - 2em)))", "-46px"), ("calc(1px - (2em - 3px))", "-28px"), ("calc(1px - 2 * (1em + 1px))", "-33px"), ("calc(1px - 2em)", "-31px"),
  ("calc(1px - min(1em, 1px))", "0px"), ("calc(1px / 3)", "0.333333px"), ("calc(1px 2px)", "0px"), ("calc(1px)", "1px"), ("calc(1px*2)", "2px"), ("calc(1px+2px)", "0px"),
  ("calc(1px,2px)", "0px"), ("calc(2 * (1px + 2em))", "66px"), ("calc(2 * min(1em, 1px))", "2px"), ("calc(2 / 1px)", "0px"), ("calc(20px + 0%)", "calc(0% + 20px)"),
  ("calc(20px + 2em)", "52px"), ("calc(20px + 30px)", "50px"), ("calc(2em - min(1px, 1em) - 3%)", "calc(-3% + 31px)"), ("calc(3px * 2em / 1px)", "96px"), ("calc(5px * -0)", "0px"),
  ("calc(NaN * 1px)", "0px"), ("calc(calc(1px) + calc(2em))", "33px"), ("calc(min(1em, 1px) / 2)", "0.5px"), ("calc(min(1px, 2em) + 3px)", "4px"), ("clamp(1em, 2em, 3em)", "32px"),
  ("clamp(1px, 2em, 3px)", "3px"), ("clamp(1px, 2px, none)", "2px"), ("clamp(none, 5px, 3px)", "3px"), ("hypot(3em, 4em)", "80px"), ("hypot(3px, 4px)", "5px"),
  ("max(1%, 2%, 3px)", "max(1%, 2%, 3px)"), ("max(10%, 5px)", "max(10%, 5px)"), ("max(1em, 2em, 1px)", "32px"), ("min(1em)", "16px"), ("min(1em, 2em)", "16px"),
  ("min(1em, infinity * 1px)", "16px"), ("min(1px)", "1px"), ("min(1px, 2em)", "1px"), ("min(1px, 2px)", "1px"), ("min(1px, 2px, 3em)", "1px"), ("min(NaN * 2px, NaN * 4em)", "0px"),
  ("mod(-5px, 3px)", "1px"), ("mod(5em, 3em)", "32px"), ("mod(5px, -infinity * 1px)", "0px"), ("mod(5px, 3em)", "5px"), ("rem(-5px, 3px)", "-2px"), ("round(5.5px, 2px)", "6px"),
  ("round(5em, 2em)", "96px"), ("round(5px, 0px)", "0px"), ("round(down, -5px, 3px)", "-6px"), ("round(nearest, 5em, 2px)", "80px"), ("round(to-zero, -5px, 3px)", "-3px"),
  ("round(up, 5em, 2px)", "80px")]

def factors : List (String × String) := [
  ("calc(1 / (-1 * 0 + 0))", "calc(infinity * 1px)"), ("calc(1 / (0 * -1))", "calc(-infinity * 1px)"), ("calc(1 / abs(-1 * 0))", "calc(infinity * 1px)"),
  ("calc(1 / max(0, -0))", "calc(infinity * 1px)"), ("calc(1 / min(0, -0))", "calc(-infinity * 1px)"), ("calc(1 / mod(-10, 5))", "calc(infinity * 1px)"),
  ("calc(1 / rem(-10, 5))", "calc(-infinity * 1px)"), ("calc(1 / round(-1, infinity))", "calc(-infinity * 1px)"), ("calc(1 / sign(-1 * 0))", "calc(-infinity * 1px)"),
  ("calc(2 - 3 - 4)", "calc(-5px)"), ("calc(3 - -2)", "calc(5px)"), ("calc(8 / (2 / 2))", "calc(8px)"), ("calc(8 / 2 / 2)", "calc(2px)"), ("cos(60deg)", "calc(0.5px)"),
  ("exp(-infinity)", "calc(0px)"), ("hypot(infinity, NaN)", "calc(NaN * 1px)"), ("log(0)", "calc(-infinity * 1px)"), ("log(0.5, 0.5)", "calc(1px)"), ("log(8, 0)", "calc(0px)"),
  ("min(1)", "calc(1px)"), ("mod(-0, 5)", "calc(0px)"), ("pow(-2, 0.5)", "calc(NaN * 1px)"), ("pow(-2, 3)", "calc(-8px)"), ("pow(-infinity, 3)", "calc(-infinity * 1px)"),
  ("pow(0, -1)", "calc(infinity * 1px)"), ("round(-2.5)", "calc(-2px)"), ("round(-3, 2)", "calc(-2px)"), ("round(0.3, 0.1)", "calc(0.3px)"), ("round(2.5)", "calc(3px)"),
  ("round(3, 2)", "calc(4px)"), ("round(to-zero, -1.5)", "calc(-1px)"), ("round(up, 1.2)", "calc(2px)"), ("sin(infinity)", "calc(NaN * 1px)"), ("sqrt(-1)", "calc(NaN * 1px)"),
  ("tan(45deg)", "calc(1px)")]

def numbers : List (String × String) := [
  ("atan2(1, 1) / 0", ""), ("atan2(1, 1) / 1", "auto"), ("atan2(1, 1) / 2", ""), ("atan2(1, 1) / 3", "0"), ("calc(-2.5) / 0", "calc(-2.5)"), ("calc(-2.5) / 1", "-2"),
  ("calc(-2.5) / 2", "calc(-2.5)"), ("calc(-2.5) / 3", "0"), ("calc(-infinity) / 0", "calc(-infinity)"), ("calc(-infinity) / 1", "-2147483648"), ("calc(-infinity) / 2", "calc(-infinity)"),
  ("calc(-infinity) / 3", "0"), ("calc(1 + 2) / 0", "calc(3)"), ("calc(1 + 2) / 1", "3"), ("calc(1 + 2) / 2", "calc(3)"), ("calc(1 + 2) / 3", "3"), ("calc(1 / 0 - 1 / 0) / 0", "calc(NaN)"),
  ("calc(1 / 0 - 1 / 0) / 1", "0"), ("calc(1 / 0 - 1 / 0) / 2", "calc(NaN)"), ("calc(1 / 0 - 1 / 0) / 3", "0"), ("calc(1%) / 0", ""), ("calc(1%) / 1", "auto"), ("calc(1%) / 2", ""),
  ("calc(1%) / 3", "0"), ("calc(1.4999) / 0", "calc(1.4999)"), ("calc(1.4999) / 1", "1"), ("calc(1.4999) / 2", "calc(1.4999)"), ("calc(1.4999) / 3", "1.4999"),
  ("calc(10 / 4) / 0", "calc(2.5)"), ("calc(10 / 4) / 1", "3"), ("calc(10 / 4) / 2", "calc(2.5)"), ("calc(10 / 4) / 3", "2.5"), ("calc(1e30) / 1", "2147483647"),
  ("calc(2.5) / 0", "calc(2.5)"), ("calc(2.5) / 1", "3"), ("calc(2.5) / 2", "calc(2.5)"), ("calc(2.5) / 3", "2.5"), ("calc(NaN) / 0", "calc(NaN)"), ("calc(NaN) / 1", "0"),
  ("calc(NaN) / 2", "calc(NaN)"), ("calc(NaN) / 3", "0"), ("calc(infinity) / 0", "calc(infinity)"), ("calc(infinity) / 1", "2147483647"), ("calc(infinity) / 2", "calc(infinity)"),
  ("calc(min(1, 2)) / 0", "calc(1)"), ("calc(min(1, 2)) / 1", "1"), ("calc(min(1, 2)) / 2", "calc(1)"), ("calc(min(1, 2)) / 3", "1"), ("calc(pi) / 1", "3"), ("max(1, 2.5) / 0", "calc(2.5)"),
  ("max(1, 2.5) / 1", "3"), ("max(1, 2.5) / 2", "calc(2.5)"), ("max(1, 2.5) / 3", "2.5"), ("sign(-3) / 0", "calc(-1)"), ("sign(-3) / 1", "-1"), ("sign(-3) / 2", "calc(-1)"),
  ("sign(-3) / 3", "0")]

def interpolated : List (String × String) := [
  ("aspectRatio: 0 / 1 to 2 / 1 at 0", "0 / 1"), ("aspectRatio: 0 / 1 to 2 / 1 at 0.25", "0 / 1"), ("aspectRatio: 0 / 1 to 2 / 1 at 0.5", "2 / 1"),
  ("aspectRatio: 0 / 1 to 2 / 1 at 1", "2 / 1"), ("aspectRatio: 1 / 2 to 2 / 1 at 0", "0.5 / 1"), ("aspectRatio: 1 / 2 to 2 / 1 at 0.25", "0.707107 / 1"),
  ("aspectRatio: 1 / 2 to 2 / 1 at 0.5", "1 / 1"), ("aspectRatio: 1 / 2 to 2 / 1 at 1", "2 / 1"), ("objectPosition: left 10px top 20% to right bottom at 0", "calc(0% + 10px) 20%"),
  ("objectPosition: left 10px top 20% to right bottom at 0.25", "calc(25% + 7.5px) 40%"), ("objectPosition: left 10px top 20% to right bottom at 0.5", "calc(50% + 5px) 60%"),
  ("objectPosition: left 10px top 20% to right bottom at 1", "100% 100%"), ("textIndent: 0% to 20px at 0", "0%"), ("textIndent: 0% to 20px at 0.25", "calc(0% + 5px)"),
  ("textIndent: 0% to 20px at 0.5", "calc(0% + 10px)"), ("textIndent: 0% to 20px at 1", "calc(0% + 20px)"), ("textIndent: 10px to 20px at 0", "10px"),
  ("textIndent: 10px to 20px at 0.25", "12.5px"), ("textIndent: 10px to 20px at 0.5", "15px"), ("textIndent: 10px to 20px at 1", "20px"), ("textIndent: 10px to 50% at 0", "calc(0% + 10px)"),
  ("textIndent: 10px to 50% at 0.25", "calc(12.5% + 7.5px)"), ("textIndent: 10px to 50% at 0.5", "calc(25% + 5px)"), ("textIndent: 10px to 50% at 1", "50%"),
  ("textIndent: calc(0% + 10px) to 20px at 0", "calc(0% + 10px)"), ("textIndent: calc(0% + 10px) to 20px at 0.25", "calc(0% + 12.5px)"),
  ("textIndent: calc(0% + 10px) to 20px at 0.5", "calc(0% + 15px)"), ("textIndent: calc(0% + 10px) to 20px at 1", "calc(0% + 20px)"),
  ("textIndent: calc(10px + 10%) to 20px at 0", "calc(10% + 10px)"), ("textIndent: calc(10px + 10%) to 20px at 0.25", "calc(7.5% + 12.5px)"),
  ("textIndent: calc(10px + 10%) to 20px at 0.5", "calc(5% + 15px)"), ("textIndent: calc(10px + 10%) to 20px at 1", "calc(0% + 20px)"), ("zIndex: -1 to -4 at 0", "-1"),
  ("zIndex: -1 to -4 at 0.25", "-2"), ("zIndex: -1 to -4 at 0.5", "-2"), ("zIndex: -1 to -4 at 1", "-4"), ("zIndex: 1 to 4 at 0", "1"), ("zIndex: 1 to 4 at 0.25", "2"),
  ("zIndex: 1 to 4 at 0.5", "3"), ("zIndex: 1 to 4 at 1", "4")]

/-- What goes wrong, with what comes out. -/
def wrong : List (String × String) :=
  let differs (question given expected : String) : Option (String × String) := if given == expected then none else some (question, given)
  let quoted (s : String) : String := "\"" ++ s ++ "\""
  let orElse (given initial : String) : String := if given == "\"\"" then quoted initial else given
  grammars.filterMap (fun (g, css, expected) => differs s!"{g}: {css}" (matched g css) expected) ++
  specified.filterMap (fun (css, expected) => differs css (writtenAgain css) (quoted expected)) ++
  computed.filterMap (fun (css, expected) => differs css (orElse (asComputed css) "0px") (quoted expected)) ++
  factors.filterMap (fun (css, expected) => differs css (writtenAgain s!"calc(1px * {css})") (quoted expected)) ++
  numbers.filterMap (fun (question, expected) => match question.splitOn " / " |>.getLast? with
    | some "0" => differs question (writtenAgain (question.dropEnd 4).toString "<integer>") (quoted expected)
    | some "1" => differs question (orElse (asComputed (question.dropEnd 4).toString "<integer>") "auto") (quoted expected)
    | some "2" => differs question (writtenAgain (question.dropEnd 4).toString "<number [0,∞]>") (quoted expected)
    | _ => differs question (orElse (asComputed (question.dropEnd 4).toString "<number [0,∞]>") "0") (quoted expected)) ++
  interpolated.filterMap fun (question, expected) => match question.splitOn ": " with
    | [property, rest] => match rest.splitOn " at " with
      | [values, p] => match values.splitOn " to " with
        | [a, b] =>
          let p : Rat := if p == "0.25" then 1 / 4 else if p == "0.5" then 1 / 2 else if p == "1" then 1 else 0
          let grammar := if property == "zIndex" then "<integer>" else if property == "aspectRatio" then "<ratio>" else if property == "objectPosition" then "<position>" else "<length-percentage>"
          -- A degenerate ratio is not interpolated (§5.7): the steps say so, and what a property does then is for the texts about animations.
          if a == "0 / 1" then none else differs question (betweenTwo a b grammar p) (quoted expected)
        | _ => some (question, "is no question")
      | _ => some (question, "is no question")
    | _ => some (question, "is no question")

/-- spec 022 FR1: what matches a grammar, and what a math function is, by the text and by what the three browsers answer alike. -/
def nothing_is_wrong : Bool := wrong.isEmpty

#guard nothing_is_wrong

end Web.CssValues
