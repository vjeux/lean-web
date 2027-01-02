import Run.ClicksTest

/-!
# Programs that give markup to the parser

What `innerHTML` makes of a text (HTML §13.2). Each test is a program and what it notes, and all three browsers note the same (Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, Jan 1 2027). The suite `idl` asks
the compiled program for each by its name (`held/<name>`), for there is no `#guard`.
-/

namespace Run.ParserTest

open Ecma Run.Interfaces Run.TimersTest

/-- spec 020 FR1, spec 002 FR7 (HTML §13.2.5.33): of attributes of a tag with the same name only the first one stays, whatever ends the name of the second one, and whatever case its letters have. -/
def an_attribute_comes_once (R : Ready) : Bool := notes R "
  for (const text of ['<a b=1 c=2 b=3>x', '<a b b=1>x', '<a b=1 B=2>x', '<a b=1/b>x', '<a b =1 b = 2 c>x', '<a b=1 b=\\'2\\'/>x', '<a b b>x', '<a c b/b d>x']) {
    const e = document.createElement('div'); e.innerHTML = text; note([...e.firstChild.attributes].map((a) => a.name + '=' + a.value).join(' ')); }"
  "b=1 c=2, b=, b=1, b=1/b, b=1 c=, b=1, b=, c= b= d="

/-- The tests, by the names by which the program is asked for them. -/
def all : List (String × (Ready → Bool)) := [("an_attribute_comes_once", an_attribute_comes_once)]

end Run.ParserTest
