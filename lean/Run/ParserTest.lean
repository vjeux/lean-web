import Run.ClicksTest
import Run.StreamsTest

/-!
# Programs that give markup to the parser

What `innerHTML` makes of a text (HTML §13.2). Each test is a program and what it notes, and all three browsers note the same (Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, Jan 1 2027). The suite `idl` asks
the compiled program for each by its name (`held/<name>`), for there is no `#guard`.
-/

namespace Run.ParserTest

open Ecma Run.Interfaces Run.TimersTest
open Run.StreamsTest (notesInTheEnd)

/-- spec 020 FR1, spec 002 FR7 (HTML §13.2.5.33): of attributes of a tag with the same name only the first one stays, whatever ends the name of the second one, and whatever case its letters have. -/
def an_attribute_comes_once (R : Ready) : Bool := notes R "
  for (const text of ['<a b=1 c=2 b=3>x', '<a b b=1>x', '<a b=1 B=2>x', '<a b=1/b>x', '<a b =1 b = 2 c>x', '<a b=1 b=\\'2\\'/>x', '<a b b>x', '<a c b/b d>x']) {
    const e = document.createElement('div'); e.innerHTML = text; note([...e.firstChild.attributes].map((a) => a.name + '=' + a.value).join(' ')); }"
  "b=1 c=2, b=, b=1, b=1/b, b=1 c=, b=1, b=, c= b= d="

/-- spec 020 FR18, spec 002 FR7 (HTML §4.2.6): the block of a `style` element is updated once when its element becomes connected, also where a parser makes it, when it gets other children, and when its `type` changes
(docs/spec-issues/elements-before-they-are-on-the-stack.md, docs/spec-issues/type-of-a-style-block.md), and each time its `load` event comes in a task of its own. -/
def a_style_block_is_updated_when_its_element_is_connected (R : Ready) : Bool := notesInTheEnd R "
  const heard = (name, s) => { s.onload = () => note(name); return s; }, make = (name) => { const s = heard(name, document.createElement('style')); s.textContent = 'a { }'; return s; };
  const one = make('filled'); note('in no document'); document.body.append(one);
  const d = document.body.appendChild(document.createElement('div')); d.innerHTML = '<style>a { }</style>'; heard('of innerHTML', d.firstChild);
  const less = make('less'); less.type = 'text/less'; document.body.append(less);
  setTimeout(() => { note('later'); one.remove(); document.body.append(one); setTimeout(() => { note('a type'); one.type = 'text/css'; setTimeout(() => { note('a text'); one.firstChild.data = 'b { }'; }); }); });"
  "in no document, filled, of innerHTML, later, filled, a type, filled, a text, filled"

/-- spec 020 FR18, spec 002 FR7 (HTML §4.10.6, §4.15): a disabled `select` disables the `optgroup` and the `option` elements whose nearest ancestor `select` it is, which one in a `datalist` or in two `optgroup` elements
has none of; and the `button` that is the first element in a `select` is inert, so that it does not take the focus. -/
def a_select_disables_what_is_its_own (R : Ready) : Bool := notesInTheEnd R "
  const el = (name, ...all) => { const e = document.createElement(name); e.append(...all); return e; }, own = el('optgroup'), inList = el('optgroup'), inTwo = el('option');
  const s = el('select', own, el('datalist', inList), el('optgroup', el('optgroup', inTwo))); s.disabled = true; document.body.append(s);
  note([own, inList, inTwo].map((e) => e.matches(':disabled')).join(' '));
  const first = el('button', 'a'), alone = el('button', 'b'); document.body.append(el('select', 'a text', first), alone);
  note([first, alone].map((e) => { e.focus(); return document.activeElement === e; }).join(' '));"
  "true false false, false true"

/-- The tests, by the names by which the program is asked for them. -/
def all : List (String × (Ready → Bool)) :=
  [("an_attribute_comes_once", an_attribute_comes_once), ("a_style_block_is_updated_when_its_element_is_connected", a_style_block_is_updated_when_its_element_is_connected),
    ("a_select_disables_what_is_its_own", a_select_disables_what_is_its_own)]

end Run.ParserTest
