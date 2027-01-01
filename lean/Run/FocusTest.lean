import Run.ClicksTest

/-!
# Programs with the focus, and with what can be edited

`document.activeElement` (HTML §6.6.6), `contentEditable` and `isContentEditable` (HTML §6.8.1). Each test is a program and what it notes until nothing waits any more, and all three browsers note the same (Chromium 159.0.8154.112, Firefox
162.0.2 and Playwright's build 2413 of WebKit, Jan 1 2027) but where a comment says otherwise. What they do otherwise is in `docs/disagreements.md`. The suite `idl` asks the compiled program for each by its name (`held/<name>`), for there is
no `#guard`.
-/

namespace Run.FocusTest

open Ecma Run.Interfaces Run.TimersTest

/-- spec 020 FR1, spec 002 FR7 (HTML §6.6.6, corrected in docs/spec-issues/active-element-without-a-body.md): while nothing has the focus, the active element is the body, or a `frameset` in its place, and *null* in a document of HTML
without one. A shadow root has none of its own. React asks for it before each commit. -/
def the_body_is_active_at_first (R : Ready) : Bool := notes R "
  const show = (e) => e && e.localName, D = document.implementation.createHTMLDocument(''), b = D.body, get = (C) => Object.getOwnPropertyDescriptor(C.prototype, 'activeElement');
  note(show(D.activeElement), D.activeElement === b); b.remove(); note(show(D.activeElement)); const f = D.documentElement.appendChild(D.createElement('frameset')); note(show(D.activeElement)); D.documentElement.append(b); note(show(D.activeElement));
  f.remove(); note(show(D.activeElement)); b.append(D.createElement('input')); note(show(D.activeElement)); D.documentElement.remove(); note(show(D.activeElement)); D.append(D.createElement('p')); note(show(D.activeElement));
  const h = document.createElement('div'), s = h.attachShadow({ mode: 'open' }); s.append(document.createElement('body')); note(s.activeElement); D.body?.append(h); note(s.activeElement);
  note(typeof get(Document).get, get(Document).set, typeof get(ShadowRoot).get); try { get(Document).get.call(h); } catch (e) { note(e.name); }"
  "body true, null, frameset, frameset, body, body, null, null, null, null, function undefined function, TypeError"

/-- spec 020 FR1 (HTML §6.8.1): `contentEditable` gives the state of the attribute, whatever its letters are, and takes the four words alone. An element can be edited when it or one around it says so, up to one that says otherwise. -/
def what_can_be_edited (R : Ready) : Bool := notes R "
  const e = document.createElement('p'); note(e.contentEditable, e.isContentEditable);
  for (const v of ['', 'TRUE', 'False', 'PlainText-Only', 'inherit', 'x', ' true']) { e.setAttribute('contenteditable', v); note('[' + v + ']', e.contentEditable, e.isContentEditable); }
  for (const v of ['true', 'FALSE', 'plaintext-ONLY', 'Inherit', true, '', 'x', null, 1]) { e.setAttribute('contenteditable', 'false'); try { e.contentEditable = v; note(v, e.getAttribute('contenteditable')); } catch (x) { note(v, x.constructor.name, x.name, e.getAttribute('contenteditable')); } }
  const d = document.createElement('div'), all = () => [...d.querySelectorAll('*')].map((e) => e.localName + ':' + e.isContentEditable).join(' ');
  d.innerHTML = '<p contenteditable><b><i></i><input><svg><g></g></svg></b><u contenteditable=false><s></s><q contenteditable></q></u></p><p contenteditable=plaintext-only><b></b></p><p></p>'; note(all());
  d.contentEditable = 'true'; note(d.lastChild.isContentEditable); const s = d.attachShadow({ mode: 'open' }); s.append(document.createElement('p')); note(s.firstChild.isContentEditable, d.firstChild.isContentEditable);"
  ("inherit false, [] true true, [TRUE] true true, [False] false false, [PlainText-Only] plaintext-only true, [inherit] inherit false, [x] inherit false, [ true] inherit false, true true, FALSE false, plaintext-ONLY plaintext-only, " ++
    "Inherit null, true true,  DOMException SyntaxError false, x DOMException SyntaxError false, null DOMException SyntaxError false, 1 DOMException SyntaxError false, " ++
    "p:true b:true i:true input:true svg:undefined g:undefined u:false s:false q:true p:true b:true p:false, true, false true")

/-- The tests, by the names by which the program is asked for them. -/
def all : List (String × (Ready → Bool)) := [("the_body_is_active_at_first", the_body_is_active_at_first), ("what_can_be_edited", what_can_be_edited)]

end Run.FocusTest
