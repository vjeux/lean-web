import Run.ClicksTest

/-!
# Programs with the focus, and with what can be edited

`document.activeElement`, `hasFocus()`, `focus()` and `blur()` (HTML §6.6), `contentEditable` and `isContentEditable` (HTML §6.8.1). Each test is a program and what it notes until nothing waits any more, and all three browsers note the same
(Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, Jan 1 and 2 2027; Firefox in its test mode, for without the focus of the system it fires no event). What they do otherwise is in `docs/disagreements.md`. The
suite `idl` asks the compiled program for each by its name (`held/<name>`), for there is no `#guard`.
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

/-- The start of a program about the focus: `made(html)` puts a tree into the page, `name(x)` shows a node, and `hear(...targets)` notes each event of the focus at these, with the related target and the active element while it is fired. -/
def tools : String := "
  const page = document.documentElement ?? document.appendChild(document.createElement('html')), body = document.body ?? page.appendChild(document.createElement('body'));
  const made = (html) => { const d = document.createElement('div'); d.innerHTML = html; body.append(d); return d; }, name = (e) => e === null ? 'null' : e === undefined ? '-' : e === window ? 'window' : e.id || e.localName;
  const active = () => name(document.activeElement), types = ['focus', 'blur', 'focusin', 'focusout'];
  const hear = (...targets) => { for (const t of targets) for (const n of types) t.addEventListener(n, (e) => { if (e.target === t) note(e.type + ' ' + name(t) + ' ' + name(e.relatedTarget) + ' ' + active()); }); };"

/-- spec 020 FR1, spec 002 FR7 (HTML §6.6.4, UI Events §3.3, corrected in docs/spec-issues/focusin-and-focusout.md): `blur`, `focusout`, `focus` and `focusin` come in this order, each with the other element as its related target, while the old
one has lost the focus already and the new one has it. They are trusted, go through the page but don't bubble unless they end in `in` or `out`, and nobody can cancel them. -/
def the_events_of_the_focus (R : Ready) : Bool := notes R (tools ++ "
  const d = made('<input id=a><button id=b>x</button>'), [a, b] = d.children; hear(a, b); a.focus(); b.focus(); b.focus(); note('again'); b.blur(); b.blur(); a.blur(); note(active(), document.hasFocus());
  const w = made('<p><input id=c></p>'), c = w.querySelector('input'); for (const t of types) { w.addEventListener(t, (e) => note(e.type, e.eventPhase, e.constructor.name, e.isTrusted, e.bubbles, e.cancelable, e.composed, e.view === window, e.detail)); }
  w.addEventListener('focus', (e) => note('on its way', e.eventPhase), true); c.focus(); c.blur();")
  ("focus a null a, focusin a null a, blur a b body, focusout a b body, focus b a b, focusin b a b, again, blur b null body, focusout b null body, body true, " ++
    "on its way 1, focusin 3 FocusEvent true true false true true 0, focusout 3 FocusEvent true true false true true 0")

/-- spec 020 FR1, spec 002 FR7 (HTML §6.6.4, corrected in docs/spec-issues/listeners-that-move-the-focus.md): what a listener does with the focus counts. When one of `blur` gives it to another element, that one keeps it; when it takes the
new one away, nothing has it; and `focusin` isn't fired where a listener of `focus` has moved it on. -/
def listeners_that_move_the_focus (R : Ready) : Bool := notes R (tools ++ "
  const d = made('<input id=a><input id=b><input id=c>'), [a, b, c] = d.children, once = { once: true }, off = (...all) => all.join(); hear(a, b, c);
  a.focus(); a.addEventListener('blur', () => c.focus(), once); a.blur(); note('1', active());
  c.addEventListener('blur', () => b.remove(), once); b.focus(); note('2', active()); d.append(b);
  a.addEventListener('focus', () => b.focus(), once); a.focus(); note('3', active());
  b.addEventListener('blur', () => { b.remove(); }, once); a.focus(); note('4', active());")
  ("focus a null a, focusin a null a, blur a null body, focus c null c, focusin c null c, focusout a null c, 1 c, blur c b body, focusout c b body, 2 body, " ++
    "focus a null a, blur a b body, focusout a b body, focus b a b, focusin b a b, 3 b, blur b a body, focusout b a body, focus a b a, focusin a b a, 4 a")

/-- spec 020 FR1, spec 002 FR7 (HTML §6.6.2, §6.6.3, corrected in docs/spec-issues/elements-that-can-have-the-focus.md): what can have the focus. -/
def what_can_have_the_focus (R : Ready) : Bool := notes R (tools ++ "
  const d = made('<a id=a>x</a><a id=b href=#>x</a><button id=c disabled>x</button><input id=e type=hidden><p id=f>x</p><p id=g tabindex=-1>x</p><p id=h tabindex=x>x</p><p id=i contenteditable>x</p><p id=j tabindex=0 inert>x</p>' +
    '<button id=k style=\"visibility: hidden\">x</button><button id=l style=\"display: contents\">x</button><p style=\"display: none\"><button id=m>x</button></p><details><summary id=n>x</summary><button id=o>x</button></details>');
  note([...d.querySelectorAll('[id]')].map((e) => { document.activeElement.blur(); e.focus(); return e.id + (document.activeElement === e ? 1 : 0); }).join(' ')); document.activeElement.blur();
  const o = document.createElement('input'); o.focus(); note(active(), ['a', 'button', 'p', 'iframe', 'label', 'summary'].map((n) => document.createElement(n).tabIndex).join(' '));")
  "a0 b1 c0 e0 f0 g1 h0 i1 j0 k0 l0 m0 n1 o0, body 0 0 -1 0 -1 -1"

/-- spec 020 FR1, spec 002 FR7 (HTML §6.6.4, §6.6.6, corrected in docs/spec-issues/blur-of-what-can-not-have-the-focus.md, focus-of-a-label.md and focus-of-a-window-that-has-it.md): `blur()` works at an element that can't have the focus any
more; a label gives it to its control; `window.focus()` leaves it where it is, and `blur()` of a window does nothing. -/
def blur_works_at_whatever_has_the_focus (R : Ready) : Bool := notes R (tools ++ "
  const d = made('<input id=a><label id=l>x<input id=b></label>'), [a, l] = d.children;
  a.focus(); a.disabled = true; note(active()); a.blur(); note(active()); a.disabled = false; a.focus(); d.inert = true; a.blur(); note(active()); d.inert = false;
  l.focus(); note(active()); l.blur(); note(active()); window.focus(); note(active()); window.blur(); note(active()); document.body.blur(); note(active());")
  "a, body, body, b, b, b, b, b"

/-- spec 020 FR1, spec 002 FR7 (HTML §15.3.1, §15.3.3, §15.5.5, CSS Display 4 B, CSS Containment 2 §4): what is hidden can't have the focus, whoever hides it: an element with no box, one that is invisible, what a closed `details` leaves out, and
the children of an element that shows none. -/
def what_is_hidden_has_no_focus (R : Ready) : Bool := notes R (tools ++ "
  const each = (html) => { const d = made(html), out = [...d.querySelectorAll('[id]')].map((e) => { document.activeElement.blur(); e.focus(); return e.id + (document.activeElement === e ? 1 : 0); }); document.activeElement.blur(); d.remove(); note(out.join(' ')); }, b = (id) => '<button id=' + id + '>x</button>';
  each('<p hidden=until-found id=a tabindex=0>' + b('b') + '</p><p hidden=UNTIL-FOUND>' + b('c') + '</p><p hidden=until-found style=\"content-visibility:visible\">' + b('d') + '</p><p hidden=x>' + b('e') + '</p><button hidden id=f>x</button><button hidden style=\"display:block\" id=g>x</button><button hidden=until-found id=h>x</button>');
  each('<details><summary id=a>x</summary><summary id=b tabindex=0>x</summary>' + b('c') + '</details><details open>' + b('e') + '<summary id=f>x</summary></details><details style=\"content-visibility:visible\"><summary>x</summary>' + b('g') + '</details>');
  each('<dialog id=a tabindex=0>' + b('b') + '</dialog><dialog style=\"display:block\" id=i tabindex=0>' + b('j') + '</dialog>');
  each(['inherit', 'initial', 'unset', 'revert', 'revert-layer', 'none', 'NONE', 'contents', 'none;display:block', 'none!important;display:block', 'nonsense', 'none;display:nonsense', 'inline none'].map((v, i) => '<p style=\"display:' + v + '\" hidden>' + b('n' + i) + '</p>').join('') + '<p style=\"display:none\"><b style=\"display:inherit\">' + b('z') + '</b></p>');
  each('<div style=\"visibility:hidden\">' + ['inherit', 'initial', 'unset', 'revert', 'revert-layer', 'visible', 'hidden', 'collapse', 'HIDDEN', 'hidden;visibility:x'].map((v, i) => '<p style=\"visibility:' + v + '\">' + b('v' + i) + '</p>').join('') + '</div>');
  each('<select><option id=a tabindex=0>x<optgroup id=b tabindex=0><option id=c tabindex=0>y</optgroup></select><select multiple><option id=d tabindex=0>x<optgroup id=e tabindex=0><option id=f tabindex=0>y</optgroup></select><select size=4><option id=g tabindex=0>x</select><datalist><option id=h tabindex=0>x</datalist>');
  each('<input type=hidden id=a tabindex=0 style=\"display:block!important\"><p style=\"all:initial\" hidden>' + b('b') + '</p><p style=\"visibility:hidden\"><b style=\"all:initial\">' + b('c') + '</b><b style=\"all:unset\">' + b('d') + '</b></p>');")
  ("a1 b0 c0 d1 e0 f0 g1 h1, a1 b0 c0 e1 f1 g0, a0 b0 i1 j1, n01 n11 n21 n31 n40 n50 n60 n71 n81 n90 n100 n110 n120 z0, v00 v11 v20 v30 v40 v51 v60 v70 v80 v90, " ++
    "a0 b0 c0 d1 e1 f1 g1 h0, a0 b1 c1 d0")

/-- spec 020 FR1, spec 002 FR7 (HTML §6.6.4, §6.6.6, DOM §2.9): the focus in a shadow tree. The document sees the host and the shadow root the element, a change within the tree isn't heard outside, and a tree that delegates the focus gives it to
what has `autofocus`, and keeps it where it is. -/
def the_focus_in_a_shadow_tree (R : Ready) : Bool := notes R (tools ++ "
  const d = made('<p id=h></p><input id=a><p id=k></p>'), [h, a, k] = d.children, s = h.attachShadow({ mode: 'open' }), t = k.attachShadow({ mode: 'open', delegatesFocus: true });
  s.innerHTML = '<input id=i><input id=j>'; t.innerHTML = '<label>x</label><input id=x><input id=y autofocus>'; hear(h); const both = () => note(active(), name(s.activeElement), h.matches(':focus'), h.matches(':focus-within'), d.matches(':focus-within'));
  s.firstChild.focus(); both(); s.lastChild.focus(); both(); a.focus(); both(); h.focus(); note(active());
  k.focus(); note(active(), name(t.activeElement), k.matches(':focus')); t.querySelector('#x').focus(); k.focus(); note(name(t.activeElement)); k.blur(); note(active(), t.activeElement);")
  ("focus h null h, focusin h null h, h i true true true, h j true true true, blur h a body, focusout h a body, a null false false true, a, k y true, x, body null")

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

/-- spec 020 FR1, spec 002 FR7 (HTML §6.6.2, §6.6.6, corrected in docs/spec-issues/active-element-of-an-image-map.md): an `area` has the focus itself, and its image hasn't. -/
def the_focus_of_an_image_map (R : Ready) : Bool := notes R (tools ++ "
  const d = made('<map name=m><area id=r href=# coords=\"0,0,9,9\"></map><img id=g usemap=#m alt=x width=9 height=9 src=\"data:image/gif;base64,R0lGODlhAQABAAAAACwAAAAAAQABAAA=\">'), [r, g] = d.querySelectorAll('[id]');
  hear(r, g); r.focus(); note(r.matches(':focus'), g.matches(':focus')); r.focus(); r.blur(); note(active()); g.focus(); note(active()); document.body.append(d.firstChild); d.remove(); r.focus(); note(active());")
  "focus r null r, focusin r null r, true false, blur r null body, focusout r null body, body, body, body"

/-- The tests, by the names by which the program is asked for them. -/
def all : List (String × (Ready → Bool)) := [("the_body_is_active_at_first", the_body_is_active_at_first), ("the_events_of_the_focus", the_events_of_the_focus), ("listeners_that_move_the_focus", listeners_that_move_the_focus),
  ("what_can_have_the_focus", what_can_have_the_focus), ("blur_works_at_whatever_has_the_focus", blur_works_at_whatever_has_the_focus), ("the_focus_in_a_shadow_tree", the_focus_in_a_shadow_tree),
  ("the_focus_of_an_image_map", the_focus_of_an_image_map), ("what_can_be_edited", what_can_be_edited),
  ("what_is_hidden_has_no_focus", what_is_hidden_has_no_focus)]

end Run.FocusTest
