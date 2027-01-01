import Run.Interfaces

/-!
# Programs with event handlers

What `onclick` and the others do by the steps of HTML §8.1.8.1, set by a program and by a content attribute. Each test is a program and what it notes, and all three browsers note the same (Chromium 159.0.8154.112,
Firefox 162.0.2 and Playwright's build 2413 of WebKit, Jan 1 2027) but where a comment says otherwise. What they do otherwise is in `docs/disagreements.md`. The suite `idl` asks the compiled program for each test by its
name (`held/<name>`), for there is no `#guard`.
-/

namespace Run.HandlersTest

open Ecma Run.Interfaces

/-- What a script has in the list `log` when it has run, in a new window whose document has a `body`. -/
def noted (R : Ready) (source : String) : Except String String := do
  let r ← (Live.new R "Window").mapError (·.why)
  let (_, _, r) ← (r.run R ("const log = [], note = (...all) => log.push(all.map(String).join(' ')), make = (name) => document.createElement(name ?? 'div'), svg = (name) => document.createElementNS('http://www.w3.org/2000/svg', name);
    const fire = (target, type, init) => { const e = new Event(type, init); return target.dispatchEvent(e) + ' ' + e.defaultPrevented; };
    const html = document.appendChild(make('html')); html.append(make('head'), make('body'));" ++ source)).mapError (·.why)
  match ← (r.run R "log.join(', ')").mapError (·.why) with
  | (_, .str s, _) => return Host.Test.textOf s
  | _ => throw "no String"

def notes (R : Ready) (source expected : String) : Bool := match noted R source with
  | .ok given => given == expected
  | .error _ => false

/-- spec 020 FR1, spec 002 FR7 (HTML §8.1.8.1): a handler runs where its listener was added first, also after another value, and behind the others when it was *null* in between. It has the element for *this* and the event as
its one argument, and *false* cancels an event that can be canceled. An object that is no function is kept and does nothing, and what is no object is *null* ([the correction](function-of-a-handler.md)). -/
def handlers_run_in_their_turn (R : Ready) : Bool := notes R "
  const d = make(); d.addEventListener('click', () => note(1)); d.onclick = () => note('x'); d.addEventListener('click', () => note(3)); d.onclick = () => note(2);
  fire(d, 'click'); d.onclick = null; d.onclick = () => note(4); fire(d, 'click');
  const a = make(); a.onclick = function (e) { note(this === a, e.type, arguments.length, e.currentTarget === a); return false; }; note(fire(a, 'click', { cancelable: true }), fire(a, 'click'));
  a.onclick = () => 0; note(fire(a, 'click', { cancelable: true }));
  const b = make(); for (const x of [5, 'a', undefined, Symbol(), null, {}, { handleEvent() { note('called'); } }]) { b.onclick = x; note(b.onclick === x, b.onclick === null, fire(b, 'click')); }
  const c = make(); c.onclick = () => { note('first'); c.onclick = () => note('second'); }; fire(c, 'click'); fire(c, 'click');
  const e = make(); e.addEventListener('click', () => { e.onclick = null; }); e.onclick = () => note('no'); fire(e, 'click');
  const g = make(); g.onclick = () => note('no'); fire(g.cloneNode(), 'click');"
  ("1, 2, 3, 1, 3, 4, true click 1 true, true click 1 true, false true true false, true false, false true true false, false true true false, false true true false, false true true false, true true true false, " ++
    "true false true false, true false true false, first, second")

/-- spec 020 FR1, spec 002 FR7 (HTML §8.1.8.1): the text of a content attribute is a function when somebody asks for it: a constructor with the attribute's name, which has the event as `event`, in SVG as `evt` (SVG 2 §15.8), and the
properties of the element, its form and the document around it, the nearest first. One that is no function body, by itself or with its parameters, is *null*. -/
def texts_are_functions (R : Ready) : Bool := notes R "
  const d = make(); d.setAttribute('onclick', 'return this.x = [this.tagName, event.type, arguments.length].join()'); const f = d.onclick;
  note(f === d.onclick, f.name, f.length, JSON.stringify(f.toString()), Object.getPrototypeOf(f) === Function.prototype, typeof f.prototype, typeof new f(new Event('a'))); fire(d, 'click'); note(d.x);
  for (const text of ['a b c', '} , function () {', 'let event = 1', 'import.meta', 'await 1', 'return super.x', '/*', 'var event; this.x = typeof event', 'this.x = 1 //', '<!-- x']) { d.setAttribute('onclick', text); note(d.onclick && d.onclick.name); }
  d.setAttribute('onclick', 'this.x = 2'); d.removeAttribute('onclick'); note(d.onclick); d.setAttribute('onclick', 'this.x = 3'); d.onclick = () => note('own'); note(d.getAttribute('onclick')); fire(d, 'click');
  d.setAttribute('onclick', 'this.x = (function () { return this === globalThis; })()'); fire(d, 'click'); note(d.x); d.setAttribute('onclick', '\"use strict\"; this.x = (function () { return this; })()'); fire(d, 'click'); note(d.x);
  const form = make('form'), input = make('input'); form.append(input); form.z1 = 'form'; input.z1 = 'input'; form.z2 = 'form'; document.z2 = 'document'; document.z3 = 'document'; globalThis.z3 = 'window'; globalThis.z4 = 'window';
  input.setAttribute('onclick', 'this.out = [z1, z2, z3, z4, typeof append].join()'); fire(input, 'click'); note(input.out);
  const g = svg('g'); g.setAttribute('onclick', 'this.x = typeof evt'); fire(g, 'click'); note(g.x, JSON.stringify(String(g.onclick)));
  const other = document.createElementNS('a:b', 'c'); other.setAttribute('onclick', 'this.x = 1'); fire(other, 'click'); d.setAttributeNS('a:b', 'onclick', 'this.x = 5'); fire(d, 'click'); note(other.x, d.x);
  const copy = make(); copy.setAttribute('onclick', 'this.x = 1'); const c = copy.cloneNode(); fire(c, 'click'); note(c.x);"
  ("true onclick 1 \"function onclick(event) {\\nreturn this.x = [this.tagName, event.type, arguments.length].join()\\n}\" true object object, DIV,click,1, null, null, null, null, null, null, null, onclick, onclick, onclick, null, " ++
    "this.x = 3, own, true, undefined, input,form,document,window,undefined, object \"function onclick(evt) {\\nthis.x = typeof evt\\n}\", undefined undefined, 1")

/-- spec 020 FR1, spec 002 FR7 (HTML §8.1.8.1, §8.1.8.2): a `body` and a `frameset` have handlers of their window, and those of a document without one have none. The types of events are those of the tables. What a handler gives for
`beforeunload` is a String or *null*, and for `error` at a window it has five arguments and *true* cancels, if the event is an `ErrorEvent`. An event that can't be canceled isn't ([the correction](canceled-flag-by-a-handler.md)).
WebKit makes a function with one argument of the text of `onerror`. -/
def handlers_of_a_window (R : Ready) : Bool := notes R "
  const f = () => 1, body = document.body; body.onblur = f; note(globalThis.onblur === f, body.onblur === f); body.onclick = f; note(globalThis.onclick === f); globalThis.onhashchange = f; note(body.onhashchange === f);
  const second = make('body'); note(second.onblur === f); second.onblur = null; note(globalThis.onblur); globalThis.onhashchange = null;
  body.setAttribute('onerror', 'return 1'); note(JSON.stringify(String(onerror)), onerror.length, body.onerror === onerror); body.removeAttribute('onerror'); const frames = make('frameset'); frames.setAttribute('onmessage', '1'); note(typeof onmessage);
  const inert = document.implementation.createHTMLDocument(''); inert.body.onblur = f; note(inert.body.onblur); inert.body.onclick = f; note(typeof inert.body.onclick);
  onerror = (...all) => { note(all.length, all[0], all[4] && all[4].name); return true; }; const init = { message: 'm', filename: 'f', lineno: 1, colno: 2, error: new RangeError(), cancelable: true };
  const e = new ErrorEvent('error', init); dispatchEvent(e); note(e.defaultPrevented); note(fire(globalThis, 'error', { cancelable: true })); const open = new ErrorEvent('error', { ...init, cancelable: false }); note(dispatchEvent(open)); onerror = null;
  const unload = (text, can) => { body.setAttribute('onbeforeunload', text); const e = document.createEvent('BeforeUnloadEvent'); e.initEvent('beforeunload', false, can); dispatchEvent(e); note(e.defaultPrevented, JSON.stringify(e.returnValue)); };
  unload('return 5', true); unload('void 0', true); unload('return null', true); unload('return false', true); unload('return \"\"', true); unload('return 5', false); note(fire(globalThis, 'beforeunload', { cancelable: true }));
  const d = make(); d.onwebkitanimationend = () => note('end'); fire(d, 'webkitAnimationEnd'); fire(d, 'webkitanimationend'); const a = svg('animate'); a.onbegin = () => note('begin'); fire(a, 'beginEvent'); fire(a, 'begin');
  const s = new AbortController().signal; s.onabort = () => note('abort'); fire(s, 'abort'); note('onhashchange' in d, 'onblur' in svg('svg'), 'onclick' in document.createElementNS('http://www.w3.org/1998/Math/MathML', 'mi'));"
  ("true true, false, true, true, null, \"function onerror(event, source, lineno, colno, error) {\\nreturn 1\\n}\" 5 true, function, null, function, 5 m RangeError, true, 1 [object Event] undefined, true false, 5 m RangeError, true, " ++
    "true \"5\", false \"\", false \"\", true \"false\", true \"\", false \"5\", true false, end, begin, abort, false true true")

def all : List (String × (Ready → Bool)) := [
    ("handlers_run_in_their_turn", handlers_run_in_their_turn), ("texts_are_functions", texts_are_functions), ("handlers_of_a_window", handlers_of_a_window)]

end Run.HandlersTest
