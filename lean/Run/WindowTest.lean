import Run.HandlersTest

/-!
# Programs about the window

What a program finds under the names that a `Window` has for itself and for the windows around it (HTML §7.2.2). Each test is a program and what it notes, and all three browsers note the same (Chromium 159.0.8154.112,
Firefox 162.0.2 and Playwright's build 2413 of WebKit, Jan 1 2027). What they do otherwise is in `docs/disagreements.md`. The suite `idl` asks the compiled program for each by its name (`held/<name>`), for there is
no `#guard`.
-/

namespace Run.WindowTest

open Ecma Run.Interfaces Run.HandlersTest

/-- spec 020 FR1 (HTML §7.2.2): `window`, `self` and `frames` are the window, and so are `parent` and `top` of one that is in no frame. A program can't change `window`, `document` and `top`, strict code gets a *TypeError* for
it, and the names with [`Replaceable`] become properties of its own. The getters are the window's also without a receiver, and nobody else's. -/
def a_window_has_itself (R : Ready) : Bool := notes R "
  note(window === globalThis, self === window, frames === window, window.window === window, document.defaultView === window, top === window, parent === window, length, closed, frameElement, opener);
  for (const name of ['window', 'self', 'frames', 'document', 'parent', 'top', 'length', 'closed', 'opener', 'frameElement', 'name']) {
    const d = Object.getOwnPropertyDescriptor(window, name); note(name, typeof d.get, typeof d.set, d.enumerable, d.configurable); }
  const get = (name) => Object.getOwnPropertyDescriptor(window, name).get; note(get('window').name, get('window').length, get('window').call(undefined) === window, get('self').call(null) === window);
  for (const other of [{}, 5, document, Object.create(window)]) { try { note(get('window').call(other) === window); } catch (e) { note(e.name); } }
  (function () { 'use strict'; for (const set of [() => { window = 5; }, () => { document = 5; }, () => { top = 5; }, () => { closed = 5; }]) { try { set(); note('fine'); } catch (e) { note(e.name); } } })();
  const V = newRealm(), own = get.call(V, 'self'); V.self = 5; V.frames = 6; V.parent = 7; V.length = 8; note(V.self, V.frames, V.parent, V.length, V.window === V, JSON.stringify(Object.getOwnPropertyDescriptor(V, 'self')));
  note(document.implementation.createHTMLDocument('').defaultView, new Document().defaultView);"
  ("true true true true true true true 0 false null null, window function undefined true false, self function function true true, frames function function true true, document function undefined true false, " ++
    "parent function function true true, top function undefined true false, length function function true true, closed function undefined true true, opener function function true true, " ++
    "frameElement function undefined true true, name function function true true, get window 0 true true, TypeError, TypeError, TypeError, TypeError, TypeError, TypeError, TypeError, TypeError, " ++
    "5 6 7 8 true {\"value\":5,\"writable\":true,\"enumerable\":true,\"configurable\":true}, null null")

/-- spec 020 FR1 (HTML §7.2.2.1, §7.2.2.4, §7.2.2.5): `name` and `status` are Strings that a program sets, and `opener` becomes a property of the window's own when it is set to a value. Listeners of the window are added and
called without a receiver. -/
def what_a_program_sets_of_a_window (R : Ready) : Bool := notes R "
  note(JSON.stringify(name), JSON.stringify(status)); window.name = 5; status = null; note(typeof window.name, window.name, JSON.stringify(status)); window.name = '';
  opener = 5; note(opener, JSON.stringify(Object.getOwnPropertyDescriptor(window, 'opener')));
  window.fresh = 1; note(fresh, 'fresh' in window, delete window.fresh, typeof fresh);
  window.addEventListener('x', (e) => note(e.type, e.target === window, e.currentTarget === window)); self.dispatchEvent(new Event('x'));
  addEventListener('y', function () { note(this === window); }, { once: true }); dispatchEvent(new Event('y')); dispatchEvent(new Event('y'));"
  "\"\" \"\", string 5 \"null\", 5 {\"value\":5,\"writable\":true,\"enumerable\":true,\"configurable\":true}, 1 true true undefined, x true true, true"

def all : List (String × (Ready → Bool)) := [("a_window_has_itself", a_window_has_itself), ("what_a_program_sets_of_a_window", what_a_program_sets_of_a_window)]

end Run.WindowTest
