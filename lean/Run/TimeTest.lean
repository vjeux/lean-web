import Run.ClicksTest

/-!
# Programs with the time of a page

`performance` (High Resolution Time §7 to §10), and the times of events (DOM §2.2) beside it. Each test is a program and what it notes until nothing waits any more, and all three browsers note the same (Chromium 159.0.8154.112, Firefox 162.0.2
and Playwright's build 2413 of WebKit, Jan 2 2027). How fine their clocks are is in `docs/open-points.md`. The suite `idl` asks the compiled program for each by its name (`held/<name>`), for there is no `#guard`.
-/

namespace Run.TimeTest

open Ecma Run.Interfaces Run.TimersTest

/-- spec 020 FR1, spec 014 FR14 (High Resolution Time §7, §9): `performance` is one object for each window, which a page can replace. `now()` counts from the time origin, never goes back, and is a Number of milliseconds; `timeOrigin` stays, and
both together are the time of the wall clock. -/
def performance_has_the_time_of_its_page (R : Ready) : Bool := notes R "
  const p = performance, d = Object.getOwnPropertyDescriptor(globalThis, 'performance'), a = p.now(), b = p.now(); note(Object.prototype.toString.call(p), p instanceof Performance, p instanceof EventTarget, p === performance, d.enumerable, typeof d.get);
  note(typeof a, a >= 0, b >= a, p.timeOrigin === p.timeOrigin, Math.abs(p.timeOrigin + p.now() - Date.now()) < 100); const j = p.toJSON(); note(Object.getPrototypeOf(j) === Object.prototype, j.timeOrigin === p.timeOrigin, 'now' in j);
  for (const f of [() => new Performance(), () => Performance.prototype.now.call({}), () => Object.getOwnPropertyDescriptor(Performance.prototype, 'timeOrigin').get.call(globalThis)]) { try { note(f()); } catch (e) { note(e.name); } }
  const V = newRealm(); note(V.performance === p, V.performance instanceof V.Performance, V.performance instanceof Performance); V.performance = 5; note(V.performance, Object.getOwnPropertyDescriptor(V, 'performance').value);"
  "[object Performance] true true true true function, number true true true true, true true false, TypeError, TypeError, TypeError, false true false, 5 5"

/-- spec 020 FR1, spec 014 FR14 (High Resolution Time §4, DOM §2.2, HTML §8.7): a timer fires when its time has come by this clock, too; an event has the time at which it is made, and a window that is made later counts from then on. -/
def the_clock_goes_on_with_the_timers (R : Ready) : Bool := notes R "
  const t0 = performance.now(), e0 = new Event('a'); setTimeout(() => {
    const t1 = performance.now(), e1 = new Event('b'); note(t1 - t0 >= 29, e1.timeStamp - e0.timeStamp >= 29, e0.timeStamp >= t0 - 1, e0.timeStamp <= t1, e1.timeStamp >= t1 - 1, e0.timeStamp === e0.timeStamp);
    const V = newRealm(); note(V.performance.timeOrigin > performance.timeOrigin, V.performance.now() < performance.now(), Math.abs(V.performance.timeOrigin + V.performance.now() - performance.timeOrigin - performance.now()) < 50);
    setTimeout(() => note(V.performance.now() >= 9, new V.Event('c').timeStamp >= 9), 10);
  }, 30);"
  "true true true true true true, true true true, true true"

/-- The tests, by the names by which the program is asked for them. -/
def all : List (String × (Ready → Bool)) := [("performance_has_the_time_of_its_page", performance_has_the_time_of_its_page), ("the_clock_goes_on_with_the_timers", the_clock_goes_on_with_the_timers)]

end Run.TimeTest
