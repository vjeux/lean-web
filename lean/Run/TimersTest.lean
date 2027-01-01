import Run.HandlersTest

/-!
# Programs with timers and microtasks

What happens behind a script, one turn of the event loop after the other (HTML §8.1.7.3): timers (§8.7), `queueMicrotask` (§8.8) and promises that nobody handles (§8.1.4.7). Each test is a program and what it notes
until nothing waits any more, and all three browsers note the same (Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, Jan 1 2027) but where a comment says otherwise. Which queue goes next
is open in the text, and these runs take what was begun first (`Run.Interfaces.theNext`). The suite `idl` asks the compiled program for each by its name (`held/<name>`), for there is no `#guard`.
-/

namespace Run.TimersTest

open Ecma Run.Interfaces

/-- What a script has in the list `log` when nothing waits any more. Its window has an `error` listener that notes the name of what nobody caught. -/
def noted (R : Ready) (source : String) (take : Web.State M → Option Host.Choice := theNext) : Except String String := do
  let r ← (Live.new R "Window").mapError (·.why)
  let (_, _, r) ← (r.run R ("const log = [], note = (...all) => log.push(all.map(String).join(' '));
    addEventListener('error', (e) => { note('error', e.error.name); e.preventDefault(); });" ++ source)).mapError (·.why)
  let r ← (r.goOn R take turns).mapError (·.why)
  match ← (r.run R "log.join(', ')").mapError (·.why) with
  | (_, .str s, _) => return Host.Test.textOf s
  | _ => throw "no String"

def notes (R : Ready) (source expected : String) (take : Web.State M → Option Host.Choice := theNext) : Bool := match noted R source take with
  | .ok given => given == expected
  | .error _ => false

/-- spec 020 FR1, FR5, FR6 (HTML §8.7, §8.1.7.3): timers fire by their times, and those with the same time in the order in which they were set. Microtasks go between two of them. The function gets the other arguments and the
window, and what is thrown in one is told and ends nothing else. A chain of timers of 0 ms goes on also where they wait 4 ms, from the seventh on. -/
def timers_fire_in_order (R : Ready) : Bool := notes R "
  setTimeout(() => note('c'), 120); setTimeout(() => note('b'), 60); setTimeout(function (...all) { note('a', all.join(), this === window, all.length); }, 0, 1, 'x', null);
  for (const n of [1, 2, 3]) setTimeout(() => { note(n); Promise.resolve().then(() => note('job', n)); queueMicrotask(() => note('micro', n)); }, 5);
  for (const ms of [-5, NaN, undefined, null, 'x', {}, 2 ** 32, Infinity]) setTimeout(() => note(ms), ms);
  setTimeout(() => { throw new RangeError('r'); }, 7); setTimeout(() => note('behind'), 7);
  let n = 0; const next = () => { note('n' + ++n); if (n < 8) setTimeout(next); }; setTimeout(next, 200);
  (async () => { await new Promise((r) => setTimeout(r, 130)); note('awaited'); })(); note('sync');"
  ("sync, a 1,x, true 3, -5, NaN, undefined, null, x, [object Object], 4294967296, Infinity, 1, job 1, micro 1, 2, job 2, micro 2, 3, job 3, micro 3, error RangeError, behind, b, c, awaited, " ++
    "n1, n2, n3, n4, n5, n6, n7, n8")

/-- spec 020 FR1 (HTML §8.7): `clearTimeout` and `clearInterval` are one operation, a timer can be cleared by the one that fires before it, and what is no timer is ignored. An interval goes on until somebody clears it, and keeps
its number. The numbers of a window count from 1, and another window has its own. -/
def timers_are_cleared (R : Ready) : Bool := notes R "
  note(typeof setTimeout(() => {}), clearTimeout(setTimeout(() => note('no')))); clearInterval(setTimeout(() => note('no'))); clearTimeout(String(setTimeout(() => note('no'))));
  let second; setTimeout(() => { note(1); clearTimeout(second); }); second = setTimeout(() => note('no'));
  let n = 0; const id = setInterval(function (...all) { note(++n, all.join(), this === window); if (n === 3) { clearTimeout(id); setTimeout(() => note('end'), 30); } }, 90, 'x', 'y');
  for (const one of [undefined, null, -1, 0, 1e9, 'x', {}]) clearTimeout(one); clearTimeout();
  for (const f of [() => clearTimeout(Symbol()), () => clearTimeout(1n), () => setTimeout(), () => setTimeout.call({}, () => {}), () => setTimeout(Symbol())]) { try { f(); note('fine'); } catch (e) { note(e.name); } }
  const V = newRealm(), W = newRealm(), f = () => {}; note(V.setTimeout(f), V.setTimeout(f), W.setTimeout(f), V.setTimeout(f)); V.setTimeout(function () { note(this === V); }, 30);
  const plain = setTimeout; plain(() => note('plain')); plain.call(undefined, () => note('undefined')); note(setTimeout.length, setInterval.length, clearTimeout.length, queueMicrotask.length);"
  ("number undefined, TypeError, TypeError, TypeError, TypeError, TypeError, 1 2 1 3, 1 1 0 1, 1, plain, undefined, true, 1 x,y true, 2 x,y true, 3 x,y true, end")

/-- spec 020 FR1 (HTML §8.7, the timer initialization steps, step 9.8): a String or an object with one is the text of a script, which runs in the window's own scope. -/
def a_timer_can_have_a_text (R : Ready) : Bool := notes R "
  setTimeout(\"note('text', this === window); var ofTheText = 1;\"); setTimeout({ toString() { return \"note('object', ofTheText)\"; } }); setTimeout('throw new SyntaxError()'); setTimeout('let let');
  setTimeout(() => note('end'));"
  "text true, object 1, error SyntaxError, error SyntaxError, end"

/-- spec 020 FR1 (HTML §8.8): a microtask runs behind the script, in turn with the jobs of promises, without a `this` and without an argument. What is thrown in one is told, and the next one runs. -/
def microtasks_take_their_turn (R : Ready) : Bool := notes R "
  queueMicrotask(() => { note(1); queueMicrotask(() => note(4)); }); Promise.resolve().then(() => note(2)); queueMicrotask(() => note(3));
  queueMicrotask(function () { 'use strict'; note(this === undefined, arguments.length); }); queueMicrotask(() => { throw new RangeError('r'); });
  note(queueMicrotask(() => note('last but one'))); for (const one of [5, null, {}]) { try { queueMicrotask(one); } catch (e) { note(e.name); } }"
  "undefined, TypeError, TypeError, TypeError, 1, 2, 3, true 0, error RangeError, last but one, 4"

/-- spec 020 FR1 (HTML §8.1.4.7): a promise that is rejected and that nobody handles by the end of a checkpoint is told in a task, and when it is handled later that is told too. One that a job handles in time isn't told. -/
def rejections_are_told (R : Ready) : Bool := notes R "
  addEventListener('unhandledrejection', (e) => { note(e.type, e.reason, e.cancelable, e.promise instanceof Promise, e instanceof PromiseRejectionEvent); e.preventDefault(); });
  addEventListener('rejectionhandled', (e) => note(e.type, e.reason)); const late = Promise.reject(1), inTime = Promise.reject(2);
  Promise.resolve().then(() => inTime.catch(() => note('caught'))); setTimeout(() => late.catch(() => note('late')), 30);"
  "caught, unhandledrejection 1 true true true, late, rejectionhandled 1"

/-- spec 020 FR5, spec 014 FR3 (HTML §8.1.7.3, step 2.1): the text leaves open which queue goes next, and a browser can answer otherwise from one run to the next. What was begun first goes first here, and the last timer is set before
the rejection is told. In 80 runs in each browser on Jan 1 2027 Chromium noted that 50 times, Firefox and WebKit always the second order, and Chromium the third one once. A choice that the page doesn't offer ends the run. -/
def another_queue_may_go_first (R : Ready) : Bool :=
  let isTimer : Host.Choice → Bool | .timerFires _ => true | _ => false
  let first (is : Host.Choice → Bool) (s : Web.State M) : Option Host.Choice := s.offers.find? is <|> s.offers.head?
  let program := "addEventListener('unhandledrejection', (e) => { note('told'); e.preventDefault(); }); setTimeout(() => { note(1); Promise.reject(); setTimeout(() => note(3)); }); setTimeout(() => note(2));"
  notes R program "1, 2, 3, told" && notes R program "1, 2, told, 3" (fun s => first (if s.parallel.length > 1 then isTimer else (!isTimer ·)) s) &&
    notes R program "1, told, 2, 3" (first (!isTimer ·)) && (noted R program fun s => if s.offers.isEmpty then none else some (.timerFires 99)) matches .error _

/-- spec 020 FR6 (HTML §8.7, the timer initialization steps, step 5): a timer that the sixth in a row sets waits at least 4 ms, and the ones before it none. The clock of these runs is exact, so what others note at 2 and at 6 ms
comes in between; no browser was asked, whose clock goes on by itself. -/
def deep_timers_wait_longer (R : Ready) : Bool := notes R
  "let n = 0; const next = () => { note(++n); if (n < 8) setTimeout(next); }; setTimeout(next); setTimeout(() => note('at 2'), 2); setTimeout(() => note('at 6'), 6);"
  "1, 2, 3, 4, 5, 6, at 2, 7, at 6, 8"

/-- spec 020 FR6 (DOM §3.2, `AbortSignal.timeout()`, which runs steps after a timeout of HTML §8.7): a signal is aborted when its time has come, with a *TimeoutError*, and so is one that depends on it. A stream can wait for a
timer in its `pull`. -/
def a_signal_times_out (R : Ready) : Bool := notes R "
  const s = AbortSignal.timeout(20); note(s.aborted); s.onabort = (e) => note(e.type, s.aborted, s.reason.name, s.reason instanceof DOMException); setTimeout(() => note('before'), 5); setTimeout(() => note('after'), 60);
  const any = AbortSignal.any([AbortSignal.timeout(90), new AbortController().signal]); any.onabort = () => note('any', any.reason.name);
  const t = AbortSignal.timeout(0); t.addEventListener('abort', () => note('at once')); Promise.resolve().then(() => note('job', t.aborted));
  for (const ms of [-1, Infinity, 'x']) { try { AbortSignal.timeout(ms); } catch (e) { note(e.name); } }
  const stream = new ReadableStream({ async pull(c) { await new Promise((r) => setTimeout(r, 130)); c.enqueue('x'); c.close(); } }); (async () => { for await (const x of stream) note(x); note('end'); })();"
  "false, TypeError, TypeError, TypeError, job false, at once, before, abort true TimeoutError true, after, any TimeoutError, x, end"

def all : List (String × (Ready → Bool)) := [
    ("a_signal_times_out", a_signal_times_out),
    ("timers_fire_in_order", timers_fire_in_order), ("timers_are_cleared", timers_are_cleared), ("a_timer_can_have_a_text", a_timer_can_have_a_text), ("microtasks_take_their_turn", microtasks_take_their_turn),
    ("rejections_are_told", rejections_are_told), ("another_queue_may_go_first", another_queue_may_go_first), ("deep_timers_wait_longer", deep_timers_wait_longer)]

end Run.TimersTest
