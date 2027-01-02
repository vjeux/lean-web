import Run.MessagesTest

/-!
# Programs with clicks and the events of a user interface

The classes of UI Events and Pointer Events as a program makes them, what `click()` does to an element by HTML §6.5, §4.10.4 to §4.10.6 and §4.11, and the groups of radio buttons (§4.10.5.1.15). Each test is a program and what it
notes until nothing waits any more, and all three browsers note the same (Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, Jan 1 2027) but where a comment says otherwise. What they do otherwise is in
`docs/disagreements.md`. The suite `idl` asks the compiled program for each by its name (`held/<name>`), for there is no `#guard`.
-/

namespace Run.ClicksTest

open Ecma Run.Interfaces Run.TimersTest

/-- spec 020 FR1 (UI Events §3.2 to §3.6, §7; Pointer Events §3.1, §11, §12): each class has its values by default, those that it was made with, and the ones that they come from. The list of events that belong to one is another Array each
time. -/
def events_of_a_user_interface_can_be_made (R : Ready) : Bool := notes R "
  const show = (e, ...names) => names.map((n) => e[n] === window ? 'window' : typeof e[n] === 'object' && e[n] ? e[n].constructor.name : String(e[n])).join(' '), p = document.createElement('p');
  note(show(new UIEvent('x'), 'type', 'view', 'detail', 'which', 'bubbles'), show(new UIEvent('x', { view: window, detail: 3, bubbles: true }), 'view', 'detail', 'bubbles'));
  note(show(new FocusEvent('x', { relatedTarget: p }), 'relatedTarget', 'view'), new FocusEvent('x').relatedTarget, new InputEvent('x', { data: 'd', inputType: 'insertText', isComposing: true }).data, new InputEvent('x').data);
  note(show(new KeyboardEvent('x', { key: 'a', code: 'KeyA', location: 1, ctrlKey: true, repeat: true }), 'key', 'code', 'location', 'ctrlKey', 'altKey', 'repeat', 'isComposing'), '[' + new CompositionEvent('x').data + ']');
  const m = new MouseEvent('x', { screenX: 1, clientY: 2, button: 3, buttons: 4, shiftKey: true, relatedTarget: p }); note(show(m, 'screenX', 'screenY', 'clientY', 'button', 'buttons', 'which', 'shiftKey', 'metaKey', 'relatedTarget'));
  const e = new PointerEvent('x', { pointerId: 7, width: 2.5, pointerType: 'pen', isPrimary: true, coalescedEvents: [new PointerEvent('y')] }), list = e.getCoalescedEvents();
  note(show(e, 'pointerId', 'width', 'height', 'pressure', 'twist', 'pointerType', 'isPrimary'), list.length, list[0].type, list === e.getCoalescedEvents(), e.getPredictedEvents().length);
  note(show(new WheelEvent('x', { deltaY: 1.5, deltaMode: 1 }), 'deltaX', 'deltaY', 'deltaMode'), [UIEvent, FocusEvent, InputEvent, KeyboardEvent, CompositionEvent, MouseEvent, PointerEvent, WheelEvent].map((C) => Object.getPrototypeOf(C).name).join());
  for (const f of [() => new MouseEvent('x', { view: 1 }), () => new UIEvent(), () => new PointerEvent('x', { coalescedEvents: [new MouseEvent('y')] })]) { try { f(); note('fine'); } catch (e) { note(e.name); } }"
  ("x null 0 0 false window 3 true, HTMLParagraphElement null null d null, a KeyA 1 true false true false [], 1 0 2 3 4 4 true false HTMLParagraphElement, 7 2.5 1 0 0 pen true 1 y false 0, 0 1.5 1 " ++
    "Event,UIEvent,UIEvent,UIEvent,UIEvent,UIEvent,MouseEvent,MouseEvent, TypeError, TypeError, TypeError")

/-- spec 020 FR1 (UI Events §6.1, §8.2; Pointer Events §16.1): the older methods set what they get and take the rest for its default, and do nothing while the event is on its way. -/
def events_are_initialized_again (R : Ready) : Bool := notes R "
  const u = document.createEvent('UIEvent'), m = document.createEvent('MouseEvents'), c = document.createEvent('CompositionEvent'), t = document.createEvent('TextEvent');
  u.initUIEvent('t', true, false, window, 5); note(u.type, u.bubbles, u.cancelable, u.view === window, u.detail); u.initUIEvent('v'); note(u.type, u.bubbles, u.view, u.detail);
  m.initMouseEvent('t', true, true, window, 1, 2, 3, 4, 5, true, false, true, false, 1, document); note(m.screenX, m.screenY, m.clientX, m.clientY, m.ctrlKey, m.altKey, m.shiftKey, m.button, m.relatedTarget === document, m.which);
  note(m.getModifierState('Control'), m.getModifierState('Alt')); m.initMouseEvent('v'); note(m.screenX, m.ctrlKey, m.relatedTarget, m.getModifierState('Control'));
  c.initCompositionEvent('t', true, true, null, 'd'); t.initTextEvent('t', false, true, window, 'e'); note(c.data, c.cancelable, t.data, t.view === window);
  const target = new EventTarget(); target.addEventListener('v', (e) => { e.initUIEvent('w', true, true, window, 9); note(e.type, e.detail); }); target.dispatchEvent(u); try { u.initUIEvent(); } catch (e) { note(e.name); }"
  "t true false true 5, v false null 0, 2 3 4 5 true false true 1 true 2, true false, 0 false null false, d true e true, v 0, TypeError"

/-- spec 020 FR1 (UI Events §3.5.3): `getModifierState` knows the four that have an attribute and those of the members `modifier…`. Not every browser has each of the others. -/
def modifiers_of_an_event (R : Ready) : Bool := notes R "
  const all = ['Control', 'Shift', 'Alt', 'Meta', 'AltGraph', 'CapsLock', 'control', 'None'];
  for (const C of [MouseEvent, KeyboardEvent, PointerEvent, WheelEvent]) { const f = (init) => { const e = new C('x', init); return all.filter((n) => e.getModifierState(n)).join('+'); };
    note(C.name, '[' + f() + ']', f({ ctrlKey: true, metaKey: true }), f({ modifierAltGraph: true, modifierCapsLock: true, shiftKey: true })); }"
  ("MouseEvent [] Control+Meta Shift+AltGraph+CapsLock, KeyboardEvent [] Control+Meta Shift+AltGraph+CapsLock, PointerEvent [] Control+Meta Shift+AltGraph+CapsLock, WheelEvent [] Control+Meta Shift+AltGraph+CapsLock")

/-- spec 020 FR1 (Pointer Events §3.1.5): an event that is given tilts has the angles that they make, and the other way round. Chromium and Firefox do the same; WebKit has no angles. -/
def tilts_and_angles (R : Ready) : Bool := notes R "
  const f = (init) => { const e = new PointerEvent('x', init); return [e.tiltX, e.tiltY, e.altitudeAngle, e.azimuthAngle].join('/'); };
  note(f(), f({ tiltX: 10 }), f({ tiltX: 10, tiltY: 20 }), f({ altitudeAngle: 1 }), f({ altitudeAngle: 1, azimuthAngle: 2 }), f({ altitudeAngle: 0, azimuthAngle: 1 }), f({ tiltX: 30, altitudeAngle: 1 }), f({ tiltX: 90 }), f({ tiltY: -45 }));"
  ("0/0/1.5707963267948966/0 10/0/1.3962634015954636/0 10/20/1.1864747974457859/1.119662363149681 33/0/1/0 -15/30/1/2 90/90/0/1 30/0/1/0 90/0/0/0 0/-45/0.7853981633974483/4.71238898038469")

/-- spec 020 FR1 (HTML §6.5, §8.1.8.3): `click()` fires an event that no user made and no pointing device, which goes through the tree, and nothing while one is going on or at a control that is disabled. -/
def a_click_by_a_program (R : Ready) : Bool := notes R "
  const html = document.documentElement ?? document.appendChild(document.createElement('html')), d = html.appendChild(document.createElement('div')), b = d.appendChild(document.createElement('b'));
  d.onclick = (e) => note(e.constructor.name, e.target === b, e.isTrusted, e.bubbles, e.cancelable, e.composed, e.pointerId, '[' + e.pointerType + ']', e.button, e.detail, e.view === window); b.click();
  let n = 0; b.onclick = () => { note('in', ++n); b.click(); d.click(); note('out'); }; d.onclick = (e) => note('d', e.target === d); b.click();
  for (const name of ['button', 'input', 'select', 'textarea', 'option', 'fieldset', 'a', 'x-y']) { const e = document.createElement(name); let n = 0; e.onclick = () => n++; e.disabled = true; e.setAttribute('disabled', ''); e.click(); e.dispatchEvent(new MouseEvent('click')); note(name, n); }
  const f = document.createElement('fieldset'), i = f.appendChild(document.createElement('input')), l = f.insertBefore(document.createElement('legend'), i), j = l.appendChild(document.createElement('input')); f.disabled = true;
  i.onclick = () => note('no'); j.onclick = () => note('in the legend'); i.click(); j.click(); note(typeof document.createElementNS('http://www.w3.org/2000/svg', 'g').click);"
  ("PointerEvent true false true true true -1 [] 0 0 true, in 1, d true, out, d false, button 1, input 1, select 1, textarea 1, option 1, fieldset 2, a 2, x-y 2, in the legend, undefined")

/-- spec 020 FR1, spec 002 FR7 (HTML §4.10.5, §4.10.5.1.14, corrected in docs/spec-issues/clicks-that-make-checkedness-dirty.md): a click changes a checkbox before its listeners run, and back when one of them prevents it. In a document it
fires `input` and `change`, whose events are trusted. An event that is no `MouseEvent` does nothing. -/
def clicks_on_checkboxes (R : Ready) : Bool := notes R "
  const html = document.documentElement ?? document.appendChild(document.createElement('html')), d = html.appendChild(document.createElement('div')), c = d.appendChild(document.createElement('input')); c.type = 'checkbox';
  const s = (e) => (e.checked ? 1 : 0) + (e.indeterminate ? '?' : ''); for (const t of ['click', 'input', 'change']) d.addEventListener(t, (e) => note(t, s(c), e.isTrusted, e.constructor.name), true);
  c.click(); c.click(); c.onclick = (e) => { e.preventDefault(); note('still', s(c)); }; c.click(); note(s(c)); c.onclick = null;
  note(c.dispatchEvent(new MouseEvent('click', { cancelable: true })), s(c)); c.dispatchEvent(new Event('click')); note(s(c)); c.disabled = true; c.click(); note(s(c)); c.dispatchEvent(new PointerEvent('click')); note(s(c));
  const o = document.createElement('input'); o.type = 'checkbox'; o.onchange = () => note('no'); o.click(); note(s(o)); o.setAttribute('checked', ''); o.click(); o.removeAttribute('checked'); o.setAttribute('checked', ''); note(s(o));
  const p = document.createElement('input'); p.type = 'checkbox'; p.setAttribute('checked', ''); note(s(p)); p.indeterminate = true; p.click(); note(s(p)); p.checked = true; p.removeAttribute('checked'); note(s(p));"
  ("click 1 false PointerEvent, input 1 true Event, change 1 true Event, click 0 false PointerEvent, input 0 true Event, change 0 true Event, click 1 false PointerEvent, still 1, 0, click 1 false MouseEvent, input 1 true Event, " ++
    "change 1 true Event, true 1, click 1 false Event, 1, 1, click 0 false PointerEvent, input 0 true Event, change 0 true Event, 0, 1, 0, 1, 0, 1")

/-- spec 020 FR1, spec 002 FR7 (HTML §4.10.5.1.15, corrected in docs/spec-issues/radio-buttons-that-change-together.md): one radio button of a group is checked at most, whether a program sets it, a click does, or its name, its type, its
form or its place changes. Of several that come together it is the last one. -/
def groups_of_radio_buttons (R : Ready) : Bool := notes R "
  const html = document.documentElement ?? document.appendChild(document.createElement('html')), make = (name, checked, type = 'radio') => { const e = document.createElement('input'); e.type = type; if (name !== null) e.name = name; if (checked) e.setAttribute('checked', ''); return e; };
  const s = (...all) => all.map((e) => +e.checked).join(''), d = html.appendChild(document.createElement('div')), [a, b, c, e] = [make('n', true), make('n'), make('m', true), make(null, true)]; d.append(a, b, c, e); note(s(a, b, c, e));
  b.checked = true; note(s(a, b, c, e)); a.click(); note(s(a, b, c, e)); c.name = 'n'; note(s(a, b, c, e)); e.name = 'n'; note(s(a, b, c, e)); const x = make('n', true, 'checkbox'); d.append(x); note(s(a, e, x)); x.type = 'radio'; note(s(a, e, x));
  const f = document.createElement('form'), g = make('n', true); f.append(g); d.append(f); note(s(x, g)); f.append(x); note(s(x, g)); g.checked = true; d.append(g); a.checked = true; note(s(a, x, g)); f.append(a); note(s(a, x, g));
  const p = document.createElement('p'), [u, v, w] = [make('z', true), make('z', true), make('z', true)]; p.append(u, v, w); note(s(u, v, w)); w.checked = false; d.append(p); note(s(u, v, w)); p.remove(); u.checked = true; note(s(u, v, w));
  const [k, l] = [make('q', true), make('q')]; d.append(k, l); l.onclick = (e) => { note('sees', s(k, l)); e.preventDefault(); }; l.click(); note(s(k, l)); l.onclick = () => l.remove(); l.click(); note(s(k, l));"
  ("1011, 0111, 1011, 0011, 0001, 011, 001, 11, 10, 100, 100, 111, 010, 100, sees 01, 10, 01")

/-- spec 020 FR1 (HTML §4.10.4, §4.10.18.3): a click on a label is one on its control, but for one on what a user can use in it. The control is the element that `for` names, or the first one inside, and `labels` has those of a control as they
are now. -/
def labels_and_their_controls (R : Ready) : Bool := notes R "
  const html = document.documentElement ?? document.appendChild(document.createElement('html')), make = (name, id) => { const e = document.createElement(name); if (id) e.id = id; return e; }, d = html.appendChild(make('div'));
  const l = make('label', 'l'), b = make('b', 'b'), c = make('input', 'c'), y = make('button', 'y'), h = make('a', 'h'); c.type = 'checkbox'; l.append(b, y, h, c); d.append(l); d.addEventListener('click', (e) => note(e.target.id, c.checked), true);
  note(l.control === y); y.remove(); note(l.control === c, l.htmlFor === ''); l.click(); b.click(); c.click(); h.click(); l.append(y); y.click(); const k = make('select', 'k'); l.append(k); k.click(); y.remove(); l.removeChild(k);
  l.onclick = (e) => e.preventDefault(); l.click(); l.onclick = null; c.disabled = true; l.click(); c.disabled = false; l.htmlFor = 'none'; note(l.control); l.click(); const m = make('label', 'm'); m.htmlFor = 'c'; d.append(m); m.click();
  const labels = c.labels; note(labels.length, labels[0] === m, labels === c.labels); l.htmlFor = 'c'; note(labels.length, labels[0] === l); l.htmlFor = ''; note(l.control, labels.length); c.type = 'hidden'; note(c.labels, m.control);
  const f = make('form', 'f'), o = make('output', 'o'), n = make('label', 'n'); n.htmlFor = 'o'; o.setAttribute('form', 'f'); d.append(f, o, n); note(n.form === f, o.form === f); f.id = 'g'; note(n.form, o.form); const t = make('form', 'f'); d.append(t); note(o.form === t);
  for (const name of ['meter', 'progress', 'textarea', 'fieldset', 'img']) { const e = make(name), w = make('label'); w.append(e); d.append(w); note(name, w.control === e, e.labels?.length); }"
  ("true, true true, l false, c true, b true, c false, c true, h true, c false, y false, k false, l false, l false, null, l false, m false, c true, 1 true true, 2 true, null 1, null null, true true, null null, true, " ++
    "meter true 1, progress true 1, textarea true 1, fieldset false undefined, img false undefined")

/-- spec 020 FR1, spec 002 FR7 (HTML §4.11.1, §4.11.2, corrected in docs/spec-issues/clicks-on-elements-that-do-nothing.md): a click on the first `summary` of a `details` opens and closes it, and one event tells of all changes of a script.
One of a name is open at most. What does nothing when it is clicked leaves the click to what is around it. -/
def details_open_and_close (R : Ready) : Bool := notes R "
  const html = document.documentElement ?? document.appendChild(document.createElement('html')), make = (name, ...all) => { const e = document.createElement(name); e.append(...all); return e; };
  const b = make('b', 'x'), s = make('summary', b), t = make('summary', 'y'), D = make('details', s, t, 'z'); html.append(D); D.ontoggle = (e) => note(e.constructor.name, e.oldState, e.newState, D.open, e.isTrusted, e.bubbles);
  s.click(); note(D.open, '[' + D.getAttribute('open') + ']'); t.click(); note(D.open); b.click(); note(D.open); s.onclick = (e) => e.preventDefault(); s.click(); note(D.open); s.onclick = null; s.click(); s.click(); s.click(); note(D.open);
  const a = make('a', 'no address'), c = make('input'), l = make('label', 'l', c); s.append(a, l); c.type = 'checkbox'; a.click(); note(D.open); c.click(); l.click(); note(D.open, c.checked);
  setTimeout(() => { const [p, q, r] = ['n', 'n', 'm'].map((n) => { const e = make('details', make('summary')); e.name = n; html.append(e); return e; }), o = () => [p, q, r].map((e) => +e.open).join(''); p.ontoggle = (e) => note('p', e.newState);
    p.open = true; r.open = true; note(o()); q.firstChild.click(); note(o()); r.name = 'n'; note(o()); p.open = true; note(o()); q.remove(); q.open = true; note(o()); html.append(q); note(o()); }, 50);"
  ("true [], true, false, false, true, false, false false, ToggleEvent closed closed false true false, 101, 011, 010, 100, 110, 100, p open")

/-- spec 002 FR7 (HTML §8.1.8.1, corrected in docs/spec-issues/handlers-in-a-document-without-scripting.md), as web-platform-tests assert it: in a document without a window a handler that is a function runs, as a listener does, and a text
never becomes one. -/
def handlers_without_a_window (R : Ready) : Bool := notes R "
  const D = document.implementation.createHTMLDocument(''), d = D.createElement('div'); D.body.append(d); d.addEventListener('click', (e) => note('listener', e.view)); d.onclick = function (e) { note('handler', this === d); }; d.click();
  const t = D.createElement('div'); D.body.append(t); t.setAttribute('onclick', 'globalThis.ran = true'); note(t.onclick); t.click(); note(globalThis.ran); t.onclick = () => note('again'); t.click();
  const e = document.createElement('div'); e.onclick = () => note('moved'); e.click(); D.body.append(e); e.click();"
  "listener null, handler true, null, undefined, again, moved, moved"

/-- spec 020 FR1 (UI Events §8.1.1, §8.1.2): behind its `click`, and before what it does, an element that is activated gets a `DOMActivate`, which is trusted. When a listener prevents that one, nothing is activated, and who sent the
click isn't told. -/
def an_event_tells_of_an_activation (R : Ready) : Bool := notes R "
  const html = document.documentElement ?? document.appendChild(document.createElement('html')), make = (name, p) => p.appendChild(document.createElement(name)), d = make('div', html), b = make('button', d), t = make('p', d); t.id = 'told'; b.type = 'button'; b.setAttribute('commandfor', 'told');
  b.setAttribute('command', '--go'); for (const n of ['click', 'DOMActivate', 'command']) d.addEventListener(n, (e) => note(n, e.target.localName, e.isTrusted, e.bubbles, e.cancelable), true); b.click(); note(b.dispatchEvent(new MouseEvent('click', { bubbles: true, cancelable: true })));
  const show = (e) => note(e.constructor.name, e.composed, e.view === window, e.eventPhase), no = (e) => e.preventDefault(); d.addEventListener('DOMActivate', show); b.click(); d.removeEventListener('DOMActivate', show); b.addEventListener('DOMActivate', no); b.click(); b.removeEventListener('DOMActivate', no);
  b.onclick = () => false; b.click(); b.onclick = null; b.disabled = true; b.click(); const f = make('form', d), i = make('input', f); for (const type of ['submit', 'reset', 'image']) { i.type = type; i.onclick = null; i.addEventListener('DOMActivate', no); i.click(); } d.remove();"
  ("click button false true true, DOMActivate button true true true, command p true false true, click button false true true, DOMActivate button true true true, command p true false true, true, click button false true true, " ++
    "DOMActivate button true true true, UIEvent true true 3, command p true false true, click button false true true, DOMActivate button true true true, click button false true true, click input false true true, " ++
    "DOMActivate input true true true, click input false true true, DOMActivate input true true true, click input false true true, DOMActivate input true true true")

/-- spec 020 FR1, spec 002 FR7 (DOM §2.9, corrected in docs/spec-issues/clicks-of-other-buttons.md): a click that a program makes with another button than the first changes no checkbox and no radio button, and what is around it does nothing
either. -/
def clicks_of_other_buttons (R : Ready) : Bool := notes R "
  const html = document.documentElement ?? document.appendChild(document.createElement('html')), make = (name, p, more) => p.appendChild(Object.assign(document.createElement(name), more)), d = make('div', html), c = make('input', d, { type: 'checkbox' }), a = make('input', d, { type: 'radio', name: 'g', checked: true });
  const b = make('input', d, { type: 'radio', name: 'g' }); for (const t of ['click', 'input', 'change']) d.addEventListener(t, (e) => note(t, e.button, c.checked, c.indeterminate, a.checked, b.checked)); c.indeterminate = true;
  for (const e of [c, b]) for (const button of [1, 2, 0]) e.dispatchEvent(new MouseEvent('click', { bubbles: true, cancelable: true, button })); c.addEventListener('click', (e) => e.preventDefault()); c.dispatchEvent(new PointerEvent('click', { cancelable: true, button: 1 })); note(c.checked);
  const t = make('details', html), s = make('summary', t), l = make('label', s), x = make('input', l, { type: 'checkbox' }); x.dispatchEvent(new MouseEvent('click', { bubbles: true, button: 2 })); note(x.checked, t.open); d.remove(); t.remove();"
  ("click 1 false true true false, click 2 false true true false, click 0 true false true false, input undefined true false true false, change undefined true false true false, click 1 true false true false, click 2 true false true false, " ++
    "click 0 true false false true, input undefined true false false true, change undefined true false false true, true, false false")

/-- spec 020 FR1, spec 002 FR7 (DOM §2.9, HTML §4.10.4, §4.10.6, §4.11.2; docs/spec-issues/clicks-on-elements-that-do-nothing.md): what is activated is asked for again behind the listeners. A label whose control is gone does nothing, a link that
has lost its address leaves the click to the label around it, and a `summary` or a button that is for nothing any more stays still. -/
def what_a_listener_takes_away (R : Ready) : Bool := notes R "
  const html = document.documentElement ?? document.appendChild(document.createElement('html')), make = (name, p, more) => p.appendChild(Object.assign(document.createElement(name), more)), d = make('div', html), l = make('label', d), c = make('input', l, { type: 'checkbox' });
  d.addEventListener('click', (e) => note(e.target.localName)); l.onclick = () => c.remove(); l.click(); note(c.checked); const k = make('label', d), u = make('button', k, { type: 'button' }), a = make('a', k, { href: 'javascript:void 0' }); a.onclick = () => a.removeAttribute('href'); a.click(); const t = make('details', d), s = make('summary', t);
  s.onclick = () => s.remove(); s.click(); note(t.open); const r = make('summary', t); r.onclick = () => t.prepend(document.createElement('summary')); r.click(); note(t.open); const b = make('button', d, { type: 'button' }), p = make('p', d, { id: 'gone' }); b.setAttribute('commandfor', 'gone'); b.setAttribute('command', '--x');
  p.addEventListener('command', () => note('command')); b.onclick = () => { b.disabled = true; }; b.click(); b.disabled = false; b.onclick = () => p.remove(); b.click(); d.remove();"
  "label, false, a, button, summary, false, summary, false, button, button"

/-- spec 020 FR1, spec 002 FR7 (DOM §2.9, HTML §4.10.4; docs/spec-issues/clicks-on-elements-that-do-nothing.md): a label that gets its control from a listener gives it the click, wherever it is, and not the `summary` or the label around it. What
was clicked can be somewhere else by then: the label from before has it, as in Chromium and WebKit. In Firefox neither label does. -/
def what_a_listener_gives (R : Ready) : Bool := notes R "
  const html = document.documentElement ?? document.appendChild(document.createElement('html')), make = (name, p, more) => p.appendChild(Object.assign(document.createElement(name), more)), box = (l) => { l.onclick = () => { l.onclick = null; note('in', make('input', l, { type: 'checkbox' }).checked); }; return l; }, d = make('div', html);
  const told = (l) => { l.click(); note(l.lastChild?.checked); }, x = make('details', d), s = make('summary', x), o = make('label', d), u = make('input', o, { type: 'checkbox' }); d.addEventListener('click', (e) => note(e.target.localName)); told(box(make('label', d))); told(box(make('label', s))); note(x.open); told(box(make('label', o))); note(u.checked);
  const y = make('details', o), r = make('summary', y); r.onclick = () => y.prepend(r); y.prepend(document.createElement('summary')); r.click(); note(y.open, u.checked); d.remove();
  const e = make('div', html), one = make('label', e), c = make('input', one, { type: 'checkbox' }), two = make('label', e), f = make('input', two, { type: 'checkbox' }), b = make('b', one); b.onclick = () => two.append(b); b.click(); note(c.checked, f.checked); b.onclick = () => b.remove(); b.click(); note(c.checked, f.checked); e.remove();"
  "in false, label, input, true, in false, label, input, true, false, in false, label, input, true, false, summary, true false, true false, true true"

/-- spec 020 FR1, spec 002 FR7 (HTML §4.10.5, the cloning steps of `input`): a clone is checked and indeterminate as its original, also one further down or in a fragment. -/
def clones_of_checkboxes (R : Ready) : Bool := notes R "
  const i = Object.assign(document.createElement('input'), { type: 'checkbox', indeterminate: true, checked: true }), d = document.createElement('div'); d.append(i);
  for (const c of [i.cloneNode(), d.cloneNode(true).firstChild, document.importNode(d, true).firstChild, i.cloneNode().cloneNode()]) note(c.indeterminate, c.checked, c.defaultChecked);
  i.indeterminate = false; note(i.cloneNode().indeterminate);"
  "true true false, true true false, true true false, true true false, false"

/-- spec 020 FR1, spec 002 FR7 (HTML §4.3.11.1, §4.16.3): the level of a heading is that of its name and what each `headingoffset` around it and on it adds, up to the nearest `headingreset` and to 9; a value that is no number adds
nothing. Firefox notes the same; WebKit counts the two attributes only in a document, and Chromium has no `:heading`. -/
def levels_of_headings (R : Ready) : Bool := notes R "
  const level = (html) => { const d = document.createElement('div'); d.innerHTML = html; const h = d.querySelector('h1, h2, h4'); return [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].filter((i) => h.matches(`:heading(${i})`)).join(); };
  note(...['<h2>', '<div headingoffset=1><h2>', '<h2 headingoffset=2>', '<div headingoffset=1><div headingoffset=2><h1>', '<div headingoffset=8><h4>', '<div headingoffset=99><h1>'].map(level));
  note(...['<div headingoffset=3><div headingreset><h1>', '<div headingoffset=3><div headingreset headingoffset=1><h1>', '<div headingoffset=x><h1>', '<div headingoffset=-1><h2>'].map(level));
  const host = document.createElement('div'), root = host.attachShadow({ mode: 'open' }); host.setAttribute('headingoffset', '2'); root.innerHTML = '<h1>'; note(root.firstChild.matches(':heading(3)'));"
  "2 3 4 4 9 9, 1 2 1 2, true"

/-- The tests, by the names by which the program is asked for them. -/
def all : List (String × (Ready → Bool)) :=
  [("clones_of_checkboxes", clones_of_checkboxes), ("levels_of_headings", levels_of_headings),
    ("events_of_a_user_interface_can_be_made", events_of_a_user_interface_can_be_made), ("events_are_initialized_again", events_are_initialized_again), ("modifiers_of_an_event", modifiers_of_an_event),
    ("tilts_and_angles", tilts_and_angles), ("a_click_by_a_program", a_click_by_a_program), ("clicks_on_checkboxes", clicks_on_checkboxes), ("groups_of_radio_buttons", groups_of_radio_buttons),
    ("labels_and_their_controls", labels_and_their_controls), ("details_open_and_close", details_open_and_close), ("handlers_without_a_window", handlers_without_a_window),
    ("an_event_tells_of_an_activation", an_event_tells_of_an_activation), ("clicks_of_other_buttons", clicks_of_other_buttons), ("what_a_listener_takes_away", what_a_listener_takes_away),
    ("what_a_listener_gives", what_a_listener_gives)]

end Run.ClicksTest
