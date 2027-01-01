import Run.Interfaces

/-!
# Programs that clone values

What `structuredClone()` (HTML §8.9) gives by the steps of §2.7, with values of the language and objects of the platform. Each test is a program and what it notes, and all three browsers note the same (Chromium 159.0.8154.112,
Firefox 162.0.2 and WebKit 27.2, Jan 1 2027) but where a comment says otherwise. What they do otherwise is in `docs/disagreements.md`. The suite `idl` asks the compiled program for each test by its name (`held/<name>`), so
there is no `#guard`.
-/

namespace Run.StructuredTest

open Ecma Run.Interfaces

/-- What a script has in the list `log` when it has run, in a new window. -/
def noted (R : Ready) (source : String) : Except String String := do
  let r ← (Live.new R "Window").mapError (·.why)
  let (_, _, r) ← (r.run R ("const log = [], note = (...all) => log.push(all.join(' ')), fails = (f) => { try { f(); note('no error'); } catch (e) { note(e.name); } }, clone = (x, o) => structuredClone(x, o);" ++ source)).mapError (·.why)
  match ← (r.run R "log.join(', ')").mapError (·.why) with
  | (_, .str s, _) => return Host.Test.textOf s
  | _ => throw "no String"

def notes (R : Ready) (source expected : String) : Bool := match noted R source with
  | .ok given => given == expected
  | .error _ => false

/-- spec 020 FR1, spec 002 FR7 (HTML §2.7.3, §2.7.6): values of the language are cloned with their own enumerable properties, in their order and with what getters give, one for each that is there once, and circles stay circles. A
RegExp can be used again and begins at 0, a map keeps its entries, and a class and a prototype are lost. -/
def values_are_cloned (R : Ready) : Bool := notes R "
  const o = { b: 1, 2: 'x', a: -0, get g() { return [1, , 3]; }, [Symbol('s')]: 1 }, c = clone(o);
  note(Object.keys(c).join(''), c[2], Object.is(c.a, -0), c.g.length, 1 in c.g, Object.getOwnPropertySymbols(c).length);
  const circle = { x: {} }; circle.self = circle; circle.y = circle.x; const d = clone(circle);
  note(d.self === d, d !== circle, d.y === d.x);
  const map = new Map([[1, new Set(['a'])]]); map.set(map, 2); const m = clone(map);
  note(m.get(1).has('a'), m.get(m), m.size);
  const re = /(?<n>a)(b)?/gi; re.lastIndex = 2; const r = clone(re);
  note(r, r.lastIndex, r.exec('xA').groups.n, r.lastIndex);
  note(typeof clone(Object(5n)), clone(new String('ab')).length, clone(new Date(1.5)).getTime(), clone(Object(false)).valueOf());
  class A { #p = 1; q = 2; } note(clone(new A()).constructor.name, clone(new A()).q, clone(new (class extends Array {})(3)).constructor.name);
  const array = Object.assign([1, 2], { more: 1 }); array.length = 4; note(Object.keys(clone(array)).join(''), clone(array).length);
  note(clone(Object.create(null)) instanceof Object, Object.isFrozen(clone(Object.freeze({}))), clone(undefined), clone(1n));"
  "2bag x true 3 false 0, true true true, true 2 2, /(?<n>a)(b)?/gi 0 A 2, object 2 1 false, Object 2 Array, 01more 4, true false  1"

/-- spec 020 FR1, spec 002 FR7 (HTML §2.7.3, steps 6 and 20 to 23, and 26.4): what can't be cloned is a *DataCloneError*, and what a getter throws comes through. Keys are those of the beginning, without one that a getter has deleted. -/
def what_cannot_be_cloned (R : Ready) : Bool := notes R "
  for (const x of [Symbol(), () => 1, class {}, new WeakMap(), new WeakRef({}), Promise.resolve(), [][Symbol.iterator](), (function () { return arguments; })(1), new Proxy({}, {}), document, new Event('a'), new URL('a:b'), { a: [() => 1] }]) fails(() => clone(x));
  fails(() => clone({ get a() { throw new RangeError(); } })); fails(() => structuredClone()); fails(() => clone(1, 1)); fails(() => clone(1, { transfer: 5 }));
  note(Object.keys(clone({ get a() { delete this.b; this.c = 1; return 1; }, b: 1 })).join());"
  ("DataCloneError, DataCloneError, DataCloneError, DataCloneError, DataCloneError, DataCloneError, DataCloneError, DataCloneError, DataCloneError, DataCloneError, DataCloneError, DataCloneError, DataCloneError, " ++
    "RangeError, TypeError, TypeError, TypeError, a")

/-- spec 020 FR1, spec 002 FR7 (HTML §2.7.3, step 17, §2.7.6, step 21): an error has one of seven names, a message that is its own data property and a String, and its `cause`, which web-platform-tests asserts (WebKit has a String for
it). Other properties are lost. -/
def errors_are_cloned (R : Ready) : Bool := notes R "
  const shown = (e) => note(e instanceof Error, e.constructor.name, e.name, Object.getOwnPropertyNames(e).filter((n) => n === 'message' || n === 'cause' || n === 'more').join('+'), e.message, e.cause);
  shown(clone(new RangeError('r'))); shown(clone(new Error())); shown(clone(Object.assign(new Error('m'), { name: 'TypeError', more: 1 }))); shown(clone(Object.assign(new TypeError('m'), { name: 'Own' })));
  shown(clone(Object.assign(new Error(), { message: 5 }))); shown(clone(Object.defineProperty(new Error('m'), 'message', { get() { return 1; } })));
  const error = new Error('m', { cause: { a: 1 } }); error.cause.error = error; const c = clone(error);
  note(c.cause.a, c.cause !== error.cause, c.cause.error === c);
  fails(() => clone(new Error('m', { cause() {} }))); fails(() => clone(Object.defineProperty(new Error(), 'name', { get() { throw new URIError(); } })));
  const e = clone(new DOMException('m', 'AbortError')); note(e instanceof DOMException, e.name, e.message, e.code);
  const q = clone(new QuotaExceededError('m', { quota: 5, requested: 7 })); note(q.constructor.name, q.quota, q.requested);"
  ("true RangeError RangeError message r , true Error Error   , true TypeError TypeError message m , true Error Error message m , true Error Error message 5 , true Error Error   , 1 true true, DataCloneError, URIError, " ++
    "true AbortError m 20, QuotaExceededError 5 7")

/-- spec 020 FR1, spec 002 FR7 (HTML §2.7.3, steps 13 and 14, §2.7.7, §2.7.8): a buffer is copied, with its views, and one that is transferred is detached and keeps its bytes. What is no buffer and what is there twice is refused before
anything is detached, and so is a value that can't be cloned. A buffer that is detached already is refused when its turn comes (§2.7.7, step 5.1), and those before it in the list are detached then, as in Firefox; Chromium and WebKit look
at all of them first. -/
def buffers_are_cloned_and_transferred (R : Ready) : Bool := notes R "
  const b = new ArrayBuffer(8), [x, y, z] = clone([new Uint8Array(b, 1, 2), new DataView(b, 2, 3), b]);
  note(x.buffer === y.buffer, x.buffer === z, z !== b, x.byteOffset, x.length, y.byteOffset, y.byteLength, z.byteLength);
  const v = new Uint16Array([1, 2]); const w = clone(v); w[0] = 9; note(v[0], w.join(), w.constructor.name);
  const resizable = new ArrayBuffer(2, { maxByteLength: 8 }), t = clone(new Uint8Array(resizable)); t.buffer.resize(5); note(t.length, t.buffer.maxByteLength, resizable.byteLength);
  const u = clone(v, { transfer: [v.buffer] }); note(u.join(), v.length, v.buffer.detached);
  const big = clone(resizable, { transfer: new Set([resizable]) }); note(big.byteLength, big.maxByteLength, resizable.detached);
  const one = new ArrayBuffer(1); for (const transfer of [[one, one], [one, {}], [one, new Uint8Array(1)]]) fails(() => clone(1, { transfer }));
  fails(() => clone({ one, f() {} }, { transfer: [one] })); note(one.detached); fails(() => clone(1, { transfer: [one, v.buffer] })); note(one.detached); fails(() => clone(one));
  fails(() => clone(new WebAssembly.Memory({ shared: true, initial: 1, maximum: 1 }).buffer)); fails(() => clone(1, { transfer: [new WebAssembly.Memory({ initial: 1 }).buffer] }));"
  ("true true true 1 2 2 3 8, 1 9,2 Uint16Array, 5 8 2, 1,2 0 true, 2 8 true, DataCloneError, DataCloneError, DataCloneError, DataCloneError, false, DataCloneError, true, DataCloneError, " ++
    "DataCloneError, TypeError")

/-- spec 020 FR1, FR2 (HTML §2.7.1, §2.7.3; Geometry §7; WebAssembly Web API §3): an interface's own steps say what an object of it keeps, also for an object within another one, and steps within steps have their own sub-serialization.
An object that is there twice is there twice in the clone (WebKit makes two). -/
def objects_of_the_platform_are_cloned (R : Ready) : Bool := notes R "
  const q = clone(new DOMQuad({ x: 1 }, { y: 2 }, { z: 3 }, { w: 4 })); note(q.p1.x, q.p2.y, q.p3.z, q.p4.w, q.p1 instanceof DOMPoint);
  const m = clone(new DOMMatrixReadOnly([1, 2, 3, 4, 5, 6])); note(m.constructor.name, m.is2D, m);
  const r = clone(new DOMRect(1, 2, 3, 4)); note(r.constructor.name, r.x, r.y, r.width, r.height);
  const p = new DOMPoint(1, 2, 3, 4); Object.setPrototypeOf(p, null); const [a, b] = clone([p, p]); note(a === b, a.w, a instanceof DOMPoint);
  const i = clone(new ImageData(new Uint8ClampedArray([1, 2, 3, 4]), 1)); note(i.width, i.height, i.data.join(), i.colorSpace);
  note(clone(new WebAssembly.Module(Uint8Array.of(0, 97, 115, 109, 1, 0, 0, 0))) instanceof WebAssembly.Module); fails(() => clone(new WebAssembly.Memory({ initial: 1 })));"
  "1 2 3 4 true, DOMMatrixReadOnly true matrix(1, 2, 3, 4, 5, 6), DOMRect 1 2 3 4, true 4 true, 1 1 1,2,3,4 srgb, true, DataCloneError"

/-- spec 020 FR1, FR2 (HTML §8.9, §2.7.6): a clone is of the realm of *this*, whichever realm the method and the value are of; a *DataCloneError* is of the method's realm (Chromium has it of the realm of *this*). -/
def clones_are_of_the_realm_of_this (R : Ready) : Bool := notes R "
  const V = newRealm(), of = (x) => x instanceof V.Object ? 'there' : 'here';
  const values = [{}, [], new Date(1), /a/, new Map(), new ArrayBuffer(1), new Uint8Array(1), new DOMPoint(), new DOMQuad(), new DOMException('m')];
  note(values.map((x) => of(structuredClone.call(V, x))).join()); note(values.map((x) => of(V.structuredClone.call(globalThis, x))).join());
  note([new V.Date(1), new V.Map(), new V.DOMPoint(), V.Object.prototype].map((x) => of(clone(x))).join(), of((0, V.structuredClone)([])));
  for (const f of [() => structuredClone.call(V, () => 1), () => V.structuredClone.call(globalThis, () => 1)]) try { f(); } catch (e) { note(of(e)); }"
  "there,there,there,there,there,there,there,there,there,there, here,here,here,here,here,here,here,here,here,here, here,here,here,here there, here, there"

def all : List (String × (Ready → Bool)) := [
    ("values_are_cloned", values_are_cloned), ("what_cannot_be_cloned", what_cannot_be_cloned), ("errors_are_cloned", errors_are_cloned),
    ("buffers_are_cloned_and_transferred", buffers_are_cloned_and_transferred), ("objects_of_the_platform_are_cloned", objects_of_the_platform_are_cloned),
    ("clones_are_of_the_realm_of_this", clones_are_of_the_realm_of_this)]

end Run.StructuredTest
