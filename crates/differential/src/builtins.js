// What the lines of `builtins.txt` use. Every operand says what is done to it. A line makes its call once as it is, and then again and again, each time with one of the operations that were seen going
// another way: it throws, it says `false`, it throws and so does all that comes after it, or it changes what the call works on. So a line takes every way that leads out of an algorithm, and prints what each
// of them gives and what is done behind the change.
'use strict';

// The objects that go by a name: the built-in ones, for the order of their properties is the implementation's own, and the operands of the line.
var builtIn = new Map([[globalThis, 'globalThis']]);
for (const name of [
  'Object', 'Function', 'Array', 'Number', 'String', 'Boolean', 'Symbol', 'BigInt', 'Map', 'Set', 'WeakMap', 'WeakSet', 'WeakRef', 'FinalizationRegistry', 'Promise', 'Proxy', 'Reflect', 'JSON', 'Math',
  'Iterator', 'Error', 'TypeError', 'RangeError', 'ReferenceError', 'SyntaxError', 'EvalError', 'URIError', 'AggregateError', 'SuppressedError', 'RegExp', 'Date', 'ArrayBuffer', 'SharedArrayBuffer', 'DataView',
  'Uint8Array', 'Int8Array', 'Uint8ClampedArray', 'Int16Array', 'Uint16Array', 'Int32Array', 'Uint32Array', 'Float16Array', 'Float32Array', 'Float64Array', 'BigInt64Array', 'BigUint64Array', 'Atomics',
  'DisposableStack', 'AsyncDisposableStack',
  ...['PlainDate', 'PlainTime', 'PlainDateTime', 'PlainYearMonth', 'PlainMonthDay', 'ZonedDateTime', 'Instant', 'Duration'].map((kind) => `Temporal.${kind}`),
]) {
  let object = globalThis;
  for (const key of name.split('.')) object = object[key];
  builtIn.set(object, name);
  if (object.prototype !== undefined) builtIn.set(object.prototype, `${name}.prototype`);
}
for (const [name, instance] of [
  ['Generator', (function* () {}).prototype], ['GeneratorFunction', function* () {}], ['AsyncGenerator', (async function* () {}).prototype], ['AsyncGeneratorFunction', async function* () {}],
  ['AsyncFunction', async function () {}], ['ArrayIterator', [].values()], ['SetIterator', new Set().values()], ['MapIterator', new Map().values()], ['StringIterator', ''[Symbol.iterator]()],
  ['IteratorHelper', [].values().map((value) => value)], ['RegExpStringIterator', ''.matchAll(new RegExp('', 'g'))], ['WrapForValidIterator', Iterator.from({ next() {} })], ['TypedArray', Uint8Array.prototype],
]) builtIn.set(Reflect.getPrototypeOf(instance), `${name}.prototype`);
// An operand goes by a letter for what it is, and its number in the line: `o1` is the first, `f2` a function behind it.
var named = new Map();
var fresh = (letter) => `${letter}${current.made += 1}`;
var name = (object, own) => {
  named.set(object, own);
  return object;
};

// What a line finds by its path: `Array.prototype.at`, `get Map.prototype.size`, `Symbol.prototype.@toPrimitive`. Some start with a name that no program can write.
var prototypeOf = (instance) => ({ prototype: Reflect.getPrototypeOf(instance) });
var hidden = {
  TypedArray: Reflect.getPrototypeOf(Uint8Array), GeneratorFunction: (function* () {}).constructor, AsyncGeneratorFunction: (async function* () {}).constructor, AsyncFunction: (async function () {}).constructor,
  Generator: prototypeOf((function* () {}).prototype), AsyncGenerator: prototypeOf((async function* () {}).prototype), AsyncIterator: prototypeOf(Reflect.getPrototypeOf((async function* () {}).prototype)),
  ArrayIterator: prototypeOf([].values()), SetIterator: prototypeOf(new Set().values()), MapIterator: prototypeOf(new Map().values()), StringIterator: prototypeOf(''[Symbol.iterator]()),
  RegExpStringIterator: prototypeOf(''.matchAll(new RegExp('', 'g'))), IteratorHelper: prototypeOf([].values().map((value) => value)), WrapForValidIterator: prototypeOf(Iterator.from({ next() {} })),
};
var found = new Map();
var find = (path) => {
  if (found.has(path)) return found.get(path);
  const [kind, way] = path.startsWith('get ') || path.startsWith('set ') ? [path.slice(0, 3), path.slice(4)] : ['value', path];
  const keys = way.split('.').map((key) => (key.startsWith('@') ? Symbol[key.slice(1)] : key));
  let object = globalThis;
  if (Object.hasOwn(hidden, keys[0])) object = hidden[keys.shift()];
  const last = keys.pop();
  for (const key of keys) object = object?.[key];
  const own = last === undefined ? object : object && Reflect.getOwnPropertyDescriptor(object, last)?.[kind];
  if (own === undefined) throw without(path);
  found.set(path, own);
  return own;
};
// What an engine says of a line whose function it has not.
var without = (path) => `without ${path}`;
// A call of it, as a function and as a constructor.
var on = (path, receiver, ...operands) => Reflect.apply(find(path), receiver, operands);
var make = (path, ...operands) => Reflect.construct(find(path), operands);
var makeFor = (target, path, ...operands) => Reflect.construct(find(path), operands, target);

// The run that is made: what was done, and which of it goes another way.
var current;
// How often the jobs that wait have had their turn since the run began, how much was seen, and whether something is looked at, which is no part of a run.
var round = 0;
var seen = 0;
var isLooking = false;
// Whether an operation says `false` in place of what it would give.
var note = (run, what) => {
  if (isLooking) return false;
  const { log, at, way } = run;
  const place = log.length;
  log[place] = round === 0 ? what : `${what}@${round}`;
  seen += 1;
  if (place < at) return false;
  if (way === 'all' || place === at && way === 'throw') throw `!${what}`;
  if (place > at || way === 'false') return place === at;
  for (const change of run.changes) change();
  return false;
};

// A value as text, which nothing that it shows can see.
var show = (value, depth = 3) => {
  if (typeof value === 'string') return showText(value);
  if (typeof value === 'symbol') return keyText(value);
  if (typeof value === 'bigint') return `${value}n`;
  if (Object.is(value, -0)) return '-0';
  if (value === null || typeof value !== 'object' && typeof value !== 'function') return String(value);
  return named.get(value) ?? builtIn.get(value) ?? (depth === 0 ? '…' : showObject(value, depth));
};
// Each control character, and each half of a surrogate pair that stands alone, by its number.
var showText = (text) => {
  let shown = '';
  for (const c of text) {
    const code = c.codePointAt(0);
    shown += code < 0x20 || code >= 0xD800 && code <= 0xDFFF ? `\\x${code.toString(16)};` : c;
  }
  return `'${shown}'`;
};
var keyText = (key) => (typeof key === 'symbol' ? `@${String(key.description).replace('Symbol.', '')}` : key);
var ofFunctions = ['length', 'name', 'prototype'];
var ofErrors = ['cause', 'errors', 'error', 'suppressed'];
var showObject = (object, depth) => {
  const wasLooking = isLooking;
  isLooking = true;
  try {
    const prototype = Reflect.getPrototypeOf(object);
    const isFunction = typeof object === 'function';
    let keys = Reflect.ownKeys(object);
    // The order of these in a function is the implementation's own, and so is what an error has besides.
    if (isFunction) keys = [...ofFunctions.filter((key) => keys.includes(key)), ...keys.filter((key) => !ofFunctions.includes(key))];
    if (Error.isError(object)) keys = keys.filter((key) => typeof key === 'symbol' || ofErrors.includes(key));
    const kind = isFunction ? 'function'
      : Array.isArray(object) && prototype === Array.prototype ? ''
      : prototype === null ? 'null'
      : (named.get(prototype) ?? builtIn.get(prototype) ?? 'object').replace('.prototype', '');
    const parts = keys.map((key) =>
      (key === 'prototype' && isFunction ? 'prototype' : `${keyText(key)}:${showProperty(Reflect.getOwnPropertyDescriptor(object, key), depth)}`));
    return `${kind}{${[...parts, ...inside(object, depth - 1)].join(' ')}}${Reflect.isExtensible(object) ? '' : '!'}`;
  } catch (error) {
    return `nothing to look at: ${typeof error === 'string' ? error : error.name}`;
  } finally {
    isLooking = wasLooking;
  }
};
var showProperty = ({ value, get, set, writable, enumerable, configurable }, depth) => {
  const has = get === undefined && set === undefined ? show(value, depth - 1)
    : `${get === undefined ? '' : `get ${show(get, depth - 1)}`}${set === undefined ? '' : `set ${show(set, depth - 1)}`}`;
  return `${has}${writable === false ? '-w' : ''}${enumerable ? '' : '-e'}${configurable ? '' : '-c'}`;
};
// What an object has that is no property.
var slots = [
  [Map, (map, depth) => [...Map.prototype.entries.call(map)].map(([key, value]) => `${show(key, depth)}=>${show(value, depth)}`)],
  [Set, (set, depth) => [...Set.prototype.values.call(set)].map((value) => show(value, depth))],
  [Date, (date) => [show(Date.prototype.getTime.call(date))]],
  [RegExp, (regexp) => [`/${find('get RegExp.prototype.source').call(regexp)}/`]],
  [ArrayBuffer, (buffer) => [buffer.detached ? 'detached' : `${[...new Uint8Array(buffer)].join()} of ${buffer.maxByteLength}`]],
  [SharedArrayBuffer, (buffer) => [`${[...new Uint8Array(buffer)].join()} of ${buffer.maxByteLength}`]],
  [DataView, (view, depth) => [show(view.buffer, depth), String(view.byteOffset), String(view.byteLength)]],
  ...[Number, String, Boolean, Symbol, BigInt].map((kind) => [kind, (object) => [show(kind.prototype.valueOf.call(object))]]),
  ...['PlainDate', 'PlainDateTime', 'PlainYearMonth', 'PlainMonthDay', 'ZonedDateTime'].map((kind) => [Temporal[kind], (object) => [Temporal[kind].prototype.toString.call(object, { calendarName: 'always' })]]),
  ...['PlainTime', 'Instant', 'Duration'].map((kind) => [Temporal[kind], (object) => [Temporal[kind].prototype.toString.call(object)]]),
];
var inside = (object, depth) => {
  for (const [kind, has] of slots) {
    if (!(object instanceof kind)) continue;
    try {
      return has(object, depth);
    } catch {
      return [`no ${builtIn.get(kind)}`];
    }
  }
  return [];
};

// The operands. Each is made anew for every run.
var traps = {
  get(target, key, receiver) {
    // Nobody but SpiderMonkey asks for it, and with an answer it asks for nothing more (known: to-source-for-a-message).
    if (key === 'toSource') return () => '';
    return !note(this.run, `${this.own}.get:${keyText(key)}`) && Reflect.get(target, key, receiver);
  },
  set(target, key, value, receiver) {
    return !note(this.run, `${this.own}.set:${keyText(key)}=${show(value, 1)}`) && Reflect.set(target, key, value, receiver);
  },
  has(target, key) {
    return !note(this.run, `${this.own}.has:${keyText(key)}`) && Reflect.has(target, key);
  },
  deleteProperty(target, key) {
    return !note(this.run, `${this.own}.delete:${keyText(key)}`) && Reflect.deleteProperty(target, key);
  },
  defineProperty(target, key, descriptor) {
    // What a stack says is the implementation's own.
    const says = key === 'stack' ? '' : `=${fieldsOf(descriptor)}`;
    return !note(this.run, `${this.own}.define:${keyText(key)}${says}`) && Reflect.defineProperty(target, key, descriptor);
  },
  getOwnPropertyDescriptor(target, key) {
    return !note(this.run, `${this.own}.own:${keyText(key)}`) && Reflect.getOwnPropertyDescriptor(target, key);
  },
  ownKeys(target) {
    return !note(this.run, `${this.own}.keys`) && Reflect.ownKeys(target);
  },
  getPrototypeOf(target) {
    return !note(this.run, `${this.own}.prototype`) && Reflect.getPrototypeOf(target);
  },
  setPrototypeOf(target, prototype) {
    return !note(this.run, `${this.own}.prototype=${show(prototype, 1)}`) && Reflect.setPrototypeOf(target, prototype);
  },
  isExtensible(target) {
    return !note(this.run, `${this.own}.extensible`) && Reflect.isExtensible(target);
  },
  preventExtensions(target) {
    return !note(this.run, `${this.own}.prevent`) && Reflect.preventExtensions(target);
  },
  apply(target, receiver, operands) {
    return !note(this.run, `${this.own}(${said(receiver, operands)})`) && Reflect.apply(target, receiver, operands);
  },
  construct(target, operands, from) {
    return !note(this.run, `new ${this.own}(${said(from, operands)})`) && Reflect.construct(target, operands, from);
  },
};
var said = (receiver, operands) => {
  let text = show(receiver, 1);
  for (const operand of operands) text += `,${show(operand, 1)}`;
  return text;
};
// The fields of a descriptor, each by its first letter.
var fieldsOf = (descriptor) => {
  let text = '';
  for (const key of ['value', 'get', 'set', 'writable', 'enumerable', 'configurable']) {
    if (key in descriptor) text += `${key[0]}:${show(descriptor[key], 1)} `;
  }
  return `{${text.slice(0, -1)}}`;
};
// A Proxy that says every operation on it. When a run changes what it works on, an array gets shorter, and another object has its last property no more, and a new one.
var traced = (target) => {
  const own = fresh('o');
  current.changes.push(() => {
    if (typeof target === 'function') return;
    if (Array.isArray(target)) return void Reflect.set(target, 'length', Math.min(target.length, 1));
    Reflect.deleteProperty(target, Reflect.ownKeys(target).at(-1));
    Reflect.set(target, 'z', 'new');
  });
  return name(new Proxy(target, { __proto__: traps, run: current, own }), own);
};
// A Proxy whose handler has one trap, which gives this, and one that is revoked.
var trapped = (trap, target, result) => new Proxy(target, { [trap]: calls(() => result) });
var revoked = (target) => {
  const { proxy, revoke } = Proxy.revocable(target, {});
  revoke();
  return proxy;
};
// An object of a kind for which a Proxy does not do: these properties of it say that they are read. What they give is what it had.
var watched = (object, keys) => {
  const [run, own] = [current, fresh('o')];
  for (const key of keys.split(' ').map((key) => (key.startsWith('@') ? Symbol[key.slice(1)] : key))) {
    const value = object[key];
    Object.defineProperty(object, key, { get: () => !note(run, `${own}.get:${keyText(key)}`) && value, configurable: true });
  }
  return name(object, own);
};
// An object whose `constructor` says what its methods make other objects with.
var specied = (object, maker) => watched(Object.assign(object, { constructor: traced({ [Symbol.species]: maker }) }), 'constructor');
// A function that says what it's called with. It gives its first operand back, or what it is told to, which can be made then.
var calls = (gives = (value) => value) => {
  const [run, own] = [current, fresh('f')];
  return name(function (...operands) {
    if (note(run, `${new.target === undefined ? '' : 'new '}${own}(${said(new.target === undefined ? this : new.target, operands)})`)) return false;
    const before = current;
    current = run;
    try {
      return Reflect.apply(gives, this, operands);
    } finally {
      current = before;
    }
  }, own);
};
// One that only says so, for what a job calls: nobody sees what comes out of a job that throws, and the host has its own way with it.
var hears = () => {
  const [run, own] = [current, fresh('h')];
  return name((...operands) => {
    run.log.push(`${own}(${said(undefined, operands)})@${round}`);
    seen += 1;
  }, own);
};
// One that gives these values one after the other, and the last one again and again.
var gives = (...values) => calls(() => (values.length > 1 ? values.shift() : values[0]));
// Objects that say how they're made a primitive value: with a method of their own for it, and with the two that all have.
var made = (value) => {
  const [run, own] = [current, fresh('p')];
  return name({ [Symbol.toPrimitive]: (hint) => !note(run, `${own}.${hint}`) && value }, own);
};
var older = (asNumber, asString) => {
  const [run, own] = [current, fresh('p')];
  return name({
    get valueOf() { return !note(run, `${own}.get:valueOf`) && (() => !note(run, `${own}.valueOf()`) && asNumber); },
    get toString() { return !note(run, `${own}.get:toString`) && (() => !note(run, `${own}.toString()`) && asString); },
  }, own);
};
// What a step of an iterator gives.
var step = (run, own, done, value) => ({
  get done() { return !note(run, `${own}.done`) && done; },
  get value() { return !note(run, `${own}.value`) && value; },
});
// An iterator that says when it is asked, and when somebody looks for its methods; what is iterated over and gives it; and the same for `for await`.
var steps = (...values) => {
  const [run, own] = [current, fresh('i')];
  const method = (key, gives) =>
    !note(run, `${own}.get:${key}`)
    && ((...sent) => !note(run, `${own}.${key}(${sent.map((value) => show(value, 1)).join()})`) && gives(...sent));
  return name({
    get next() { return method('next', () => step(run, own, values.length === 0, values.shift())); },
    get return() { return method('return', (value) => step(run, `${own}.return`, true, value)); },
    get throw() { return method('throw', (value) => step(run, `${own}.throw`, true, value)); },
  }, own);
};
var over = (iterator, key = Symbol.iterator) => {
  const [run, own] = [current, fresh('v')];
  return name({ get [key]() { return !note(run, `${own}.get:${keyText(key)}`) && (() => !note(run, `${own}()`) && iterator); } }, own);
};
var iterates = (...values) => over(steps(...values));
var awaits = (...values) => {
  const iterator = steps(...values);
  const waits = new Proxy(iterator, {
    get(target, key) {
      const method = Reflect.get(target, key);
      return typeof method === 'function' ? (...sent) => Promise.resolve(method(...sent)) : method;
    },
  });
  return over(name(waits, named.get(iterator)), Symbol.asyncIterator);
};
// Something with a `then`.
var later = (value, isRejected = false) => {
  const [run, own] = [current, fresh('t')];
  return name({ get then() { return !note(run, `${own}.get:then`) && ((resolve, reject) => !note(run, `${own}.then`) && (isRejected ? reject : resolve)(value)); } }, own);
};
// Maps and sets whose first entry goes, and which get a new one, when a run changes what it works on.
var mapped = (...entries) => {
  const map = new Map(entries);
  current.changes.push(() => {
    map.delete(entries[0]?.[0]);
    map.set('new', 0);
  });
  return map;
};
var setOf = (...values) => {
  const set = new Set(values);
  current.changes.push(() => {
    set.delete(values[0]);
    set.add('new');
  });
  return set;
};
// What the methods of sets ask of another one.
var like = (size, ...values) => {
  const keys = steps(...values);
  return traced({ size, has: calls((value) => values.includes(value)), keys: calls(() => keys) });
};
// Buffers and views of them that get smaller when a run changes what it works on, and one whose buffer is gone.
var resizable = (length, most) => {
  const buffer = new ArrayBuffer(length, { maxByteLength: most });
  new Uint8Array(buffer).fill(5);
  current.changes.push(() => buffer.resize(1));
  return buffer;
};
var viewOf = (length, own) => new DataView(resizable(length, 16), 0, own);
var viewed = (Kind, length, ...values) => {
  const size = Kind.BYTES_PER_ELEMENT;
  const buffer = new ArrayBuffer(size * values.length, { maxByteLength: 64 });
  const view = new Kind(buffer, 0, length);
  view.set(values);
  current.changes.push(() => buffer.resize(size));
  return view;
};
var gone = (view) => {
  view.buffer.transfer();
  return view;
};
// What is done with what a call gives: an iterator is asked some times, or left behind its first step, and properties are read one after the other.
var asked = (iterator, times = 4, ...sent) => {
  const results = [];
  for (let i = 0; i < times; i += 1) results.push(iterator.next(...sent));
  return results;
};
var left = (iterator, ...sent) => [iterator.next(), iterator.return(...sent), iterator.next()];
var several = (value, keys) => keys.split(' ').map((key) => `${key}:${show(value[key])}`).join(' ');

// A run. What a promise settles to is there some rounds later.
var then = Promise.prototype.then;
var start = (call, at, way) => {
  const run = { log: [], at, way, changes: [], made: 0, end: undefined };
  current = run;
  let value;
  try {
    value = call();
  } catch (error) {
    run.end = `throws ${show(error)}`;
    return run;
  }
  const settled = (how) => (own) => {
    run.end = `${how}@${round} ${show(own)}`;
    seen += 1;
  };
  isLooking = true;
  try {
    then.call(value, settled('fulfilled'), settled('rejected'));
    run.end = 'never settled';
  } catch {
    run.end = show(value);
  }
  isLooking = false;
  return run;
};
// Until nothing has been seen for some rounds.
var wait = async () => {
  round = 0;
  let last = seen;
  for (let quiet = 0; quiet < 6; quiet += 1) {
    await null;
    round += 1;
    if (seen !== last) quiet = 0;
    last = seen;
  }
};
// The operations that go another way: of those that say the same but for their numbers the first two and the last.
var placesOf = (log) => {
  const kinds = new Map();
  for (const [at, what] of log.entries()) {
    let kind = '';
    for (const c of what) if (c < '0' || c > '9') kind += c;
    const places = kinds.get(kind);
    if (places === undefined) kinds.set(kind, [at]);
    else places[Math.min(places.length, 2)] = at;
  }
  return [...kinds.values()].flat().sort((a, b) => a - b).slice(0, MOST);
};
var MOST = 40;
var every = async (call) => {
  let waiting = wait();
  const whole = start(call, Infinity, 'whole');
  await waiting;
  const ways = whole.changes.length === 0 ? ['throw', 'false'] : ['throw', 'false', 'change'];
  waiting = wait();
  const runs = placesOf(whole.log).flatMap((at) => ways.map((way) => start(call, at, way)));
  await waiting;
  // Where more is done behind the error, that can throw as well.
  waiting = wait();
  const again = runs.filter(({ way, log, at }) => way === 'throw' && log.length > at + 1);
  runs.push(...again.map(({ at }) => start(call, at, 'all')));
  await waiting;
  // A run goes by the operation that goes another way in it, and by which of those that say the same this is.
  const [names, counts] = [[], new Map()];
  for (const what of whole.log) {
    const count = (counts.get(what) ?? 0) + 1;
    counts.set(what, count);
    names.push(count === 1 ? what : `${what}#${count}`);
  }
  const lines = [`whole ¦ ${whole.end} ¦ ${whole.log.join(' · ')}`];
  for (const { way, at, end, log } of runs) lines.push(`${way} ${names[at]} ¦ ${end} ¦ ${log.slice(at + 1).join(' · ')}`);
  return lines.join('\n');
};
var turn = Promise.resolve();
var say = (call) => {
  turn = turn.then(() => {
    named = new Map();
    return every(call);
  }).then(print, (error) => print(`this line is wrong: ${typeof error === 'string' ? error : `${error.name}: ${error.message}`}`));
};
