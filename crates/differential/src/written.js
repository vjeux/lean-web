// What only programs that nobody wrote use, behind `prelude.js`: the grammar (`grammar.txt`) puts these around what an engine is known to do otherwise. The kept programs of `tests/profiles/` run without it, for they
// show just that, and have names of their own.

// JavaScriptCore has a tag on the prototype of what `Iterator.from` makes, which is read-only, so a program couldn't give such an iterator another one (known: prototype-of-a-wrapped-iterator).
delete Reflect.getPrototypeOf(Iterator.from({ next() {} }))[Symbol.toStringTag];

// The same with a `get` trap in any case, which answers SpiderMonkey when it asks for `toSource` to write a message (known: to-source-for-a-message).
function proxyWithGet(object, handler) {
  const { get } = handler;
  handler.get = function (target, key) {
    return key === 'toSource' ? () => '' : Reflect.apply(get ?? Reflect.get, this, arguments);
  };
  return proxy(object, handler);
}

// What a `for-in` of a program goes over: an object of its own with the keys that a `for-in` over the value gives. The standard leaves open
// what comes when the loop changes the value or its prototypes (known: for-in-while-the-prototype-changes), in which order a Proxy
// among them is asked (known: for-in-over-a-proxy), and what there is below a TypedArray (known: for-in-below-a-typed-array).
function listed(value) {
  const keys = Object.create(null);
  let object = Object(value), hasView = false;
  while (object !== null && !traces.has(object)) {
    hasView ||= ArrayBuffer.isView(object);
    object = Reflect.getPrototypeOf(object);
  }
  if (object === null) for (const key in value) if (!hasView || Object.hasOwn(value, key)) keys[key] = true;
  return keys;
}

// The same value, but the global object.
function unlessGlobal(value) {
  return value === globalThis ? undefined : value;
}

// The same value, in a place where it is used.
function same(value) {
  return value;
}

// What can stand behind `instanceof`: an object that is no function and inherits from one is none there for JavaScriptCore
// (known: instanceof-with-no-function).
function own(value) {
  return typeof value === 'object' && value !== null && Symbol.hasInstance in value ? Object : value;
}

// What `Object` makes of a value, but for a String: JavaScriptCore lets what inherits from its object write the characters (known: index-of-a-string-below).
function boxed(value) {
  return Object(typeof value === 'string' ? value.length : value);
}


var valueOfText = String.prototype.valueOf;
// What a program can write an index into. JavaScriptCore also looks behind the nearest prototype that has the index, for a setter, a Proxy or what is read-only
// (known: index-found-below-another-one): so an object whose prototype has an index, and is not the last one but for a built-in object, is none.
function near(value) {
  const isPlain = (object) => object !== null && !traces.has(object) && !builtIn.has(object);
  const isText = (object) => { try { Reflect.apply(valueOfText, object, []); return true; } catch { return false; } };
  const hasIndex = (object) => Reflect.ownKeys(object).some((key) => typeof key === 'string' && String(key >>> 0) === key);
  let object = Object(value);
  if (!isPlain(object)) return value;
  for (object = Reflect.getPrototypeOf(object); isPlain(object); object = Reflect.getPrototypeOf(object)) {
    // JavaScriptCore writes the characters of a String that an object inherits, too (known: index-of-a-string-below).
    if (isText(object)) return [];
    const behind = Reflect.getPrototypeOf(object);
    if (hasIndex(object) && behind !== null && !builtIn.has(behind)) return [];
  }
  return value;
}

// What `Object.assign` writes to as an assignment does: nothing that has, or inherits, an index with a getter or a setter or one that is read-only, for JavaScriptCore defines an index instead
// (known: assign-to-an-index), and nothing where an assignment itself looks too far (known: index-found-below-another-one).
function assignable(value) {
  const isWritable = (object, key) => String(key >>> 0) !== key || Reflect.getOwnPropertyDescriptor(object, key).writable;
  for (let object = Object(value); object !== null && !traces.has(object); object = Reflect.getPrototypeOf(object)) {
    if (!Reflect.ownKeys(object).every((key) => typeof key === 'symbol' || isWritable(object, key))) return {};
  }
  return near(value);
}

// What has the `apply` of a function and can be called: JavaScriptCore reads the arguments before it looks (known: arguments-read-before-the-function-is-looked-at).
function callable(value) {
  return typeof value === 'object' && value !== null ? Object : value;
}

// A list of arguments that no engine refuses by its length alone (known: length-before-the-arguments-are-read): with a Proxy among what it is made of, its length can be another one each time.
function short(value) {
  let object = value;
  while (typeof object === 'object' && object !== null && !traces.has(object)) object = Reflect.getPrototypeOf(object);
  return object === null && !(Reflect.get(Object(value), 'length') > 1000) ? value : typeof value === 'object' && value !== null ? [value] : value;
}

// What V8 can freeze whole, and takes for frozen only when it is: no array that has nothing and can not be extended already (known: length-of-a-frozen-array).
function extensible(value) {
  return Array.isArray(value) && !Object.isExtensible(value) && Reflect.ownKeys(value).length < 2 ? {} : listable(value);
}

// Nothing that is a TypedArray and can not be extended: V8 takes it for sealed (known: typed-array-that-is-sealed).
function untyped(value) {
  return ArrayBuffer.isView(value) && !Object.isExtensible(value) ? {} : listable(value);
}

// A function whose properties have an order that the standard gives: none of the built-in ones, for which that is the implementation's own (§18). SpiderMonkey makes them as they are asked for
// (known: function-properties-as-asked-for).
function ordinary(value) {
  return typeof value === 'function' && !builtIn.has(value) ? value : {};
}


// An object whose keys a `for-in` finds alike everywhere: without a Proxy, a TypedArray or a built-in object among its prototypes but for the last one. What it finds is not changed while it runs
// (known: for-in-over-a-proxy, for-in-while-the-prototype-changes, for-in-below-a-typed-array).
function plain(value) {
  for (let object = value; ; object = Reflect.getPrototypeOf(object)) {
    if (object === null || object === undefined) return value ?? {};
    if (typeof object !== 'object' || traces.has(object) || ArrayBuffer.isView(object)) return {};
    if (builtIn.has(object)) return object === value ? {} : value;
  }
}

// What a `with` has for V8: it cannot change, and nobody sees how often and in which order it is asked (known: with-asks-once, with-initializer-first, name-found-again-for-the-write).
function frozen(value) {
  return Object.freeze(Reflect.getPrototypeOf(value) === Object.prototype && !(Symbol.unscopables in value) ? value : {});
}

// A value that has properties (known: key-before-a-base-that-is-none, target-before-the-value-is-looked-at).
function some(value) {
  return value ?? {};
}

// A key that is converted without anybody seeing it (known: key-converted-twice).
function primitive(key) {
  return typeof key === 'symbol' ? key : typeof key === 'object' || typeof key === 'function' ? 'a' : key;
}


// A function that is no Proxy, whose prototype nobody sees being asked for (known: bind-asks-for-the-prototype-last), with its name defined once more: JavaScriptCore finds none that came from a key in brackets
// (known: bound-function-of-one-with-a-computed-name).
function untraced(value) {
  if (typeof value !== 'function' || traces.has(value)) return () => 1;
  const name = Reflect.getOwnPropertyDescriptor(value, 'name');
  return name === undefined || !('value' in name) || Reflect.defineProperty(value, 'name', name) && name.configurable ? value : () => 1;
}

// What a class can extend: a constructor whose `prototype` is an object or null and says nothing when it is asked for. V8 computes the keys of the class before it looks (known: class-keys-before-heritage).
function heritage(value) {
  if (typeof value !== 'function' || traces.has(value)) return Object;
  const own = Reflect.getOwnPropertyDescriptor(value, 'prototype');
  if (own === undefined || !('value' in own) || typeof own.value !== 'object' && typeof own.value !== 'function') return Object;
  try { Reflect.construct(Object, [], value); } catch { return Object; }
  return value;
}

// SpiderMonkey and V8 refuse an array by its length alone, before they ask for an element (known: long-array-before-its-elements). The semantics would not come to the end of one in the steps that it has.
var joinShort = Array.prototype.join;
Array.prototype.join = function join(separator) {
  let object = Object(this), own;
  while (object !== null && !traces.has(object) && (own = Reflect.getOwnPropertyDescriptor(object, 'length')) === undefined) object = Reflect.getPrototypeOf(object);
  if (object === null || typeof own?.value === 'number') {
    if (own?.value > 1048576) throw 'a long array';
    return Reflect.apply(joinShort, this, [separator]);
  }
  // Somebody sees that the length is asked for: it is, once, and then the elements are.
  if (joining.has(this)) throw 'an array in itself';
  const length = +this.length;
  if (length > 1048576) throw 'a long array';
  joining.add(this);
  try {
    return Reflect.apply(joinShort, new Proxy({}, { get: (_, key) => (key === 'length' ? length : this[key]) }), [separator]);
  } finally {
    joining.delete(this);
  }
};

// A promise that nothing waits for: how many jobs it takes is another number in JavaScriptCore (known: finally-takes-other-jobs). What its function does is seen all the same.
function left(promise) {
  promise.catch(() => 0);
  return Promise.resolve('left');
}

// The values of an iterable, none of which throws or rejects any more (known: from-async-closes-twice, from-async-rejects-later).
function settled(values) {
  return Array.from(values, (value) => (typeof value === 'object' || typeof value === 'function' ? 'an object' : value));
}

// A Proxy whose prototypes have `toSource`, so that SpiderMonkey finds it without asking for more (known: to-source-for-a-message).
Object.defineProperty(Object.prototype, 'toSource', { value: () => '', writable: true, configurable: true });
function proxyWithSource(object, handler) {
  let last = targetFor(object);
  while (last !== null && last !== Object.prototype && !traces.has(last)) last = Reflect.getPrototypeOf(last);
  return handler.get || last !== Object.prototype ? proxyWithGet(object, handler) : proxy(object, handler);
}

// A constructor with no Proxy among what it inherits from (known: super-before-super-of-a-proxy).
function direct(value) {
  let object = value;
  while (typeof object === 'function' && !traces.has(object)) object = Reflect.getPrototypeOf(object);
  return object === Object.prototype || typeof value !== 'function' ? value : Object;
}

// What a literal can begin with as a spread: V8 reads an object there in the order in which its properties were made, and a symbol before a name that came later (known: spread-with-a-symbol-in-front).
function unmixed(value) {
  if (typeof value !== 'object' && typeof value !== 'function' || value === null || traces.has(value)) return value;
  const kinds = new Set(Reflect.ownKeys(value).map((key) => typeof key));
  return kinds.size > 1 ? {} : value;
}
