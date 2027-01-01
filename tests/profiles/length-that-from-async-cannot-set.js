// mode: strict
// not yet: v8
// At the end `Array.fromAsync` sets the length of what it has made, and throws where that can't be set (`array.fromasync`, step 5.h.iv.1). V8 doesn't where a Proxy says so. It does for an object that has a length of its own.
const refusing = function () { return new Proxy({}, { set: (target, key, value) => key !== 'length' && Reflect.set(target, key, value) }); };
const fixed = function () { return Object.defineProperty({}, 'length', { value: 7 }); };
const settled = async (label, promise) => {
  try {
    await promise;
    log(label, 'fulfilled');
  } catch (error) {
    log(label, error.name);
  }
};
const all = async () => {
  for (const [name, maker] of [['a proxy', refusing], ['an object', fixed]]) {
    await settled(`${name}, values`, Array.fromAsync.call(maker, [1]));
    await settled(`${name}, no value`, Array.fromAsync.call(maker, []));
    await settled(`${name}, like an array`, Array.fromAsync.call(maker, { length: 1, 0: 1 }));
    await settled(`${name}, from`, (async () => Array.from.call(maker, [1]))());
  }
};
all();
/* v8:
"a proxy, values" "fulfilled"
"a proxy, no value" "fulfilled"
"a proxy, like an array" "fulfilled"
"a proxy, from" "TypeError"
"an object, values" "TypeError"
"an object, no value" "TypeError"
"an object, like an array" "TypeError"
"an object, from" "TypeError"
spidermonkey, javascriptcore, test262:
"a proxy, values" "TypeError"
"a proxy, no value" "TypeError"
"a proxy, like an array" "TypeError"
"a proxy, from" "TypeError"
"an object, values" "TypeError"
"an object, no value" "TypeError"
"an object, like an array" "TypeError"
"an object, from" "TypeError"
*/
