// mode: strict
// not yet: v8
// An async generator waits for what its `return` is given before it goes on, and when that rejects, its `yield*` gets a throw: it calls `throw` of the inner iterator, or closes it where it has none (§27.6.3.7, §15.5.5).
// V8 calls `next` of the inner iterator with the reason, and goes on. At a `yield` the reason is thrown in all of them.
const inner = (asked, names) => {
  const own = { [Symbol.asyncIterator]() { return this; }, next(value) { asked.push('next', value); return { value: 1, done: false }; } };
  for (const name of names) own[name] = (value) => { asked.push(name, value); return { value, done: true }; };
  return own;
};
const say = async (label, asked, generator) => {
  const given = [];
  for (const [name, value] of [['next'], ['return', Promise.reject('mine')], ['next', 'on']]) {
    try { given.push((await generator[name](value)).done); } catch (error) { given.push(error.name ?? error); }
  }
  log(label, given.join(), asked.join());
};
(async () => {
  for (const names of [[], ['return'], ['throw'], ['return', 'throw']]) {
    const asked = [];
    await say(names.join() || 'next', asked, (async function* () { yield* inner(asked, names); })());
  }
  const asked = [];
  await say('yield', asked, (async function* () { try { yield 1; } catch (error) { asked.push('caught', error); } yield 2; })());
})();
/* v8:
"next" "false,false,false" "next,,next,mine,next,on"
"return" "false,false,false" "next,,next,mine,next,on"
"throw" "false,false,false" "next,,next,mine,next,on"
"return,throw" "false,false,false" "next,,next,mine,next,on"
"yield" "false,false,true" "caught,mine"
spidermonkey, javascriptcore, test262:
"next" "false,TypeError,true" "next,"
"return" "false,TypeError,true" "next,,return,"
"throw" "false,true,true" "next,,throw,mine"
"return,throw" "false,true,true" "next,,throw,mine"
"yield" "false,false,true" "caught,mine"
*/
