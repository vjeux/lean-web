// What the language's own errors say, and that an error has a stack with its name and message in front.
const of = (what) => { try { what(); } catch (e) { return e; } };
for (const what of [() => null.x, () => nobody, () => undefined(), () => [].reduce((a) => a), () => new Array(-1), () => JSON.parse('{'), () => 1n + 1]) {
  const e = of(what);
  console.log(e.name, JSON.stringify(e.message));
}
const own = new Error('own');
console.log(typeof own.stack, String(own.stack).split('\n')[0], String(own.stack).split('\n').length > 1);
process.on('uncaughtException', (e) => { console.log('uncaught', e.name, JSON.stringify(e.message)); process.exitCode = 3; });
null.y;
