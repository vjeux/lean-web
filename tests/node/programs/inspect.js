// What `util.inspect` and `util.format` make of values.
const util = require('node:util');
class Point { constructor() { this.x = 1; this.y = [1, , 3]; } get z() { return 3; } }
console.log(util.inspect(new Point(), { showHidden: true }), new Point());
console.log(new Map([['a', { b: 1 }], [2, new Set([1])]]), [undefined, null, -0, 1n, Symbol('s'), 'it\'s']);
console.log(util.inspect({ a: { b: { c: { d: 1 } } } }), util.inspect({ a: { b: { c: { d: 1 } } } }, { depth: Infinity, compact: false }));
console.log(util.format('%s %d %i %f %j %o %%', 'a', '42', 4.9, '1.5', { x: 1 }, [1]), util.format(1, 2, '3'));
const loop = { name: 'loop' }; loop.self = loop;
console.log(loop, function named() {}, class A extends Point {}, new Date(0), /a/gi, Object.create(null));
console.log(util.inspect('a'.repeat(3)), util.isDeepStrictEqual({ a: [1] }, { a: [1] }), util.inspect(new Uint8Array(3)), [1.5, 'x', { a: 1 }]);
console.log(Array.from({ length: 120 }, (_, i) => i));
