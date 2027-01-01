// How `util.inspect` names an object by what it inherits from.
const util = require('node:util');
class Foo { constructor() { this.a = 1; } }
console.log(Object.create(null), Object.create({}), Object.create(Foo.prototype), new Foo());
const foo = new Foo();
Object.setPrototypeOf(Foo.prototype, null);
console.log(foo, util.format('%s', foo));
const bare = new (class Bar {})();
Object.setPrototypeOf(bare, null);
console.log(bare, Object.setPrototypeOf(new Map([[1, 2]]), null), Object.setPrototypeOf([1], null));
