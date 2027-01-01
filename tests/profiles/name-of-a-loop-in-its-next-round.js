// not yet: javascriptcore
// A `for` over values makes the names of its head anew for each round, and while the pattern binds them a name that it has not come to has no value (§14.7.5.7, step 6.g, §14.7.5.4). In JavaScriptCore it
// still has the one of the round before, so that a default behind which the name stands can read it, and write to it. A loop inside of another one begins anew, and so does a declaration in the body.
const shown = (name, body) => { let value; try { value = body(); } catch (error) { value = error.name; } log(name, value); };
const values = [{ a: 1, b: 2 }, {}];
shown('a default', () => { const all = []; for (const { a = b, b } of values) all.push(a); return all.join(); });
shown('with let', () => { const all = []; for (let { a = b, b } of values) all.push(a); return all.join(); });
shown('of an array', () => { const all = []; for (const [a = b, b] of [[1, 2], []]) all.push(a); return all.join(); });
shown('in an object', () => { const all = []; for (const { 0: a = b, length: b } in { x: 1, '': 2 }) all.push(a); return all.join(); });
shown('itself', () => { const all = []; for (const { b = b } of values) all.push(b); return all.join(); });
shown('a key', () => { const all = []; let i = 0; for (const { [i++ ? b : 'a']: a, b } of values) all.push(a); return all.join(); });
shown('a write', () => { const all = []; for (let { a = (b = 3), b = 4 } of values) all.push(a, b); return all.join(); });
shown('in an eval', () => { const all = []; for (const { a = eval('b'), b } of values) all.push(a); return all.join(); });
shown('in the first round', () => { const all = []; for (const { a = b, b } of [{}]) all.push(a); return all.join(); });
shown('in another loop', () => { const all = []; for (const value of values) for (const { a = b, b } of [value]) all.push(a); return all.join(); });
shown('in the body', () => { const all = []; for (const value of values) { const { a = b, b } = value; all.push(a); } return all.join(); });
shown('a function of the round before', () => { const all = []; for (const { a = all[0](), b } of [{ a: 1, b: 2 }, {}]) all.push(() => b, a); return all[3]; });
/* v8, spidermonkey, test262:
"a default" "ReferenceError"
"with let" "ReferenceError"
"of an array" "ReferenceError"
"in an object" "ReferenceError"
"itself" "ReferenceError"
"a key" "ReferenceError"
"a write" "ReferenceError"
"in an eval" "ReferenceError"
"in the first round" "ReferenceError"
"in another loop" "ReferenceError"
"in the body" "ReferenceError"
"a function of the round before" 2
javascriptcore:
"a default" "1,2"
"with let" "1,2"
"of an array" "1,2"
"in an object" "x,1"
"itself" "2,2"
"a key" "1,"
"a write" "1,2,3,4"
"in an eval" "1,2"
"in the first round" "ReferenceError"
"in another loop" "ReferenceError"
"in the body" "ReferenceError"
"a function of the round before" 2
*/
