// not yet: javascriptcore
// The name of a bound function is that of its target with `bound ` in front (§20.2.3.2). When the target has its name from a key in brackets, JavaScriptCore finds none, though it has one when it is asked: for a
// property, a method, an accessor and a field. It finds one that the function has of its own, that a plain key or a variable gave, or that was defined later.
const symbol = Symbol('s');
const object = { ['a']: function () { }, ['m']() { }, get ['g']() { return 1; }, [symbol]: () => 1, ['own']: function own() { }, plain: function () { }, ['later']: function () { } };
Object.defineProperty(object.later, 'name', { value: 'defined' });
const field = new class { ['f'] = function () { }; }().f, variable = function () { };
const all = [object.a, object.m, Object.getOwnPropertyDescriptor(object, 'g').get, object[symbol], field, object.own, object.plain, object.later, variable];
for (const target of all) log(target.name, target.bind().name);
/* v8, spidermonkey, test262:
"a" "bound a"
"m" "bound m"
"get g" "bound get g"
"[s]" "bound [s]"
"f" "bound f"
"own" "bound own"
"plain" "bound plain"
"defined" "bound defined"
"variable" "bound variable"
javascriptcore:
"a" "bound "
"m" "bound "
"get g" "bound get "
"[s]" "bound "
"f" "bound "
"own" "bound own"
"plain" "bound plain"
"defined" "bound defined"
"variable" "bound variable"
*/
