// mode: strict
// not yet: javascriptcore
// `delete object?.[key]` deletes, also as the initializer of a field (§13.5.1.2). JavaScriptCore reads the property there and leaves it, when the `delete` is the whole initializer and has a `?.`.
const left = (code) => { const object = { a: 1 }; new Function('object', `new class { field = ${code}; }`)(object); return 'a' in object; };
for (const code of ["delete object?.['a']", "(delete object?.['a'])", 'delete object?.a', "delete object['a']", "[delete object?.['a']]", "!(delete object?.['a'])", "(() => delete object?.['a'])()"]) log(code, left(code));
/* v8, spidermonkey, test262:
"delete object?.['a']" false
"(delete object?.['a'])" false
"delete object?.a" false
"delete object['a']" false
"[delete object?.['a']]" false
"!(delete object?.['a'])" false
"(() => delete object?.['a'])()" false
javascriptcore:
"delete object?.['a']" true
"(delete object?.['a'])" true
"delete object?.a" true
"delete object['a']" false
"[delete object?.['a']]" false
"!(delete object?.['a'])" false
"(() => delete object?.['a'])()" false
*/
