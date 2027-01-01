// not yet: v8
// The getter `flags` asks for `unicodeSets` before `sticky` (§22.2.6.4). V8 asks the other way round.
const asked = [];
const flags = Reflect.getOwnPropertyDescriptor(RegExp.prototype, 'flags').get.call(new Proxy({}, { get(target, key) { asked.push(key); return true; } }));
log(flags, ...asked);
/* v8:
"dgimsuvy" "hasIndices" "global" "ignoreCase" "multiline" "dotAll" "unicode" "sticky" "unicodeSets"
spidermonkey, javascriptcore, test262:
"dgimsuvy" "hasIndices" "global" "ignoreCase" "multiline" "dotAll" "unicode" "unicodeSets" "sticky"
*/
