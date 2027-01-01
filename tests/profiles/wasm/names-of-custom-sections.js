// not yet: v8, spidermonkey, javascriptcore
// The name that `customSections` is asked for is a `DOMString`, and a section has it when the UTF-8 of its own name gives this string (WebAssembly JavaScript Interface §5.1, `customSections`, step 3): U+FFFD is a name like another, and
// a surrogate that is alone is the name of none.
const withSection = (...name) => new WebAssembly.Module(Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, 0, name.length + 2, name.length, ...name, 42));
const found = (module, name) => WebAssembly.Module.customSections(module, name).length;
const replacement = withSection(0xef, 0xbf, 0xbd);
log(found(replacement, "\uFFFD"), found(replacement, "\uD800"), found(replacement, "\uDC01"), found(replacement, ""));
const pair = withSection(0xf0, 0x9f, 0x98, 0x80);
log(found(pair, "\u{1F600}"), found(pair, "\uFFFD"), found(pair, "\uD83D"), found(pair, "\uFFFD\uFFFD"));
/* v8, javascriptcore:
1 0 0 0
1 0 0 0
spidermonkey:
1 1 1 0
1 0 0 0
test262:
throws ReferenceError
*/
