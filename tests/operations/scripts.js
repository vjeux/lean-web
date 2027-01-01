// Scripts (HTML §8.1.4): which run, in which order, and what becomes of what they throw; import maps and how a module specifier becomes a URL (§8.1.5); and what a module is told of itself (§8.1.6.7).
// What a browser says of an error is its own, so the cases show what an event has beside its message.
const root = () => { if (document.documentElement === null) document.append(document.createElement("html")); return document.documentElement; };
const made = (name, attributes, text) => { const e = document.createElement(name); for (const [key, value] of Object.entries(attributes)) e.setAttribute(key, value); e.textContent = text; return e; };
const put = (text, attributes = {}) => { const e = made("script", attributes, text); root().append(e); return e; };
// What a case notes, in this order. A script of a page sees it by its name.
globalThis.seen = [];
const noting = (body) => () => { seen = []; const then = body(); const all = seen; return then === undefined ? all.join(" ") : then; };
const value = (x) => x === undefined ? "undefined" : x === null ? "null" : x instanceof Error ? x.name : typeof x === "object" ? "object" : String(x);
// Runs steps with a listener for what nothing caught.
const errorsOf = (steps, answer = () => {}) => { const listener = (event) => { seen.push(`error(${value(event.error)})`); answer(event); event.preventDefault(); }; addEventListener("error", listener); try { steps(); } finally { removeEventListener("error", listener); } };
// The same where a later task reports it.
const after = (steps, last = () => {}) => { const listener = (event) => { seen.push(`error(${value(event.error)})`); event.preventDefault(); }; seen = []; addEventListener("error", listener); return later([steps, () => { removeEventListener("error", listener); last(); }], () => seen.splice(0).join(" ")); };

// Which scripts run.
test("a script", noting(() => { put("seen.push(1)"); }));
test("a script runs once", noting(() => { const e = put("seen.push(1)"); root().append(e); }));
test("a clone of a script that ran", noting(() => { root().append(put("seen.push(1)").cloneNode(true)); }));
test("a clone of one that did not", noting(() => { root().append(made("script", {}, "seen.push(1)").cloneNode(true)); }));
test("a script that is in no document", noting(() => { const e = made("script", {}, "seen.push(1)"); document.createElement("div").append(e); seen.push("in none"); root().append(e); }));
test("a script without text gets some", noting(() => { const e = put(""); seen.push("empty"); e.append("seen.push(1)"); }));
test("a script without text gets an empty one first", noting(() => { const e = put(""); e.append(""); seen.push("empty"); e.append("seen.push(1)"); }));
test("a script gets its text in two parts", noting(() => { const e = put(""); e.append("seen.push(1);", "seen.push(2);"); e.append("seen.push(3)"); }));
test("text in a fragment", noting(() => { const e = put(""), f = document.createDocumentFragment(); f.append("seen.push(1);", "seen.push(2);"); e.append(f); }));
test("only the text of its children counts", noting(() => { const e = made("script", {}, "seen.push(1);"); const b = document.createElement("b"); b.textContent = "seen.push(2);"; e.append(b, document.createComment("seen.push(3);"), "seen.push(4);"); root().append(e); }));
for (const type of ["", "text/javascript", " TEXT/JavaScript ", "text/javascript;charset=utf-8", "text/jscript", "text/javascript1.5", "text/javascript1.6", "application/json", "javascript", "MODULES", "text/plain"]) test(`the type ${JSON.stringify(type)}`, noting(() => { put("seen.push(1)", { type }); }));
for (const language of ["", "JavaScript", "javascript1.2", "vbscript", "ecmascript", " javascript"]) test(`the language ${JSON.stringify(language)}`, noting(() => { put("seen.push(1)", { language }); }));
test("a type and a language", noting(() => { put("seen.push(1)", { type: "text/javascript", language: "vbscript" }); put("seen.push(2)", { type: "x", language: "javascript" }); }));
for (const [name, attributes] of Object.entries({ "nomodule": { nomodule: "" }, "for and event": { for: " Window ", event: "onload" }, "for and event()": { for: "window", event: " OnLoad() " }, "for another one": { for: "document", event: "onload" }, "for another event": { for: "window", event: "onclick" }, "for alone": { for: "x" }, "event alone": { event: "x" } })) test(name, noting(() => { put("seen.push(1)", attributes); }));
test("the type changes after it ran", noting(() => { const e = put("seen.push(1)", { type: "x" }); e.setAttribute("type", "text/javascript"); seen.push("changed"); e.remove(); root().append(e); }));
test("two scripts at once", noting(() => { root().append(made("script", {}, "seen.push(1)"), made("script", {}, "seen.push(2)")); }));
test("one removes the other", noting(() => { globalThis.other = made("script", {}, "seen.push(2)"); root().append(made("script", {}, "seen.push(1); other.remove()"), other); }));
test("one in the other's run", noting(() => { put("seen.push(1); { const e = document.createElement('script'); e.textContent = 'seen.push(2)'; document.documentElement.append(e); } seen.push(3);"); }));

// What a script sees.
test("the script that runs", noting(() => { const e = put("globalThis.found = document.currentScript"); seen.push(found === e, document.currentScript === null); }));
test("the script that runs, in each other", noting(() => { const e = put("globalThis.first = document.currentScript; { const e = document.createElement('script'); e.textContent = 'globalThis.second = document.currentScript'; document.documentElement.append(e); globalThis.inner = e; } globalThis.third = document.currentScript"); seen.push(first === e, second === inner, third === e); }));
test("the script that runs, in a shadow tree", noting(() => { const host = document.createElement("div"); root().append(host); host.attachShadow({ mode: "open" }).append(made("script", {}, "seen.push(document.currentScript === null)")); }));
test("the script that runs, when it throws", noting(() => { errorsOf(() => put("seen.push(document.currentScript !== null); throw 1")); seen.push(document.currentScript === null); }));
test("names of a script", noting(() => { put("var inScripts1 = 1; let inScripts2 = 2; function inScripts3() {}"); seen.push("inScripts1" in globalThis, "inScripts2" in globalThis, "inScripts3" in globalThis); put("seen.push(inScripts2)"); }));
test("a script is sloppy", noting(() => { put("seen.push(this === globalThis, (function () { return this === globalThis; })())"); }));
test("jobs wait for the script around", noting(() => { put("Promise.resolve().then(() => seen.push('job')); seen.push('script')"); seen.push("after"); return Promise.resolve().then === undefined ? "" : seen.join(" "); }));

// What nothing caught.
for (const thrown of ["new Error('a')", "new TypeError('b')", "1", "'x'", "null", "undefined", "{}", "Symbol.iterator", "1n"]) test(`a script throws ${thrown}`, noting(() => errorsOf(() => put(`seen.push(0); throw ${thrown === "{}" ? "({})" : thrown}; seen.push(1)`))));
test("a script that is none", noting(() => errorsOf(() => put("seen.push(0); a b"))));
test("a name twice", noting(() => { put("let inScripts4"); errorsOf(() => put("seen.push(0); let inScripts4")); }));
test("the next one runs all the same", noting(() => errorsOf(() => { put("throw 1"); put("seen.push(2)"); })));
test("reportError", noting(() => errorsOf(() => { for (const x of [new Error("a"), 1, null, undefined]) reportError(x); })));
test("reportError without a value", () => { try { reportError(); return "nothing"; } catch (e) { return e.name; } });
test("an error is an ErrorEvent", noting(() => errorsOf(() => put("throw 1"), (e) => seen.push(e instanceof ErrorEvent, e.cancelable, e.bubbles, e.composed, e.isTrusted, e.target === globalThis, e.type))));
test("a listener throws", noting(() => errorsOf(() => reportError(1), () => { seen.push("in it"); reportError(2); seen.push("behind it"); })));
test("a listener runs a script that throws", noting(() => errorsOf(() => reportError(1), () => { put("seen.push('script'); throw 2"); })));
test("after a listener threw", noting(() => { errorsOf(() => reportError(1), () => reportError(2)); errorsOf(() => reportError(3)); }));
const fields = (e) => JSON.stringify([e.type, e.message, e.filename, e.lineno, e.colno, value(e.error), e.cancelable]);
test("new ErrorEvent", () => fields(new ErrorEvent("a")));
test("new ErrorEvent with all", () => fields(new ErrorEvent("a", { message: 1, filename: "x", lineno: 2, colno: 3, error: 4, cancelable: true })));
test("new ErrorEvent with odd numbers", () => fields(new ErrorEvent("a", { lineno: -1, colno: 4294967298.7, filename: "\uD800", message: undefined, error: null })));
test("new ErrorEvent without a type", () => { try { return fields(new ErrorEvent()); } catch (e) { return e.name; } });

// Modules.
const MODULE = { type: "module" };
test("a module waits", () => after(() => { put("seen.push('module')", MODULE); seen.push("after"); }));
test("a module runs once", () => after(() => { const e = put("seen.push('module')", MODULE); e.remove(); root().append(e); }));
test("a module for browsers without modules", () => after(() => { put("seen.push('module')", { type: "module", nomodule: "" }); }));
test("the type of a module", () => after(() => { for (const type of ["MODULE", " module", "module "]) put(`seen.push(${JSON.stringify(type)})`, { type }); }));
test("what a module sees", () => after(() => { put("seen.push(this === undefined, document.currentScript === null, typeof import.meta, Object.getPrototypeOf(import.meta) === null, Object.keys(import.meta).join())", MODULE); }));
test("names of a module", () => after(() => { put("var inScripts5 = 1; seen.push('inScripts5' in globalThis)", MODULE); }));
test("a module waits for what it awaits", () => after(() => { put("seen.push(1); await null; seen.push(3)", MODULE); put("seen.push(2)", MODULE); }));
test("a module throws", () => after(() => { put("seen.push(0); throw 1; seen.push(2)", MODULE); }));
test("a module throws later", () => after(() => { put("seen.push(0); await null; throw 1", MODULE); }));
test("a module that is none", () => after(() => { put("seen.push(0); with (a) b", MODULE); }));
test("a module asks for a name that nothing says", () => after(() => { put("seen.push(0); import 'inScripts6'", MODULE); }));
test("import() of such a name", () => after(() => { put("import('inScripts7').then(() => seen.push('there'), (e) => seen.push(e.name))"); }));
test("import() with an attribute that nobody has", () => after(() => { put("import('data:text/javascript,1', { with: { a: 'b' } }).then(() => seen.push('there'), (e) => seen.push(e.name))"); }));
test("import() of a type that nobody has", () => after(() => { put("import('data:text/javascript,1', { with: { type: 'x' } }).then(() => seen.push('there'), (e) => seen.push(e.name))"); }));
test("import.meta.resolve", () => after(() => { put("const { resolve } = import.meta; seen.push(resolve.name, resolve.length, resolve('data:a'), resolve({ toString: () => 'data:b' })); try { new resolve('data:c'); } catch (e) { seen.push(e.name); } try { resolve(Symbol()); } catch (e) { seen.push(e.name); } try { resolve(); } catch (e) { seen.push(e.name); }", MODULE); }));

// Import maps. A page has one for all of its modules, and remembers what was resolved. So each case has names and hosts of its own, and a module that was there before its maps: `~` stands for the case in `~a` and in `https://~.test/`. A step is a map or a name that is resolved.
let many = 0;
const maps = (name, ...steps) => test(`map: ${name}`, () => {
  const own = `m${++many}`, out = [];
  const mine = (text) => text.replaceAll("~", own), plain = (text) => text.replaceAll(own, "~");
  const base = made("base", { href: mine("https://~.test/b/c") }, "");
  const listener = (event) => { out.push(`error(${value(event.error)})`); event.preventDefault(); };
  return later([() => {
    root().prepend(base);
    put(`globalThis.${own} = import.meta.resolve`, MODULE);
  }, () => {
    addEventListener("error", listener);
    for (const step of steps) {
      if (typeof step === "string") { try { out.push(`${step}=${plain(globalThis[own](mine(step)))}`); } catch (e) { out.push(`${step}=${e.name}`); } }
      else put(mine(Array.isArray(step) ? step[0] : JSON.stringify(step)), { type: "importmap" });
    }
    removeEventListener("error", listener);
    base.remove();
  }], () => out.join(" "));
});
maps("one", { imports: { "~a": "/x", "~b/": "/y/" } }, "~a", "~b/c", "~b", "~c", "/d", "./d", "../d", "d:e", "//f.test/");
maps("no map", "~a", "./a", "https://~.test/é", "https://[", "", "data:a");
maps("a prefix of what was resolved", "https://~.test/d/e", { imports: { "https://~.test/d/": "/z/" } }, "https://~.test/d/e", "https://~.test/d/f");
maps("what begins with what was resolved", "https://~.test/d", { imports: { "https://~.test/de": "/z", "https://~.test/d": "/w" } }, "https://~.test/de", "https://~.test/d");
maps("what was asked for in vain", "~a", { imports: { "~a": "/x", "~ab": "/y" } }, "~a", "~ab");
maps("a name that was resolved", { imports: { "~a": "/x" } }, "~a", { imports: { "~a": "/w", "~ab": "/y", "~a/": "/q/" } }, "~a", "~ab", "~a/b");
maps("a folder that was resolved", { imports: { "~a/": "/x/" } }, "~a/b", { imports: { "~a/b": "/w", "~a/bc": "/v", "~a/c": "/u", "~a/b/": "/t/" } }, "~a/b", "~a/bc", "~a/c", "~a/b/d");
maps("a longer folder in a later map", { imports: { "~a/": "/1/" } }, { imports: { "~a/b/": "/2/", "~a/b": "/3" } }, "~a/b/c", "~a/c", "~a/b");
maps("a shorter folder in a later map", { imports: { "~a/b/": "/2/" } }, { imports: { "~a/": "/1/" } }, "~a/b/c", "~a/c");
maps("a longer folder in a scope of a later map", { scopes: { "/b/": { "~a/": "/1/" } } }, { scopes: { "/b/": { "~a/b/": "/2/" } } }, "~a/b/c", "~a/c");
maps("a longer scope in a later map", { scopes: { "/": { "~a": "/1" } } }, { scopes: { "/b/": { "~a": "/2" } } }, "~a");
maps("a shorter scope in a later map", { scopes: { "/b/": { "~a": "/2" } } }, { scopes: { "/": { "~a": "/1" } } }, "~a");
maps("the page as a scope in a later map", { scopes: { "/b/": { "~a": "/2" } } }, { scopes: { "/b/c": { "~a": "/1" } } }, "~a");
maps("shorter folders", { imports: { "~a/b/c": "/x" } }, "~a/b/c", { imports: { "~a/b/": "/1/", "~a/": "/2/", "~a/b": "/3" } }, "~a/b/d", "~a/e", "~a/b");
maps("a shorter name", { imports: { "~ab": "/x" } }, "~ab", { imports: { "~a": "/y" } }, "~a", "~ab");
maps("scopes", { imports: { "~a": "/x" }, scopes: { "/b/": { "~a": "/s" }, "/": { "~a": "/r" } } }, "~a");
maps("a scope after resolving", { imports: { "~a": "/x" } }, "~a", { scopes: { "/b/": { "~a": "/s", "~ab": "/t" } } }, "~a", "~ab");
maps("a scope's folder after resolving", { imports: { "~a/b": "/x" } }, "~a/b", { scopes: { "/b/": { "~a/": "/y/" } } }, "~a/b", "~a/c");
maps("two maps with one name", { imports: { "~a": "/x" } }, { imports: { "~a": "/y", "~b": "/z" } }, "~a", "~b");
maps("two maps with one scope", { scopes: { "/b/": { "~a": "/1" } } }, { scopes: { "/b/": { "~a": "/2", "~b": "/3" } } }, "~a", "~b");
maps("null", { imports: { "~a": null, "~b/": "/no", "~c": 1, "~d": "x", "~e/": "/f/" } }, "~a", "~b/c", "~c", "~d", "~e/../g", "~e/%2e%2e/g");
maps("null in a scope", { imports: { "~a": "/x", "~b": "/y" }, scopes: { "/b/": { "~a": null } } }, "~a", "~b");
maps("names that are URLs", { imports: { "": "/x", "/x": "/1", "../y": "/2", "https://~.TEST/z": "/3", "./": "/4/" } }, "/x", "https://~.test/x", "../y", "https://~.test/z", "./q", "https://~.test/b/r", "");
maps("the longest folder", { imports: { "~a/": "/1/", "~a/b/": "/2/", "~a/b/c": "/3" } }, "~a/x", "~a/b/x", "~a/b/c", "~a/b/cd");
maps("out of the folder", { imports: { "~a/": "/x/y/" } }, "~a/../z", "~a/./z", "~a/b/../z", "~a//z", "~a/https://b.test/");
maps("a scheme that is not special", { imports: { "~:a/": "/1/", "~:b": "/2" } }, "~:a/x", "~:b", "~:c");
maps("addresses", { imports: { "~a": "https://b.test", "~b": "//c.test/", "~c": "../d", "~d": "data:text/javascript,1", "~f": "https://[", "~g/": "/h", "~i": "./", "~j": "" } }, "~a", "~b", "~c", "~d", "~f", "~g/h", "~i", "~j");
maps("one name twice", ['{"imports":{"~a":"/1","~a":"/2"}}'], "~a");
maps("two names of one URL", ['{"imports":{"/x":"/1","https://~.test/x":"/2","../x":"/3"}}'], "/x");
maps("folders and pages as scopes", { scopes: { "/b/c": { "~a": "/1" }, "/b": { "~a": "/2", "~b": "/3" } } }, "~a", "~b");
maps("three scopes", { scopes: { "/": { "~a": "/1", "~b": "/2", "~c": "/3" }, "/b/": { "~a": "/4", "~b": "/5" }, "/b/c": { "~a": "/6" } } }, "~a", "~b", "~c");
maps("no JSON", ["{"], [""], ["{/**/}"], "~a");
maps("no map at all", ["1"], ["[]"], ["null"], ['{"imports":1}'], ['{"imports":null}'], ['{"scopes":[]}'], ['{"integrity":1}'], "~a");
maps("a scope that is none", ['{"scopes":{"/b/":1}}'], ['{"scopes":{"https://[":1}}'], ['{"scopes":{"https://[":{}}}'], "~a");
maps("keys that nobody knows", { foo: 1, imports: { "~a": "/x" } }, "~a");
test("an import map with an address of its own", () => after(() => { const e = document.createElement("script"); e.setAttribute("type", "importmap"); e.setAttribute("src", "data:,{}"); e.addEventListener("error", (event) => seen.push(event.type, event.bubbles, event.cancelable)); e.addEventListener("load", () => seen.push("load")); root().append(e); seen.push("after"); }));
