// What a `Document` gives of its tree (HTML §3.1.7). Each case makes a document of its own. A case shows a String as JSON has it.
const shown = (body) => () => JSON.stringify(body());
const named = (body) => { try { return body() ?? null; } catch (e) { return e.name; } };
const page = (text) => new DOMParser().parseFromString(text, "text/html");
const SVG = "http://www.w3.org/2000/svg", HTML = "http://www.w3.org/1999/xhtml";
const of = (x) => x === undefined ? "undefined" : x === null ? "null" : x instanceof HTMLCollection ? [...x].map(of) : x.localName ? `${x.localName}${x.id ? `#${x.id}` : ""}${x.getAttribute("name") ? `.${x.getAttribute("name")}` : ""}` : String(x);
const inside = (d) => d.documentElement?.innerHTML ?? null;

// `title`.
for (const [name, text] of [["an empty one", ""], ["one in the head", "<title>a</title>"], ["one with white space", "<title> a \n\t b\u00a0\f c </title>"], ["one in the body", "<body><title>c</title>"], ["two", "<title>a</title><title>b</title>"], ["one with markup", "<title>a<b>c</b></title>"], ["one of SVG in HTML", "<svg><title>s</title></svg>"], ["one of SVG before one of HTML", "<svg><title>s</title></svg><title>h</title>"]]) {
  test(`title of ${name}`, shown(() => page(text).title));
  test(`title set in ${name}`, shown(() => { const d = page(text); d.title = " x  y "; return [d.title, inside(d)]; }));
}
test("title of elements in a title", shown(() => { const d = page("<title>a</title>"); const t = d.head.firstChild; t.append(d.createElement("b"), "c"); t.childNodes[1].append("no"); return d.title; }));
test("title set over elements", shown(() => { const d = page("<title>a</title>"); d.head.firstChild.append(d.createElement("b"), "c"); d.title = "x"; return d.head.firstChild.childNodes.length; }));
test("title set to nothing", shown(() => { const d = page("<title>a</title>"); d.title = ""; return [d.title, d.head.firstChild.childNodes.length]; }));
test("title set without a head", shown(() => { const d = page(""); d.head.remove(); d.title = "x"; return [d.title, inside(d)]; }));
test("title set without a head, with a title", shown(() => { const d = page("<body><title>a</title>"); d.head.remove(); d.title = "x"; return [d.title, inside(d)]; }));
test("title without an element", shown(() => { const d = page(""); d.documentElement.remove(); d.title = "x"; return [d.title, d.childNodes.length]; }));
const drawing = () => document.implementation.createDocument(SVG, "svg");
test("title of SVG", shown(() => { const d = drawing(); const a = d.title; d.title = " x  y "; const b = [d.title, d.documentElement.childNodes.length, d.documentElement.firstChild.namespaceURI]; d.title = "z"; return [a, ...b, d.title, d.documentElement.childNodes.length]; }));
test("title of SVG before other elements", shown(() => { const d = drawing(); d.documentElement.append(d.createElementNS(SVG, "g"), d.createElementNS(HTML, "title")); d.title = "x"; return [...d.documentElement.childNodes].map((n) => `${n.localName} ${n.textContent}`); }));
test("title of SVG in a group", shown(() => { const d = drawing(); const g = d.createElementNS(SVG, "g"), t = d.createElementNS(SVG, "title"); t.append("x"); g.append(t); d.documentElement.append(g); return d.title; }));
test("title of another root", shown(() => { const d = document.implementation.createDocument("urn:x", "svg"); d.title = "x"; return [d.title, d.documentElement.childNodes.length]; }));
test("title of another root with a title of HTML", shown(() => { const d = document.implementation.createDocument("urn:x", "a"); const t = d.createElementNS(HTML, "title"); t.append("x"); d.documentElement.append(t); const a = d.title; d.title = "y"; return [a, d.title]; }));
test("title of a root of HTML that is no html", shown(() => { const d = document.implementation.createDocument(HTML, "p"); d.title = "x"; return [d.title, d.documentElement.childNodes.length]; }));

// `head` and `body`.
for (const [name, text] of [["an empty page", ""], ["a frameset", "<frameset>"], ["a body with one in it", "<body><body>"]]) test(`head and body of ${name}`, shown(() => { const d = page(text); return [of(d.head), of(d.body)]; }));
test("head and body of other children", shown(() => { const d = page(""); const html = d.documentElement; html.replaceChildren(d.createElement("p"), d.createElementNS(SVG, "head"), d.createElementNS(SVG, "body"), d.createElement("frameset"), d.createElement("body"), d.createElement("head")); return [of(d.head), d.head.namespaceURI, of(d.body)]; }));
test("head and body of another root", shown(() => { const d = document.implementation.createDocument(HTML, "p"); d.documentElement.append(d.createElementNS(HTML, "head"), d.createElementNS(HTML, "body")); return [of(d.head), of(d.body)]; }));
test("head is not to be set", shown(() => { "use strict"; const d = page(""); return named(() => { d.head = d.createElement("head"); return "set"; }); }));
for (const [name, value] of [["null", () => null], ["an element with another name", (d) => d.createElement("div")], ["a body", (d) => d.createElement("body")], ["a frameset", (d) => d.createElement("frameset")], ["a body of SVG", (d) => d.createElementNS(SVG, "body")], ["the same one", (d) => d.body], ["a body of another document", () => page("x").body], ["a String", () => "x"]]) {
  test(`body set to ${name}`, shown(() => { const d = page("<p>1"); const r = named(() => { d.body = value(d); return "set"; }); return [r, inside(d)]; }));
}
test("body set where there is none", shown(() => { const d = page(""); d.body.remove(); const b = d.createElement("body"); d.body = b; return [d.body === b, inside(d)]; }));
test("body set without a root", shown(() => { const d = page(""); d.documentElement.remove(); return [d.body, d.head, named(() => { d.body = d.createElement("body"); return "set"; })]; }));
test("body set in another root", shown(() => { const d = document.implementation.createDocument(HTML, "p"); const r = named(() => { d.body = d.createElementNS(HTML, "body"); return "set"; }); return [r, d.body, d.documentElement.childNodes.length]; }));

// The collections.
const MANY = "<a href=x>1</a><a>2</a><a href>3</a><map><area href=y><area></map><a name=z>4</a><a name>5</a><img><image><embed><object></object><form></form><script></script><svg><a href=q></a><script></script><form></form></svg><p name=z>6</p><div name=z></div>";
const COLLECTIONS = ["images", "embeds", "plugins", "links", "forms", "scripts", "anchors", "applets"];
for (const name of COLLECTIONS) test(`what is in ${name}`, shown(() => { const all = page(MANY)[name]; return [Object.prototype.toString.call(all), all.length, [...all].map((e) => e.namespaceURI === HTML ? of(e) : "another")]; }));
test("each time the same object", shown(() => { const d = page(MANY); return [COLLECTIONS.map((name) => d[name] === d[name]), d.embeds === d.plugins, d.images === d.embeds, page("").images === page("").images]; }));
test("a collection follows the tree", shown(() => { const d = page(""); const all = d.images, before = all.length; d.body.innerHTML = "<img id=a><p><img id=b></p>"; const then = [...all].map(of); d.body.firstChild.remove(); return [before, then, [...all].map(of), all.a ?? null, of(all.b)]; }));
test("links follow the attribute", shown(() => { const d = page("<a id=a>"); const all = d.links, a = d.body.firstChild, out = [all.length]; a.setAttribute("href", ""); out.push(all.length); a.removeAttribute("href"); out.push(all.length); a.setAttributeNS("urn:x", "x:href", ""); out.push(all.length); return out; }));
test("getElementsByName", shown(() => { const d = page("<a name=z>1</a><p name=z>2</p><svg name=z></svg><b name=Z></b><i id=z></i>"); d.body.append(d.createElementNS("urn:x", "q")); d.body.lastChild.setAttribute("name", "z"); const all = d.getElementsByName("z"); return [Object.prototype.toString.call(all), [...all].map(of), all === d.getElementsByName("z"), all === d.getElementsByName("Z"), d.getElementsByName("").length]; }));
test("getElementsByName follows the tree", shown(() => { const d = page(""); const all = d.getElementsByName("z"); const before = all.length; d.body.innerHTML = "<p name=z><b name=z></b>"; const then = all.length; d.body.firstChild.setAttribute("name", "y"); return [before, then, all.length]; }));
test("getElementsByName of a name that is empty", shown(() => { const d = page("<p name><b name=''></b><i></i>"); return d.getElementsByName("").length; }));
test("getElementsByName without a name", shown(() => named(() => page("").getElementsByName())));
test("what does nothing", shown(() => { const d = page("x"); return [d.clear() ?? null, d.captureEvents() ?? null, d.releaseEvents() ?? null, inside(d)]; }));

// The names. They are asked of the page's own document, for Chromium gives none to a document without a window.
const here = (text, read) => { const root = document.createElement("div"); (document.documentElement ?? document).append(root); root.innerHTML = text; try { return read(document, root); } finally { root.remove(); } };
const own = (d) => Object.getOwnPropertyNames(d).filter((name) => /^[a-h]$/.test(name));
const NAMES = ["<img name=a>", "<img id=a>", "<img id=a name=b>", "<img id=a name=''>", "<img id='' name=b>", "<form name=a></form>", "<form id=a></form>", "<embed name=a>", "<embed id=a>", "<object name=a></object>", "<object id=a></object>", "<object id=a name=b></object>", "<img name=a><img name=a>", "<img name=a><form name=a></form>", "<img id=a name=b><form name=a></form>", "<object id=a><embed name=b></object>", "<object id=a><object id=b></object></object>", "<object id=a><img name=b></object>", "<a name=a>", "<input name=a>", "<p id=a>", "<svg name=a id=a></svg>", "<form name=b><img name=a></form>"];
for (const text of NAMES) test(`the names of ${text}`, shown(() => here(text, (d) => [own(d).sort(), of(d.a), of(d.b), "a" in d])));
test("a name that Document has", shown(() => here("<img name=characterSet><form name=documentURI></form><img name=createElement>", (d) => [of(d.characterSet), of(d.documentURI), of(d.createElement)])));
test("a name that an object has", shown(() => here("<img name=a>", (d, root) => { d.b = 1; try { const before = of(d.b); root.innerHTML = "<img name=b>"; return [before, of(d.b), of(d.a)]; } finally { delete d.b; } })));
test("a name as a property", shown(() => here("<img name=a>", (d) => { const p = Object.getOwnPropertyDescriptor(d, "a"); return [of(p?.value), p?.writable, p?.enumerable, p?.configurable, named(() => { "use strict"; d.a = 1; return of(d.a); }), named(() => { "use strict"; return delete d.a; })]; })));
test("a name of several is a collection that follows the tree", shown(() => here("<img name=a><form name=a></form>", (d, root) => { const all = d.a; const before = of(all); root.append(d.createElement("embed")); root.lastChild.setAttribute("name", "a"); return [before, of(all), all === d.a]; })));
test("the order of names", shown(() => here("<img id=c name=d><form name=b><img name=a></form><embed name=d>", own)));
test("a document without a window", shown(() => { const d = page("<img name=a>"); return [own(d), of(d.a)]; }));
