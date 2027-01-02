// Markup from a tree and a tree from markup (HTML §8.5, §13.3), and the language and the direction of its elements (§3.2.6). A case shows a String as JSON has it.
const shown = (body) => () => JSON.stringify(body());
const named = (body) => { try { return body(); } catch (e) { return e.name; } };
const element = (name, attributes = {}, ...children) => { const e = document.createElement(name); for (const [k, v] of Object.entries(attributes)) e.setAttribute(k, v); e.append(...children); return e; };
const [HTML, SVG, MATH, XML, XMLNS, XLINK] = ["http://www.w3.org/1999/xhtml", "http://www.w3.org/2000/svg", "http://www.w3.org/1998/Math/MathML", "http://www.w3.org/XML/1998/namespace", "http://www.w3.org/2000/xmlns/", "http://www.w3.org/1999/xlink"];
const page = (body = "") => { const d = document.implementation.createHTMLDocument(""); d.documentElement.lastChild.innerHTML = body; return d; };

// The serialization of a fragment (§13.3).
for (const [name, text] of [["every character that is escaped", "a&b<c>d\u00a0e\"f"], ["others that are not", "'`\t\n\r\u0000\u2028\ud83d\ude00\ud800"], ["what looks escaped already", "&amp;&lt;&nbsp;"]]) {
  test(`a text with ${name}`, shown(() => element("p", {}, text).outerHTML));
  test(`an attribute with ${name}`, shown(() => element("p", { a: text }).outerHTML));
}
for (const name of ["style", "script", "xmp", "iframe", "noembed", "noframes", "plaintext", "noscript", "title", "textarea", "pre", "listing", "template"]) test(`a text in ${name}`, shown(() => element(name, {}, "\n<&>\u00a0").outerHTML));
for (const name of ["style", "script", "xmp", "plaintext"]) test(`a text in ${name} of SVG`, shown(() => { const e = document.createElementNS(SVG, name); e.append("<&>"); return e.outerHTML; }));
test("an element in an element with raw text", shown(() => element("style", {}, element("b", {}, "<&>")).outerHTML));
for (const name of ["area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "source", "track", "wbr", "basefont", "bgsound", "frame", "keygen", "param", "image", "command", "menuitem", "isindex", "nextid"]) {
  test(`${name} with a child`, shown(() => element("i", {}, element(name, {}, "x")).innerHTML));
}
for (const name of ["br", "img", "param", "hr"]) test(`what is in ${name}`, shown(() => element(name, {}, "x").innerHTML));
for (const name of ["br", "area", "param"]) test(`${name} of SVG with a child`, shown(() => { const e = document.createElementNS(SVG, name); e.append("x"); return [e.outerHTML, e.innerHTML]; }));
for (const [where, space] of [["HTML", HTML], ["SVG", SVG], ["MathML", MATH], ["another namespace", "urn:x"], ["no namespace", null]]) {
  test(`an element of ${where} without a prefix`, shown(() => document.createElementNS(space, "aB").outerHTML));
  if (space !== null) test(`an element of ${where} with a prefix`, shown(() => document.createElementNS(space, "p:aB").outerHTML));
}
for (const [where, space, name] of [["no namespace", null, "aB"], ["XML", XML, "p:lang"], ["XML without a prefix", XML, "lang"], ["XMLNS", XMLNS, "xmlns"], ["XMLNS with a prefix", XMLNS, "xmlns:p"], ["XLink", XLINK, "p:href"], ["XLink without a prefix", XLINK, "href"], ["another one", "urn:x", "p:a"], ["another one without a prefix", "urn:x", "a"]]) {
  test(`an attribute of ${where}`, shown(() => { const e = element("p"); e.setAttributeNS(space, name, "1"); return e.outerHTML; }));
}
test("the order of attributes", shown(() => { const e = element("p", { b: 1, a: 2, c: 3 }); e.setAttribute("b", 4); e.removeAttribute("a"); e.setAttribute("a", 5); return e.outerHTML; }));
test("what an element is", shown(() => [document.createElement("p", { is: "a-b" }).outerHTML, document.createElement("p", { is: "&\"" }).outerHTML, (() => { const e = document.createElement("p", { is: "a-b" }); e.setAttribute("is", "c"); return e.outerHTML; })()]));
test("a comment", shown(() => { const e = element("p"); e.append(document.createComment("a-->b"), document.createComment(""), document.createComment("&<")); return e.innerHTML; }));
test("a processing instruction", shown(() => { const e = element("p"); e.append(document.createProcessingInstruction("t", "d>"), document.createProcessingInstruction("t", "")); return e.innerHTML; }));
test("texts beside each other", shown(() => element("p", {}, "a", "", "<", "b").innerHTML));
test("elements in each other", shown(() => element("div", {}, element("p", {}, element("b", {}, "1"), "2"), "3", element("i")).innerHTML));
test("a template", shown(() => { const t = element("template"); t.innerHTML = "<b>x</b>"; t.append("light"); return [t.innerHTML, t.outerHTML, element("div", {}, t).innerHTML]; }));
test("a template in a template", shown(() => { const t = element("template"); t.innerHTML = "<template>a<br></template>"; return t.outerHTML; }));
test("a whole page", shown(() => new DOMParser().parseFromString("<!DOCTYPE html PUBLIC 'a' 'b'><!--c--><title>x</title><p>y", "text/html").documentElement.outerHTML));

// Shadow trees.
const host = (init, inner = "<b>x</b>", light = "light") => { const e = element("div", {}, light); const root = e.attachShadow(init); root.innerHTML = inner; return [e, root]; };
for (const mode of ["open", "closed"]) for (const serializable of [false, true]) for (const asked of [false, true]) {
  test(`${mode} ${serializable ? "serializable " : ""}tree, ${asked ? "asked for" : "not asked for"}`, shown(() => host({ mode, serializable })[0].getHTML({ serializableShadowRoots: asked })));
}
test("a tree that is listed", shown(() => { const [e, root] = host({ mode: "closed" }); return [e.getHTML({ shadowRoots: [root] }), e.getHTML({ serializableShadowRoots: true }), e.innerHTML, e.outerHTML]; }));
test("everything that a tree can be", shown(() => { const [e, root] = host({ mode: "open", delegatesFocus: true, serializable: true, slotAssignment: "manual", clonable: true }); return e.getHTML({ shadowRoots: [root] }); }));
test("a tree in a parent", shown(() => element("p", {}, host({ mode: "open", serializable: true })[0]).getHTML({ serializableShadowRoots: true })));
test("a tree in a tree", shown(() => { const [e, root] = host({ mode: "open", serializable: true }, ""); root.append(host({ mode: "open", serializable: true })[0], host({ mode: "open" })[0]); return e.getHTML({ serializableShadowRoots: true }); }));
test("what is in a tree", shown(() => { const [, root] = host({ mode: "open" }, "<b>&amp;</b>"); return [root.innerHTML, root.getHTML()]; }));
test("getHTML without options", shown(() => [element("p", {}, "x").getHTML(), element("p", {}, "x").getHTML({}), element("p", {}, "x").getHTML({ shadowRoots: [] })]));
test("getHTML with what is no tree", shown(() => named(() => element("p").getHTML({ shadowRoots: [1] }))));

// Setters of markup.
for (const [parent, text] of [["div", "a<b>b<i>c"], ["table", "<tr><td>x"], ["table", "<td>x"], ["tr", "<td>x<tr><td>y"], ["select", "<option>a<p>b"], ["p", "<p>x"], ["title", "<b>&amp;"], ["textarea", "\n<b>"], ["script", "<b>"], ["template", "<td>x"], ["html", "<p>x"], ["body", "<body a=1>x"], ["br", "x"], ["div", "<!DOCTYPE a><html b=1><head><body c=1>y"]]) {
  test(`innerHTML of ${parent}: ${text.trim()}`, shown(() => { const e = element(parent); e.innerHTML = text; return [e.innerHTML, e.childNodes.length, e.outerHTML]; }));
}
for (const text of ["<a b=1 c=2 b=3>x", "<a b b=1>x", "<a b=1 B=2>x", "<a b=1/b>x", "<a b =1 b = 2 c>x", "<a b=1 b='2'/>x"]) test(`an attribute that comes twice: ${text}`, shown(() => { const e = element("div"); e.innerHTML = text; return [e.innerHTML, e.firstChild.attributes.length]; }));
test("innerHTML of a tree", shown(() => { const [, root] = host({ mode: "open" }); root.innerHTML = "<td>a</td><p>b"; return root.innerHTML; }));
for (const text of ["<i>1</i><td>2</td>", "", "text", "<!--c-->"]) test(`outerHTML of a child: ${text}`, shown(() => { const e = element("div", {}, "a", element("b"), "c"); e.childNodes[1].outerHTML = text; return [e.innerHTML, e.childNodes.length]; }));
test("outerHTML without a parent", shown(() => { const e = element("div"); e.outerHTML = "<i>1</i>"; return e.outerHTML; }));
test("outerHTML of the root", shown(() => { const d = page("x"); return [named(() => { d.documentElement.outerHTML = "<p>"; }), d.documentElement.outerHTML]; }));
test("outerHTML in a fragment", shown(() => { const f = document.createDocumentFragment(); f.append(element("td")); f.firstChild.outerHTML = "<td>x</td><p>"; return [...f.childNodes].map((n) => n.outerHTML ?? n.data); }));
test("outerHTML in a table", shown(() => { const e = element("table", {}, element("tr")); e.firstChild.outerHTML = "<tr><td>x"; return e.outerHTML; }));
test("outerHTML in a template", shown(() => { const t = element("template"); t.innerHTML = "<i></i>"; t.content.firstChild.outerHTML = "<td>x"; return t.innerHTML; }));
for (const where of ["beforebegin", "afterbegin", "beforeend", "afterend", "BeForeBeGin", "AFTEREND", "inside", "", "after\u212aegin"]) {
  test(`insertAdjacentHTML ${where}`, shown(() => { const e = element("div", {}, "a", element("b", {}, "m"), "z"); return [named(() => e.childNodes[1].insertAdjacentHTML(where, "1<i>2</i>")), e.innerHTML]; }));
  test(`insertAdjacentHTML ${where} without a parent`, shown(() => { const e = element("div", {}, "a"); return [named(() => e.insertAdjacentHTML(where, "1<i>2</i>")), e.outerHTML]; }));
  test(`insertAdjacentHTML ${where} at the root`, shown(() => { const d = page("x"); return [named(() => d.documentElement.insertAdjacentHTML(where, "<head a=1>1</head><body>2")), d.documentElement.outerHTML]; }));
}
test("insertAdjacentHTML in a table", shown(() => { const e = element("table", {}, element("tbody")); e.firstChild.insertAdjacentHTML("afterbegin", "<td>1"); e.firstChild.insertAdjacentHTML("beforebegin", "<td>2"); return e.outerHTML; }));
test("insertAdjacentHTML in a template", shown(() => { const t = element("template"); t.insertAdjacentHTML("beforeend", "<td>1"); return [t.innerHTML, t.childNodes.length]; }));
test("insertAdjacentHTML beside a child of a fragment", shown(() => { const f = document.createDocumentFragment(); f.append(element("b")); return [named(() => f.firstChild.insertAdjacentHTML("afterend", "<td>1<i>2")), f.childNodes.length]; }));

// The fragment of a range (§8.5.7).
const of = (start, offset, text) => { const r = start.ownerDocument.createRange(); r.setStart(start, offset); const f = r.createContextualFragment(text); return [[...f.childNodes].map((n) => n.outerHTML ?? n.data), f.ownerDocument === start.ownerDocument]; };
test("a range in an element", shown(() => of(element("table"), 0, "<tr><td>x")));
test("a range in a text", shown(() => of(element("table", {}, "x").firstChild, 0, "<tr><td>x")));
test("a range in a text without a parent", shown(() => of(document.createTextNode("x"), 0, "<td>x<p>y")));
test("a range in a comment", shown(() => { const e = element("tr"); e.append(document.createComment("c")); return of(e.firstChild, 0, "<td>x"); }));
test("a range in a fragment", shown(() => of(document.createDocumentFragment(), 0, "<td>x<p>y")));
test("a range in a processing instruction", shown(() => { const e = element("tr"); e.append(document.createProcessingInstruction("a", "b")); return of(e.firstChild, 0, "<td>x"); }));
test("a range in html", shown(() => of(page("x").documentElement, 0, "<head a=1>1</head><body>2")));
test("a range in a document", shown(() => { const d = page("x"); const r = d.createRange(); const f = r.createContextualFragment("<td>x"); return [f.ownerDocument === d, f.textContent]; }));
test("a range in html of SVG", shown(() => { const e = document.createElementNS(SVG, "html"); return of(e, 0, "<a>1</a><p>2"); }));

// Who gives the language, and the direction (§3.2.6).
const said = (light, shadow) => shown(() => {
  const root = document.createElement("div"); (document.documentElement ?? document).append(root); root.innerHTML = light;
  if (shadow !== undefined) root.firstChild.attachShadow({ mode: "open" }).innerHTML = shadow;
  const out = [];
  (function go(node) { for (const e of node.children) { if (e.id) out.push([e.id, directionOf(e), languageOf(e).toLowerCase()].join(" ")); go(e); if (e.shadowRoot) go(e.shadowRoot); } })(root);
  root.remove();
  return out.sort();
});
for (const text of ["<p id=a>x", "<p id=a dir=rtl><b id=b>x", "<p id=a dir=auto>\u05d0x", "<p id=a dir=auto>x\u05d0", "<p id=a dir=auto>1 \u0627", "<p id=a dir=auto>12", "<div id=a dir=rtl><p id=b dir=auto>12", "<p id=a dir=RTL><b id=b dir=foo>x", "<p id=a dir=ltr><b id=b dir=''>x", "<bdi id=a>\u05d0</bdi>",
  "<div id=a dir=rtl><bdi id=b>x</bdi>", "<div id=a dir=rtl><bdi id=b></bdi>", "<div id=a dir=rtl><bdi id=b dir=rtl>x</bdi>", "<div id=a dir=auto><bdi>\u05d0</bdi>x", "<div id=a dir=auto><script>\u05d0</" + "script>x", "<div id=a dir=auto><style>x</style>\u05d0", "<div id=a dir=auto><textarea>x</textarea>\u05d0",
  "<div id=a dir=auto><b dir=ltr>x</b>\u05d0", "<div id=a dir=auto><b dir=x>x</b>\u05d0", "<div id=a dir=auto><b><i>\u05d0</i></b>x", "<div id=a dir=auto><!--x-->\u05d0", "<p id=a dir=auto>\ud802\ude00", "<p id=a dir=auto>\u202dx", "<div id=a dir=rtl><input id=b type=tel><input id=c><input id=d type=tel dir=rtl>",
  "<input id=a dir=auto value='\u05d0'>", "<input id=a dir=auto value='1\u05d0x'>", "<input id=a dir=auto value='x'>", "<div dir=rtl><input id=a dir=auto value=''>", "<div dir=rtl><input id=a dir=auto value='1'>", "<input id=a dir=auto type=checkbox value='\u05d0'>", "<input id=a dir=auto type=submit value='\u05d0'>", "<input id=a dir=auto type=hidden value='\u05d0'>",
  "<svg id=a dir=rtl><g id=b /></svg>", "<div dir=rtl><svg id=a><g id=b />", "<div id=a dir=auto><svg>\u05d0</svg>x", "<div id=a lang=de><p id=b>x", "<div id=a lang=de><p id=b lang=''>x", "<svg id=a lang=fr><g id=b xml:lang=it /></svg>", "<svg id=a xml:lang=fr lang=it />", "<div id=a xml:lang=es><p id=b>x", "<p id=a lang=DE-at>x"]) test(`said of ${text}`, said(text));
for (const [light, shadow] of [["<div id=a dir=rtl></div>", "<p id=b>x</p>"], ["<div id=a>\u05d0</div>", "<slot id=b dir=auto></slot>"], ["<div id=a><b>\u05d0</b></div>", "<slot id=b dir=auto></slot>"], ["<div id=a><b dir=ltr>\u05d0</b></div>", "<slot id=b dir=auto></slot>"], ["<div id=a><bdi>\u05d0</bdi>\u05d0</div>", "<slot id=b dir=auto></slot>"],
  ["<div id=a>12<b>\u05d0</b></div>", "<slot id=b dir=auto></slot>"], ["<div id=a dir=rtl>x</div>", "<div id=b dir=auto><slot></slot></div>"], ["<div id=a dir=rtl></div>", "<slot id=b dir=auto>x</slot>"], ["<div id=a dir=rtl>12</div>", "<slot id=b dir=auto></slot>"], ["<div id=a lang=de></div>", "<p id=b>x</p>"],
  ["<div id=a lang=de></div>", "<div lang=fr><slot><p id=b>x</p></slot></div>"], ["<div id=a><p id=b>x</p></div>", "<div dir=rtl lang=fr><slot></slot></div>"]]) test(`said of ${light} with ${shadow}`, said(light, shadow));
