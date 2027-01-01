// What selectors match (Selectors 4, CSS Nesting 1, CSS Shadow 1), asked by `querySelectorAll`, `matches` and `closest` of DOM. A case makes a tree of its own, and shows the IDs of what matches in it.
const HTML = "http://www.w3.org/1999/xhtml", SVG = "http://www.w3.org/2000/svg";
const page = (text) => new DOMParser().parseFromString(text, "text/html");
const ids = (all) => [...all].map((e) => e.id || e.localName).join(" ");
const asked = (body) => { try { return body(); } catch (e) { return e.name; } };
const TREE = `<div id=a class="x y"><p id=b class=x title="One two">1</p><p id=c lang=fr>2<b id=d class="X"></b></p><!-- --><ul id=e class="y z"><li id=f><li id=g class=x><li id=h class="x z"><li id=i></ul><p id=j></p></div>` +
  `<div id=k dir=rtl title="one-two"><p id=l class="x-y"> </p><span id=m title=""><i id=n data-a="A"></i><i id=o data-a="a"></i></span><p id=q><!-- --></p></div>`;
const every = (selector, text = TREE) => asked(() => ids(page(text).body.querySelectorAll(selector)));

// One selector each, by groups.
const GROUPS = {
  "types": ["p", "P", "*", "*|p", "|p", "ns|p", "p.x", "p*", "*p", "**", "b, i", "b,", ",b", "b,,i", "", " ", " p ", "/**/p/**/", "p/**/.x", "p /**/ .x", "p\\62", "\\70", "\\50 ", "p:not(*)", "html p", "body > div", "div/**/ /**/p"],
  "classes and IDs": [".x", ".X", ".x.y", ".y.x", ".x.x", ". x", ".", ".1", ".\\31", "#a", "#A", "#1", "#\\61", "#-a", "#a#a", "#a#k", "#a.x.y", "##a", "#", ".x-y", ".x-", ".--x", ".-x", ".x\\-y"],
  "attributes": ["[title]", "[TITLE]", "[title=\"One two\"]", "[title='one two']", "[title='one two' i]", "[title='one two'i]", "[title='One two' s]", "[title='one two' I]", "[title='One two' x]", "[title=One]", "[title~=One]",
    "[title~=\"One two\"]", "[title~='']", "[title|=one]", "[title|=One]", "[title|='']", "[title^=One]", "[title$=two]", "[title*=o]", "[title*='']", "[title^='']", "[title$='']", "[title='']", "[title=]", "[title=1]",
    "[ title ]", "[ title = 'One two' i ]", "[title~ =One]", "[title ~=One]", "[*|title]", "[|title]", "[ns|title]", "[*|*]", "[*]", "[]", "[title][title]", "[title", "[title='One two", "[title]]", "[dir=RTL]", "[dir=RTL s]", "[data-a=a]",
    "[data-a=a i]", "[class~=x]", "[id=a]", "[id=A]", "[id=A i]", "[lang=FR]", "[title=\\6fne-two]", "[title=one-two]", "[--x]"],
  "combinators": ["div p", "div > p", "div>p", "div>  p", "p + p", "p ~ p", "p+p", "p~ul", "div + div", "div > > p", "> p", "p >", "+ p", "p p", "div * b", "div > * > b", "ul > li + li", "ul > li ~ li.z", "div + div p", "p || p", "li:first-child ~ li",
    "div p ~ ul li.x", "* *", "* > * > * > *", "b ~ b", "html body div p b", "p >> b", ".x .x", ".x > .x"],
  "positions": ["li:first-child", "li:last-child", ":only-child", "p:first-of-type", "p:last-of-type", "p:only-of-type", "li:nth-child(1)", "li:nth-child(2n)", "li:nth-child(2n+1)", "li:nth-child(odd)", "li:nth-child(EVEN)", "li:nth-child( n )", "li:nth-child(-n+2)",
    "li:nth-child(n+3)", "li:nth-child(+2n - 1)", "li:nth-child(2 n)", "li:nth-child(2n + -1)", "li:nth-child(0)", "li:nth-child(-1)", "li:nth-child()", "li:nth-child(a)", "li:nth-child(1.0)", "li:nth-last-child(1)", "li:nth-last-child(2n)", "p:nth-of-type(2)",
    "p:nth-last-of-type(2)", "li:nth-child(1 of .x)", "li:nth-child(2 of .x)", "li:nth-child(even of .x, .z)", ":nth-child(1 of li.x)", "li.x:nth-child(1)", "li:nth-last-child(1 of .x)", "li:nth-child(1 of)", "li:nth-child(1of .x)", "li:nth-child(1 OF .x)",
    "li:nth-child(1 of .x + .x)", "li:nth-child(1 of ::before)", "li:nth-child(1 of !)", "p:nth-of-type(1 of .x)", "li:nth-child(n of .x)", "li:nth-child(-n + 1 of :not(.x))", ":root", ":root > body", "p:empty", ":empty", "li:not(:empty)", ":root:first-child", ":root:nth-child(1)",
    ":root:only-of-type", "li:nth-child(calc(1))", "li:nth-child(1)x", "li:first-child()", "li:nth-child"],
  "logic": [":not(p)", "p:not(.x)", "p:not(.x, #c)", "p:not(.x):not(#c)", ":not()", ":not(!)", "p:not(::before)", "p:not(div p)", "p:not(div > .x)", ":is(p, b)", ":is(p, !)", ":is()", ":is(!)", ":where(p.x, li.x)", "div :is(p, ul) > *", "p:is(.x, #c)b", ":is(::before, p)", ":is(div > p)", ":is(p, )",
    ":is(,p)", ":not(:is())", ":not(:not(p))", ":IS(p)", ":is(:not(p), .x):is(li, b)", ":not(:has(b))", ":is(p", ":not(p", ":matches(p)", ":any(p)", ":-webkit-any(p)", ":not(*|*)", ":not(ns|p)", ":is(ns|p, b)", ":not(p.x, )", ":is(&)", "&", "& p", ":not(&)", ":is(&, p)", "&p", "p&"],
  "relations": ["p:has(b)", "div:has(> p)", "div:has(> b)", "p:has(+ ul)", "p:has(~ p)", "div:has(p, b)", ":has(#n + #o)", "p:has(+ ul > li.x)", "p:has(~ p:empty)", "div:has(.x.y)", "ul:has(.x ~ :last-child)", ":has()", ":has(!)", ":has(p, !)", "div:has(:has(b))", "div:has(:not(:has(b)))", ":not(:has(*))", "div:has(> p + p)", "div:has(> p ~ p:empty)",
    ":has(> > p)", "p:has(::before)", "p:has(> ::before)", "li:has(+ .x)", "li:has(~ .z):not(.x)", "div:has(ul li.x + li.x.z)", ":has(:is(b, i))", ":has(div b)", "p:has(div b)", ":has(body b)", ":is(:has(b))", ":where(:has(> b))", "div:has(+ div)", "div:has(+ div p)", ":has(:scope)", ":has(&)"],
  "languages": [":lang(fr)", ":lang(FR)", ":lang('fr')", ":lang(f)", ":lang(de, fr)", ":lang(de,)", ":lang()", ":lang('*-fr')", ":lang(\\*)", ":lang(*)", ":lang('')", ":lang(fr-FR)", ":lang(fr fr)", "b:lang(fr)", ":dir(rtl)", ":dir(ltr)", ":dir(RTL)", ":dir(x)", ":dir()", ":dir('rtl')", ":dir(rtl rtl)", "p:dir( rtl )"],
  "scopes": [":scope", ":scope > div", ":scope p", ":scope > p", "div:scope", ":scope :scope", "html :scope div", ":not(:scope)", "body > div", ":scope + *", ":scope()"],
  "pseudo-elements": ["p::before", "p::first-line", "p:before", "p::BEFORE", "p:first-letter", "p::foo", "p::-webkit-foo", "p::-webkit-foo()", "p::-moz-foo", "::before", "p::before::after", "p::before:hover", "p::before.x", "p::before b", "p::marker", "p::placeholder", "p::selection", "p::part(a)", "p::part()", "p::slotted(b)", "p::slotted()",
    "p::slotted(b i)", "p::highlight(a)", "p::highlight()", "p::after::marker", "p::before::before", "p::before:first-child", "p::before:is(:hover)", "p::before:not(:hover)", "p, p::before", "p:::before", "p: :before", "p::backdrop", "p::file-selector-button", "p::details-content", "p::first-letter::prefix"],
  "names that nobody knows": [":foo", ":foo(a)", "p:foo", ":-webkit-foo", ":-moz-foo", ":hover()", ":first", ":left", ":contains(a)", ":nth-column(1)", ":current", ":past", ":local-link", ":target-within", ":blank", ":user-error", "p:link(a)", ":state(a)", ":state()", ":host", ":host(p)", ":host p", ":host-context(p)", ":defined", "x-y:defined", ":heading", ":heading(1)", ":popover-open", ":modal", ":open",
    ":fullscreen", ":picture-in-picture", ":autofill", ":-webkit-autofill", ":-webkit-any-link", ":-moz-any-link", ":playing", ":muted", ":volume-locked", ":seeking"],
  "escapes": ["#\\000061", "#\\61 ", "#\\61\\62", ".\\78", ".\\78 .y", ".x\\", ".x\\\n", "p\\", "#a\\:b", ".x\\.y", "\\*", "#\\0", "p\u0000", "P\u0130", ".\u0130", "#\u{1F600}", "p\f.x", "p\r\n.x"],
};
for (const [name, all] of Object.entries(GROUPS)) for (const selector of all) test(`${name}: ${JSON.stringify(selector)}`, () => every(selector));

const TAGS = ["cmn", "zh-cmn", "zh-yue-HK", "yue-HK", "iw", "he", "sgn-US", "ase", "i-klingon", "tlh", "zh-guoyu", "de-DD", "de-DE", "zh", "de-Latn-DE-1996", "de-x-DE", "de-a-DE", "und", "EN-us", "english", ""].map((tag, n) => `<p id=t${n} lang="${tag}"></p>`).join("");
for (const range of ["cmn", "zh-cmn", "zh", "yue-HK", "iw", "he", "sgn-ase", "i-klingon", "de-DD", "de-DE", "de-de-1996", "de-x-DE", "de-a", "de-De", "de-Latn", "und", "en", "en-US", "english", "x-foo", "d", "'de-DE'", "'*-DE'", "'de-*-DE'", "'*'", "'', en", "'en-'", "'-en'", "'*-x'", "' en'"]) test(`tags of one language: :lang(${range})`, () => every(`:lang(${range})`, TAGS));

// The states that HTML gives an element.
const STATES = `<a id=a href=x></a><a id=b></a><map id=c><area id=d href=y><area id=e></map><input id=f><input id=g type=checkbox checked><input id=h type=checkbox><input id=i type=radio name=r><input id=j type=radio name=s checked><select id=k><option id=l selected><option id=m disabled><optgroup id=n disabled><option id=o></optgroup></select>` +
  `<button id=p></button><button id=q disabled></button><fieldset id=r disabled><legend id=s><input id=t></legend><input id=u></fieldset><textarea id=v readonly></textarea><textarea id=w placeholder=x></textarea><progress id=x></progress><progress id=y value=1></progress><input id=z required><h2 id=A></h2>` +
  `<form id=D><button id=E></button><button id=F></button></form><p id=G contenteditable><b id=H></b></p><select id=I required></select><textarea id=J required></textarea><input id=K readonly><input id=L type=button><input id=M type=checkbox readonly><dialog id=N open></dialog>`;
for (const selector of [":open", "details:not(:open)"]) test(`${selector} of a details`, () => every(selector, "<details id=a open></details><details id=b></details>"));
for (const name of ["any-link", "link", "visited", "enabled", "disabled", "checked", "default", "indeterminate", "required", "optional", "read-only", "read-write", "placeholder-shown", "open", "heading", "target", "defined", "focus", "focus-within", "hover", "active", "focus-visible", "valid", "invalid", "in-range", "out-of-range", "user-valid", "user-invalid", "modal", "popover-open", "unchecked"])
  test(`the state :${name}`, () => every(`:${name}`, STATES));
for (const selector of [":checked", ":indeterminate", ":not(:checked)", ":checked:indeterminate"]) test(`${selector} of a box that is both`, () => asked(() => { const d = page("<input id=a type=checkbox checked><input id=b type=checkbox><input id=c type=checkbox checked>"); d.getElementById("a").indeterminate = d.getElementById("b").indeterminate = true; return ids(d.body.querySelectorAll(selector)); }));

// Elements of other languages, and documents that are no HTML.
const mixed = () => {
  const d = document.implementation.createDocument("urn:r", "r");
  d.documentElement.setAttribute("id", "a");
  for (const [space, name, attributes] of [[HTML, "h:P", { id: "b" }], [HTML, "h:p", { id: "c", TITLE: "x" }], [SVG, "s:linearGradient", { id: "d", "xml:lang": "de", title: "X" }], ["urn:r", "p", { id: "e", class: "k K" }], [HTML, "h:p", { id: "f", class: "k", lang: "fr" }]]) {
    const e = d.createElementNS(space, name);
    for (const [key, value] of Object.entries(attributes)) e.setAttributeNS(key === "xml:lang" ? "http://www.w3.org/XML/1998/namespace" : null, key, value);
    d.documentElement.append(e);
  }
  return d;
};
for (const selector of ["p", "P", "lineargradient", "linearGradient", "*", "[title]", "[TITLE]", "[title=x]", "[TITLE=X i]", ".k", ".K", "[lang]", "[*|lang]", "[|lang]", ":lang(de)", ":lang(fr)", "|p", "*|p", ":root", ":root > *", "#b + *", "[title=X]", ":defined"]) test(`${selector} in XML`, () => asked(() => ids(mixed().querySelectorAll(selector))));
const WITH_SVG = `<svg id=a viewBox="0 0 1 1"><linearGradient id=b></linearGradient><foreignObject id=c><p id=d></p></foreignObject><a id=e href=x></a></svg>`;
for (const selector of ["lineargradient", "linearGradient", "LINEARGRADIENT", "[viewbox]", "[viewBox]", "foreignobject > P", "foreignObject p", "svg *", ":link", ":any-link"]) test(`${selector} in HTML with SVG`, () => every(selector, WITH_SVG));
const QUIRKS = `<p id=a class="One two"></p><p id=B class=ONE></p>`;
for (const selector of [".one", ".ONE", "#A", "#b", "[class=one]", "[id=b]", ".one:not(.TWO)"]) {
  test(`${selector} without quirks`, () => every(selector, `<!doctype html>${QUIRKS}`));
  test(`${selector} with quirks`, () => every(selector, QUIRKS));
}

// `matches`, `closest` and `querySelector`, in fragments and trees without a document.
const where = (body) => () => { const d = page(TREE); return asked(() => body((id) => d.getElementById(id), d)); };
test("matches", where((e) => ["p", "b", "p b", ":scope", ":scope b", "p > :scope", "!", ":not(:scope)", ":is(:scope)", ":root"].map((s) => asked(() => e("d").matches(s))).join(" ")));
test("closest", where((e) => ["b", "p", "div", ":scope", "li", ":not(b)", "body", ":root", "div:has(:scope)", "!", "p:scope"].map((s) => asked(() => e("d").closest(s)?.localName ?? null)).join(" ")));
test("querySelector", where((e, d) => ["p", "li.x", "q", "body p ~ p", "html", ":root"].map((s) => asked(() => d.querySelector(s)?.id ?? null)).join(" ")));
test("below an element only, with what is above", where((e) => ids(e("e").querySelectorAll("div li.x")) + " / " + ids(e("e").querySelectorAll(":scope > .z")) + " / " + ids(e("e").querySelectorAll("ul"))));
test("an element without a document", where((e, d) => { const r = e("e"); r.remove(); return [ids(r.querySelectorAll("li")), ids(r.querySelectorAll(":scope > li.x")), r.matches(":root"), r.matches(":first-child"), r.matches(":only-child"), r.matches("ul"), r.matches(":scope"), r.matches(":nth-last-of-type(1)")].join(" / "); }));
test("a fragment", where((e, d) => { const f = d.createDocumentFragment(); f.append(e("b"), e("c")); return [ids(f.querySelectorAll("p")), ids(f.querySelectorAll(":scope > p")), ids(f.querySelectorAll("p + p")), ids(f.querySelectorAll(":root")), ids(f.querySelectorAll(":first-child")), ids(f.querySelectorAll(":scope b"))].join(" / "); }));
test("a shadow tree", where((e) => { const s = e("l").attachShadow({ mode: "open" }); s.innerHTML = "<i id=s1 class=x></i><i id=s2><u id=s3></u></i>"; return [":host > i", "i", "p i", "div i", ":scope > i", ":host", ":root", "i + i u", ":first-child", ":host(p) i", ":host(.x-y) > i", ":host(b) i", ":host-context(div) i", ":is(:host) > i", ":host:has(> i)", ":host:has(.x) u", ":host:has(b) u", ":host + i", ":host > i + i", ":host ~ i", ":host i:has(u)", "div:host i", ":host:not(b) i", ":not(:host) > u"].map((q) => asked(() => ids(s.querySelectorAll(q)))).join(" / "); }));
test("out of a shadow tree", where((e, d) => { const s = e("l").attachShadow({ mode: "open" }); s.innerHTML = "<i id=s1 class=x></i>"; return [ids(d.querySelectorAll("#s1")), s.firstChild.matches("p i"), s.firstChild.matches(":host i"), s.firstChild.closest("p")?.id ?? null, s.firstChild.matches(":scope")].join(" "); }));
test("text and comments", () => { const d = page("<div id=a>x<b id=b></b>y</div><div id=c> </div><div id=d><!-- --></div><div id=e></div>"); d.getElementById("e").append(""); return [":empty", ":first-child", ":last-child", ":only-child", "b:only-child"].map((s) => ids(d.body.querySelectorAll(s))).join(" / "); });

// Selectors that are made by chance, of parts that are right: 300 of them, asked of the same tree.
let state = 20270101;
const random = (n) => { state ^= state << 13; state ^= state >>> 17; state ^= state << 5; state >>>= 0; return state % n; };
const pick = (...all) => all[random(all.length)];
const compound = (depth) => { let s = pick("", "", "p", "li", "div", "*", "i"); const count = random(3) + (s === "" ? 1 : 0); for (let k = 0; k < count; k++) s += simple(depth); return s; };
const simple = (depth) => { const k = random(depth > 0 ? 15 : 9); return k === 0 ? "." + pick("x", "y", "z", "X") : k === 1 ? "#" + pick("a", "e", "k", "m") : k === 2 ? pick("[title]", "[class]", "[data-a=A]", "[class~=x]", "[title^=o i]", "[id]") : k === 3 ? pick(":first-child", ":last-child", ":only-child") : k === 4 ? pick(":first-of-type", ":last-of-type", ":only-of-type") :
  k === 5 ? `:nth-child(${pick("odd", "even", "2", "-n+3", "3n+1", "n+2")})` : k === 6 ? `:nth-last-of-type(${pick("1", "2n", "2n+1", "-n+2")})` : k === 7 ? pick(":empty", ":root", ":scope", ":dir(rtl)", ":lang(fr)") : k === 8 ? "." + pick("x", "z") : k === 9 || k === 10 ? `:not(${list(depth - 1)})` : k === 11 ? `:is(${list(depth - 1)})` :
  k === 12 ? `:where(${list(depth - 1)})` : k === 13 ? (depth > 1 ? `:has(${pick("", "> ", "+ ", "~ ")}${complex(0)})` : ".y") : `:nth-child(${pick("1", "2", "even", "-n+2")} of ${list(0)})`; };
const complex = (depth) => { let s = compound(depth); const more = pick(0, 0, 1, 1, 2); for (let k = 0; k < more; k++) s += pick(" ", " > ", " + ", " ~ ") + compound(depth); return s; };
const list = (depth) => { let s = complex(depth); if (random(3) === 0) s += ", " + complex(depth); return s; };
const made = new Set();
while (made.size < 300) made.add(complex(2));
for (const selector of made) { test(`${selector} (made by chance)`, () => every(selector)); }
