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

// Selectors that were made by chance, of parts that are right: 300 of them, asked of the same tree. What made them took the semantics 32 of the 42 s in which they read this script.
const MADE = [
  "i ~ *:not(div:nth-child(odd) ~ li) ~ #k", "li:is(li:nth-last-of-type(2n+1):nth-last-of-type(2n+1)) > div", "[title^=o i] ~ div div", ":nth-last-of-type(1)[class] > *.x",
  "*:nth-last-of-type(-n+2) + div > li", "div", "p:not(:first-child ~ li#k:where(i), li + div:is(p:last-of-type) > *) > p ~ .x",
  "* *:where(:is(*[title^=o i]:only-child > p > i.z:nth-child(2)) + *:only-child:nth-child(2) ~ p.z:is(.x.X, i:last-child[data-a=A]))", "i:has(~ p):root",
  "*.y + :nth-child(even of i.z:dir(rtl))", "li:nth-child(even) ~ li:nth-child(odd):only-child", "li > .y", "li:has(~ :only-child:nth-child(n+2) *) + li:nth-last-of-type(-n+2).z",
  "li li:nth-child(-n+2 of li:only-child, div ~ div):nth-child(even)",
  "*:has(~ p:nth-last-of-type(2n+1):nth-last-of-type(1) ~ *#e):not(li:is(:root:last-of-type[class~=x] + :nth-last-of-type(2n+1) i).y > i:nth-last-of-type(2n) ~ i:nth-child(2 of * > div#k).x, :dir(rtl):first-of-type:nth-child(3n+1) ~ .X:nth-last-of-type(-n+2)) ~ div:nth-child(1 of *:nth-child(even), :last-of-type:empty > p):where(p:not(:scope:nth-child(2).z)#e) *",
  "p",
  "i.x:not(:not(div.x:only-child, div:empty):not(i ~ i:first-child):not(.y > li, i + i[class]:nth-child(odd)) [data-a=A]:not(p:nth-last-of-type(1):nth-child(even), *:root.z > *), *:nth-child(odd):not(*#m:nth-last-of-type(-n+2) ~ div:only-child))",
  "div li[title^=o i]:not(div:lang(fr) + p > #k)", "*#m ~ i",
  ":where(:where(div[title]:last-child):last-of-type) li:nth-last-of-type(-n+2):empty > :is(li div):has(+ #e > p[class~=x])",
  "li:not(.z:nth-child(even of .X.z:nth-child(n+2) + .x:last-of-type li:last-of-type[id], div:only-child:first-of-type > #a#e#e):not(*:scope:nth-last-of-type(1) + div.z))",
  "div ~ *:is(* + :nth-last-of-type(2n+1)[title^=o i], .y:nth-child(even):not(.z:last-child, #m[title^=o i]#m ~ i:only-of-type) + :nth-child(3n+1):nth-child(-n+3):last-of-type p.z) > p:nth-last-of-type(2n)",
  "li:not(*:not(#k:first-of-type:nth-last-of-type(2n+1) > p:first-child, p.z ~ :only-of-type.x.z)) :not(*.y:not(*.x:nth-last-of-type(1))):last-child", "i > div#e", "*",
  "i:nth-child(even of *) > :nth-child(1 of * + :last-of-type.z, .z:lang(fr):nth-last-of-type(-n+2))", "li#e:dir(rtl)", "div:root:has(> i[title])", "div > li.x > p",
  ":is([title] ~ div.y#m) ~ div:not(i > :nth-child(2):nth-last-of-type(1):nth-last-of-type(2n+1) + i:not(div > i:only-child)[class])",
  "li > li:nth-child(-n+2 of :nth-child(even) *, p:nth-last-of-type(-n+2):first-child) + i:has(~ :nth-last-of-type(2n+1) + #e#k)#k",
  ":is(li:not(li:last-child:nth-last-of-type(-n+2) + p:nth-child(even)#k).z div > p):has(~ *[class].z div[class~=x]) + :not(p:not(li:lang(fr), li:root ~ *:last-child:nth-last-of-type(2n+1))) p:nth-last-of-type(1):where([title^=o i] ~ p.x)",
  "#e:nth-child(2 of .x):nth-child(-n+2 of *) ~ li:first-of-type", "*:not(div ~ div#m) :nth-child(3n+1).z",
  "p > i:nth-child(2 of i) ~ div:has(i.x:only-of-type li):nth-last-of-type(-n+2)",
  "div:nth-child(-n+3) ~ i:nth-last-of-type(-n+2):last-child :not(div.y .X *:nth-child(n+2):where(div:last-child + li.x))",
  ":where(p:nth-child(3n+1):not(li:nth-child(-n+3))) ~ :only-child:not(i.x ~ *#k:nth-child(1 of li.z.x))",
  "li:not(i:not(div ~ #m:only-child ~ *.x:nth-child(even))#e + p#e > li):scope > div",
  "p#m[title^=o i] + li:not(*:is(div:first-child:nth-last-of-type(-n+2) > i) li:only-of-type:where(:root:first-of-type:nth-last-of-type(1) *) > :nth-last-of-type(1)#e:not(li *:nth-child(3n+1)#k ~ .x:nth-child(2):nth-last-of-type(-n+2))) *.y:where(i:empty.y, :nth-child(1 of li:nth-last-of-type(2n+1) :nth-last-of-type(2n):first-child))",
  "li:has(> :dir(rtl).X ~ p#m:nth-child(2) ~ p):nth-last-of-type(1) + :not(p + * + *:scope:only-of-type, p > i:nth-child(n+2))[title^=o i]#a > *:is(*#k:not(*:last-of-type, *:lang(fr):last-of-type > *))",
  "div:nth-child(n+2) ~ :has(> li:nth-child(n+2) > p):only-child", "*[title] + div:where(i#a > :only-of-type:nth-child(-n+3):first-of-type + [class~=x]#k)",
  ":where(.y:not(p.z:only-child ~ :first-child.X, p#k), [class~=x].X.y > :root:last-of-type li) > :where(*):where(*.y)", "li.z.z *", ":where(i)",
  "div.x:nth-child(n+2) ~ div > i#e:nth-child(2)", "p:has(~ p#e#k):only-child",
  "*:nth-child(2 of :scope:nth-last-of-type(1):nth-last-of-type(2n+1)):is(i, li:not(div p.x)) + *:not(:nth-child(even of li:first-of-type + div:nth-last-of-type(2n) :nth-last-of-type(2n+1):root, div[id].X ~ *):nth-child(1 of div.x.z li *) :only-child:is(p.X):dir(rtl)):not(i:where([title], li#e:nth-last-of-type(2n+1)).x) ~ :where(p:not(#e:last-of-type ~ #k:first-of-type + p) ~ *:nth-child(even of li.x > :first-child, *:dir(rtl) i.z:only-child ~ *:lang(fr)#a):first-of-type)[class~=x]",
  "li", "li:nth-child(odd)",
  ".X.z:scope + div:nth-last-of-type(-n+2) > :not(div:nth-child(1 of :nth-child(3n+1):only-child, :nth-last-of-type(1):nth-child(-n+3)):last-child ~ *:nth-child(-n+2 of li:first-child)):nth-last-of-type(2n+1)[title^=o i]",
  "div:is(:where(:nth-child(3n+1):only-child + i#k:lang(fr)):nth-child(-n+2 of p)#e :nth-child(even):nth-child(even of li[class~=x] + *.z:root):not(p > li:only-of-type)):nth-last-of-type(1) *:only-of-type:nth-child(-n+2 of p:nth-last-of-type(2n+1) *[class~=x]:scope) > *:not(:is(*.x[class~=x]) > :root.z:last-child, p.y ~ :not(li:nth-last-of-type(1):last-of-type ~ *):nth-last-of-type(2n+1).x ~ .X:last-of-type):where(i:nth-child(2), i:where(p.y:first-child p.X, div:nth-last-of-type(-n+2):nth-last-of-type(-n+2)) > li)",
  "p:is(*:where(li:nth-child(2).z, p[title^=o i])):only-child ~ div:nth-child(1 of [class~=x] > .x:dir(rtl):first-child):nth-last-of-type(2n)",
  "li > :has(+ li:only-child:only-child p):is(.y.y > i:first-child[class~=x])", "*:not(p.z):not(div) i",
  "p[class~=x]:where(:is(li:nth-child(n+2) + *:nth-child(3n+1):nth-last-of-type(1), .y:empty:lang(fr) > div + div:nth-child(odd)):is(li:first-child + div#m.x, .x :nth-last-of-type(2n+1)) div) i:is(*)[id]",
  "li:nth-child(3n+1):has(~ div.x.z) :dir(rtl).y:only-child",
  ":not(:not(:nth-child(odd) i.x):last-of-type, :last-child.x:first-child > p.z > :nth-last-of-type(-n+2):is(*.z + i div.z)) ~ i", "p:is(:nth-last-of-type(-n+2) li)",
  "div#m ~ *.z#k + i",
  "i:not(li, *):not(.y[class~=x]:root li:is(#m > i.z#m)) .x:where(p.x, p#a li) > div:has(* :nth-last-of-type(2n+1)#a:nth-last-of-type(1)):is(.z:is(i, i + :nth-last-of-type(1):nth-last-of-type(2n))#a ~ i:is(:scope:nth-last-of-type(-n+2), .X:nth-child(even).x + p:only-child).z ~ :where(:nth-child(-n+3) ~ p#m.z, li > i.z:nth-last-of-type(2n)):where(i + :dir(rtl), div + *:nth-child(2)#m):nth-child(-n+2 of li:only-of-type > li))",
  ":nth-child(1 of div:nth-last-of-type(1)):where(:nth-child(even of p:nth-child(3n+1) :nth-last-of-type(1):only-of-type *.z, .y:nth-child(-n+3):dir(rtl) + i:nth-child(2).x > p[class]), div ~ li.y):root ~ :is(i:nth-last-of-type(1) > :nth-child(n+2):nth-child(odd) div, li:nth-child(even).x) + i",
  "i[class~=x] > :dir(rtl):has(~ *)", ":first-of-type:first-child:last-child ~ .x",
  "p#m ~ div:last-of-type:nth-last-of-type(2n+1) + :not(div, [data-a=A]:is(p, *[title^=o i]) ~ p.y.y):nth-child(n+2):where(li)", "li.X", ":nth-last-of-type(-n+2):only-of-type.z",
  ":only-of-type:is(li:nth-child(-n+3):first-of-type p:nth-last-of-type(1)):not(:not(:nth-child(odd) *, #m[class]:nth-last-of-type(2n) + [class~=x]:nth-child(odd):only-of-type):where(*#m.z li))",
  "i ~ i:has(> p:scope > div:dir(rtl) + li#m[class])", ":scope:nth-child(2) + .z:nth-child(1 of li.z:last-child > div#k:first-child li.x)", "li:nth-child(2) > p", "i#m.z + p",
  "i:has(+ p:first-child#a ~ li):first-of-type > *.z#e", "div ~ li:is([id]:not(p:only-child)):nth-child(2 of i > *)", ":nth-last-of-type(2n+1) div:only-child", "*#e#m + li", ".z",
  "*[class~=x] ~ :not(.y) div.z:has(> i:last-of-type i)", "p > *:not(:dir(rtl):only-child)",
  ":is(:nth-child(even):only-of-type, p:nth-child(1 of i.z[data-a=A], i p + div:empty):only-of-type > div:dir(rtl) > li:nth-child(n+2))",
  "li:lang(fr) ~ p:only-of-type :is(div):nth-child(2 of :empty):nth-child(2 of div, *:first-child[title] + *)", "i:where(p)", "li ~ * + :has(*)[class~=x]:is(*:dir(rtl).y)",
  "*:has(+ li.z + li#k.z)",
  "div ~ :nth-child(even of i, *:root > *.x:nth-child(2)):first-child:not(i:not(div ~ *#k#k) ~ [title^=o i].X + *:not([id]:nth-child(-n+3):nth-last-of-type(1), :only-child), p)",
  "li:is(div, *)", ":only-of-type#a.X > :not(div#e#e)", "i:has(~ .z:nth-child(2):last-child * + li):not(i div.x.X) ~ i:not(p)",
  ":where(li:nth-last-of-type(2n):nth-last-of-type(2n+1) i, *:only-child):has(+ p).x ~ i", "*:lang(fr)[class] > .z:nth-last-of-type(-n+2):nth-last-of-type(-n+2)",
  ":nth-child(-n+2 of p:empty, i:last-of-type:last-of-type):not([id]:nth-last-of-type(1).y):has(> div[title])", "p:nth-child(1 of li#a):dir(rtl)",
  "li ~ :only-child:not(*#k:nth-child(1 of :lang(fr):nth-child(-n+3)#k > p) i#k, li > i :not(i:nth-child(odd):last-child ~ li:nth-child(-n+3).x > i:nth-child(odd):first-of-type))",
  "i:is(i:where(li:only-child i#m:nth-child(2) i:last-of-type[title], :last-child:root):nth-child(2 of p:nth-last-of-type(-n+2) > *:only-child:nth-last-of-type(2n) *[id].z), *:where(*.x#m + :last-of-type:nth-child(even):nth-last-of-type(2n+1)))#a + :is(div) > *.X",
  "div > li:where(:where(:lang(fr).z) div#m ~ :nth-last-of-type(1))",
  "*:dir(rtl) + div:not(li.x :not(p.X:lang(fr) > *[data-a=A] #e):not(.x) i.y[title^=o i], div:where(*.x div ~ p:last-child)[class] + [id]:first-of-type):nth-last-of-type(2n+1)",
  "div > p:has(> *:only-child:root p:first-child ~ .z) li:is(:empty:not(p:lang(fr) > li)#k)",
  "p:has(~ :nth-child(odd):nth-last-of-type(-n+2).y + i.X).X + i:is(:not(:nth-child(even)):is(:root.x div + div.x.x, li:nth-last-of-type(-n+2)):not(li[data-a=A] + p:first-of-type, li)) li:is(:dir(rtl)):first-child",
  "* > *", "div:nth-child(-n+2 of [data-a=A].X i, *:nth-child(even) p) > :empty",
  ":not(:nth-child(1 of .y[class] + i) + *:first-of-type:nth-last-of-type(1))#e[id] + :not(:first-of-type:where(div, i:empty ~ li:empty):not(li)) div.x", ":last-child",
  "i:nth-child(1 of *:nth-last-of-type(2n+1) + i:only-child:nth-last-of-type(2n+1)):nth-last-of-type(1) + i:only-of-type p:is(*)", "p:nth-child(even of .z)",
  "p:is(* > :where(div):last-of-type ~ #e:where(i:first-child)):is(p#e)", ":last-child:is(div.X + div)", "i ~ :last-of-type:not(.x)#k",
  ":where(:nth-child(odd):first-of-type > #e[class~=x]:only-of-type > li:only-of-type)#m:nth-last-of-type(2n+1)",
  "p:only-of-type + li > li:where(i.x > *:not(:nth-child(3n+1).X[title], p.x:lang(fr)), :is(li:nth-last-of-type(-n+2) .z[title^=o i]):not(div:nth-child(even).y, * > li:nth-child(even):last-of-type + *[title]).y + li:first-of-type > div:last-child):not(li[title].y ~ div:nth-child(1 of *.x ~ i, .z ~ *:nth-last-of-type(2n)#m + li.x):nth-child(2 of :last-of-type ~ i:only-child, i + li:first-child + i:empty:lang(fr)))",
  "p:is(*:is(li:nth-last-of-type(2n+1):first-of-type .z ~ #a), i:not(:scope:first-of-type + i:last-of-type.z) div.y.y div:only-of-type)", "* p#k",
  ".y:where(*) + li:first-child.z ~ p", ":has(~ *#e:nth-last-of-type(-n+2) ~ :nth-child(2).X.x) > .x[title]",
  ":dir(rtl):last-of-type:where(div:nth-child(-n+2 of *:nth-last-of-type(2n+1):nth-last-of-type(2n+1), .x) ~ :only-child [title^=o i]) + p",
  "p:is(.x[id].y > i:nth-child(-n+3)#e):first-of-type + div:nth-child(2 of i:nth-last-of-type(-n+2)[class] li:empty:first-child):not(*)", "div#a",
  "p:has(> :nth-child(even):dir(rtl).y) ~ *[id]:not(div:dir(rtl)) > *", "i", "div:first-of-type:nth-last-of-type(-n+2) + i:first-child", "div:last-of-type > li", "p:not(div)",
  "li.x ~ :not(p:not(li:only-of-type).z ~ div:not(i .z, i#a:nth-last-of-type(-n+2)):only-child ~ div:not(p:nth-child(3n+1), :scope[id]:only-of-type i):first-child, div:where(.y:nth-child(-n+3), div.x > :only-child.x[id])#m div:root:is(:nth-child(n+2):nth-last-of-type(2n) > *:only-of-type)).x + li[class~=x]",
  "* ~ li.z:only-child > li", "div:scope", "i:has(~ p:dir(rtl) :last-child):has(*:only-of-type ~ div) li.x", "li.x", "i:root ~ div:root", ":where(:last-child) > li",
  "[data-a=A]:last-child ~ li:where(div:where(div#e + li.x, p:last-of-type):not(p:scope + div, p div:scope) > p > p[class~=x]):not(.y)",
  "p.z:not(div:is(:only-of-type:nth-last-of-type(-n+2)):scope + :lang(fr)) + i:where(li.y + p).x div:nth-child(even of li + li:lang(fr) + p):first-child",
  "li:nth-last-of-type(-n+2) ~ .x #e:not(li:nth-child(2 of div:nth-last-of-type(2n+1).x, i#m:only-child > .z:nth-last-of-type(2n+1)).x + p:nth-last-of-type(2n+1):is(* :first-of-type:last-of-type, li:scope p:nth-child(3n+1)) + :only-child)#m",
  "i:nth-child(3n+1) *:nth-last-of-type(1):is(.y:is(li:last-child#e) + *:is(li):not(li + *))", "*:root", ":lang(fr)", "li ~ div:only-of-type:nth-last-of-type(2n) > div:has(p.z)",
  ".x > div:last-of-type:has(~ li#m :scope#k)", "i:scope", "li i:nth-child(even of .x:nth-child(-n+3))",
  "i:is(*:not(div:last-of-type + *.z:last-of-type > [title^=o i]:nth-last-of-type(2n+1):root, * + div:nth-last-of-type(2n+1)[title^=o i]) ~ *, #m.X[title^=o i] ~ i:where(*[id].z ~ li > :last-of-type:nth-child(-n+3)):last-of-type) ~ :lang(fr)",
  "div + li", "* ~ li:nth-child(2 of :lang(fr) + :lang(fr):nth-last-of-type(2n+1)#a)", "[id]:root",
  "p :where(p.y > .y:not(li:only-of-type > p:nth-last-of-type(1):nth-last-of-type(1), :only-child:last-of-type:lang(fr) ~ :only-child[class]):is(p.x:nth-child(3n+1) ~ li#m) ~ div:nth-child(odd).y)#a:nth-last-of-type(2n) + *",
  "*:nth-child(-n+2 of *, p > *)", "p[class]:first-of-type", "*:dir(rtl)", ":nth-child(-n+3):only-of-type ~ div:last-of-type:not([class~=x], i#k)",
  "i:nth-child(3n+1):nth-child(1 of * :nth-last-of-type(2n+1):empty:nth-last-of-type(1)) > div:nth-child(2):where(li)",
  "*:nth-last-of-type(1) > :not(:dir(rtl)):has(div + li:nth-last-of-type(1)#k *):not(li:root:last-child > :only-child:where(:nth-last-of-type(1) + :nth-last-of-type(2n+1):nth-last-of-type(2n)[data-a=A]))",
  "i:last-child:nth-child(-n+2 of i:last-child > :last-child:nth-last-of-type(1), li#k[class])",
  "div#k:scope + p:nth-child(n+2):not(:nth-last-of-type(1) *:not(div:dir(rtl).x p#a > li)) + .x", ":is(p.y:first-of-type).X", "div:not(li:nth-child(odd):first-of-type) ~ i.z",
  "i:only-child:first-child ~ :nth-last-of-type(-n+2).z :nth-last-of-type(2n):nth-child(-n+2 of i:nth-child(2), * > i:nth-child(-n+3)#m):nth-last-of-type(1)",
  ":not(*:nth-child(1 of *, *#a:only-child).z)",
  "i#e ~ i:not(:where(:lang(fr)#e li:last-child + p.X, :only-of-type:nth-last-of-type(2n+1):first-of-type):is(i:lang(fr).x, li):last-child, *)",
  ":nth-child(1 of i#k > [id].z, p:nth-last-of-type(2n) > *[id].x) div:not(*):nth-child(even of :last-child > li:only-child:root)",
  "i > :where(*:nth-child(1 of :first-of-type:nth-last-of-type(2n+1) i:empty:first-child, :nth-last-of-type(1))[class] i:scope:last-of-type > *.x[id]) + [class~=x]:nth-child(2)",
  "div:nth-child(n+2):nth-child(odd)",
  ":not(*:not(div)[title^=o i] + :where(div:lang(fr):nth-last-of-type(2n+1) ~ *:nth-last-of-type(-n+2), *:nth-child(even)) ~ :not(*:nth-child(n+2) + i:last-of-type, :first-child:only-child:nth-last-of-type(-n+2)):scope#m):nth-child(3n+1):is(p:only-of-type) ~ div:not(p.z :only-child:root):not(p > *:is(i.X#e ~ i, [id]:scope ~ div:last-of-type) ~ i:only-of-type, i)",
  "*.x:where(.X:last-child:only-of-type > *:not(:nth-child(even)#m[data-a=A] > :nth-last-of-type(1))) + div:nth-last-of-type(2n+1)", "div:nth-last-of-type(-n+2) > :first-of-type",
  ":not(.x:nth-child(2 of p) div ~ #k.y:nth-child(-n+3)) > *:where(:not(p:nth-last-of-type(2n)) > i)", ":has(~ i ~ p#m) > div.X", "i:last-child + :nth-last-of-type(1)", ".z + i",
  "*#a:not(p:nth-last-of-type(1) i:only-child:is([title^=o i]:nth-last-of-type(-n+2):first-of-type > *:dir(rtl)) + .y:nth-child(n+2)) + li:dir(rtl):first-of-type li",
  "i:not(p:nth-child(-n+2 of div :last-of-type.y) ~ :nth-last-of-type(2n+1):where(:first-child:nth-last-of-type(1):only-child > *, .y + li + li.x:first-child):where(li > .z:first-child)):not(i, i)",
  ":scope#m:nth-last-of-type(1)", "div:last-of-type:scope ~ p:first-child:has(+ [class])",
  ":not(div:nth-child(3n+1)):nth-child(3n+1):nth-child(3n+1) > p:where(li.X:is(.y, *:nth-last-of-type(1)) > p:not(.z:dir(rtl)):first-child) ~ li#a:lang(fr)",
  "i[title^=o i]:not(p:nth-child(even of :lang(fr) ~ i, div#k:nth-last-of-type(2n) > p:only-child:nth-last-of-type(2n)):not(p:first-of-type > li:last-of-type:only-child #k.x)) li",
  "div:dir(rtl) *", "i:lang(fr)[title] + p:has(+ [title]:only-child)", "[data-a=A]", "p.z", ":nth-child(-n+3) p li[title^=o i]:has(> p[title] > *:first-child:last-of-type)",
  ":nth-child(1 of i + i:nth-last-of-type(1):nth-child(odd) + p):not(i:first-child > p:not(:empty):last-of-type):only-of-type > div.x:only-of-type ~ *:nth-child(2 of p:nth-child(2))",
  "i > p:not(li[data-a=A] > i:is(p.y i:last-of-type.z))", "div i + div.x:nth-child(even)", "[class]",
  "*:has(> :nth-last-of-type(1) > :lang(fr):nth-child(n+2).x):where(p:nth-child(even) > div:where(p :nth-child(n+2), :nth-last-of-type(2n+1):last-of-type > p)) > div:is(:first-child:last-of-type ~ div:is(.X:root:last-child > li:first-child) ~ #a:where(* + p:lang(fr):nth-last-of-type(2n) ~ li)).x",
  "li:has(> p)#a", "li > :nth-last-of-type(2n+1):first-of-type[class~=x]",
  "li:only-of-type:not(*:is(p[data-a=A] > :only-child:last-child:root):nth-last-of-type(2n) > i, i:not(li:nth-last-of-type(2n+1)) ~ li:where(i :first-child):scope i)",
  "div:dir(rtl) > div[class~=x]", ":first-of-type#m", "li ~ i",
  "li:not(div):not(.z[class]#m > div:not(div ~ li.x:last-child, * > *.X)[data-a=A]) > li:not(div:nth-child(-n+2 of p, p > :last-of-type:scope div) li:nth-child(2 of [class~=x][title] li ~ p):nth-child(-n+2 of i:first-child:nth-child(3n+1)))",
  "div.x:scope", ":has(+ :nth-child(-n+3)#a.z + [data-a=A]:last-child)", "li:last-child:nth-last-of-type(-n+2)",
  ":not(*:not(p:nth-last-of-type(1) ~ p:last-child:nth-child(n+2), li:nth-child(n+2):lang(fr) + div.z):is(div[id]:last-child li:nth-child(odd).z ~ :nth-child(-n+3):only-child, *.x:nth-last-of-type(2n+1) ~ div)):only-child:first-of-type > li div.x",
  "p.y", ":has(li:nth-last-of-type(2n+1):lang(fr) + #e)#e:scope + li", ".x:last-child + div:has(+ p).z ~ li", "i > i", ":nth-child(even) + div > li",
  ":is(div:is(li:nth-last-of-type(1):only-of-type) > [title]:last-of-type :last-of-type:only-of-type:last-child) div:empty[id] > p:not(:nth-child(n+2).z):root",
  "p:first-child:nth-last-of-type(1) i:not(i:nth-child(1 of *[class~=x][title^=o i]) .x)",
  ":not(div:not(div):nth-child(2 of :only-of-type ~ :only-child:root + div:only-child) > p):not(*:is(:first-child ~ p:dir(rtl):only-child, div.z .x)[class], :first-of-type + i:dir(rtl):last-child) > p:where(p.z :nth-last-of-type(-n+2).y:not(:first-of-type))",
  ":first-of-type:not(li:nth-last-of-type(2n)) li.y div", "p:first-of-type:where(* + li.x:nth-last-of-type(1), p ~ :last-of-type) div",
  "div + p.X:not(i[title^=o i]) :is(:not(#k#k:nth-child(2) ~ i) > div ~ :last-of-type.y[class])[title]:not(li:first-of-type:nth-last-of-type(1))",
  "i:last-of-type ~ p:last-child.x",
  ":not(i:is(p:empty > *.X.x, :only-child + i[title^=o i] ~ .x.X):not(*, i:root + :only-of-type :last-child:first-of-type) + p + div):only-of-type",
  "*[class~=x]:nth-last-of-type(2n) li", "p:nth-child(n+2).z ~ .x:nth-child(-n+2 of li:last-child:first-of-type)",
  "i:not(p:where(div:dir(rtl) *:only-child#e) ~ li.y ~ *, :nth-child(2 of li > :nth-last-of-type(1).x:only-child, .z:nth-last-of-type(1)):lang(fr)) ~ [title]:nth-last-of-type(-n+2)",
  "li + :where(li[data-a=A] > :last-child:not(* + div:root):is(p#a.z) ~ i.x).x:lang(fr)", "p:scope.z", "div:nth-child(1 of li p:empty)", ".X",
  "li:not(*):not(:nth-child(even):scope, *.x.X div:nth-last-of-type(2n+1):is(div ~ li.X, i.z#m ~ i)) > li:first-child", ":scope p + li",
  "p:is(i:nth-child(odd) div) p:not(:not(li, div.y[class~=x] + div:last-child:last-child ~ :nth-last-of-type(1):scope:nth-last-of-type(1)):nth-child(-n+3):last-of-type).X",
  "p:is(p > i.y.y)", "i:is(:nth-last-of-type(2n+1)[class~=x] + p:not(div:last-of-type)):not(div ~ i)", ".x:nth-last-of-type(-n+2).x ~ p:not(p:is(div:root.z).x)", "*:scope",
  "p ~ li:root", ":is(li:is(div:last-child.z > p.x div:nth-child(odd)) *.z + div):nth-last-of-type(1) div#a", "[class~=x]:nth-child(even of li > li:first-of-type):dir(rtl)",
  "[title^=o i]:not(:last-child:is(:scope[class~=x] + i > li))", "div:dir(rtl):only-child", "li:nth-child(2 of p:first-child ~ *.y) > p",
  "*:is(div ~ [class].x, p[id]:nth-child(odd)):nth-last-of-type(2n+1) *:is(:nth-child(-n+3)):first-child", "i:nth-last-of-type(2n+1):nth-child(1 of i#e#a) *",
  ".X:is(div:is(p ~ #a:dir(rtl):empty + div.x, * *:only-child p):is(li.x.x + li:first-child:last-of-type))#k",
  "*:is([title^=o i]:empty.x ~ li):nth-child(2 of li, [id]:scope > div) :is(li:first-of-type:first-child + :nth-child(3n+1), .x#k)",
  "p:nth-child(odd):last-of-type > *:not(*:not(div:last-of-type):not(li.x + div:root) :where(.x.x, p).y:scope ~ *:nth-last-of-type(1), li:not(div#e):not(:nth-last-of-type(2n+1):nth-last-of-type(1):nth-child(3n+1))) ~ [class]",
  "*#e li",
  "li:is(li:nth-child(3n+1) > :nth-child(3n+1)[data-a=A]:scope):is(li ~ :is(li.x:first-of-type + i:nth-last-of-type(2n+1) + *, .x:nth-last-of-type(2n)), p:last-of-type) > div.y.z",
  "div:where(p:not(p:dir(rtl) + :nth-child(-n+3):only-of-type:nth-last-of-type(-n+2)), li#a):not(:nth-child(odd).y[id] > *:not(:scope:nth-child(n+2).y :only-child, * ~ p:last-child + p):nth-last-of-type(2n+1)) ~ *:has(> p .x:scope.y)",
  ":nth-last-of-type(2n+1) + *:nth-child(n+2):has(+ p)", "i.z[class] .z.z.y", "*.z:last-child", ":is(:only-of-type.y) > div[title^=o i] + i:has(~ div#k).y", "i > div",
  "li:has(+ .X.z > :nth-last-of-type(1).y:first-child)", "i.X[class~=x]",
  "p:nth-last-of-type(2n) + li:empty:has(> p#k:last-child + div:nth-last-of-type(-n+2).x) + :not(:empty + i:where(p[title] #a:last-child)#k li.z:not(li.z:dir(rtl), * + p#a))",
  "#m#k", "li.z", ":only-of-type p:nth-child(2 of li ~ p + *) > li:not(.x[title] > :nth-last-of-type(1))",
  "li:nth-last-of-type(2n):not(.z + .z:nth-child(n+2):not(i:only-of-type > li#e ~ p:nth-last-of-type(-n+2)))",
  ":only-child:dir(rtl):nth-child(-n+2 of [data-a=A]:scope.z, :empty:nth-last-of-type(2n+1)[class] ~ *) i:nth-child(2 of div:last-child:nth-last-of-type(1) + p.y.x)",
  "div:not(p.x.X i.z:where(i:last-of-type ~ :empty#k)) > :last-of-type:is(p:not(p, i:nth-child(3n+1))#m > div:nth-child(1 of *.x > *#m.y):is(p#k)):last-child",
  ":lang(fr):last-of-type:not(p:where(p:nth-last-of-type(1)):where(*))", "p:nth-child(-n+2 of *.z, li:nth-last-of-type(2n):root)[title] ~ p#a > p.x[class~=x]",
  ":where(div ~ i:not(li[data-a=A], p).z div:where(div:nth-child(3n+1):dir(rtl) > div, p)) + p", "li > div:last-of-type.X :not(p *[title^=o i].x):only-of-type",
  "*.x:not(li#m:not(i:nth-child(2):only-of-type li.X:nth-last-of-type(1))) ~ *:not(*.x i.y:only-child, *:nth-last-of-type(2n).y)",
  "div ~ [class]:not(p:is(div * + p) + [id] p) :nth-child(even):nth-child(2):is(p:nth-child(1 of * #k.x, li:only-of-type):empty)",
  ":not(:last-of-type:where(p:nth-last-of-type(-n+2):nth-child(-n+3)) > div[title] :nth-child(n+2)):first-of-type > div:nth-child(2) ~ div",
  "i:has(+ i.x:nth-child(even) + li ~ p[id][id]) + :only-of-type:not(* > .y) ~ :nth-child(n+2)[title]:has(i.X:only-of-type)",
  "i:nth-child(even) + :nth-last-of-type(1):last-of-type > :first-of-type", "*:only-of-type:not(.z) ~ li.x:has(+ *:last-child) ~ li:nth-child(n+2)", "p#m ~ li",
  ":nth-last-of-type(2n+1):not(*.X):has(~ *:nth-child(odd):nth-last-of-type(2n+1) + i#k:nth-last-of-type(2n+1))",
  "*:only-child:not(div.x:not(li:lang(fr):nth-child(odd) ~ i#e:nth-child(even), div:last-child))", ":first-of-type ~ li:nth-child(-n+3)",
  ":not(.X *:nth-child(2 of div):nth-last-of-type(2n+1), #m.x:nth-last-of-type(1) + li:nth-last-of-type(2n+1):first-child):nth-last-of-type(2n) :first-child", "div#k",
  "div:not(:nth-child(even of .x:nth-last-of-type(1)#a):nth-child(1 of i + :only-child:first-child:root, #e:only-of-type.X ~ li#m ~ div#e), :where(:nth-child(2):nth-child(2) p + li.x):nth-child(even of :nth-last-of-type(1), li:lang(fr):root + li[data-a=A] + p) > :nth-child(-n+3).y:last-of-type i[id]):not(.y:is(i + li#e + p) + .y.z, p:only-child.y)",
  "li.x#e + div", ":not(:where(*.x.z > :first-child)#a i:nth-child(-n+2 of div.X.x), p.y + i)", ":is(*):last-of-type.z", "li.z:is(p > .X)",
  "i:is(*, li.y:nth-last-of-type(1) ~ [id].y).x", ":only-of-type:nth-last-of-type(-n+2):only-of-type + p", ":first-child",
  "div[title^=o i]:where(.z > p:first-child li#k:where(p.x)) p[data-a=A]", "i:scope ~ p:not(li + i:nth-child(2 of p.x.x))",
  "li:last-of-type:is(.z ~ div:is(div):nth-child(odd)) > p:nth-child(2 of i li:nth-child(n+2):first-of-type):where(#k ~ .y:first-of-type:nth-last-of-type(2n)) + i",
  "i#m:root > *:not(.y:first-of-type, div)",
  "i:nth-last-of-type(2n+1):only-of-type ~ :nth-last-of-type(2n):is(:nth-child(2 of *:last-child > p:nth-child(3n+1):nth-last-of-type(2n+1), div:nth-child(odd).z > i#m.x))",
  "p:nth-last-of-type(2n+1)",
  ":is(i:only-child[class~=x] > :last-of-type:not(div).X):not(li#m ~ li i):nth-child(1 of li.x:lang(fr) + li:nth-last-of-type(1), div:nth-last-of-type(2n+1):root) > div#a",
  "i:nth-last-of-type(1)[class] + li:not(:is(:dir(rtl)[title] ~ :first-child):nth-last-of-type(-n+2):only-child, *:nth-child(odd)):is(:is(div.z:only-of-type ~ div:nth-last-of-type(1).y)[data-a=A])",
  "*:has(+ *:nth-last-of-type(2n+1) + i:nth-child(even))#a + *:where(:last-of-type:nth-child(-n+3).z > li > i:not(div.z:nth-child(3n+1))):has(~ li ~ :empty:last-of-type ~ *[title^=o i])",
  ":not(:nth-last-of-type(2n):nth-last-of-type(1):is(*#m:first-of-type ~ div:nth-last-of-type(-n+2)) + div > *:last-child, li:not(* + p:last-of-type, i[title^=o i]:root + div:last-of-type.x) ~ div) > div",
  "*:has(> *:nth-child(3n+1):nth-last-of-type(2n+1) ~ p[title]#m).x",
  "*:not(p:nth-child(-n+3) i:not(:nth-child(even):first-child#m, i:empty:last-of-type) + [data-a=A]:where(p > div ~ [data-a=A]:last-of-type:only-of-type, .x:last-of-type.z > i:only-of-type), :nth-child(2)):where(p:not(*.x + *)) p > i:has(+ [class]):last-of-type",
  "i:nth-child(-n+2 of *:scope.z :scope):has(> :nth-child(odd)) > p:nth-child(odd):first-of-type", "#e:scope[id]",
  ":where(i, [title^=o i]:nth-child(odd):is(p[id] > p > :nth-last-of-type(-n+2)) + :last-child:nth-child(even of i#k#k) + .y).x",
  "i:not(:is(i:first-child):nth-child(even of div:nth-child(even):first-of-type, [id]:nth-child(even) *):only-child ~ *, * i:not(div):last-child).x + :nth-child(1 of p:lang(fr):nth-last-of-type(2n+1) + div:only-of-type) ~ li.x",
  "[class]:lang(fr) li", "p:dir(rtl):nth-child(2)", "li:has(~ :last-child ~ :nth-child(odd)) > div:where(div) > i",
  ":nth-last-of-type(1):dir(rtl) ~ :nth-child(3n+1):only-of-type:has(> i:last-of-type ~ li.z)",
  "li.X > :nth-last-of-type(1):is(:first-child > [title] + .z:last-child):nth-last-of-type(-n+2)",
  "div.x:not(:first-child:is(*:last-child:nth-child(n+2), div.x:scope ~ .X:only-child[title^=o i]).x) > :nth-child(2 of :nth-last-of-type(2n))[id]", "i.x:nth-last-of-type(-n+2)",
  "li + :first-child:only-of-type:has(p:lang(fr))", "li:not(:nth-last-of-type(2n):nth-child(3n+1) ~ div:nth-last-of-type(2n)) + p.x", "i:nth-child(2)",
  "li.z + *:root:not(:nth-child(3n+1):not(i:dir(rtl))[title] i, p.x)",
  "i:where(:where(* > li ~ li, .x[title^=o i]).y > i :nth-child(2)#e:not(:first-child + i.x#e p[data-a=A]), *[class~=x] :is(:lang(fr):first-child ~ :nth-child(-n+3), li.x[id] > [title^=o i].z):nth-child(-n+3) > *:not(* ~ [data-a=A]:nth-last-of-type(1) > li:nth-child(3n+1)))",
];
for (const selector of MADE) test(`${selector} (made by chance)`, () => every(selector));
