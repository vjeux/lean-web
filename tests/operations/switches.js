// What is shown by the languages of the user and by what an engine knows (SVG 2, 5.9 and 5.10): `systemLanguage`, `requiredExtensions` and `switch`. The user's languages are en-US and en.
const drawn = (markup) => picture(svg(`<svg xmlns="http://www.w3.org/2000/svg" xmlns:x="urn:x" width="3" height="1">${markup}</svg>`), 3, 1);
const one = (x, fill, rest = "") => `<rect x="${x}" width="1" height="1" fill="${fill}" ${rest}/>`;
const page = (markup) => svg(`<svg xmlns="http://www.w3.org/2000/svg" width="40" height="20">${markup}</svg>`);
const big = (x, id, rest = "") => `<rect id="${id}" x="${x}" width="10" height="10" ${rest}/>`;
// Which of them are there, by what is hit: a picture of Chromium knows no language of the user.
const places = (root) => [5, 15, 25].map((x) => hit(root, x, 5)).join();
const languages = ["en", "en-US", "EN", "en-us", "en-GB", "en-US-x", "en-Latn-US", "de", "de, en", "de,en", "en, de", "de, fr", "", " ", ",", "de,", "en,", ",en", " en ", "en ", "\ten", "de en", "en de", "en;", "e", "eng", "en-", "-en", "*", "en-*", "en_US", "x-en", "i-en", "mul", "und", "en-us-posix", "de ,en", "de, , en", "en-US, en-GB"];
for (const language of languages) {
  test(`systemLanguage=${JSON.stringify(language)}`, () => places(page(big(0, "a", `systemLanguage="${language}"`) + big(10, "b"))));
  test(`switch with systemLanguage=${JSON.stringify(language)}`, () => places(page(`<switch>${big(0, "a", `systemLanguage="${language}"`)}${big(10, "b")}</switch>`)));
}
const extensions = ["", " ", "http://www.w3.org/1999/xhtml", "http://www.w3.org/1998/Math/MathML", "http://www.w3.org/2000/svg", "http://www.w3.org/1999/xlink", "HTTP://www.w3.org/1999/xhtml", "http://www.w3.org/1999/xhtml http://www.w3.org/1998/Math/MathML", "http://www.w3.org/1999/xhtml,http://www.w3.org/1998/Math/MathML", "http://www.w3.org/1999/xhtml x", "x", "http://www.w3.org/TR/SVG11/feature#Shape", " http://www.w3.org/1999/xhtml "];
for (const extension of extensions) {
  test(`requiredExtensions=${JSON.stringify(extension)}`, () => drawn(one(0, "lime", `requiredExtensions="${extension}"`) + one(1, "blue")));
  test(`switch with requiredExtensions=${JSON.stringify(extension)}`, () => drawn(`<switch>${one(0, "lime", `requiredExtensions="${extension}"`)}${one(1, "blue")}</switch>`));
}
for (const feature of ["", "http://www.w3.org/TR/SVG11/feature#Shape", "x"]) test(`requiredFeatures=${JSON.stringify(feature)}`, () => drawn(one(0, "lime", `requiredFeatures="${feature}"`) + one(1, "blue")));
test("both attributes", () => places(page(big(0, "a", `systemLanguage="en" requiredExtensions=""`) + big(10, "b", `systemLanguage="de" requiredExtensions="http://www.w3.org/1999/xhtml"`) + big(20, "c", `systemLanguage="en" requiredExtensions="http://www.w3.org/1999/xhtml"`))));
test("a switch with a g of each language", () => places(page(`<switch><g systemLanguage="de">${big(0, "a")}</g><g systemLanguage="en">${big(10, "b")}</g><g>${big(20, "c")}</g></switch>`)));
test("a switch with the best of several languages behind a good one", () => places(page(`<switch>${big(0, "a", `systemLanguage="en-GB"`)}${big(10, "b", `systemLanguage="en"`)}${big(20, "c", `systemLanguage="en-US"`)}</switch>`)));
// What a switch takes.
const choose = (name, children, attributes = "") => test(name, () => drawn(`<switch ${attributes}>${children}</switch>`));
choose("an empty switch", ``);
choose("a switch whose first child is enough", one(0, "lime") + one(1, "red"));
choose("a switch with none that counts", one(0, "red", `systemLanguage="de"`) + one(1, "red", `systemLanguage="fr"`));
choose("a switch with one of another namespace first", `<x:rect width="1" height="1"/>` + one(1, "lime"));
choose("a switch with an unknown element first", `<unknown/>` + one(1, "lime"));
choose("a switch with a title first", `<title>a</title>` + one(1, "lime"));
choose("a switch with a desc first", `<desc>a</desc>` + one(1, "lime"));
choose("a switch with metadata first", `<metadata/>` + one(1, "lime"));
choose("a switch with defs first", `<defs/>` + one(1, "lime"));
choose("a switch with a style first", `<style>rect { fill: lime }</style>` + one(1, "red"));
choose("a switch with a script first", `<script/>` + one(1, "lime"));
choose("a switch with a symbol first", `<symbol/>` + one(1, "lime"));
choose("a switch with a gradient first", `<linearGradient/>` + one(1, "lime"));
choose("a switch with an animation first", `<set attributeName="x" to="9"/>` + one(1, "lime"));
choose("a switch with a clipPath first", `<clipPath/>` + one(1, "lime"));
choose("a switch with a foreignObject first", `<foreignObject/>` + one(1, "lime"));
choose("a switch with an empty g first", `<g/>` + one(1, "lime"));
choose("a switch with a tspan first", `<tspan/>` + one(1, "lime"));
choose("a switch with a g that isn't displayed first", `<g display="none"/>` + one(1, "lime"));
choose("a switch with one that isn't displayed first", one(0, "red", `display="none"`) + one(1, "lime"));
choose("a switch with one that is hidden first", one(0, "red", `visibility="hidden"`) + one(1, "lime"));
choose("a switch in a switch", `<switch>${one(0, "red", `systemLanguage="de"`)}</switch>` + one(1, "lime"));
choose("a switch with a g whose content is of another language", `<g>${one(0, "red", `systemLanguage="de"`)}</g>` + one(1, "lime"));
choose("a switch that isn't displayed", one(0, "red"), `display="none"`);
choose("a switch of another language", one(0, "red"), `systemLanguage="de"`);
choose("a switch with a transform", one(0, "lime") + one(1, "red"), `transform="translate(1)"`);
choose("a switch with a fill", `<rect width="1" height="1"/>` + one(1, "red"), `fill="lime"`);
choose("a switch with an svg", `<svg systemLanguage="de">${one(0, "red")}</svg><svg>${one(0, "lime")}</svg>`);
choose("a switch with a use of nothing", `<use href="#a" systemLanguage="de"/><use href="#b"/>${one(2, "red")}`);
test("a switch with a use of something", () => drawn(`<defs>${one(0, "red", `id="a"`)}${one(1, "lime", `id="b"`)}</defs><switch><use href="#a" systemLanguage="de"/><use href="#b"/>${one(2, "red")}</switch>`));
// Where the attributes say nothing, or something else.
test("a use of what is of another language", () => drawn(`<defs>${one(0, "lime", `id="a" systemLanguage="de"`)}</defs><use href="#a"/>${one(1, "blue")}`));
test("a use in another language", () => drawn(`<defs>${one(0, "red", `id="a"`)}</defs><use href="#a" systemLanguage="de"/>${one(1, "blue")}`));
test("a clip of another language", () => drawn(`<clipPath id="c" systemLanguage="de"><rect width="1" height="1"/></clipPath><rect width="3" height="1" fill="lime" clip-path="url(#c)"/>`));
test("a shape of another language in a clip", () => drawn(`<clipPath id="c"><rect width="1" height="1" systemLanguage="de"/><rect x="1" width="1" height="1"/></clipPath><rect width="3" height="1" fill="lime" clip-path="url(#c)"/>`));
test("a mask of another language", () => drawn(`<mask id="c" maskUnits="userSpaceOnUse" x="0" y="0" width="3" height="1" systemLanguage="de"><rect width="1" height="1" fill="white"/></mask><rect width="3" height="1" fill="lime" mask="url(#c)"/>`));
test("a pattern of another language", () => drawn(`<pattern id="c" patternUnits="userSpaceOnUse" width="1" height="1" systemLanguage="de"><rect width="1" height="1" fill="lime"/></pattern><rect width="3" height="1" fill="url(#c) red"/>`));
test("a gradient of another language", () => drawn(`<linearGradient id="c" systemLanguage="de"><stop stop-color="lime"/></linearGradient><rect width="3" height="1" fill="url(#c) red"/>`));
test("a marker of another language", () => drawn(`<marker id="c" systemLanguage="de" markerUnits="userSpaceOnUse" markerWidth="1" markerHeight="1"><rect width="1" height="1" fill="lime"/></marker><path d="M0 0h1" marker-start="url(#c)"/>`));
test("an svg of another language", () => drawn(`<svg systemLanguage="de">${one(0, "red")}</svg>${one(1, "blue")}`));
test("a symbol of another language", () => drawn(`<symbol id="a" systemLanguage="de">${one(0, "lime")}</symbol><use href="#a"/>${one(1, "blue")}`));
test("an a of another language", () => drawn(`<a systemLanguage="de">${one(0, "red")}</a>${one(1, "blue")}`));
// What an element says while it isn't shown, and when that changes.
const boxOf = (e) => { const b = e.getBBox(); return [b.x, b.y, b.width, b.height].join(); };
test("the box of a switch", () => boxOf(page(`<switch>${big(0, "a", `systemLanguage="de"`)}${big(10, "b")}${big(20, "c")}</switch>`).find("switch")));
test("the box of a g with one of another language", () => boxOf(page(`<g>${big(0, "a", `systemLanguage="de"`)}${big(10, "b")}</g>`).find("g")));
test("the box of one of another language", () => boxOf(page(big(0, "a", `systemLanguage="de"`)).find("#a")));
test("the box of one that a switch leaves out", () => boxOf(page(`<switch>${big(0, "a")}${big(10, "b")}</switch>`).find("#b")));
test("what is hit in a switch", () => places(page(`<switch>${big(0, "a", `systemLanguage="de"`)}${big(10, "b")}${big(20, "c")}</switch>`)));
test("what is hit of another language", () => places(page(big(0, "a", `systemLanguage="de"`) + big(10, "b"))));
const changed = (name, markup, change) => test(name, () => { const root = page(markup); const before = places(root); change(root); return `${before} ${places(root)}`; });
const three = `<switch>${big(0, "a", `systemLanguage="de"`)}${big(10, "b")}${big(20, "c")}</switch>`;
changed("a language that changes", three, (root) => root.find("#a").setAttribute("systemLanguage", "en"));
changed("a language that goes", three, (root) => root.find("#a").removeAttribute("systemLanguage"));
changed("a language that comes", three, (root) => root.find("#b").setAttribute("systemLanguage", "de"));
changed("a language that a list gets", three, (root) => root.find("#a").systemLanguage.appendItem("en"));
changed("a language that a list loses", three, (root) => root.find("#a").systemLanguage.clear());
changed("an extension that a list gets", three, (root) => root.find("#b").requiredExtensions.appendItem("x"));
changed("a child that goes", three, (root) => root.find("#b").remove());
changed("a child that comes", three, (root) => { const made = document.createElementNS("http://www.w3.org/2000/svg", "rect"); for (const [key, value] of [["id", "d"], ["x", "0"], ["width", "10"], ["height", "10"]]) made.setAttribute(key, value); root.find("switch").prepend(made); });
// The lists.
const lists = (attributes, read) => () => { const e = page(big(0, "a", attributes)).find("#a"); return read(e); };
test("the lists of an element without the attributes", lists("", (e) => `${e.systemLanguage.length} ${e.requiredExtensions.length} ${e.systemLanguage === e.systemLanguage}`));
for (const value of ["en", "en, de", "en,de", " en , de ", "en de", "", ",", "en,", "en,,de"]) test(`the list of systemLanguage=${JSON.stringify(value)}`, lists(`systemLanguage="${value}"`, (e) => JSON.stringify([...e.systemLanguage])));
for (const value of ["a", "a b", "a,b", " a  b ", "", " ", "a\tb"]) test(`the list of requiredExtensions=${JSON.stringify(value)}`, lists(`requiredExtensions="${value}"`, (e) => JSON.stringify([...e.requiredExtensions])));
test("the attribute after the list changes", lists(`systemLanguage="en,  de" requiredExtensions="a  b"`, (e) => { e.systemLanguage.appendItem("fr"); e.requiredExtensions.appendItem("c"); return [e.getAttribute("systemLanguage"), e.getAttribute("requiredExtensions")].join("/"); }));
test("the attribute after the list is empty", lists(`systemLanguage="en"`, (e) => { e.systemLanguage.clear(); return JSON.stringify(e.getAttribute("systemLanguage")); }));
test("a root of another language", () => places(svg(`<svg xmlns="http://www.w3.org/2000/svg" systemLanguage="de" width="40" height="20">${big(0, "a")}</svg>`)));
const written = (change) => () => { const e = page(big(0, "a", `systemLanguage="en,  de,fr"`)).find("#a"); change(e.systemLanguage); return `${e.getAttribute("systemLanguage")}|${e.systemLanguage.length}`; };
test("the attribute after an item is replaced", written((list) => list.replaceItem("x", 0)));
test("the attribute after an item is removed", written((list) => list.removeItem(0)));
test("the attribute after an item with a comma comes", written((list) => list.initialize("a,b")));
test("an item with a space", () => { const e = page(big(0, "a")).find("#a"); e.requiredExtensions.appendItem("a b"); return `${e.getAttribute("requiredExtensions")}|${e.requiredExtensions.length}`; });
// As `svg/struct/systemLanguage-dom.html` and `systemLanguage-clear.html` of web-platform-tests ask it.
const items = (list) => `${list.length}:${Array.from({ length: list.length }, (_, i) => list.getItem(i)).join("|")}`;
test("an empty item that is put in, taken out and put in again", () => { const list = page(big(0, "a")).find("#a").systemLanguage, seen = []; list.initialize(""); seen.push(items(list)); list.initialize("en"); list.replaceItem("", 0); seen.push(items(list)); list.removeItem(0); list.appendItem(""); seen.push(items(list)); return seen.join(" "); });
test("an extension that is put in, and the list that is emptied", () => { const e = page(big(0, "a")).find("#a"), list = e.requiredExtensions, seen = []; seen.push(list.appendItem("x"), items(list)); list.clear(); seen.push(items(list), JSON.stringify(e.getAttribute("requiredExtensions"))); return seen.join(" "); });
