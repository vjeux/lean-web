// What the interfaces of SVG answer that no other script here asks: where an element is, the sizes and the places of `svg` and `use`, and values that are set on the objects of animated attributes.
const doc = (markup, attributes = `width="40" height="20"`) => svg(`<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" ${attributes}>${markup}</svg>`);
const tried = (steps) => { try { return String(steps()); } catch (error) { return `throws ${error.name}`; } };
const length = (l) => `${Math.round(l.baseVal.value * 1e3) / 1e3}/${l.baseVal.valueAsString}/${l.baseVal.unitType}`;
const nested = `<svg id="s" x="1" y="2" width="20" height="10"><g id="g"><svg id="t"><rect id="r" width="5" height="5"/></svg></g></svg><symbol id="y"><rect id="q"/></symbol><marker id="m"><path id="p"/></marker><pattern id="n"><path id="o"/></pattern><foreignObject id="f"><svg id="u" xmlns="http://www.w3.org/2000/svg"><rect id="v"/></svg></foreignObject><use id="w" href="#r"/>`;
const named = (e) => e === null ? "null" : e === undefined ? "undefined" : e.id || e.localName;
for (const id of ["s", "g", "t", "r", "y", "q", "m", "p", "n", "o", "f", "u", "v", "w"]) test(`the svg and the viewport of ${id}`, () => { const e = doc(nested).find(`#${id}`); return `${named(e.ownerSVGElement)} ${named(e.viewportElement)}`; });
test("the svg and the viewport of the root", () => { const e = doc(nested); return `${e.ownerSVGElement} ${e.viewportElement}`; });
test("the svg and the viewport of what is in no document", () => { const e = document.createElementNS("http://www.w3.org/2000/svg", "rect"); return `${e.ownerSVGElement} ${e.viewportElement}`; });
test("the svg and the viewport of an svg in no document", () => { const e = document.createElementNS("http://www.w3.org/2000/svg", "svg"), f = document.createElementNS("http://www.w3.org/2000/svg", "svg"); e.append(f); return `${e.ownerSVGElement} ${e.viewportElement} ${f.ownerSVGElement === e} ${f.viewportElement === e}`; });
for (const root of ["<svg xmlns='http://www.w3.org/2000/svg'/>", "<svg/>", "<g xmlns='http://www.w3.org/2000/svg'/>", "<x/>"]) test(`rootElement of ${root}`, () => { const d = new DOMParser().parseFromString(root, "image/svg+xml"); return `${d.rootElement === null} ${d.rootElement === d.documentElement}`; });
// Places and sizes.
const sizes = ["x", "y", "width", "height"];
for (const [name, attributes] of Object.entries({ "nothing": "", "numbers": `x="1" y="2" width="3" height="4"`, "units": `x="1em" y="2pt" width="3cm" height="50%"`, "auto": `width="auto" height="auto"`, "what is none": `x="a" y="" width="-3" height="4 5"` })) for (const [kind, tag] of [["an svg in an svg", "svg"], ["a use", "use"], ["an image", "image"], ["a foreignObject", "foreignObject"]])
  test(`${kind} with ${name}`, () => { const e = doc(`<${tag} id="e" ${attributes}/>`).find("#e"); return sizes.map((n) => length(e[n])).join(" "); });
test("a root with numbers", () => { const e = doc("", `x="1" y="2" width="3" height="4"`); return sizes.map((n) => length(e[n])).join(" "); });
test("a size of an svg is set", () => { const e = doc(`<svg id="e" x="1"/>`).find("#e"); e.x.baseVal.value = 7; e.width.baseVal.valueAsString = "3em"; return `${e.getAttribute("x")} ${e.getAttribute("width")} ${e.x === e.x}`; });
test("a size of a use is set", () => { const e = doc(`<use/>`).find("use"); e.x.baseVal.value = 7; e.height.baseVal.valueAsString = "3em"; return `${e.getAttribute("x")} ${e.getAttribute("height")} ${e.y === e.y}`; });
// The root.
test("the scale and the translation", () => { const e = doc(""); return `${e.currentScale} ${e.currentTranslate.x} ${e.currentTranslate.y} ${e.currentTranslate === e.currentTranslate}`; });
test("the scale is set", () => { const e = doc(""); e.currentScale = 2; return e.currentScale; });
test("the translation is set", () => { const e = doc(""); e.currentTranslate.x = 5; return `${e.currentTranslate.x} ${e.currentTranslate.y}`; });
test("the scale of an svg in an svg", () => { const e = doc(`<svg id="e"/>`).find("#e"); e.currentScale = 3; return `${e.currentScale} ${tried(() => e.currentTranslate.x)}`; });
test("the matrix on the screen", () => { const e = doc(`<g transform="translate(3 4) scale(2)"><rect x="1" width="2" height="2"/></g>`), m = e.find("rect").getScreenCTM(), b = e.getScreenCTM(); return [m.a, m.b, m.c, m.d, m.e - b.e, m.f - b.f].map((n) => Math.round(n * 1000) / 1000).join(); });
test("the matrix on the screen of what isn't displayed", () => { const e = doc(`<rect display="none" transform="scale(2)" width="2" height="2"/>`).find("rect").getScreenCTM(); return e === null ? "null" : [e.a, e.d].join(); });
test("the matrix on the screen of what is in no document", () => { const e = document.createElementNS("http://www.w3.org/2000/svg", "rect"); const m = e.getScreenCTM(); return m === null ? "null" : [m.a, m.b, m.c, m.d, m.e, m.f].join(); });
test("an element by its ID", () => { const e = doc(`<svg id="s"><g id="a"/></svg><g id="a"/><g id="b"/>`); return `${e.getElementById("a") === e.find("#s").firstChild} ${named(e.find("#s").getElementById("b"))} ${e.getElementById("zz")}`; });
// Markers.
for (const value of ["auto", "auto-start-reverse", "45", "45deg", "1rad", ".25turn", "50grad", "", "x", " auto "]) test(`orient=${JSON.stringify(value)}`, () => { const e = doc(`<marker orient="${value}"/>`).find("marker"); return `${e.orientType.baseVal} ${Math.round(e.orientAngle.baseVal.value * 1e3) / 1e3} ${e.orientAngle.baseVal.unitType} ${JSON.stringify(e.orient)}`; });
test("orient isn't there", () => { const e = doc(`<marker/>`).find("marker"); return `${e.orientType.baseVal} ${e.orientAngle.baseVal.value} ${JSON.stringify(e.orient)}`; });
test("orient is set", () => { const e = doc(`<marker/>`).find("marker"); e.orient = "auto"; return `${e.getAttribute("orient")} ${e.orientType.baseVal}`; });
test("orientType is set", () => { const e = doc(`<marker orient="45"/>`).find("marker"), all = []; for (const value of [1, 2, 3, 0, 4]) all.push(tried(() => { e.orientType.baseVal = value; return e.getAttribute("orient"); })); return all.join(" "); });
test("setOrientToAuto and setOrientToAngle", () => { const r = doc(`<marker/>`), e = r.find("marker"), a = r.createSVGAngle(); e.setOrientToAuto(); const first = e.getAttribute("orient"); a.valueAsString = "30deg"; e.setOrientToAngle(a); return `${first} ${e.getAttribute("orient")} ${e.orientType.baseVal} ${e.orientAngle.baseVal.value}`; });
// Angles.
const angle = (text) => { const a = doc("").createSVGAngle(); if (text !== undefined) a.valueAsString = text; return a; };
const ofAngle = (a) => `${Math.round(a.value * 1e3) / 1e3}/${Math.round(a.valueInSpecifiedUnits * 1e3) / 1e3}/${a.valueAsString}/${a.unitType}`;
test("an angle", () => ofAngle(angle()));
for (const text of ["90", "90deg", "1rad", "100grad", "1turn", "1DEG", "", "x", "1e1", " 5 ", "5 deg", "+5", "-5.50deg"]) test(`an angle of ${JSON.stringify(text)}`, () => tried(() => ofAngle(angle(text))));
for (const unit of [0, 1, 2, 3, 4, 5, 9]) {
  test(`an angle converted to ${unit}`, () => tried(() => { const a = angle("90deg"); a.convertToSpecifiedUnits(unit); return ofAngle(a); }));
  test(`an angle given in ${unit}`, () => tried(() => { const a = angle("90deg"); a.newValueSpecifiedUnits(unit, 2); return ofAngle(a); }));
}
test("an angle whose value is set", () => { const a = angle("1rad"); a.value = 90; const first = ofAngle(a); a.valueInSpecifiedUnits = 2; return `${first} ${ofAngle(a)}`; });
test("an angle whose value is set to what is no number", () => tried(() => { const a = angle("1rad"); a.value = NaN; return ofAngle(a); }));
// Objects of animated attributes.
const animated = (markup, name, attribute, values) => test(`${name} of ${markup} is set`, () => { const e = doc(markup).find(markup.match(/<(\w+)/)[1]), all = [JSON.stringify(e[name].baseVal)]; for (const value of values) all.push(tried(() => { e[name].baseVal = value; return JSON.stringify(e.getAttribute(attribute)); })); return all.join(" "); });
animated(`<feConvolveMatrix/>`, "preserveAlpha", "preserveAlpha", [true, false, 1, ""]);
animated(`<feConvolveMatrix preserveAlpha="true"/>`, "preserveAlpha", "preserveAlpha", [false]);
animated(`<feConvolveMatrix order="3 4"/>`, "orderX", "order", [5, 0, -1, 2.7]);
animated(`<feConvolveMatrix/>`, "targetX", "targetX", [5, 2.7, "x"]);
animated(`<feTurbulence/>`, "numOctaves", "numOctaves", [5, -3]);
animated(`<a/>`, "target", "target", ["x", "", null]);
animated(`<rect class="a b"/>`, "className", "class", ["c", ""]);
animated(`<marker/>`, "markerUnits", "markerUnits", [1, 2, 0, 3]);
animated(`<feOffset/>`, "dx", "dx", [1.5, "x"]);
test("preserveAspectRatio is set", () => { const e = doc(`<image/>`).find("image"), r = e.preserveAspectRatio.baseVal, all = [`${r.align} ${r.meetOrSlice}`]; for (const [name, value] of [["align", 1], ["align", 10], ["align", 0], ["align", 11], ["meetOrSlice", 2], ["meetOrSlice", 1], ["meetOrSlice", 0], ["meetOrSlice", 3]]) { try { r[name] = value; all.push(`${e.getAttribute("preserveAspectRatio")} ${r.align} ${r.meetOrSlice}`); } catch { all.push("throws"); } } return all.join(" | "); });
for (const value of ["none", "none slice", "xMinYMin", "xMaxYMax slice", "xMidYMid meet", "xmidymid", "xMidYMid  slice", " xMidYMid ", "defer xMinYMin", "", "x", "none x"]) test(`preserveAspectRatio=${JSON.stringify(value)}`, () => { const r = doc(`<image preserveAspectRatio="${value}"/>`).find("image").preserveAspectRatio.baseVal; return `${r.align} ${r.meetOrSlice}`; });
test("the constants of preserveAspectRatio", () => ["UNKNOWN", "NONE", "XMINYMIN", "XMIDYMIN", "XMAXYMIN", "XMINYMID", "XMIDYMID", "XMAXYMID", "XMINYMAX", "XMIDYMAX", "XMAXYMAX"].map((n) => SVGPreserveAspectRatio[`SVG_PRESERVEASPECTRATIO_${n}`]).join() + " " + ["UNKNOWN", "MEET", "SLICE"].map((n) => SVGPreserveAspectRatio[`SVG_MEETORSLICE_${n}`]).join());
test("viewBox is changed", () => { const e = doc("", `viewBox="1 2 3 4"`), b = e.viewBox.baseVal; b.x = 9; b.height = 7; return `${e.getAttribute("viewBox")} ${e.viewBox.animVal.x} ${e.viewBox.baseVal === b}`; });
test("viewBox isn't there", () => { const e = doc(""); const b = e.viewBox.baseVal; return b === null ? "null" : `${b.x} ${b.y} ${b.width} ${b.height}`; });
test("viewBox isn't there, and is changed", () => tried(() => { const e = doc(""); e.viewBox.baseVal.width = 7; return e.getAttribute("viewBox"); }));
// Lists of lengths of a text.
test("x, y, dx, dy and rotate of a text", () => { const e = doc(`<text x="1 2" y="3" dx="4em" rotate="5 6"/>`).find("text"); return ["x", "y", "dx", "dy", "rotate"].map((n) => `${n}=${[...e[n].baseVal].map((l) => l.valueAsString ?? l.value)}`).join(" "); });
test("a list of lengths begins anew", () => tried(() => { const r = doc(`<text x="1 2 3"/>`), e = r.find("text"), l = r.createSVGLength(); l.valueAsString = "7em"; const given = e.x.baseVal.initialize(l); return `${e.getAttribute("x")} ${e.x.baseVal.numberOfItems} ${given === l} ${e.x.baseVal.getItem(0) === given}`; }));
test("a list of lengths begins with one of another list", () => tried(() => { const e = doc(`<text x="1 2 3" y="4 5"/>`).find("text"); e.x.baseVal.initialize(e.y.baseVal.getItem(1)); return `${e.getAttribute("x")} ${e.getAttribute("y")}`; }));
// Lengths.
for (const text of ["10", "10px", "1em", "1ex", "1ch", "1rem", "1vw", "1in", "2.54cm", "25.4mm", "1q", "6pc", "72pt", "50%", "calc(1px + 2px)", "calc(1em + 1px)", "calc(10%)", "", "x", "1e1", " 1 ", "1 px"]) test(`a length of ${JSON.stringify(text)}`, () => tried(() => { const l = doc("").createSVGLength(); l.valueAsString = text; return `${l.unitType} ${JSON.stringify(l.valueAsString)}`; }));
for (const text of ["10", "1em", "2.54cm", "25.4mm", "1in", "6pc", "72pt", "50%", "calc(1px + 2px)"]) for (const unit of [1, 2, 3, 6, 9]) test(`width ${text} converted to ${unit}`, () => tried(() => { const l = doc(`<rect width="${text}" font-size="10"/>`, `width="40" height="20" viewBox="0 0 40 20"`).find("rect").width.baseVal; l.convertToSpecifiedUnits(unit); return `${l.unitType} ${Math.round(l.valueInSpecifiedUnits * 1e4) / 1e4} ${Math.round(l.value * 1e4) / 1e4}`; }));
// The title, and a style sheet.
test("the title of a document", () => { const made = new DOMParser().parseFromString(`<svg xmlns="http://www.w3.org/2000/svg"><g><title>b</title></g><title> a  c </title><title>d</title></svg>`, "image/svg+xml"); return JSON.stringify(made.title); });
test("the title of a document without one", () => { const made = new DOMParser().parseFromString(`<svg xmlns="http://www.w3.org/2000/svg"><g><title>b</title></g></svg>`, "image/svg+xml"); return JSON.stringify(made.title); });
test("the title is set", () => { const made = new DOMParser().parseFromString(`<svg xmlns="http://www.w3.org/2000/svg"><g/></svg>`, "image/svg+xml"); made.title = "x"; return `${made.documentElement.firstChild.localName} ${made.documentElement.firstChild.namespaceURI} ${made.title}`; });
for (const name of ["media", "title", "type"]) test(`${name} of a style`, () => { const e = doc(`<style ${name}="x"/>`).find("style"), f = doc(`<style/>`).find("style"); f[name] = "y"; return `${e[name]} ${JSON.stringify(doc("<style/>").find("style")[name])} ${f.getAttribute(name)}`; });
// The matrix of what isn't drawn, and of what is in no document.
const six = (m) => m === null ? "null" : [m.a, m.b, m.c, m.d, m.e, m.f].map((n) => Math.round(n * 1000) / 1000).join();
const two = `<rect transform="scale(2)" width="2" height="2"/>`;
for (const [name, markup, find] of [["a hidden rect", `<rect display="none" transform="scale(2)" width="2" height="2"/>`, "rect"], ["a hidden rect in a viewBox", `<svg viewBox="0 0 10 10" width="20" height="20"><rect display="none" transform="scale(2)" width="2" height="2"/></svg>`, "rect"], ["a rect in a hidden group", `<g display="none" transform="translate(3)">${two}</g>`, "rect"], ["a hidden group", `<g display="none" transform="scale(2)"><rect width="2" height="2"/></g>`, "g"], ["a rect in defs", `<defs><g transform="translate(3)">${two}</g></defs>`, "rect"], ["a rect in a symbol", `<symbol>${two}</symbol>`, "rect"], ["a rect in a clipPath", `<clipPath transform="translate(3)">${two}</clipPath>`, "rect"], ["a rect of another language", `<rect systemLanguage="de" transform="scale(2)" width="2" height="2"/>`, "rect"]])
  test(`getCTM of ${name}`, () => six(doc(markup).find(find).getCTM()));
const alone = (name, attributes = {}) => { const e = document.createElementNS("http://www.w3.org/2000/svg", name); for (const [key, value] of Object.entries(attributes)) e.setAttribute(key, value); return e; };
test("getCTM of a rect in no document", () => six(alone("rect", { transform: "scale(2)", width: "2", height: "2" }).getCTM()));
test("getCTM of a rect in an svg in no document", () => { const s = alone("svg"), e = alone("rect", { transform: "scale(2)" }); s.append(e); return six(e.getCTM()); });
