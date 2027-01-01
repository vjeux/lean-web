// The view that an `svg` shows, as an object (SVG 1.1, 7.15): `currentView` and `useCurrentView`. Only WebKit has them. And what SVG 1.1 has besides and all of them still answer.
const root = (attributes = "", inside = "") => svg(`<svg xmlns="http://www.w3.org/2000/svg" width="40" height="20" ${attributes}>${inside}</svg>`);
const names = ["viewBoxString", "preserveAspectRatioString", "transformString", "viewTargetString", "zoomAndPan"];
test("the view of an svg", () => { const v = root().currentView; return names.map((n) => `${n}=${JSON.stringify(v[n])}`).join(" "); });
test("the view of an svg with its attributes", () => { const v = root(`viewBox="1 2 3 4" preserveAspectRatio="none" zoomAndPan="disable"`).currentView; return names.map((n) => `${n}=${JSON.stringify(v[n])}`).join(" "); });
test("useCurrentView", () => root().useCurrentView);
test("the view is the same object", () => { const e = root(); return `${e.currentView === e.currentView} ${e.currentView instanceof SVGViewSpec}`; });
test("the view of an svg in an svg", () => { const v = root("", `<svg id="a"/>`).find("#a").currentView; return v === null ? "null" : names.map((n) => JSON.stringify(v[n])).join(" "); });
test("the parts of a view", () => { const v = root(`viewBox="1 2 3 4"`).currentView; return `${v.viewBox?.baseVal?.width} ${v.preserveAspectRatio?.baseVal?.align} ${v.transform?.numberOfItems} ${v.viewTarget}`; });
test("zoomAndPan", () => { const e = root(`zoomAndPan="disable"`); return `${e.zoomAndPan} ${root().zoomAndPan} ${root(`zoomAndPan="x"`).zoomAndPan}`; });
test("zoomAndPan is set", () => { const e = root(), all = []; for (const value of [1, 2, 0, 3]) { try { e.zoomAndPan = value; all.push(`${e.getAttribute("zoomAndPan")}/${e.zoomAndPan}`); } catch (error) { all.push(`throws ${error.name}`); } } return all.join(" "); });
test("the zoomAndPan of a view", () => { const e = root("", `<view zoomAndPan="disable" viewBox="1 2 3 4" preserveAspectRatio="none"/>`).find("view"); return `${e.zoomAndPan} ${e.viewBox.baseVal.width} ${e.preserveAspectRatio.baseVal.align}`; });
for (const name of ["suspendRedraw", "unsuspendRedraw", "unsuspendRedrawAll", "forceRedraw", "pauseAnimations", "unpauseAnimations"]) test(`${name}`, () => { const e = root(), given = e[name](name === "unsuspendRedraw" ? 1 : 5); return `${given}`; });
test("the constants of zoomAndPan", () => [SVGSVGElement.SVG_ZOOMANDPAN_UNKNOWN, SVGSVGElement.SVG_ZOOMANDPAN_DISABLE, SVGSVGElement.SVG_ZOOMANDPAN_MAGNIFY, SVGViewElement.SVG_ZOOMANDPAN_MAGNIFY].join());
test("the units", () => ["SVG_UNIT_TYPE_UNKNOWN", "SVG_UNIT_TYPE_USERSPACEONUSE", "SVG_UNIT_TYPE_OBJECTBOUNDINGBOX"].map((n) => SVGUnitTypes[n]).join());
// The views that an address selects, which no browser shows in this object: what has to come out is in SVG 1.1, 5.11.2, “The definition of the initial view”.
const linked = (fragment, inside = "") => { const e = root(`id="all" viewBox="0 0 9 9"`, `<view id="v" viewBox="1 2 3 4" zoomAndPan="disable"/><svg id="inner" viewBox="5 6 7 8"><g id="g"/></svg>${inside}`); return [e, ask("TheKindOfTheViewFor", e.ownerDocument, fragment)]; };
const said = (given, wanted) => { if (given !== wanted) throw new Error(`${given} and not ${wanted}`); return given; };
for (const [fragment, kind] of Object.entries({ "": "standard", v: "view element", g: "another element", "%67": "another element", nobody: "standard", "svgView(viewBox(1,2,3,4))": "specification", "xywh=1,2,3,4": "standard", "t=3": "standard" }))
  internal(`the kind of the view for #${fragment}`, () => said(linked(fragment)[1], `~${kind}~`));
const parts = (text, wanted) => { for (const one of wanted) if (!text.includes(one)) throw new Error(`no ${one} in ${text}`); return text; };
internal("the view of a specification", () => parts(ask("TheViewOfASpecification", linked("")[0], "svgView(viewBox(1,2,3,4);preserveAspectRatio(none);transform(scale(2));zoomAndPan(disable);viewTarget(g))"), [`"viewBox": "1,2,3,4"`, `"preserveAspectRatio": "none"`, `"transform": "scale(2)"`, `"zoomAndPan": "disable"`, `"viewTarget": <SVGGElement>`]));
internal("the view of a specification with two of a kind", () => parts(ask("TheViewOfASpecification", linked("")[0], "svgView(viewBox(1,2,3,4);viewBox(5,6,7,8))"), [`"viewBox": "0 0 9 9"`]));
internal("the view of a view element", () => { const e = linked("v")[0]; return parts(ask("TheViewOfAViewElement", e, e.find("#v")), [`"viewBox": "1 2 3 4"`, `"zoomAndPan": "disable"`, `"viewTarget": null`]); });
internal("the view of another element", () => parts(ask("TheViewOfAnotherElement", linked("g")[0].find("#g")), [`"viewBox": "5 6 7 8"`, `"viewTarget": <SVGGElement>`]));
