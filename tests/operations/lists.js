// What Web IDL asks of a list of SVG, the methods of an `svg` without an effect, `disabled` of a `style`, a click on a link, and which declarations of CSS make a stacking context.
const doc = (markup, more = "") => svg(`<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" width="20" height="20" ${more}>${markup}</svg>`);
const asked = (body) => { try { return body(); } catch (e) { return e.name; } };
const points = (...steps) => () => { const p = doc(`<polyline points="1,2 3,4 5,6"/>`).find("polyline"); return steps.map((step) => asked(() => step(p.points, p, (x, y) => { const q = p.ownerSVGElement.createSVGPoint(); q.x = x; q.y = y; return q; }))).join(" | "); };
// The attribute as the numbers in it, for each engine has its own way to separate them.
const numbers = (text) => text.split(/[ ,]+/).join(" ");

test("the names of the places of a list", points((l) => Object.keys(l).join(), (l) => [0 in l, 2 in l, 3 in l, "length" in l].join(), (l) => String(l[3]), (l) => `${l[1].x} ${l[1].y}`, (l) => l[1] === l.getItem(1)));
test("the objects of a list", points((l) => l[1] === l[1], (l) => l.getItem(1) === l.getItem(1), (l, p) => p.points === l, (l) => { l[1].x = 8; return l.getItem(1).x; }));
test("the objects of a list of lengths", () => { const l = doc(`<text x="1 2"/>`).find("text").x; return [l.baseVal[1] === l.baseVal[1], l.baseVal === l.baseVal, l === l.baseVal].join(); });
test("a place of a list that is set", points((l, p, q) => { l[1] = q(9, 8); return numbers(p.getAttribute("points")); }, (l) => l.length, (l, p) => { l[1].x = 7; return numbers(p.getAttribute("points")); }));
for (const index of [3, 9]) test(`place ${index} of a list of three that is set`, points((l, p, q) => { l[index] = q(0, 0); return "set"; }, (l, p) => `${l.length} ${numbers(p.getAttribute("points"))}`));
test("a place of a list that is set to a number", points((l) => { l[0] = 5; return "set"; }, (l, p) => numbers(p.getAttribute("points"))));
test("a place of a list that is set to the point of another one", points((l, p, q) => { const other = doc(`<polygon points="7,7"/>`).find("polygon"); l[0] = other.points[0]; return `${numbers(p.getAttribute("points"))} ${numbers(other.getAttribute("points"))} ${l[0] === other.points[0]}`; }));
test("places of lists of lengths, numbers and transforms", () => {
  const root = doc(`<text x="1 2 3" rotate="4 5"/><g transform="translate(1) scale(2)"/>`), t = root.find("text"), g = root.find("g");
  const length = root.createSVGLength(), number = root.createSVGNumber(), turned = root.createSVGTransform(); length.value = 7; number.value = 8; turned.setRotate(90, 0, 0);
  t.x.baseVal[0] = length; t.rotate.baseVal[1] = number; g.transform.baseVal[1] = turned;
  return [numbers(t.getAttribute("x")), numbers(t.getAttribute("rotate")), g.transform.baseVal[1].type, g.transform.baseVal[1].angle, Object.keys(g.transform.baseVal).join(), Object.keys(t.x.animVal).join(), asked(() => { t.x.animVal[0] = length; return "set"; })].join(" | ");
});
test("the places of the languages of an element", () => { const g = doc(`<g systemLanguage="de, fr"/>`).find("g"); return [Object.keys(g.systemLanguage).join(), g.systemLanguage[1], asked(() => { g.systemLanguage[0] = "it"; return g.getAttribute("systemLanguage").split(/[ ,]+/).join(); })].join(" | "); });
test("the methods without an effect", () => { const root = doc(""); return [root.suspendRedraw(5), root.unsuspendRedraw(1), root.unsuspendRedrawAll(), root.forceRedraw(), asked(() => root.unsuspendRedraw()), asked(() => root.suspendRedraw())].join(); });

// A style sheet that is there, and that isn't.
test("a style that is disabled", () => { const s = doc(`<style>rect { fill: red }</style>`).find("style"), seen = [s.disabled]; s.disabled = true; seen.push(s.disabled); s.disabled = false; seen.push(s.disabled); return seen.join(); });
test("a style of another type that is disabled", () => { const s = doc(`<style type="text/other">rect { fill: red }</style>`).find("style"), seen = [s.disabled]; s.disabled = true; seen.push(s.disabled); return seen.join(); });
test("a style in no document that is disabled", () => { const s = document.createElementNS("http://www.w3.org/2000/svg", "style"), seen = [s.disabled]; s.disabled = true; seen.push(s.disabled); return seen.join(); });
test("a style that is taken out", () => { const s = doc(`<style>rect { fill: red }</style>`).find("style"); s.disabled = true; s.remove(); const seen = [s.disabled]; s.disabled = true; seen.push(s.disabled); return seen.join(); });

// An `svg` that comes into another one, and out of it.
test("the translation of an svg that is no longer the outermost", () => {
  const root = doc(""), other = doc(""); root.currentTranslate.x = 3; other.currentTranslate.y = 4;
  const seen = [root.currentTranslate.x, other.currentTranslate.y]; root.append(other); seen.push(other.currentTranslate.x, other.currentTranslate.y, asked(() => { other.currentTranslate.x = 1; return "set"; }), root.currentTranslate.x);
  return seen.join();
});

// Which declarations make an element of HTML a stacking context. A page is asked whether something with `z-index: 1` in it goes above what stands behind it with `z-index: 0`.
for (const [around, tag, styles] of [["", "div", ["", "opacity: .5", "opacity: 1", "position: relative", "position: relative; z-index: 0", "position: absolute; z-index: 0", "position: fixed", "position: sticky", "z-index: 0", "transform: translate(0)", "translate: 0", "rotate: 0deg", "scale: 1", "translate: none",
  "transform-style: preserve-3d", "perspective: 10px", "filter: blur(0)", "filter: none", "clip-path: inset(0)", "clip-path: none", "mix-blend-mode: multiply", "mix-blend-mode: normal", "isolation: isolate", "will-change: opacity", "will-change: transform", "will-change: position", "will-change: top",
  "will-change: mask", "will-change: contain", "will-change: contents", "will-change: view-transition-name", "will-change: -webkit-transform", "will-change: -webkit-position", "will-change: TRANSFORM", "will-change: auto", "will-change: top, opacity", "contain: layout", "contain: paint", "contain: size", "contain: style", "contain: content", "contain: strict", "content-visibility: auto", "view-transition-name: a", "offset-path: path('M0,0 L1,1')",
  "overflow: hidden", "display: flow-root"]], ["", "span", ["transform: translate(0)", "opacity: .5", "contain: paint", "contain: layout", "will-change: opacity", "perspective: 10px", "filter: blur(0)", "clip-path: inset(0)", "translate: 0", "offset-path: path('M0,0 L1,1')", "transform-style: preserve-3d",
  "view-transition-name: a", "z-index: 0"]], ["display: flex", "div", ["z-index: 0", ""]], ["display: grid", "div", ["z-index: 0"]], ["display: inline-flex", "div", ["z-index: 0"]], ["display: block", "div", ["z-index: 0"]]])
  for (const style of styles) test(`a ${tag} with “${style}”${around ? ` in one with “${around}”` : ""}`, () => stacks(around, tag, style));
