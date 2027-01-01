// Bounding boxes, lengths and points of shapes, also of those that aren't shown.
const doc = (markup) => svg(`<svg xmlns="http://www.w3.org/2000/svg" width="12" height="12">${markup}</svg>`);
const box = (one, options) => { const b = one.getBBox(options); return [b.x, b.y, b.width, b.height].join(" "); };
const asked = (body) => { try { return String(body()); } catch (e) { return e.name; } };
for (const d of ["M1 1H5V5M20 20", "M20 20M1 1H5V5", "M7 8", "M7 8M1 2", "M7 8M1 2h0", "M7 8z", "M7 8zM1 1", "M7 8h0M1 1z", "M1 1H5M8 8M20 20h0", "", "M0 0C0 8 8 8 8 0", "M1 5A4 4 0 1 1 5 9"]) test(`the box of "${d}"`, () => box(doc(`<path d="${d}"/>`).find("path")));
test("the box of defs", () => box(doc(`<defs><rect x="2" y="2" width="4" height="4"/></defs>`).find("defs")));
test("the box of a hidden group", () => box(doc(`<g display="none"><rect x="1" y="1" width="9" height="9"/></g>`).find("g")));
test("the box of a rect in a hidden group", () => box(doc(`<g display="none"><rect x="1" y="1" width="9" height="9"/></g>`).find("rect")));
test("the box of a group with a hidden group", () => box(doc(`<g><rect x="3" y="3" width="1" height="1"/><g display="none"><rect x="1" y="1" width="9" height="9"/></g></g>`).find("g")));
test("the box of a use of a rect in a hidden group", () => box(doc(`<g display="none"><rect id="r" x="1" y="1" width="9" height="9"/></g><use href="#r" x="1" y="1"/>`).find("use")));
test("the box of a symbol", () => box(doc(`<symbol><rect x="1" y="1" width="9" height="9"/></symbol>`).find("symbol")));
const clips = `<clipPath id="a"><path d="M0 0H10L0 10z"/></clipPath><clipPath id="b"><rect x="1" y="1" width="2" height="2"/><rect x="50" y="50" width="2" height="2"/></clipPath><clipPath id="c"><rect x="1" y="1" width="2" height="9" clip-path="url(#d)"/></clipPath><clipPath id="d"><rect width="9" height="3"/></clipPath><clipPath id="e" clip-path="url(#d)"><rect x="1" y="1" width="8" height="8"/></clipPath><clipPath id="f"><circle cx="5" cy="5" r="4"/></clipPath>`;
for (const [name, markup, tag] of [["a triangle", `<rect x="4" y="4" width="6" height="6" clip-path="url(#a)"/>`, "rect"], ["two of which one is far", `<path d="M0 0H9V9H0z" clip-path="url(#b)"/>`, "path"], ["a child that is clipped", `<ellipse cx="4.5" cy="4.5" rx="4.5" ry="4.5" clip-path="url(#c)"/>`, "ellipse"],
  ["one that is clipped", `<line x2="9" y2="9" clip-path="url(#e)"/>`, "line"], ["a circle", `<polygon points="5,0 9,0 9,9 5,9" clip-path="url(#f)"/>`, "polygon"], ["a triangle, on a group", `<g clip-path="url(#a)"><rect x="4" y="4" width="6" height="6"/></g>`, "g"], ["a triangle, turned", `<g transform="rotate(90)"><rect x="4" y="4" width="6" height="6" clip-path="url(#a)"/></g>`, "g"]])
  test(`a box clipped by ${name}`, () => box(doc(markup + clips).find(tag), { clipped: true }));
test("a box with its stroke", () => box(doc(`<path d="M1 1H5V5" stroke="red" stroke-width="2" stroke-linecap="square"/>`).find("path"), { stroke: true }));
test("a box with its stroke, not scaled", () => box(doc(`<path transform="scale(2 1)" d="M1 1H5" stroke="red" stroke-width="2" stroke-linecap="square" vector-effect="non-scaling-stroke"/>`).find("path"), { stroke: true }));
test("a box with its markers", () => box(doc(`<marker id="m" markerWidth="4" markerHeight="4" refX="1"><rect width="2" height="3"/></marker><path d="M4 4H8" stroke="red" marker-start="url(#m)"/>`).find("path"), { markers: true }));
test("a box of overflow that is hidden", () => box(doc(`<g><svg x="1" y="1" width="3" height="3"><rect width="9" height="9"/></svg></g>`).find("g"), { clipped: true }));
for (const [tag, attributes] of [["rect", `x="5" y="6" width="3"`], ["rect", `x="5" y="6" height="3"`], ["rect", `x="5" y="6"`], ["ellipse", `cx="5" cy="6" rx="3" ry="0"`], ["circle", `cx="5" cy="6"`], ["line", `x1="1" y1="2" x2="1" y2="2"`], ["rect", `x="1" y="1" width="4" height="4" rx="1"`],
  ["ellipse", `cx="5" cy="5" rx="3" ry="2"`], ["polygon", `points="1,1 4,1 4,5"`], ["polyline", `points="1,1 4,1 4,5"`]])
  test(`the box and the length of a ${tag} with ${attributes}`, () => { const one = doc(`<${tag} ${attributes}/>`).find(tag); return box(one) + " / " + asked(() => one.getTotalLength()); });
for (const d of ["M5 5", "M5 5h0", "M0 0H10M20 20V30", "M0 0C0 8 8 8 8 0"]) test(`the length of "${d}"`, () => { const one = doc(`<path d="${d}"/>`).find("path"); return [one.getTotalLength(), asked(() => { const p = one.getPointAtLength(10); return `${p.x} ${p.y}`; })].join(" "); });
for (const [name, markup] of [["rendered", `<path/>`], ["hidden", `<path display="none"/>`], ["in defs", `<defs><path/></defs>`], ["with data, hidden", `<path d="M0 0H4V4z" display="none"/>`]])
  test(`a path without data, ${name}`, () => { const one = doc(markup).find("path"); return [() => one.getTotalLength(), () => one.getPointAtLength(1).x, () => one.isPointInFill({ x: 1, y: 1 }), () => one.isPointInStroke({ x: 1, y: 1 })].map(asked).join(" "); });
for (const [name, markup] of [["a rect without a size", `<g><rect x="3" y="4" width="0" height="0"/><rect x="6" y="7" width="2" height="1"/></g>`], ["a rect without a height", `<g><rect x="3" y="4" width="2"/><rect x="6" y="7" width="2" height="1"/></g>`], ["a circle without a radius", `<g><circle cx="3" cy="4"/><rect x="6" y="7" width="2" height="1"/></g>`],
  ["a path without data", `<g><path/><rect x="6" y="7" width="2" height="1"/></g>`], ["a line without a length", `<g><line x1="3" y1="4" x2="3" y2="4"/><rect x="6" y="7" width="2" height="1"/></g>`], ["nothing else", `<g><rect x="3" y="4" width="2"/></g>`]])
  test(`the box of a group with ${name}`, () => box(doc(markup).find("g")));
test("the box of a use of a rect without a height", () => box(doc(`<defs><rect id="a" x="5" y="6" width="3"/></defs><use href="#a" x="3" y="3"/>`).find("use")));
for (const markup of [`<circle cx="3" cy="4"/>`, `<rect x="3" y="4"/>`, `<rect x="3" y="4" width="2"/>`, `<ellipse cx="3" cy="4" rx="2" ry="0"/>`, `<line x1="3" y1="4" x2="3" y2="4"/>`, `<path d="M3 4"/>`, `<path d="M3 4z"/>`, `<polyline points="3,4"/>`, `<polygon/>`])
  test(`the point at 0 of ${markup}`, () => { const one = doc(markup).find(markup.match(/[a-z]+/)[0]); try { const p = one.getPointAtLength(0); return `${one.getTotalLength()} ${p.x} ${p.y}`; } catch (e) { return `${one.getTotalLength()} ${e.name}`; } });
// A `viewBox` without a width or a height.
const numbers = (m) => m === null ? "null" : [m.a, m.b, m.c, m.d, m.e, m.f].map((n) => Number(n.toFixed(4))).join(" ");
for (const given of ["0 0 0 0", "0 0 0 5", "0 0 5 0", "1 2 0 0"]) {
  test(`an outermost svg with viewBox="${given}"`, () => { const s = svg(`<svg xmlns="http://www.w3.org/2000/svg" width="20" height="10" viewBox="${given}"><rect x="1" y="2" width="3" height="4"/></svg>`), r = s.find("rect"); return [() => box(s), () => box(r), () => numbers(s.getCTM()), () => numbers(r.getCTM())].map(asked).join(" | "); });
  test(`an inner svg with viewBox="${given}"`, () => { const s = doc(`<g><svg width="8" height="8" viewBox="${given}"><rect x="1" y="2" width="3" height="4"/></svg></g>`), i = s.find("svg"), r = s.find("rect"); return [() => box(s), () => box(s.find("g")), () => box(i), () => box(r), () => numbers(i.getCTM()), () => numbers(r.getCTM())].map(asked).join(" | "); });
}
