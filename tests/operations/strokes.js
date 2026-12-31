// The shape of a stroke: joins, caps and dashes at their edges, lengths that the author gives, strokes that aren't scaled, and what has no length or no inverse.
const draw = (width, height, markup) => () => picture(svg(`<svg xmlns="http://www.w3.org/2000/svg" width="${width}" height="${height}">${markup}</svg>`), width, height);
const S = `fill="none" stroke="red"`;
const all = {
  "a line that turns back": `<path d="M1 2H4H1" ${S} stroke-width="2"/>`,
  "back to the start and closed": `<path d="M2 2V6H6V2H2z" ${S} stroke-width="2"/>`,
  "a segment without a length at a corner": `<path d="M1 2H5h0V6" ${S} stroke-width="2"/>`,
  "a segment without a length at a corner, round": `<path d="M1 2H5h0V6" ${S} stroke-width="2" stroke-linejoin="round"/>`,
  "nothing but a point and a round cap": `<path d="M3 3h0" ${S} stroke-width="4" stroke-linecap="round"/>`,
  "a moveto alone": `<path d="M3 3" ${S} stroke-width="4" stroke-linecap="round"/>`,
  "a moveto behind a line": `<path d="M1 1H3M5 5" ${S} stroke-width="2" stroke-linecap="square"/>`,
  "a closed point": `<path d="M3 3z" ${S} stroke-width="4" stroke-linecap="square"/>`,
  "a closed point, dashed": `<path d="M3 3z" ${S} stroke-width="4" stroke-linecap="square" stroke-dasharray="1"/>`,
  "a point in a gap": `<path d="M3 3h0" ${S} stroke-width="4" stroke-linecap="square" stroke-dasharray="1" stroke-dashoffset="1.5"/>`,
  "a line that turns back, round": `<path d="M6 2H3H6" ${S} stroke-width="4" stroke-linejoin="round"/>`,
  "a line that turns back upwards, round": `<path d="M2 6V3V6" ${S} stroke-width="4" stroke-linejoin="round"/>`,
  "a line that turns back at a slant, round": `<path d="M1 1L5 4L1 1" ${S} stroke-width="2" stroke-linejoin="round"/>`,
  "a dash up to a corner": `<path d="M1 2H5V6" ${S} stroke-width="2" stroke-dasharray="4 4"/>`,
  "a dash from a corner": `<path d="M1 2H5V6" ${S} stroke-width="2" stroke-dasharray="4 4" stroke-dashoffset="4"/>`,
  "a dash without a length": `<path d="M2 2H7" ${S} stroke-width="2" stroke-linecap="square" stroke-dasharray="0 4"/>`,
  "an offset of one dash": `<path d="M2 2H7" ${S} stroke-width="1" stroke-linecap="square" stroke-dasharray="2 3" stroke-dashoffset="2"/>`,
  "an offset below 0": `<path d="M1 2H7" ${S} stroke-width="1" stroke-dasharray="2 1" stroke-dashoffset="-1"/>`,
  "rx without ry": `<rect width="6" height="3" rx="2" ry="0" fill="red"/>`,
  "ry without rx": `<rect width="6" height="3" rx="0" ry="1" fill="red"/>`,
  "a stroke, not scaled, closed": `<path d="M2 2H6V6H2z" ${S} stroke-width="2" stroke-linejoin="round" stroke-linecap="square" vector-effect="non-scaling-stroke"/>`,
  "a stroke, not scaled, in the author's length": `<path d="M0 2H8" pathLength="4" ${S} stroke-width="2" stroke-dasharray="1" vector-effect="non-scaling-stroke"/>`,
  "a stroke, not scaled and has no inverse": `<path transform="scale(0 1)" d="M1 2H4" ${S} stroke-width="2" vector-effect="non-scaling-stroke"/>`,
  "a transform without an inverse": `<rect transform="scale(0 1)" width="4" height="4" fill="red"/><g transform="scale(1 0)"><rect width="4" height="4" fill="red" stroke="blue"/></g>`,
  "a gradient without an inverse": `<linearGradient id="p" gradientTransform="scale(0 1)"><stop stop-color="red"/><stop offset="1" stop-color="blue"/></linearGradient><rect width="8" height="2" fill="url(#p)"/><rect y="4" width="8" height="2" fill="none" stroke="url(#p)"/>`,
  "a pattern without an inverse": `<pattern id="p" width="1" height="1" patternTransform="scale(0 1)"><rect width="8" height="8" fill="red"/></pattern><rect width="8" height="2" fill="url(#p)"/>`,
  "a clip without an inverse": `<clipPath id="c" transform="scale(0 1)"><rect width="8" height="8"/></clipPath><rect width="8" height="2" fill="red" clip-path="url(#c)"/>`,
  "a mask in a box without a width": `<mask id="m"><rect width="8" height="8" fill="white"/></mask><path d="M2 1V5" ${S} mask="url(#m)"/>`,
  "a clip in a box without a width": `<clipPath id="c" clipPathUnits="objectBoundingBox"><rect width="1" height="1"/></clipPath><path d="M2 1V5" ${S} clip-path="url(#c)"/>`,
  "a marker without an inverse": `<marker id="m" markerWidth="2" markerHeight="2"><rect transform="scale(0 1)" width="2" height="2" fill="blue"/></marker><path d="M2 1V5" ${S} marker-end="url(#m)"/>`,
  "pathLength of 0": `<path d="M0 2H8" pathLength="0" ${S} stroke-width="2" stroke-dasharray="1"/>`,
  "pathLength of 0 with caps": `<path d="M1 2H8" pathLength="0" ${S} stroke-width="2" stroke-linecap="square" stroke-dasharray="1"/>`,
  "pathLength below 0": `<path d="M0 2H8" pathLength="-4" ${S} stroke-width="2" stroke-dasharray="1"/>`,
  "pathLength of a point": `<path d="M3 3h0" pathLength="4" ${S} stroke-width="2" stroke-linecap="square" stroke-dasharray="1"/>`,
  "a clip by a stroke": `<clipPath id="c"><path d="M0 2H8" ${S} stroke-width="4"/></clipPath><rect width="8" height="8" clip-path="url(#c)"/>`,
  "pathLength of 0 and a dash of 0": `<path d="M2 2H7" pathLength="0" ${S} stroke-width="2" stroke-linecap="square" stroke-dasharray="0 1"/>`,
  "an offset of one dash, square": `<path d="M2 2H7" ${S} stroke-width="2" stroke-linecap="square" stroke-dasharray="2 3" stroke-dashoffset="2"/>`,
  "an offset of one dash, round": `<path d="M2 2H7" ${S} stroke-width="2" stroke-linecap="round" stroke-dasharray="2 3" stroke-dashoffset="2"/>`,
  "an offset up to a dash of 0": `<path d="M2 2H7" ${S} stroke-width="2" stroke-linecap="square" stroke-dasharray="3 1 0 2" stroke-dashoffset="4"/>`,
  "an offset behind a dash of 0": `<path d="M2 2H7" ${S} stroke-width="2" stroke-linecap="square" stroke-dasharray="0 2 2 9" stroke-dashoffset="0.5"/>`,
  "a stroke, not scaled, in the author's length of a smaller path": `<path transform="scale(2 1)" d="M0 2H4" pathLength="4" ${S} stroke-width="2" stroke-dasharray="1" vector-effect="non-scaling-stroke"/>`,
  "a stroke, not scaled, with dashes": `<path transform="scale(2 1)" d="M0 2H4" ${S} stroke-width="2" stroke-dasharray="1" vector-effect="non-scaling-stroke"/>`,
  "a first segment without a length": `<path d="M1 2h0H5V6" ${S} stroke-width="2"/>`,
  "two segments without a length at a corner": `<path d="M1 2H5h0h0V6H1v0V2h0z" ${S} stroke-width="2"/>`,
  "a dash over a segment without a length": `<path d="M1 2H5h0V6" ${S} stroke-width="2" stroke-dasharray="4 1"/>`,
  "a closed line with one dash": `<path d="M2 2H6V6H2z" ${S} stroke-width="2" stroke-dasharray="100"/>`,
  "a closed line with a dash to its start": `<path d="M2 2H6V6H2z" ${S} stroke-width="2" stroke-linecap="square" stroke-dasharray="10 6" stroke-dashoffset="10"/>`,
};
for (const [name, markup] of Object.entries(all)) test(name, draw(8, 8, markup));
test("points in a stroke of a rectangle", () => { const one = svg(`<svg xmlns="http://www.w3.org/2000/svg" width="8" height="8"><path d="M1 2H4V6H1z" stroke="red" stroke-width="2"/></svg>`).find("path"); return [{ x: 1, y: 1.5 }, { x: 2.5, y: 4 }, { x: 0.5, y: 0.5 }, {}, new DOMPoint(4, 4), { x: NaN, y: 1 }, undefined].map((p) => `${one.isPointInFill(p)} ${one.isPointInStroke(p)}`).join(" | "); });
test("a stroke, not scaled, in a viewBox", () => picture(svg(`<svg xmlns="http://www.w3.org/2000/svg" width="8" height="8" viewBox="0 0 4 4"><path d="M1 1H3" ${S} stroke-width="2" vector-effect="non-scaling-stroke"/></svg>`), 8, 8));
const twelve = (markup) => draw(12, 12, markup);
for (const [name, markup] of Object.entries({
  "a cap over a turn": `<path d="M1 4H6L12 10" ${S} stroke-width="2" stroke-dasharray="5 20" stroke-linecap="square"/>`,
  "a cap at the start of a dash at a turn": `<path d="M1 4H6L12 10" ${S} stroke-width="2" stroke-dasharray="0 5 3 20" stroke-linecap="square"/>`,
  "straight on, at a slant": `<path d="M1 1L2 2L5 5" ${S} stroke-width="2"/>`,
  "straight on, steep": `<path d="M1 1L2 3L4 7" ${S} stroke-width="2"/>`,
  "straight on, flat": `<path d="M1 1L4 2L10 4" ${S} stroke-width="2"/>`,
  "straight on, behind an arc": `<path d="M1 1A9 9 0 0 1 6 3L6 3L9 6" ${S} stroke-width="2"/>`,
  "a number that is too large, in a path": `<path d="M0 1H4M0 0H1e400V1" ${S}/>`,
  "a number that is too large, in a rect": `<rect width="1e400" height="2" fill="red"/>`,
  "a dash up to the start of a closed line, and one from there": `<path d="M2 2H8V8H2z" ${S} stroke-width="2" stroke-dasharray="8 4" stroke-dashoffset="4"/>`,
  "a dash up to the start of a closed line, and one from there, square": `<path d="M2 2H8V8H2z" ${S} stroke-width="2" stroke-dasharray="8 4" stroke-dashoffset="4" stroke-linecap="square" stroke-linejoin="bevel"/>`,
  "a dash up to the start of a closed line, and one from there, round": `<path d="M2 2H8V8H2z" ${S} stroke-width="2" stroke-dasharray="6 6" stroke-dashoffset="3" stroke-linecap="round" stroke-linejoin="miter"/>`,
  "a dash over all of a closed line, square": `<path d="M2 2H8V8H2z" ${S} stroke-width="2" stroke-dasharray="24 4" stroke-linecap="square" stroke-linejoin="bevel"/>`,
  "wide dashes that meet at the start of a closed line, square": `<path d="M3 3H9V9H3z" ${S} stroke-width="4" stroke-dasharray="4 4" stroke-dashoffset="2" stroke-linecap="square" stroke-linejoin="bevel"/>`,
  "wide dashes that meet at the start of a closed line, round": `<path d="M3 3H9V9H3z" ${S} stroke-width="4" stroke-dasharray="4 4" stroke-dashoffset="2" stroke-linecap="round" stroke-linejoin="miter"/>`,
  "a wide dash over all of a closed line, square": `<path d="M3 3H9V9H3z" ${S} stroke-width="4" stroke-dasharray="24 4" stroke-linecap="square" stroke-linejoin="bevel"/>`,
  "a wide dash over all of a closed line, round": `<path d="M3 3H9V9H3z" ${S} stroke-width="4" stroke-dasharray="30 4" stroke-linecap="round" stroke-linejoin="miter"/>`,
  "a wide dash from the start of a closed line only, square": `<path d="M3 3H9V9H3z" ${S} stroke-width="4" stroke-dasharray="6 18" stroke-linecap="square"/>`,
  "a wide dash up to the start of a closed line only, round": `<path d="M3 3H9V9H3z" ${S} stroke-width="4" stroke-dasharray="6 18" stroke-dashoffset="6" stroke-linecap="round"/>`,
  "a dash over all of a closed line": `<path d="M2 2H8V8H2z" ${S} stroke-width="2" stroke-dasharray="24 4"/>`,
  "a dash from the start of a closed line only": `<path d="M2 2H8V8H2z" ${S} stroke-width="2" stroke-dasharray="8 16"/>`,
  "closed twice": `<path d="M3 3H7V7zz" ${S} stroke-width="2" stroke-linecap="square" stroke-linejoin="bevel"/>`,
  "a point that is closed twice": `<path d="M3 3zz" ${S} stroke-width="2" stroke-linecap="square"/>`,
  "closed, and a line without a length": `<path d="M3 3H7V7zh0" ${S} stroke-width="2" stroke-linecap="square" stroke-linejoin="bevel"/>`,
  "a rect without a height, stroked": `<rect x="2" y="2" width="4" ${S} stroke-width="2"/>`,
  "a circle without a radius, stroked": `<circle cx="4" cy="4" ${S} stroke-width="2" stroke-linecap="round"/>`,
  "a use of a rect without a height": `<defs><rect id="a" width="3" fill="red"/></defs><use href="#a" x="1" y="1"/>`,
  "a use of a rect with sizes": `<defs><rect id="a" width="3" height="2" fill="red"/></defs><use href="#a" x="1" y="1" width="9" height="9"/>`,
  "a curve with dashes": `<path d="M1 9C1 1 11 1 11 9" ${S} stroke-width="2" stroke-dasharray="4.5 2"/>`,
  "an arc with round caps": `<path d="M2 6A4 4 0 0 1 10 6" ${S} stroke-width="2" stroke-linecap="round"/>` })) test(name, twelve(markup));
const inside = (markup, tag, points) => () => { const one = svg(`<svg xmlns="http://www.w3.org/2000/svg" width="12" height="12">${markup}</svg>`).find(tag); return points.map(([x, y]) => `${one.isPointInFill({ x, y })} ${one.isPointInStroke({ x, y })}`).join(" | "); };
test("points at the edges of a stroke", inside(`<path d="M2 4H10" stroke="red" stroke-width="2"/>`, "path", [[5, 3], [5, 5], [2, 3], [10, 4], [2, 4], [5, 5.001], [10.001, 4]]));
test("points on a line", inside(`<line x1="2" y1="2" x2="8" y2="2" stroke="red"/>`, "line", [[4, 2], [2, 2], [8, 2], [9, 2]]));
test("points on a line by evenodd", inside(`<line x1="2" y1="2" x2="8" y2="2" stroke="red" fill-rule="evenodd"/>`, "line", [[4, 2], [2, 2], [8, 2]]));
test("points on a line at a slant", inside(`<line x1="2" y1="2" x2="8" y2="5" stroke="red"/>`, "line", [[4, 3], [2, 2], [8, 5], [4, 3.01]]));
test("points where a path goes back over itself", inside(`<path d="M2 2H8V8H5V2" stroke="red"/>`, "path", [[4, 2], [5, 5], [6, 5], [2, 2], [5, 2], [3, 2]]));
test("points at the edge of two squares that touch", inside(`<path d="M2 2H5V5H2zM5 2H8V5H5z" stroke="red"/>`, "path", [[5, 3], [5, 2], [2, 3], [8, 3], [5, 5]]));
test("points at the edge of two squares that touch, by evenodd", inside(`<path d="M2 2H5V5H2zM5 2H8V5H5z" fill-rule="evenodd" stroke="red"/>`, "path", [[5, 3], [5, 2], [2, 3], [8, 3], [5, 5]]));
test("points on an open path", inside(`<path d="M2 2H8V8" stroke="red"/>`, "path", [[4, 2], [8, 5], [5, 5], [2, 2], [4, 6]]));
test("points on a stroke that isn't scaled", inside(`<path transform="scale(2 1)" d="M1 2H4" stroke="red" stroke-width="2" vector-effect="non-scaling-stroke"/>`, "path", [[2, 2.9], [2, 3.1], [1, 2]]));
const squares = `M0 0H10V10H0zM0 5H10`;
test("a circle whose stroke is wider than it", draw(12, 12, `<circle cx="6" cy="6" r="1" fill="none" stroke="red" stroke-width="4"/>`));
test("a square whose stroke is wider than it", draw(12, 12, `<rect x="5" y="5" width="2" height="2" fill="none" stroke="red" stroke-width="6"/>`));
for (const d of ["M3 3H7V7zz", "M3 3H7V7zM3 3z", "M3 3H7V7zm0 0z", "M3 3H7V7zm4 0z", "M4 4zz", "M3 3H7V7zzz", "M3 3H7V7zzH1"]) test(`caps where "${d}" is closed`, draw(12, 12, `<path d="${d}" fill="none" stroke="red" stroke-width="2" stroke-linecap="square" stroke-linejoin="bevel"/>`));
for (const [d, points] of [[squares, [[0, 5], [10, 5], [5, 5], [2, 5], [0, 0], [10, 10]]], ["M0 0H5V5H0zM5 0V5H10V0z", [[5, 5], [5, 0], [5, 2], [0, 0], [10, 5]]], ["M0 0H5V5H0zM0 0V5H5V0z", [[0, 0], [5, 5], [5, 0], [2, 0], [0, 2], [2, 2]]], ["M0 0H10V10H0zM3 3H7V7H3z", [[3, 5], [7, 5], [5, 3], [5, 7], [3, 3], [7, 7]]],
  ["M0 0H10V10H0zM3 3V7H7V3z", [[3, 5], [7, 5], [5, 3], [5, 7], [3, 3], [7, 7]]], ["M1 1L9 9M9 1L1 9", [[5, 5], [1, 1], [9, 9], [3, 3], [7, 3]]], ["M2 2L8 8L8 2L2 8z", [[5, 5], [2, 2], [8, 8], [8, 5], [2, 5]]]])
  for (const rule of ["nonzero", "evenodd"]) test(`points on "${d}" by ${rule}`, inside(`<path d="${d}" fill-rule="${rule}" stroke="red" stroke-width=".5"/>`, "path", points));
test("points on a stroke without a width", inside(`<path d="M2 2H8" stroke="red" stroke-width="0"/>`, "path", [[4, 2], [2, 2], [4, 3]]));
