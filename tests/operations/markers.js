// Where markers are, how they are turned, and what a reference point does.
const doc = (markup) => svg(`<svg xmlns="http://www.w3.org/2000/svg" width="12" height="12">${markup}</svg>`);
const draw = (markup) => () => picture(doc(markup), 12, 12);
const S = `fill="none" stroke="red"`;
const blue = `<rect width="4" height="4" fill="blue"/>`;
for (const [x, view] of [["50%", `viewBox="-2 -2 4 4"`], ["25%", `viewBox="0 0 4 4"`], ["50%", ``], ["left", `viewBox="-2 -2 4 4"`], ["center", `viewBox="0 0 4 4"`], ["", `viewBox="-2 -2 4 4"`]])
  test(`a marker with refX="${x}" ${view}`, draw(`<marker id="m" ${view} markerWidth="4" markerHeight="4" refX="${x}" overflow="visible"><rect x="-1" y="-1" width="2" height="2" fill="blue"/></marker><path d="M7 7H8" ${S} marker-start="url(#m)"/>`));
test("a marker that is aligned", draw(`<marker id="m" markerWidth="8" markerHeight="4" viewBox="0 0 4 4" refX="2" refY="2" markerUnits="userSpaceOnUse">${blue}</marker><path d="M6 6H8" ${S} marker-start="url(#m)"/>`));
test("a marker that is aligned and turned", draw(`<marker id="m" orient="90" markerWidth="8" markerHeight="4" viewBox="0 0 4 4" refX="2" refY="1" markerUnits="userSpaceOnUse">${blue}<rect width="1" height="1" fill="red"/></marker><path d="M6 6H8" ${S} marker-start="url(#m)"/>`));
test("a marker as a shorthand attribute", draw(`<marker id="m" markerWidth="4" markerHeight="4">${blue}</marker><path d="M6 6H8" ${S} marker="url(#m)"/>`));
test("a marker as a shorthand property", draw(`<marker id="m" markerWidth="2" markerHeight="2">${blue}</marker><path d="M6 6H8" ${S} style="marker: url(#m)"/>`));
const arrow = `<marker id="m" orient="auto" markerWidth="4" markerHeight="4" overflow="visible" markerUnits="userSpaceOnUse"><rect width="3" height="1" fill="blue"/></marker>`;
for (const d of ["M2 6H8H2", "M8 6H2H8", "M6 2V8V2", "M2 2L8 8L2 2"]) test(`a marker where "${d}" turns back`, draw(`${arrow}<path d="${d}" ${S} marker-mid="url(#m)"/>`));
for (const d of ["M6 2h0V9", "M6 2V9h0", "M6 2h0", "M2 6H5h0V9", "M2 6h0h0H8", "M6 9V2h0", "M6 9h0V2"]) test(`markers at the ends of "${d}"`, draw(`${arrow}<path d="${d}" ${S} marker-start="url(#m)" marker-end="url(#m)"/>`));
for (const d of ["M6 2h0V9", "M6 2V9h0", "M2 6H5h0V9", "M2 6V3h0V9", "M6 9V2h0"]) test(`markers between the ends of "${d}"`, draw(`${arrow}<path d="${d}" ${S} marker-mid="url(#m)"/>`));
const small = `<marker id="m" markerWidth="2" markerHeight="2" markerUnits="userSpaceOnUse">${blue}</marker>`;
const all = `marker-start="url(#m)" marker-mid="url(#m)" marker-end="url(#m)"`;
for (const [name, markup] of [["a rect", `<rect x="2" y="2" width="6" height="6" ${S} ${all}/>`], ["a circle", `<circle cx="6" cy="6" r="3" fill="none" ${all}/>`], ["an ellipse", `<ellipse cx="6" cy="6" rx="4" ry="2" fill="none" ${all}/>`], ["a line", `<line x1="2" y1="2" x2="8" y2="2" ${S} ${all}/>`],
  ["a polygon", `<polygon points="2,2 8,2 8,8" ${S} ${all}/>`], ["a polyline", `<polyline points="2,2 8,2 8,8" ${S} ${all}/>`]]) test(`markers on ${name}`, draw(small + markup));
test("a marker behind a curve and a line without a length", draw(`${arrow}<path d="M2 9C2 2 10 2 10 9L10 9L6 5" fill="none" marker-mid="url(#m)"/>`));
for (const d of ["M3 3h5v5zz", "M3 3h5zz", "M3 3zz", "M3 3h5zM1 9H4", "M3 3h5zh4"]) test(`markers where "${d}" is closed`, draw(small + `<path d="${d}" ${S} ${all}/>`));
for (const d of ["M6 6", "M2 2M6 6", "M2 2H4M6 6"]) test(`markers on "${d}"`, draw(small + `<path d="${d}" ${S} ${all}/>`));
for (const d of ["M3 3H7V7zV10", "M3 6H9zH10", "M3 6H9zH1", "M3 3H7V7zH1", "M3 3H7V7zzV10", "M3 3H7V7zM3 3V10", "M3 3H7V7zL1 6V9"]) test(`turned markers on "${d}"`, draw(`${arrow}<path d="${d}" ${S} marker-mid="url(#m)"/>`));
