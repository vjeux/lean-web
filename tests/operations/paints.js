// Gradients, patterns, markers and what a paint falls back to.
const doc = (width, height, markup) => svg(`<svg xmlns="http://www.w3.org/2000/svg" width="${width}" height="${height}">${markup}</svg>`);
const filled = (server, shape = `<rect width="6" height="2" fill="url(#p)"/>`, width = 6, height = 2) => () => picture(doc(width, height, server + shape), width, height);
const stops = `<stop stop-color="red"/><stop offset="1" stop-color="blue"/>`;

test("a linear gradient", filled(`<linearGradient id="p">${stops}</linearGradient>`));
test("a linear gradient on the canvas", filled(`<linearGradient id="p" gradientUnits="userSpaceOnUse" x1="1" x2="4" y2="0">${stops}</linearGradient>`));
["pad", "reflect", "repeat"].forEach((spread) => test(`a gradient with ${spread}`, filled(`<linearGradient id="p" x1="25%" x2=".5" spreadMethod="${spread}">${stops}</linearGradient>`)));
test("a gradient that is turned", filled(`<linearGradient id="p" gradientTransform="rotate(90)">${stops}</linearGradient>`));
test("a gradient with three stops", filled(`<linearGradient id="p"><stop offset="20%" stop-color="red"/><stop offset=".5" stop-color="lime" stop-opacity=".5"/><stop offset=".3" stop-color="blue"/></linearGradient>`));
test("a gradient with one stop", filled(`<linearGradient id="p"><stop stop-color="lime"/></linearGradient>`));
test("a gradient without stops", filled(`<linearGradient id="p"/>`));
test("a gradient without a length", filled(`<linearGradient id="p" x1="1" x2="1">${stops}</linearGradient>`));
test("a gradient of another one", filled(`<linearGradient id="q" x2=".5" spreadMethod="repeat">${stops}</linearGradient><linearGradient id="p" href="#q"/>`));
test("a gradient of itself", filled(`<linearGradient id="p" href="#p">${stops}</linearGradient>`));
test("a gradient in linear light", filled(`<linearGradient id="p" color-interpolation="linearRGB">${stops}</linearGradient>`));
test("a gradient on a line", filled(`<linearGradient id="p">${stops}</linearGradient>`, `<path d="M0 1H6" stroke="url(#p) lime" stroke-width="2"/>`));
test("a gradient of the current color", filled(`<linearGradient id="p" color="red"><stop stop-color="currentColor"/></linearGradient>`));
test("a radial gradient", filled(`<radialGradient id="p">${stops}</radialGradient>`, `<rect width="6" height="6" fill="url(#p)"/>`, 6, 6));
test("a radial gradient with a focus", filled(`<radialGradient id="p" fx=".25" fr="10%" r="40%" spreadMethod="reflect">${stops}</radialGradient>`, `<rect width="6" height="6" fill="url(#p)"/>`, 6, 6));
test("a radial gradient with a focus outside", filled(`<radialGradient id="p" fx="2" r=".25">${stops}</radialGradient>`, `<rect width="6" height="6" fill="url(#p)"/>`, 6, 6));
test("a radial gradient without a radius", filled(`<radialGradient id="p" r="0">${stops}</radialGradient>`));
test("a radial gradient of a linear one", filled(`<linearGradient id="q">${stops}</linearGradient><radialGradient id="p" href="#q" cx="0" cy="0" r="1"/>`));
const cell = `<rect width="1" height="1" fill="red"/>`;
test("a pattern", filled(`<pattern id="p" patternUnits="userSpaceOnUse" width="2" height="2">${cell}</pattern>`));
test("a pattern in parts of the box", filled(`<pattern id="p" width="50%" height="1">${cell}</pattern>`));
test("a pattern with contents in parts of the box", filled(`<pattern id="p" width=".5" height="1" patternContentUnits="objectBoundingBox"><rect width=".25" height=".5" fill="red"/></pattern>`));
test("a pattern with a viewBox", filled(`<pattern id="p" width=".5" height="1" viewBox="0 0 2 2">${cell}</pattern>`));
test("a pattern that is moved", filled(`<pattern id="p" patternUnits="userSpaceOnUse" x="1" width="2" height="2" patternTransform="translate(0 1)">${cell}</pattern>`));
test("a pattern of another one", filled(`<pattern id="q" patternUnits="userSpaceOnUse" width="3" height="2">${cell}</pattern><pattern id="p" href="#q" width="2"/>`));
test("a pattern without a width", filled(`<pattern id="p" width="0" height="1">${cell}</pattern>`));
test("a pattern that shows what is outside", filled(`<pattern id="p" patternUnits="userSpaceOnUse" width="2" height="2" overflow="visible"><rect width="3" height="1" fill="#f008"/></pattern>`));
["url(#nothing)", "url(#nothing) lime", "url(#nothing) none", "url(#r) lime", "context-fill", "#12", "none"].forEach((paint) => test(`fill="${paint}"`, filled(``, `<rect id="r" width="6" height="2" fill="${paint}"/>`)));

const marked = (attributes, line = `<path d="M1 1H4V4" fill="none" stroke="blue" marker-start="url(#m)" marker-mid="url(#m)" marker-end="url(#m)"/>`, contents = `<rect width="3" height="3" fill="red"/>`) =>
  () => picture(doc(6, 6, `<marker id="m" ${attributes}>${contents}</marker>${line}`), 6, 6);
test("markers", marked(``));
test("markers with a reference point", marked(`refX="1" refY="1" markerWidth="2" markerHeight="2"`));
test("markers in user units", marked(`markerUnits="userSpaceOnUse" markerWidth="1" markerHeight="1"`, `<path d="M1 1H4V4" fill="none" stroke="blue" stroke-width="2" marker-end="url(#m)"/>`));
test("markers that turn", marked(`orient="auto" refX="0" refY="0" markerWidth="2" markerHeight="1"`));
test("markers that turn back at the start", marked(`orient="auto-start-reverse" markerWidth="2" markerHeight="1"`));
test("markers with an angle", marked(`orient="90deg" markerWidth="2" markerHeight="1"`));
test("markers with a viewBox", marked(`viewBox="0 0 6 6" markerWidth="2" markerHeight="2"`));
test("markers with center", marked(`refX="center" refY="center" viewBox="0 0 2 2" markerWidth="2" markerHeight="2"`));
test("markers in the colors of the line", marked(`markerWidth="1" markerHeight="1"`, `<path d="M1 1H4V4" fill="lime" stroke="blue" marker-start="url(#m)" marker-end="url(#m)"/>`, `<rect width="1" height="1" fill="context-stroke"/>`));
test("markers for the fill's color", marked(`markerWidth="1" markerHeight="1"`, `<path d="M1 1H4V4" fill="lime" stroke="blue" marker-end="url(#m)"/>`, `<rect width="1" height="1" fill="context-fill"/>`));
test("markers that show what is outside", marked(`overflow="visible" markerWidth="1" markerHeight="1"`));
test("a marker on a polygon", marked(`markerWidth="1" markerHeight="1"`, `<polygon points="1,1 4,1 4,4" fill="none" stroke="blue" style="marker: url(#m)"/>`));
test("a marker below the stroke", marked(`markerWidth="2" markerHeight="2"`, `<path d="M1 1H4V4" fill="none" stroke="blue" marker-start="url(#m)" paint-order="markers"/>`));

// What counts as the content of a paint server that has another one as its template.
for (const [name, child] of [["nothing", ""], ["text", "a"], ["a title", "<title>a</title>"], ["a set", `<set attributeName="class" to="a"/>`], ["an animate", `<animate attributeName="x1" to="1" dur="9s"/>`], ["a script", "<script/>"], ["a style", "<style/>"], ["a rect", `<rect width="1" height="1" fill="lime"/>`], ["a stop", `<stop stop-color="lime"/>`], ["a g", "<g/>"], ["an unknown element", "<foo/>"], ["an element of HTML", `<b xmlns="http://www.w3.org/1999/xhtml"/>`]]) {
  test(`a gradient of another one, with ${name}`, filled(`<linearGradient id="q"><stop stop-color="blue"/></linearGradient><linearGradient id="p" href="#q">${child}</linearGradient>`, `<rect width="2" height="1" fill="url(#p)"/>`, 2, 1));
  test(`a pattern of another one, with ${name}`, filled(`<pattern id="q"><rect width="8" height="2" fill="blue"/></pattern><pattern id="p" href="#q" width="1" height="1">${child}</pattern>`, `<rect width="2" height="1" fill="url(#p)"/>`, 2, 1));
}
