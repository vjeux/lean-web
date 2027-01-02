// Transforms of CSS Transforms 1 and 2 on SVG's elements: the functions, the grammar that the attributes have for them, origins, reference boxes, the properties `translate`, `rotate` and `scale`, three
// dimensions in a drawing, and what a transform does to gradients, patterns and clipping paths.
const drawing = (markup, height = 4) => svg(`<svg xmlns="http://www.w3.org/2000/svg" width="8" height="${height}">${markup}</svg>`);
const row = (markup) => picture(drawing(markup, 2), 8, 1);
const six = (m) => [m.a, m.b, m.c, m.d, m.e, m.f].map((n) => +n.toFixed(4)).join(" ");
const ctm = (markup, name = "rect") => six(drawing(markup).find(name).getCTM());
const styled = (style, attributes = "") => ctm(`<rect x="2" width="4" height="2" ${attributes} style="${style}"/>`);

// Each function with each number of its arguments, in a style and in an attribute.
const given = {
  matrix: ["1, 2, 3, 4, 5, 6"], translate: ["3px", "3px, 2px", "50%", "50%, 50%"], translateX: ["3px", "50%"], translateY: ["3px", "50%"], scale: ["2", "2, 3", "50%"], scaleX: ["2", "50%"], scaleY: ["3"],
  rotate: ["90deg", "0", "0.25turn", "100grad"], skew: ["45deg", "45deg, 45deg", "0, 45deg"], skewX: ["45deg"], skewY: ["45deg"], matrix3d: ["1, 2, 0, 0, 3, 4, 0, 0, 0, 0, 1, 0, 5, 6, 0, 1"],
  translate3d: ["1px, 2px, 3px", "50%, 50%, 3px"], translateZ: ["3px"], scale3d: ["2, 3, 4"], scaleZ: ["4"], rotate3d: ["0, 0, 1, 90deg", "1, 0, 0, 60deg", "1, 1, 0, 60deg", "0, 0, 0, 60deg"], rotateX: ["60deg"], rotateY: ["60deg"], rotateZ: ["90deg"], perspective: ["4px", "none"],
};
for (const [name, lists] of Object.entries(given)) for (const list of lists) {
  test(`a style with ${name}(${list})`, () => styled(`transform: ${name}(${list})`));
  test(`an attribute with ${name}(${list})`, () => styled("", `transform="${name}(${list})"`));
}
for (const text of ["matrix(1, 2, 3, 4, 5)", "translate(3)", "translate(1px, 2px, 3px)", "scale(2px)", "rotate(90)", "rotate(90deg, 1, 1)", "skewX(45)", "translate(1px) foo(2)", "translate(1px), scale(2)", "TRANSLATE(3px)", "translate(calc(1px + 2px))", "translate(1em)", "none", "inherit", ""]) test(`a style with “${text}” over an attribute`, () => styled(`transform: ${text}; font-size: 2px`, `transform="scale(3)"`));

// The grammar of the attributes.
const list = (text) => { const e = drawing(`<rect width="4" height="2"/>`).find("rect"); e.setAttribute("transform", text); return `${six(e.getCTM())} ${Array.from({ length: e.transform.baseVal.numberOfItems }, (_, i) => e.transform.baseVal.getItem(i).type).join("")}`; };
for (const text of ["translate(1)scale(2)", "translate(1) scale(2)", "translate(1),scale(2)", "translate(1) , scale(2)", "translate(1),,scale(2)", "translate(1),", ",translate(1)", "translate (1)", "translate\n(1)", "translate(1,2)", "translate(1 2)", "translate(1-2)", "translate(1,,2)", "translate(1,)", "translate( 1 , 2 )", "translate()", "translate(1 2 3)", "translate(1e1)", "translate(1.)", "translate(.5.5)", "translate(+1)", "rotate(90 1)", "rotate(90 1 2)", "rotate(90,1,2)", "skewX(45)", "skewY(45)", "skewx(45)", "scale(2)scale(2)", "matrix(1 2 3 4 5 6)", "matrix(1,2,3,4,5)", "scale(1)/**/scale(2)", "", " ", "none", "translate(1)\u00a0scale(2)", "translate(1)\fscale(2)", "scale(2", "translate(1);", "translateX(1)", "translate(1px)"]) test(`the attribute ${JSON.stringify(text)}`, () => list(text));
test("the attribute under a style of none", () => styled("transform: none", `transform="scale(3)"`));

// Origins, in each pair of their words, and the three boxes.
const places = ["left", "center", "right", "top", "bottom", "1px", "25%"];
for (const x of places) test(`an origin of ${x}`, () => styled(`transform: scale(2); transform-box: fill-box; transform-origin: ${x}`));
for (const x of places) for (const y of places) test(`an origin of ${x} ${y}`, () => styled(`transform: scale(2); transform-box: fill-box; transform-origin: ${x} ${y}`));
for (const text of ["1px 1px 2px", "right bottom 2px", "1px 1px 50%", "1px 2px 3px 4px", "initial"]) test(`an origin of ${text}`, () => styled(`transform: rotateX(60deg) scale(2); transform-box: fill-box; transform-origin: ${text}`));
test("no origin", () => styled("transform: scale(2)"));
test("an origin in an attribute", () => styled("", `transform="scale(2)" transform-origin="1 1"`));
test("an origin in an attribute, in percent", () => styled("", `transform="scale(2)" transform-origin="50% 50%"`));
const shapes = {
  rect: `<rect id="e" x="2" y="1" width="4" height="2" STYLE/>`, path: `<path id="e" d="M2 1H6V3" STYLE/>`, line: `<line id="e" x1="2" y1="1" x2="6" y2="3" STYLE/>`, g: `<g id="e" STYLE><rect x="2" y="1" width="4" height="2"/></g>`,
  "an empty g": `<g id="e" STYLE/>`, use: `<rect id="r" x="1" y="1" width="2" height="1"/><use id="e" href="#r" x="1" STYLE/>`, "a svg in it": `<svg id="e" x="2" y="1" width="4" height="2" STYLE><rect width="1" height="1"/></svg>`,
  foreignObject: `<foreignObject id="e" x="2" y="1" width="4" height="2" STYLE/>`, "a rect in a viewBox": `<svg viewBox="1 1 4 2" width="8" height="4"><rect id="e" x="2" y="1" width="1" height="1" STYLE/></svg>`,
};
for (const [name, markup] of Object.entries(shapes)) for (const box of ["content-box", "border-box", "fill-box", "stroke-box", "view-box"]) test(`${name}, ${box}`, () => { const e = drawing(markup.replace("STYLE", `stroke-width="2" stroke="red" style="transform: translate(50%, 50%) scale(2); transform-origin: 100% 100%; transform-box: ${box}"`)).find("#e"); return six(e.getCTM()); });

// The same where it is drawn.
for (const [name, markup] of [["a rect", `<rect x="2" width="4" height="2" STYLE/>`], ["a g", `<g STYLE><rect x="2" width="4" height="2"/></g>`], ["a use", `<defs><rect id="r" width="4" height="2"/></defs><use href="#r" x="2" STYLE/>`]]) test(`a picture of ${name} with an origin in its fill-box`, () => row(markup.replace("STYLE", `style="transform: scale(.5, 1); transform-box: fill-box; transform-origin: 100% 0"`)));

// `translate`, `rotate`, `scale` and their order.
for (const style of ["translate: 1px", "translate: 1px 2px", "translate: 50% 50%", "translate: 1px 2px 3px", "translate: none", "rotate: 90deg", "rotate: x 60deg", "rotate: y 60deg", "rotate: z 90deg", "rotate: 1 1 0 60deg", "rotate: 60deg x", "rotate: none", "scale: 2", "scale: 2 3", "scale: 2 3 4", "scale: 50%", "scale: none",
  "translate: 1px; rotate: 90deg; scale: 2", "translate: 1px; rotate: 90deg; scale: 2; transform: translate(1px, 2px)", "scale: 2; transform-origin: 1px 1px", "translate: 50% 50%; transform-box: fill-box", "rotate: 90deg; transform-origin: 50% 50%; transform-box: fill-box"]) test(`a style with ${style}`, () => styled(style));
test("scale over an attribute", () => styled("scale: 2", `transform="translate(1)"`));
test("an attribute named translate", () => styled("", `translate="1px"`));

// Three dimensions.
const around = (outer, inner) => `<g style="${outer}"><rect width="2" height="4" style="${inner}"/></g>`;
for (const [name, outer, inner] of [["a child in three dimensions", "transform: rotateX(60deg); transform-style: preserve-3d", "transform: rotateX(-60deg)"], ["a child in a flat one", "transform: rotateX(60deg)", "transform: rotateX(-60deg)"], ["a child on its edge", "transform: rotateY(90deg)", ""]]) {
  test(`the matrix of ${name}`, () => ctm(around(outer, inner)));
  test(`a picture of ${name}`, () => picture(drawing(around(outer, inner)), 3, 4));
}
test("a z of an origin", () => styled("transform: rotateX(60deg); transform-origin: 0 0 2px"));
for (const style of ["transform: scale(0)", "transform: scale(0, 1)", "transform: matrix(1, 1, 1, 1, 0, 0)", "scale: 0"]) test(`a picture with ${style}`, () => row(`<rect width="4" height="2" style="${style}"/>`));
test("the matrix of an inverse that isn't there", () => styled("transform: scale(0)"));

// Gradients, patterns and clipping paths.
const stops = `<stop offset=".5" stop-color="red"/><stop offset=".5" stop-color="blue"/>`;
const servers = {
  "a gradient in user units": (a) => `<linearGradient id="p" gradientUnits="userSpaceOnUse" x2="4" ${a.replace("ATTRIBUTE", "gradientTransform")}>${stops}</linearGradient><rect x="2" width="4" height="2" fill="url(#p)"/>`,
  "a gradient in the units of a box": (a) => `<linearGradient id="p" ${a.replace("ATTRIBUTE", "gradientTransform")}>${stops}</linearGradient><rect x="2" width="4" height="2" fill="url(#p)"/>`,
  "a pattern in user units": (a) => `<pattern id="p" patternUnits="userSpaceOnUse" width="4" height="2" ${a.replace("ATTRIBUTE", "patternTransform")}><rect width="1" height="2"/></pattern><rect x="2" width="6" height="2" fill="url(#p)"/>`,
  "a clipping path in user units": (a) => `<clipPath id="c" ${a.replace("ATTRIBUTE", "transform")}><rect width="2" height="2"/></clipPath><rect width="8" height="2" clip-path="url(#c)"/>`,
  "a clipping path in the units of a box": (a) => `<clipPath id="c" clipPathUnits="objectBoundingBox" ${a.replace("ATTRIBUTE", "transform")}><rect width=".25" height="2"/></clipPath><rect width="8" height="2" clip-path="url(#c)"/>`,
};
for (const [name, markup] of Object.entries(servers)) for (const [what, attributes] of [["its attribute", `ATTRIBUTE="translate(1)"`], ["a style", `style="transform: translate(1px)"`], ["a style over the attribute", `ATTRIBUTE="translate(3)" style="transform: translate(1px)"`], ["a style of none over the attribute", `ATTRIBUTE="translate(1)" style="transform: none"`], ["a style with translate", `style="translate: 1px"`], ["a wrong attribute", `ATTRIBUTE="translate(1px)"`]]) test(`${name} with ${what}`, () => row(markup(attributes)));
for (const [name, markup] of Object.entries(servers)) test(`${name} moved by 25%`, () => row(markup(`style="transform: translate(25%)"`)));
for (const [name, markup] of Object.entries(servers)) test(`${name} in space`, () => row(markup(`style="transform: translate3d(1px, 0, 0)"`)));
// A server and its template, where the gradient changes its color and the pattern has its mark at 0 if nothing moves it.
const pairs = {
  gradient: (own, its) => `<linearGradient id="q" ${its.replace("ATTRIBUTE", "gradientTransform")}/><linearGradient id="p" href="#q" gradientUnits="userSpaceOnUse" x1="-2" x2="2" ${own.replace("ATTRIBUTE", "gradientTransform")}>${stops}</linearGradient><rect width="8" height="2" fill="url(#p)"/>`,
  pattern: (own, its) => `<pattern id="q" ${its.replace("ATTRIBUTE", "patternTransform")}/><pattern id="p" href="#q" patternUnits="userSpaceOnUse" width="8" height="2" ${own.replace("ATTRIBUTE", "patternTransform")}><rect width="1" height="2"/></pattern><rect width="8" height="2" fill="url(#p)"/>`,
};
const two = `ATTRIBUTE="translate(2)"`;
for (const [name, markup] of Object.entries(pairs)) for (const [what, own, its] of [["an attribute", "", two], ["a style", "", `style="transform: translate(2px)"`], ["translate", "", `style="translate: 2px"`], ["an attribute, over which it has one", `ATTRIBUTE="translate(1)"`, two], ["an attribute, and it a wrong one", `ATTRIBUTE="foo"`, two],
  ["an attribute, and it an empty one", `ATTRIBUTE=""`, two], ["an attribute, and it a style of none", `style="transform: none"`, two], ["an attribute, and it a style", `style="transform: translate(1px)"`, two], ["an attribute, and it translate", `style="translate: 1px"`, two], ["a style, and it a style of none", `style="transform: none"`, `style="transform: translate(2px)"`],
  ["an attribute and a style", "", `${two} style="transform: translate(3px)"`], ["an attribute, and it an origin", `style="transform-origin: -3px 0"`, `ATTRIBUTE="scale(2)"`], ["an attribute and an origin", "", `ATTRIBUTE="scale(2)" style="transform-origin: -3px 0"`]]) test(`a ${name} whose template has ${what}`, () => row(markup(own, its)));
for (const [name, markup] of Object.entries(pairs)) test(`a ${name} with a transform and an origin`, () => row(markup(`ATTRIBUTE="scale(2)" style="transform-origin: -3px 0"`, "")));
// What no style sheet has to be asked for: an instance of a symbol, and what can't be transformed.
for (const box of ["view-box", "fill-box", "stroke-box"]) test(`a symbol with ${box}`, () => row(`<symbol id="s" width="4" height="2" style="transform: translate(50%); transform-box: ${box}"><rect width="2" height="2"/></symbol><use href="#s"/>`));
test("a mask with a transform", () => row(`<mask id="k" style="transform: translate(4px)" maskUnits="userSpaceOnUse" width="8" height="2"><rect width="2" height="2" fill="white"/></mask><rect width="8" height="2" mask="url(#k)"/>`));
// A pattern in the units of a box that isn't as wide as the viewport, and the same of a clipping path.
const boxed = (style) => row(`<pattern id="p" width="1" height="1" style="${style}"><rect width="1" height="2"/></pattern><rect x="2" width="4" height="2" fill="url(#p)"/>`);
for (const style of ["", "transform: translate(1px)", "transform: translate(25%)", "transform: scale(2); transform-origin: 50% 0"]) test(`a pattern in the units of a box of 4 with “${style}”`, () => boxed(style));
test("a clipping path in the units of a box of 4, moved by 25%", () => row(`<clipPath id="c" clipPathUnits="objectBoundingBox" style="transform: translate(25%)"><rect width=".5" height="1"/></clipPath><rect width="4" height="2" clip-path="url(#c)"/>`));
// Three dimensions on what can't have any, and inside of it.
const clipped = (style, child = "") => row(`<clipPath id="c" style="${style}"><rect width="2" height="2" style="${child}"/></clipPath><rect width="8" height="2" clip-path="url(#c)"/>`);
test("perspective on a clipping path", () => clipped("perspective: 4px; perspective-origin: 0 0", "transform: translateZ(2px)"));
test("backface-visibility on a clipping path", () => clipped("transform: translateX(2px) rotateY(180deg); backface-visibility: hidden"));
const patterned = (style, child = "") => row(`<pattern id="p" patternUnits="userSpaceOnUse" width="8" height="2" style="${style}"><rect width="2" height="2" style="${child}"/></pattern><rect width="8" height="2" fill="url(#p)"/>`);
test("perspective on a pattern", () => patterned("perspective: 4px; perspective-origin: 0 0", "transform: translateZ(2px)"));
for (const style of ["transform: scaleZ(0)", "transform: scale3d(1, 1, 0)", "scale: 1 1 0", "transform: translateZ(2px)", "transform: rotateX(60deg)"]) test(`a picture with ${style}`, () => row(`<rect width="4" height="2" style="${style}"/>`));
// The place of a `use`, in its matrix, in its box and in what is drawn.
const moved = `<defs><rect id="r" x="1" width="4" height="2"/></defs>`;
const sides = (b) => [b.x, b.y, b.width, b.height].map((n) => +n.toFixed(4)).join(" ");
test("the matrix and the boxes of a use with a place", () => { const d = drawing(`${moved}<g><use href="#r" x="2" transform="scale(.5 1)"/></g>`, 2); return `${six(d.find("use").getCTM())} / ${sides(d.find("use").getBBox())} / ${sides(d.find("g").getBBox())}`; });
test("a use with a place and percentages of its box", () => ctm(`${moved}<use href="#r" x="2" style="translate: 50%; transform-box: fill-box"/>`, "use"));
for (const [name, effect, attribute] of [["a clip", `<clipPath id="c"><rect width="2" height="2"/></clipPath>`, "clip-path"], ["a clip in the units of its box", `<clipPath id="c" clipPathUnits="objectBoundingBox"><rect width=".5" height="1"/></clipPath>`, "clip-path"], ["a mask", `<mask id="c" maskUnits="userSpaceOnUse" x="0" y="0" width="8" height="2"><rect width="3" height="2" fill="white"/></mask>`, "mask"],
  ["a mask in the units of its box", `<mask id="c" maskContentUnits="objectBoundingBox" x="0" width=".5"><rect width="1" height="1" fill="white"/></mask>`, "mask"], ["a filter", `<filter id="c" filterUnits="userSpaceOnUse" x="0" y="0" width="3" height="2"><feOffset/></filter>`, "filter"]]) test(`a use with a place and ${name}`, () => row(`${effect}${moved}<use href="#r" x="2" ${attribute}="url(#c)"/>`));
test("a use with a place and a basic shape", () => row(`${moved}<use href="#r" x="2" style="clip-path: polygon(0 0, 2px 0, 2px 2px, 0 2px)"/>`));
test("a use with a place and a gradient", () => row(`<linearGradient id="p" gradientUnits="userSpaceOnUse" x2="4">${stops}</linearGradient><defs><rect id="r" width="6" height="2"/></defs><use href="#r" x="2" fill="url(#p)"/>`));
for (const [name, own, its] of [["a place", `x="2"`, ""], ["a target with a transform", "", `transform="translate(1)"`]]) test(`a use in a clipping path, with a clip and ${name}`, () => row(`<defs><rect id="r" x="1" width="4" height="2" ${its}/></defs><clipPath id="i"><rect width="2" height="2"/></clipPath><clipPath id="c"><use href="#r" ${own} clip-path="url(#i)"/></clipPath><rect width="8" height="2" clip-path="url(#c)"/>`));
// What `set` and `animate` do to the properties beside `transform`.
for (const [name, own, set] of [["transform-origin", `transform="scale(2)"`, `to="-2px 0px"`], ["transform-origin", `transform="scale(2)" transform-origin="-3 0"`, `to="-2 0"`], ["transform-box", `style="transform: translate(50%)"`, `to="fill-box"`]]) test(`a set of ${name} on a rect with ${own}`, () => { const r = drawing(`<rect width="2" height="2" ${own}><set attributeName="${name}" ${set} dur="4s"/></rect>`, 2); r.pauseAnimations(); r.setCurrentTime(1); return six(r.find("rect").getCTM()); });
// `attributeName`, in a picture of the middle of an animation: the name of the attribute that the element has, and in no browser `transform` for a gradient or a pattern (docs/spec-issues/svg-animated-transform-of-a-paint-server.md).
const long = (name) => `<animateTransform attributeName="${name}" type="translate" values="0;4" begin="-10000000s" dur="20000000s"/>`;
for (const name of ["transform", "gradientTransform", "patternTransform"]) {
  test(`a gradient with ${name} animated`, () => row(`<linearGradient id="p" gradientUnits="userSpaceOnUse" x2="4">${long(name)}${stops}</linearGradient><rect width="8" height="2" fill="url(#p)"/>`));
  test(`a pattern with ${name} animated`, () => row(`<pattern id="p" patternUnits="userSpaceOnUse" width="8" height="2">${long(name)}<rect width="2" height="2"/></pattern><rect width="8" height="2" fill="url(#p)"/>`));
  test(`a rect with ${name} animated`, () => row(`<rect width="2" height="2">${long(name)}</rect>`));
}
// What a script sees of a style, and the attributes that CSS Transforms 2 wants to introduce.
const types = (l) => Array.from({ length: l.numberOfItems }, (_, i) => l.getItem(i).type).join("");
for (const attributes of [`transform="translate(1)" style="transform: scale(2) scale(3)"`, `style="transform: scale(2)"`, `transform="translate(1)" style="transform: none"`]) test(`baseVal and animVal of a rect with ${attributes}`, () => { const t = drawing(`<rect ${attributes}/>`).find("rect").transform; return `${types(t.baseVal)} / ${types(t.animVal)}`; });
for (const how of [`backface-visibility="hidden" style="transform: translateX(4px) rotateY(180deg)"`, `style="transform: translateX(4px) rotateY(180deg); backface-visibility: hidden"`]) test(`a rect from behind with ${how}`, () => row(`<rect width="2" height="2" ${how}/>`));
test("an attribute named perspective", () => row(`<g perspective="4px" perspective-origin="0 0"><rect width="2" height="2" style="transform: translateZ(2px)"/></g>`));
for (const style of ["flat", "preserve-3d"]) test(`a stroke that doesn't scale, ${style}`, () => row(`<g style="transform-style: ${style}"><path d="M1 -1V3" stroke="red" stroke-width="1" vector-effect="non-scaling-stroke" style="transform: scale(3, 1) translateZ(1px)"/></g>`));
// Math functions in place of a length, a percentage, an angle or a number.
for (const style of ["rotate: calc(1) 0 0 60deg", "rotate: 0 calc(1) 0 60deg", "rotate: 0 0 calc(1) 60deg", "rotate: 0 0 1 calc(30deg * 2)", "rotate: calc(1) calc(1) calc(0) calc(30deg * 2)", "rotate: calc(30deg * 2) 0 0 1", "rotate: 60deg 0 0 calc(1)", "rotate: 60deg calc(1) 0 0", "rotate: z calc(30deg * 2)", "rotate: calc(30deg * 2) z",
  "scale: calc(1 + 1)", "scale: calc(50%)", "scale: 2 calc(1 + 2)", "scale: calc(100% + 50%)", "translate: 1px calc(50% - 1px)", "translate: calc(1px + 1px) 2px", "translate: min(50%, 1px) max(50%, 1px)", "translate: 1px 2px calc(1px + 1px)",
  "transform-origin: calc(100% - 1px) bottom; transform: scale(2)", "transform-origin: bottom calc(100% - 1px); transform: scale(2)", "transform-origin: calc(100% - 1px) calc(50% + 1px); transform: scale(2)", "transform-origin: right calc(50% + 1px); transform: scale(2)", "transform-origin: calc(1px + 1px) 1px calc(1px + 1px); transform: scale(2)",
  "transform: translate(1px, calc(50% - 1px))", "transform: translateX(calc(50% + 1px))", "transform: translateY(calc(50% + 1px))", "transform: translate3d(calc(50% + 1px), calc(50% + 1px), calc(1px + 1px))", "transform: translateX(clamp(1px, 50%, 3px))", "transform: scale(calc(50%))", "transform: scale(calc(1 + 1), 3)", "transform: rotate(calc(1rad * 0))", "transform: rotate3d(calc(1), 0, 0, 60deg)", "transform: skew(calc(30deg + 15deg))", "transform: matrix(1, calc(0), 0, 1, calc(1 + 1), 0)", "transform: translate(calc(50% + 1em)); font-size: 2px", "transform: translate(calc(50% + 1in))", "transform: translate(calc(0px + 0%))", "transform: translate(calc(50% + 1px)); transform-box: fill-box"]) test(style, () => styled(style));
// What the steps for a string of a script take.
for (const text of ["translateX(5px)", "scale(50%)", "scale(50%, 2)", "scale3d(50%, 1, 1)", "scaleY(3)", "translate(50%)", "translateX(1em)", "translate(1in)", "translate(calc(1px + 1px))", "translate3d(1px, 50%, 0)", "translate3d(1px, 2px, 3px)", "scaleZ(0)", "none", "", " ", "inherit", "translate(1)", "scale(calc(1 + 1))", "perspective(4px)", "matrix(1, 2, 3, 4, 5, 6)"]) test(`new DOMMatrix(${JSON.stringify(text)})`, () => { try { return new DOMMatrix(text).toString(); } catch (e) { return e.name; } });
for (const text of ["translate(calc(1px + 50%))", "translate(calc(1px + 1px), calc(50%))", "translate(calc(1em + 1px))", "translate(calc(1vw))", "scale(calc(50%))", "translate(calc(1in + 1px))", "rotate(calc(45deg * 2))"]) test(`new DOMMatrix(${JSON.stringify(text)})`, () => { try { const m = new DOMMatrix(text); return `${six(m)} ${m.is2D}`; } catch (e) { return e.name; } });
for (const [name, markup] of [["a tspan", `<text y="2" font-size="2">a<tspan style="transform: translate(4px)" id="e">b</tspan></text>`], ["the content of a marker", `<marker style="transform: translate(4px)"><rect id="e" width="1" height="1"/></marker>`], ["the content of a mask", `<mask style="transform: translate(4px)"><rect id="e" width="1" height="1"/></mask>`]]) test(`${name} with a transform`, () => ctm(markup, "#e"));
