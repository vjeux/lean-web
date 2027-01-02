// How a drawing gets its styles (SVG 2, chapter 6; CSS Cascade 5), and math functions in place of its lengths (CSS Values 4 §10). A commit has the cases before our steps were asked for them.
// Of those with math functions 155 had been asked of our steps before that, in another form (Jan 2 2027); all others had not.
const doc = (markup) => svg(`<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" width="8" height="4">${markup}</svg>`);
// Two pixels of a drawing with a style sheet in it and one rectangle that fills it.
const sheet = (css, attributes = "") => `<style ${attributes}>${css}</style>`;
const rect = (attributes = "") => `<rect id="a" class="b c" width="8" height="4" ${attributes}/>`;
const look = (name, markup) => test(name, () => picture(doc(markup), 2, 1));
const of = (markup, selector, name) => style(doc(markup).find(selector), name);

// "Presentation attributes contribute to the author level of the cascade, followed by all other author-level style sheets, and have specificity 0."
for (const css of ["* { fill: lime }", ":where(rect) { fill: lime }", "rect { fill: lime }", ".b { fill: lime }", "#a { fill: lime }", "circle { fill: lime }", "@layer x { rect { fill: lime } }", "@layer x { #a { fill: lime !important } }", "@layer x, y; @layer y { rect { fill: lime } } @layer x { #a { fill: blue } }", "rect { fill: revert }", "rect { fill: revert-layer }", "@layer x { rect { fill: revert-layer } }", "rect { fill: initial }", "rect { fill: unset }", "rect { fill: inherit }", "rect { fill: lime } rect { fill: nonsense }", "rect { fill: nonsense }", "rect { FILL: LIME }", "rect { all: initial; width: 8px; height: 4px }"]) {
  look(`${css} over an attribute`, sheet(css) + `<g fill="blue">${rect(`fill="red"`)}</g>`);
  look(`${css} without one`, sheet(css) + `<g fill="blue">${rect()}</g>`);
}
look("the style attribute over a rule", sheet("#a { fill: red }") + rect(`style="fill: lime"`));
look("an important rule over the style attribute", sheet("rect { fill: lime !important }") + rect(`style="fill: red"`));
look("an important style attribute over an important rule", sheet("rect { fill: red !important }") + rect(`style="fill: lime !important"`));
look("a rule of an ancestor under an attribute", sheet("g { fill: red }") + `<g>${rect(`fill="lime"`)}</g>`);
look("the attribute of an ancestor under a rule of it", sheet("g { fill: lime }") + `<g fill="red">${rect()}</g>`);
look("a style sheet behind what it is for", rect(`fill="red"`) + sheet("rect { fill: lime }"));
look("two style sheets", sheet("rect { fill: red }") + rect() + sheet("rect { fill: lime }"));
look("a style sheet in defs", `<defs>${sheet("rect { fill: lime }")}</defs>` + rect());
look("a style sheet in a group that isn't shown", `<g display="none">${sheet("rect { fill: lime }")}</g>` + rect());
look("a style sheet as CDATA", `<style><![CDATA[ svg > rect { fill: lime } ]]></style>` + rect());
look("a style sheet in two texts", `<style>rect { fill: <!-- a -->lime }</style>` + rect());

// "… an !important declaration within a presentation attribute will cause it to have an invalid value."
for (const value of ["red !important", "red!important", "red;", "red; stroke: blue", "RED", " red ", "/**/red", "red/**/", "r\\65 d", "\\72 ed", "", "initial", "inherit", "unset", "revert", "revert-layer", "INHERIT", "rgb(255 0 0)", "rgb(255, 0, 0)", "#f00", "#F00F", "currentColor", "currentcolor", "none", "transparent", "url(#x) red", "url(#x)", "url(#x) none", "context-fill", "var(--c)", "var(--d, red)", "var(--d)", "red blue", "color-mix(in srgb, red, blue)", "light-dark(red, blue)", "canvastext", "-1"])
  look(`fill="${value}"`, `<g fill="lime" color="blue" style="--c: red"><rect width="8" height="4" fill="${value}"/></g>`);

// "When a presentation attribute defined using the CSS Value Definition Syntax is parsed … Replace all instances of <length> in grammar with [<length> | <number>]."
const lengths = ["3", "3px", "+3", "-3", "3.", ".5", "1e1", "1E1px", "3 ", " 3", "3 px", "3,", "3em", "3PX", "25%", "0", "calc(1px + 2px)", "calc(1 + 2)", "calc(3)", "calc(25% + 1px)", "x", ""];
for (const [name, tag] of [["stroke-width", "g"], ["font-size", "g"], ["letter-spacing", "g"], ["word-spacing", "g"], ["stroke-dashoffset", "g"], ["baseline-shift", "g"], ["width", "rect"], ["x", "rect"], ["rx", "rect"], ["r", "circle"]])
  for (const [how, markup] of [["attribute", (value) => `<${tag} ${name}="${value}"/>`], ["style", (value) => `<${tag} style="${name}: ${value}"/>`]])
    test(`lengths for ${name} in an ${how}`, () => lengths.map((value) => of(`<g font-size="2">${markup(value)}</g>`, tag, name)).join(" | ").replaceAll(/\s+\|/g, " |"));
for (const [name, values] of [["stroke-dasharray", ["1 2", "1, 2", "1,2 3", "1,,2", "1 -2", "none", "0", "1px 25%", "calc(1px + 1px) 2", "x"]], ["stroke-miterlimit", ["3", "1", "0.5", "0", "-1", "3px"]], ["opacity", ["0.5", "50%", "2", "-1", "calc(0.5)", "calc(25% + 25%)", ".5px"]], ["fill-opacity", ["0.5", "50%", "2", "-1"]], ["transform-origin", ["1 2", "1px 2px", "1", "left top", "25% 1"]], ["stop-opacity", ["0.5", "50%"]]])
  for (const [how, markup] of [["attribute", (value) => `<g ${name}="${value}"/>`], ["style", (value) => `<g style="${name}: ${value}"/>`]])
    test(`values for ${name} in an ${how}`, () => values.map((value) => of(markup(value), "g", name)).join(" | "));

// "Most SVG presentation attributes may be specified on any element in the SVG namespace …": each property of the table in 6.6 by its attribute and by a style.
const table = { "alignment-baseline": "middle", "clip-path": "inset(1px)", "clip-rule": "evenodd", "color": "red", "color-interpolation": "linearrgb", "color-interpolation-filters": "srgb", "cursor": "help", "direction": "rtl", "display": "none", "dominant-baseline": "hanging", "fill-opacity": "0.5", "fill-rule": "evenodd", "filter": "blur(1px)", "flood-color": "red", "flood-opacity": "0.5", "font-family": "a", "font-size": "3px", "font-style": "italic", "font-variant": "small-caps", "font-weight": "700", "image-rendering": "pixelated", "letter-spacing": "3px", "lighting-color": "red", "marker-end": "none", "marker-mid": "none", "marker-start": "none", "mask-type": "alpha", "opacity": "0.5", "overflow": "hidden", "paint-order": "stroke", "pointer-events": "none", "shape-rendering": "crispedges", "stop-color": "red", "stop-opacity": "0.5", "stroke": "red", "stroke-dasharray": "1px, 2px", "stroke-dashoffset": "3px", "stroke-linecap": "round", "stroke-linejoin": "bevel", "stroke-miterlimit": "3", "stroke-opacity": "0.5", "stroke-width": "3px", "text-anchor": "end", "text-decoration": "underline", "text-overflow": "ellipsis", "text-rendering": "geometricprecision", "transform-origin": "1px 2px", "unicode-bidi": "embed", "vector-effect": "non-scaling-stroke", "visibility": "hidden", "white-space": "pre", "word-spacing": "3px", "writing-mode": "vertical-rl" };
for (const [name, value] of Object.entries(table)) test(`${name} by its attribute, by a style and without`, () => [`<g ${name}="${value}"/>`, `<g style="${name}: ${value}"/>`, `<g ${name.toUpperCase()}="${value}"/>`].map((markup) => of(markup, "g", name)).join(" | "));
// "Attributes of the same name on other elements must not affect CSS cascading and inheritance."
const geometry = { x: "3", y: "3", width: "3", height: "3", cx: "3", cy: "3", r: "3", rx: "3", ry: "3", d: "M0 0H3" };
for (const tag of ["rect", "circle", "ellipse", "line", "path", "svg", "symbol", "use", "image", "foreignObject", "g", "text", "tspan", "mask", "pattern", "filter", "marker", "linearGradient", "a", "switch"])
  test(`the geometry properties of a ${tag} by its attributes`, () => { const e = doc(`<${tag} ${Object.entries(geometry).map(([name, value]) => `${name}="${value}"`).join(" ")}/>`).find(tag); return Object.keys(geometry).map((name) => style(e, name).replaceAll(/["\s,]+/g, " ")).join(" | "); });
// "… only elements in the SVG namespace support presentation attributes." Of `fill`: "Any element in the SVG namespace except for animation elements …"
test("the attribute fill of an element of HTML", () => of(`<foreignObject><b xmlns="http://www.w3.org/1999/xhtml" fill="red" color="red" opacity="0">a</b></foreignObject>`, "b", "fill") + " " + of(`<foreignObject><b xmlns="http://www.w3.org/1999/xhtml" opacity="0">a</b></foreignObject>`, "b", "opacity"));
for (const tag of ["animate", "set", "animateTransform", "animateMotion", "mpath", "title", "stop", "feFlood", "view"]) test(`the attribute fill of a ${tag}`, () => of(`<g fill="lime"><${tag} fill="red" stroke="red"/></g>`, tag, "fill") + " " + of(`<${tag} stroke="red"/>`, tag, "stroke"));
for (const [tag, name] of [["g", "transform"], ["pattern", "patternTransform"], ["linearGradient", "gradientTransform"], ["pattern", "transform"], ["linearGradient", "transform"], ["g", "patternTransform"]]) test(`transform by ${name} of a ${tag}`, () => of(`<${tag} ${name}="translate(3)"/>`, tag, "transform"));

// "The following user agent style sheet must be applied in all SVG user agents."
for (const tag of ["svg", "image", "marker", "pattern", "symbol", "use", "g", "foreignObject", "rect", "text", "a", "switch", "mask", "clipPath", "filter"]) test(`what the user agent's style sheet says of a ${tag}`, () => { const e = doc(`<${tag} width="4" height="2" xml:space="preserve"/>`).find(tag); return ["overflow", "transform-origin", "white-space-collapse", "display"].map((name) => style(e, name)).join(" | "); });
test("the origin of an svg in a foreignObject", () => of(`<foreignObject width="8" height="4"><svg width="4" height="2"/></foreignObject>`, "svg", "transform-origin"));
test("overflow: visible over it", () => of(sheet("* { overflow: visible }") + `<marker/>`, "marker", "overflow"));
look("the clip of a symbol that a rule takes away", sheet("symbol { overflow: visible }") + `<symbol id="s" width="1" height="1"><rect width="8" height="4" fill="lime"/></symbol><use href="#s"/>`);
look("the clip of a symbol", `<symbol id="s" width="1" height="1"><rect width="8" height="4" fill="lime"/></symbol><use href="#s"/>`);
for (const [name, markup] of [["with an href", `<a href="#x"><g/></a>`], ["with an xlink:href", `<a xlink:href="#x"><g/></a>`], ["without one", `<a><g/></a>`], ["and a rule", sheet("a { cursor: help }") + `<a href="#x"><g/></a>`]]) test(`the cursor of a link ${name}`, () => of(markup, "a", "cursor") + " " + of(markup, "g", "cursor"));
// "The display value for these elements must always be set to none by the user agent style sheet, and this declaration must have importance over any other CSS rule or presentation attribute."
for (const tag of ["defs", "symbol", "marker", "clipPath", "mask", "pattern", "linearGradient", "radialGradient", "filter", "title", "desc", "metadata", "style", "script"]) {
  test(`display of a ${tag}`, () => [`<${tag}/>`, `<${tag} style="display: inline !important"/>`].map((markup) => of(markup, tag, "display")).join(" | "));
  if (!["style", "script"].includes(tag)) look(`a rect in a ${tag} that has display: inline`, `<${tag} style="display: inline !important"><rect width="8" height="4" fill="lime"/></${tag}>`);
}
look("the instance of a symbol with display: none", sheet("symbol { display: none !important }") + `<symbol id="s"><rect width="8" height="4" fill="lime"/></symbol><use href="#s"/>`);

// "This attribute specifies the style sheet language of the element's contents, as a media type." "This attribute specifies a media query that must be matched for the style sheet to apply."
for (const attributes of [`type="text/css"`, `type=""`, `type="TEXT/CSS"`, `type="text/plain"`, `type="text/css; charset=utf-8"`, `media="screen"`, `media="print"`, `media=""`, `media="all"`, `media="not all"`, `media="(min-width: 1px)"`, `media="(min-width: 99999px)"`, `media="screen, print"`, `media="nonsense"`, `title="a"`, `class="a"`]) look(`a style element with ${attributes}`, sheet("rect { fill: lime }", attributes) + rect(`fill="red"`));
// "@media, @import and @charset rules within style sheets" and what else the cascade takes.
for (const css of [`@media screen { rect { fill: lime } }`, `@media print { rect { fill: lime } }`, `@media (min-width: 1px) { rect { fill: lime } }`, `@charset "utf-8"; rect { fill: lime }`, `@import url("data:text/css,rect { fill: lime }");`, `@supports (fill: lime) { rect { fill: lime } }`, `@supports (fill: 3px) { rect { fill: lime } }`, `@namespace url(http://www.w3.org/2000/svg); rect { fill: lime }`, `@namespace url(http://www.w3.org/1999/xhtml); rect { fill: lime }`, `@namespace s url(http://www.w3.org/2000/svg); s|rect { fill: lime }`, `@unknown { rect { fill: lime } }`, `@font-face { font-family: a } rect { fill: lime }`, `svg { rect { fill: lime } }`, `svg { &amp; > rect { fill: lime } }`, `rect { fill: lime; @media print { fill: red } }`, `@scope (svg) { rect { fill: lime } }`]) look(`the rules ${css}`, sheet(css) + rect(`fill="red"`));
// The attribute `class` "assigns one or more class names to an element, which can then be used for addressing by the styling language." "all pseudo-classes defined in CSS 2.1"
for (const selector of ["svg > rect", "svg rect", ":root > rect", "g > rect", "g rect", ".c", ".b.c", ".d", "rect.b", "[class~=c]", "[class=b]", "[width='8']", "[fill=red]", "[FILL=red]", "RECT", "rect:first-child", "rect:last-child", "rect:nth-child(2)", "rect:first-of-type", "rect:only-of-type", "style + rect", "style ~ rect", "rect:not(.d)", ":is(rect, circle)", ":lang(de)", ":lang(en)", ":link", "rect:hover", "svg:root > rect", "svg:has(rect) > rect", "rect::before", "*|rect", "|rect"]) look(`the selector ${selector.replaceAll("[", "(").replaceAll("]", ")")}`, sheet(`${selector} { fill: lime }`) + `<rect id="a" class="b c" width="8" height="4" fill="red" lang="de"/>`);
// The attribute `style` "is used to supply a CSS declaration of an element. The attribute is parsed as a declaration-list."
for (const css of ["fill: red; fill: lime", "fill: lime; fill: nonsense", "fill: lime;;", "/* a */ fill: lime", "FILL: lime", "fill: lime !important; fill: red", "fill: red } fill: lime", "{ fill: lime }", "fill lime", "nonsense: 1; fill: lime", ";fill: lime", "fill: lime; @media all { fill: red }", "--c: lime; fill: var(--c)", "fill: var(--c, lime)", "fill: var(--c); fill: lime", "fill: lime; fill: var(--c)", "fill: url(#x) lime"]) look(`style="${css}"`, rect(`style="${css}"`));
look("a custom property of an ancestor", `<g style="--c: lime">${rect(`style="fill: var(--c, red)"`)}</g>`);
look("a custom property in a length", `<g style="--n: 1"><rect height="4" fill="lime" style="width: calc(var(--n) * 1px)"/></g>`);

// "… elements in the shadow tree inherit styles from its host …", but "style rules defined in the outer document do not match the elements in the shadow tree. Instead, the shadow tree maintains its own list of stylesheets …"
const used = `<defs><g class="p" fill="blue"><circle r="0"/><rect id="a" class="b" width="8" height="4"/></g></defs><use href="#a" class="u"/>`;
for (const css of ["#a { fill: lime }", ".b { fill: lime }", "rect { fill: lime }", "use { fill: lime }", ".u { fill: lime }", "use rect { fill: lime }", "use > rect { fill: lime }", ".u .b { fill: lime }", ".p rect { fill: lime }", ".p > rect { fill: lime }", "defs rect { fill: lime }", "g { fill: lime }", "rect:first-child { fill: lime }", "rect:nth-child(2) { fill: lime }", "circle + rect { fill: lime }", "svg rect { fill: lime }", ":root { fill: lime }", "@media screen { rect { fill: lime } }", "use { --c: lime } rect { fill: var(--c, red) }", "use { color: lime } rect { fill: currentcolor }"]) look(`in a use: ${css}`, sheet(css) + used);
look("in a use: what a group gives to what it has", `<defs><g fill="red"><rect id="a" width="8" height="4"/></g></defs><use href="#a" fill="lime"/>`);
look("in a use: an attribute of its own", `<defs><rect id="a" width="8" height="4" fill="lime"/></defs><use href="#a" fill="red"/>`);
look("in a use: a rule within what is used", sheet(".q > rect { fill: lime }") + `<defs><g class="q" id="a"><rect width="8" height="4"/></g></defs><use href="#a"/>`);
look("in a use of a use", sheet("rect { fill: lime }") + `<defs><rect id="a" width="8" height="4"/><use id="b" href="#a"/></defs><use href="#b"/>`);

// What is measured by the styles of a style sheet.
const box = (e) => { const b = e.getBBox(); return [b.x, b.y, b.width, b.height].map((n) => +n.toFixed(3) + 0).join(" "); };
for (const [name, css, markup, tag] of [["em", "g { font-size: 2px } rect { width: 2em; height: 1em }", `<g><rect/></g>`, "rect"], ["em of its own", "rect { font-size: 3px; width: 2em; height: 1em }", `<rect/>`, "rect"], ["percentages", "rect { x: 25%; y: 25%; width: 50%; height: 50% }", `<rect/>`, "rect"], ["auto", "rect { width: auto }", `<rect width="4" height="2"/>`, "rect"], ["a number without a unit", "rect { width: 3 }", `<rect width="4" height="2"/>`, "rect"], ["the radius of a circle", "circle { r: 50% }", `<circle r="1"/>`, "circle"], ["a path", `path { d: path("M0 0H3V2") }`, `<path d="M0 0H1"/>`, "path"], ["no path", "path { d: none }", `<path d="M0 0H1"/>`, "path"], ["a line by properties", "line { x2: 4px }", `<line x2="1"/>`, "line"], ["the place of a use", "use { x: 3px; y: 1px }", `<defs><rect id="a" width="1" height="1"/></defs><use href="#a"/>`, "use"], ["the size of a used svg", "use { width: 4px; height: 2px } rect { width: 100%; height: 100% }", `<defs><svg id="a"><rect/></svg></defs><use href="#a"/>`, "use"]]) test(`${name} by a rule`, () => box(doc(sheet(css) + markup).find(tag)));

// "The computed value of a math function is its calculation tree simplified, using all the information available at computed value time." (CSS Values 4, 10.11)
const functions = ["calc(50% + 1px)", "min(50%, 1px)", "calc(50%)", "calc(1px + 1px)", "max(50%, 1px)", "calc(1em + 1px)", "clamp(1px, 25%, 3px)"];
for (const v of functions) {
  for (const p of ["x", "y", "width", "height", "rx", "ry"]) test(`a rect with ${p}: ${v}`, () => { const e = doc(`<rect width="4" height="2" font-size="2" style="${p}: ${v}"/>`).find("rect"); return box(e) + " " + e.getTotalLength().toFixed(2); });
  for (const p of ["cx", "cy", "r"]) test(`a circle with ${p}: ${v}`, () => box(doc(`<circle r="1" font-size="2" style="${p}: ${v}"/>`).find("circle")));
  for (const p of ["cx", "cy", "rx", "ry"]) test(`an ellipse with ${p}: ${v}`, () => box(doc(`<ellipse rx="1" ry="1" font-size="2" style="${p}: ${v}"/>`).find("ellipse")));
  for (const p of ["x", "width"]) test(`a rect with the attribute ${p}="${v}"`, () => box(doc(`<rect height="2" font-size="2" ${p === "x" ? `width="4"` : ""} ${p}="${v}"/>`).find("rect")));
  for (const p of ["x1", "y2"]) test(`a line with the attribute ${p}="${v}"`, () => box(doc(`<line x2="4" font-size="2" ${p}="${v}"/>`).find("line")));
  const alphas = (markup) => () => picture(doc(markup), 8, 4);
  test(`a stroke as wide as ${v}`, alphas(`<path d="M0 2H8" stroke="red" font-size="2" style="stroke-width: ${v}"/>`));
  test(`dashes of ${v}`, alphas(`<path d="M0 2H8" stroke="red" stroke-width="2" font-size="2" style="stroke-dasharray: ${v}"/>`));
  test(`dashes with an offset of ${v}`, alphas(`<path d="M0 2H8" stroke="red" stroke-width="2" stroke-dasharray="2" font-size="2" style="stroke-dashoffset: ${v}"/>`));
  test(`clip-path: inset(0 0 0 ${v})`, alphas(`<rect width="8" height="4" font-size="2" style="clip-path: inset(0 0 0 ${v})"/>`));
  test(`clip-path: circle(${v})`, alphas(`<rect width="8" height="4" font-size="2" style="clip-path: circle(${v})"/>`));
  test(`clip-path: circle(1px at ${v} 50%)`, alphas(`<rect width="8" height="4" font-size="2" style="clip-path: circle(1px at ${v} 50%)"/>`));
  test(`clip-path: polygon(0 0, ${v} 0, ${v} 4px, 0 4px)`, alphas(`<rect width="8" height="4" font-size="2" style="clip-path: polygon(0 0, ${v} 0, ${v} 4px, 0 4px)"/>`));
  test(`a svg in an svg with x="${v}"`, () => { const c = doc(`<svg x="${v}" width="4" height="2" font-size="2"><rect width="1" height="1"/></svg>`).find("rect").getCTM(); return `${+c.e.toFixed(2)} ${+c.f.toFixed(2)}`; });
  test(`a use with x: ${v}`, () => box(doc(`<defs><rect id="a" width="1" height="1"/></defs><use href="#a" font-size="2" style="x: ${v}"/>`).find("use")));
  test(`a foreignObject with width: ${v}`, () => box(doc(`<foreignObject height="2" font-size="2" style="width: ${v}"/>`).find("foreignObject")));
  test(`an image with width: ${v}`, () => box(doc(`<image height="2" font-size="2" style="width: ${v}"/>`).find("image")));
}
for (const v of ["calc(0.25)", "calc(25%)", "calc(25% + 0.25)", "min(0.5, 25%)"]) for (const p of ["opacity", "fill-opacity"]) test(`${p}: ${v}`, () => picture(doc(`<rect width="8" height="4" style="${p}: ${v}"/>`), 1, 1));
for (const v of ["calc(0.25)", "calc(25%)", "0.5", "50%"]) test(`a stop with offset="${v}"`, () => picture(doc(`<linearGradient id="g" gradientUnits="userSpaceOnUse" x2="8"><stop offset="0"/><stop offset="${v}"/><stop offset="${v}" stop-opacity="0"/></linearGradient><rect width="8" height="4" fill="url(#g)"/>`), 8, 1));
