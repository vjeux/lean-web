// Clipping and masking.
const doc = (width, height, markup) => svg(`<svg xmlns="http://www.w3.org/2000/svg" width="${width}" height="${height}">${markup}</svg>`);
const clipped = (clip, attributes = "", shape = `<rect x="1" y="1" width="4" height="4" fill="red" clip-path="url(#c)"/>`) => () => picture(doc(6, 6, `<clipPath id="c" ${attributes}>${clip}</clipPath>${shape}`), 6, 6);
const masked = (mask, attributes = "", shape = `<rect x="1" y="1" width="4" height="4" fill="red" mask="url(#m)"/>`) => () => picture(doc(6, 6, `<mask id="m" ${attributes}>${mask}</mask>${shape}`), 6, 6);

test("a clip by a rect", clipped(`<rect x="2" y="2" width="2" height="4"/>`));
test("a clip in parts of the box", clipped(`<rect width=".5" height=".25"/>`, `clipPathUnits="objectBoundingBox"`));
test("a clip by two", clipped(`<rect x="1" y="1" width="1" height="1"/><circle cx="4" cy="4" r="1"/>`));
test("a clip by nothing", clipped(``));
test("a clip that isn't there", clipped(`<rect width="1" height="1"/>`, ``, `<rect width="4" height="4" fill="red" clip-path="url(#nothing)"/>`));
test("a clip with a rule", clipped(`<path clip-rule="evenodd" d="M0 0H6V6H0zM2 2H4V4H2z"/>`));
test("a clip that is clipped", () => picture(doc(6, 6, `<clipPath id="d"><rect width="3" height="6"/></clipPath><clipPath id="c" clip-path="url(#d)"><rect y="2" width="6" height="2"/></clipPath><rect width="6" height="6" fill="red" clip-path="url(#c)"/>`), 6, 6));
test("a child of a clip that is clipped", () => picture(doc(6, 6, `<clipPath id="d"><rect width="3" height="6"/></clipPath><clipPath id="c"><rect y="2" width="6" height="2" clip-path="url(#d)"/></clipPath><rect width="6" height="6" fill="red" clip-path="url(#c)"/>`), 6, 6));
test("a clip by a hidden child", clipped(`<rect width="3" height="6" visibility="hidden"/><rect width="2" height="6" display="none"/><rect y="4" width="6" height="2"/>`));
test("a clip by a use", () => picture(doc(6, 6, `<defs><rect id="r" x="2" y="2" width="2" height="2"/></defs><clipPath id="c"><use href="#r" x="1"/></clipPath><rect width="6" height="6" fill="red" clip-path="url(#c)"/>`), 6, 6));
test("a clip that is moved", clipped(`<rect width="2" height="2" transform="translate(2 2)"/>`, `transform="translate(1)"`));
test("a clip of a group", clipped(`<rect x="2" y="0" width="2" height="6"/>`, ``, `<g clip-path="url(#c)"><rect width="6" height="3" fill="red"/><rect y="3" width="6" height="3" fill="blue"/></g>`));
["fill-box", "stroke-box", "view-box", "border-box", "inset(1px)", "circle(1px)", "circle(1px at 1px 1px)", "ellipse(2px 1px)", "polygon(0 0, 4px 0, 0 4px)", "inset(1px) fill-box", "inset(1px) view-box"].forEach((text) =>
  test(`clip-path: ${text}`, () => picture(doc(6, 6, `<rect x="1" y="1" width="4" height="4" fill="red" stroke="blue" stroke-width="2" style="clip-path: ${text}"/>`), 6, 6)));
test("clip", () => picture(doc(6, 6, `<svg width="6" height="6" style="clip: rect(1px, 4px, auto, 2px); overflow: hidden"><rect width="6" height="6" fill="red"/></svg>`), 6, 6));

test("a mask by its luminance", masked(`<rect width="6" height="3" fill="white"/><rect y="3" width="6" height="1" fill="#0f0"/><rect y="4" width="6" height="1" fill="#fff8"/>`));
test("a mask by its alpha", masked(`<rect width="6" height="3" fill="black"/><rect y="3" width="6" height="2" fill="#0008"/>`, `style="mask-type: alpha"`));
test("a mask by its alpha, as the element says", masked(`<rect width="6" height="3" fill="#0008"/>`, ``, `<rect x="1" y="1" width="4" height="4" fill="red" style="mask-image: url(#m); mask-mode: alpha"/>`));
test("a mask in parts of the box", masked(`<rect width=".5" height=".5" fill="white"/>`, `maskContentUnits="objectBoundingBox"`));
test("a mask with a region", masked(`<rect width="6" height="6" fill="white"/>`, `x="0" y="0" width=".5" height="1"`));
test("a mask with a region on the canvas", masked(`<rect width="6" height="6" fill="white"/>`, `maskUnits="userSpaceOnUse" x="2" y="2" width="2" height="2"`));
test("a mask in linear light", masked(`<rect width="6" height="6" fill="#888"/>`, `color-interpolation="linearRGB"`));
test("a mask by nothing", masked(``));
test("a mask that isn't there", masked(``, ``, `<rect width="4" height="4" fill="red" mask="url(#nothing)"/>`));
test("a mask that is masked", () => picture(doc(4, 4, `<mask id="n"><rect width="2" height="4" fill="white"/></mask><mask id="m"><rect width="4" height="2" fill="white" mask="url(#n)"/></mask><rect width="4" height="4" fill="red" mask="url(#m)"/>`), 4, 4));
test("a mask and a clip", () => picture(doc(4, 4, `<clipPath id="c"><rect width="3" height="4"/></clipPath><mask id="m"><rect width="4" height="2" fill="white"/></mask><rect width="4" height="4" fill="red" mask="url(#m)" clip-path="url(#c)"/>`), 4, 4));
test("a mask of a group with opacity", masked(`<rect width="6" height="6" fill="white"/>`, ``, `<g opacity=".5" mask="url(#m)"><rect width="4" height="4" fill="red"/></g>`));

test("SVGClipPathElement", () => { const one = doc(4, 4, `<clipPath id="c" clipPathUnits="objectBoundingBox" transform="scale(2)"/>`).find("clipPath"); return [one.clipPathUnits.baseVal, one.clipPathUnits.animVal, one.transform.baseVal.numberOfItems, one.transform.baseVal.getItem(0).type].join(" "); });
test("SVGMaskElement", () => { const one = doc(4, 4, `<mask id="m" y="3"/>`).find("mask"); return [one.maskUnits.baseVal, one.maskContentUnits.baseVal, one.x.baseVal.valueAsString, one.y.baseVal.valueAsString, one.width.baseVal.valueAsString, one.height.baseVal.valueAsString].join(" "); });
internal("the clip of a layer", () => [[["border-box"], "border-box"], [["padding-box", "content-box"], "padding-box"], [[], "border-box"]].map(([boxes, origin]) => ask("TheBoxesOfAMaskLayer", boxes, false) + ask("TheClipOfAMaskLayer", boxes, origin)).join(" "));
for (const [name, value] of [["a circle", "circle(2px at 2px 2px)"], ["an inset", "inset(1px)"], ["a polygon", "polygon(0 0, 100% 0, 0 100%)"]])
  test(`a clipPath that is clipped by ${name}`, () => picture(doc(6, 6, `<clipPath id="c" style="clip-path: ${value}"><rect width="6" height="6"/></clipPath><rect x="1" y="1" width="4" height="4" fill="red" clip-path="url(#c)"/>`), 6, 6));
