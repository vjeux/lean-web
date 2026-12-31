// Filters: every primitive, the regions, the functions, and what a filter takes as its input.
const doc = (width, height, markup) => svg(`<svg xmlns="http://www.w3.org/2000/svg" width="${width}" height="${height}">${markup}</svg>`);
const filtered = (filter, attributes = `filterUnits="userSpaceOnUse" x="0" y="0" width="6" height="6"`, shape = `<rect x="1" y="1" width="3" height="3" fill="#80c040" filter="url(#f)"/>`) =>
  () => picture(doc(6, 6, `<filter id="f" color-interpolation-filters="sRGB" ${attributes}>${filter}</filter>${shape}`), 6, 6);

test("feOffset", filtered(`<feOffset dx="1" dy="2"/>`));
test("feOffset by a half", filtered(`<feOffset dx="1.5"/>`));
test("feFlood", filtered(`<feFlood flood-color="#123456" flood-opacity=".5"/>`));
test("feFlood in a part", filtered(`<feFlood x="1" y="2" width="3" height="2" flood-color="lime"/>`));
["normal", "multiply", "screen", "darken", "lighten", "luminosity"].forEach((mode) => test(`feBlend ${mode}`, filtered(`<feFlood flood-color="#204080" flood-opacity=".5"/><feBlend in="SourceGraphic" mode="${mode}"/>`)));
["over", "in", "out", "atop", "xor", "lighter"].forEach((operator) => test(`feComposite ${operator}`, filtered(`<feFlood x="2" y="0" width="4" height="4" flood-color="#204080"/><feComposite in="SourceGraphic" operator="${operator}"/>`)));
test("feComposite arithmetic", filtered(`<feFlood flood-color="#204080"/><feComposite in="SourceGraphic" operator="arithmetic" k1=".5" k2=".25" k3=".5" k4=".1"/>`));
["matrix", "saturate", "hueRotate", "luminanceToAlpha"].forEach((type) => test(`feColorMatrix ${type} without values`, filtered(`<feColorMatrix type="${type}"/>`)));
test("feColorMatrix matrix", filtered(`<feColorMatrix values="0 1 0 0 0  1 0 0 0 0  0 0 .5 0 .2  0 0 0 .5 0"/>`));
test("feColorMatrix saturate", filtered(`<feColorMatrix type="saturate" values=".25"/>`));
test("feColorMatrix hueRotate", filtered(`<feColorMatrix type="hueRotate" values="90"/>`));
test("feColorMatrix with too few values", filtered(`<feColorMatrix values="1 2 3"/>`));
const transfer = (functions) => filtered(`<feComponentTransfer>${functions}</feComponentTransfer>`);
test("feComponentTransfer table", transfer(`<feFuncR type="table" tableValues="0 1 .5"/><feFuncG type="table" tableValues="1 0"/><feFuncB type="table"/>`));
test("feComponentTransfer discrete", transfer(`<feFuncR type="discrete" tableValues="0 1 .5"/><feFuncA type="discrete" tableValues="0 .5"/>`));
test("feComponentTransfer linear", transfer(`<feFuncR type="linear" slope=".5" intercept=".25"/><feFuncG type="linear" slope="2"/>`));
test("feComponentTransfer gamma", transfer(`<feFuncR type="gamma" amplitude="2" exponent="2" offset=".1"/><feFuncG type="gamma" exponent="0"/>`));
test("feComponentTransfer identity", transfer(`<feFuncR type="identity"/><feFuncR type="linear" slope="0"/>`));
test("feConvolveMatrix", filtered(`<feConvolveMatrix order="3" kernelMatrix="1 1 1 1 1 1 1 1 1"/>`));
test("feConvolveMatrix with alpha kept", filtered(`<feConvolveMatrix order="3 1" kernelMatrix="1 0 -1" bias=".5" preserveAlpha="true"/>`));
["duplicate", "wrap", "none"].forEach((mode) => test(`feConvolveMatrix ${mode}`, filtered(`<feOffset dx="-1" dy="-1"/><feConvolveMatrix order="2" targetX="0" targetY="1" divisor="2" edgeMode="${mode}" kernelMatrix="1 0 0 1"/>`)));
test("feConvolveMatrix of another length", filtered(`<feConvolveMatrix order="3" kernelMatrix="1 2"/>`));
test("feConvolveMatrix with units", filtered(`<feConvolveMatrix order="3 1" kernelMatrix="1 0 0" kernelUnitLength="2"/>`));
test("feGaussianBlur", filtered(`<feGaussianBlur stdDeviation="1"/>`));
test("feGaussianBlur of one direction", filtered(`<feGaussianBlur stdDeviation="1 0"/>`));
test("feGaussianBlur of nothing", filtered(`<feGaussianBlur stdDeviation="0"/>`));
test("feGaussianBlur below nothing", filtered(`<feGaussianBlur stdDeviation="-1"/>`));
["duplicate", "wrap"].forEach((mode) => test(`feGaussianBlur ${mode}`, filtered(`<feGaussianBlur stdDeviation="2" edgeMode="${mode}"/>`)));
test("feMorphology erode", filtered(`<feMorphology radius="1"/>`));
test("feMorphology dilate", filtered(`<feMorphology operator="dilate" radius="1 0"/>`));
test("feMorphology of nothing", filtered(`<feMorphology operator="dilate" radius="0"/>`));
test("feMorphology of a flood", filtered(`<feFlood flood-color="lime"/><feMorphology radius="1"/>`));
test("feMerge", filtered(`<feFlood flood-color="#204080" flood-opacity=".5" result="a"/><feMerge><feMergeNode in="SourceGraphic"/><feMergeNode in="a"/><feMergeNode in="SourceAlpha"/></feMerge>`));
test("feMerge of nothing", filtered(`<feMerge/>`));
test("feTile", filtered(`<feOffset x="1" y="1" width="2" height="1"/><feTile/>`));
test("feDropShadow", filtered(`<feDropShadow dx="1" dy="1" stdDeviation="0" flood-color="red"/>`));
test("feDisplacementMap", filtered(`<feFlood flood-color="#ff0000"/><feDisplacementMap in="SourceGraphic" in2="" scale="2" xChannelSelector="R" yChannelSelector="G"/>`));
test("feTurbulence", filtered(`<feTurbulence baseFrequency=".2" numOctaves="2" seed="3"/>`));
test("feTurbulence fractalNoise", filtered(`<feTurbulence type="fractalNoise" baseFrequency=".1 .3" stitchTiles="stitch"/>`));
["feDistantLight azimuth='45' elevation='30'", "fePointLight x='3' y='3' z='4'", "feSpotLight x='3' y='3' z='4' pointsAtX='3' pointsAtY='3' limitingConeAngle='40' specularExponent='2'"].forEach((light) => {
  test(`feDiffuseLighting ${light}`, filtered(`<feDiffuseLighting surfaceScale="2" lighting-color="#fc8"><${light}/></feDiffuseLighting>`));
  test(`feSpecularLighting ${light}`, filtered(`<feSpecularLighting surfaceScale="2" specularConstant=".5" specularExponent="3" lighting-color="#fc8"><${light}/></feSpecularLighting>`));
});
test("feDiffuseLighting with units", filtered(`<feDiffuseLighting kernelUnitLength="2"><feDistantLight azimuth="45" elevation="30"/></feDiffuseLighting>`));
test("feDiffuseLighting without a light", filtered(`<feDiffuseLighting/>`));
test("inputs", filtered(`<feOffset in="SourceAlpha" dx="1" result="a"/><feBlend in="SourceGraphic" in2="a"/>`));
test("an input that is not there", filtered(`<feFlood flood-color="red"/><feOffset in="nothing"/>`));
test("the paint of the fill", filtered(`<feOffset in="FillPaint"/>`));
test("the paint of the stroke", filtered(`<feOffset in="StrokePaint"/>`));
test("the picture behind", filtered(`<feOffset in="BackgroundImage"/>`));
test("no primitive", filtered(``));
test("a primitive without a width", filtered(`<feFlood width="0" flood-color="red"/><feMerge><feMergeNode/></feMerge>`));
test("linear light", () => picture(doc(4, 4, `<filter id="f" x="0" y="0" width="1" height="1"><feColorMatrix values=".5 0 0 0 0 0 .5 0 0 0 0 0 .5 0 0 0 0 0 1 0"/></filter><rect width="4" height="4" fill="#80c040" filter="url(#f)"/>`), 2, 1));
test("a region by the box", filtered(`<feFlood flood-color="blue"/>`, ``));
test("a region in parts of the box", filtered(`<feFlood flood-color="blue"/>`, `x="0" y="0" width=".5" height="100%"`));
test("a region without a width", filtered(`<feFlood flood-color="blue"/>`, `width="0"`));
test("primitives in parts of the box", filtered(`<feFlood x=".5" y="0" width=".5" height=".5" flood-color="blue"/>`, `primitiveUnits="objectBoundingBox"`));
test("an element that is moved and magnified", () => picture(doc(8, 6, `<filter id="f" x="0" y="0" width="1" height="1" color-interpolation-filters="sRGB"><feOffset dx="1"/></filter><g transform="translate(1 1) scale(2)"><rect width="3" height="2" fill="red" filter="url(#f)"/></g>`), 8, 6));
["blur(1px)", "brightness(50%)", "brightness(2)", "contrast(.5)", "contrast(0)", "grayscale(1)", "grayscale()", "hue-rotate(90deg)", "invert(75%)", "opacity(.5)", "saturate(0)", "saturate(2)", "sepia(1)", "drop-shadow(1px 1px red)",
  "drop-shadow(rgb(0 0 255 / .5) 1px 0)", "invert(1) opacity(.5)", "none", "url(#nothing)", "invert(1) url(#g)"].forEach((text) =>
  test(`filter: ${text}`, () => picture(doc(6, 6, `<filter id="g" color-interpolation-filters="sRGB"><feOffset dx="1"/></filter><rect x="1" y="1" width="3" height="3" fill="#80c040" style="filter: ${text}"/>`), 6, 6)));
test("two filters", () => picture(doc(6, 6, `<filter id="a" x="0" y="0" width="2" height="1" color-interpolation-filters="sRGB"><feOffset dx="2"/></filter><filter id="b" x="0" y="0" width="2" height="1" color-interpolation-filters="sRGB"><feOffset dy="0"/></filter>
  <rect x="1" y="1" width="2" height="2" fill="red" style="filter: url(#a) url(#b)"/>`), 6, 6));

const reads = (tag, names, attributes = "") => () => { const one = doc(4, 4, `<filter id="f"><${tag} ${attributes}/></filter>`).find(tag); return names.split(" ").map((name) => {
  const v = one[name]; const b = v.baseVal; return `${name}=${typeof b === "object" ? (b.value ?? b.length ?? b) : b}/${typeof v.animVal === "object" ? "o" : v.animVal}`; }).join(" "); };
test("SVGFilterElement", () => { const one = doc(4, 4, `<filter id="f" primitiveUnits="objectBoundingBox"/>`).find("filter"); return [one.filterUnits.baseVal, one.primitiveUnits.baseVal, one.x.baseVal.valueAsString, one.y.baseVal.valueAsString, one.width.baseVal.valueAsString, one.height.baseVal.valueAsString, one.href?.baseVal].join(" "); });
test("SVGFEBlendElement", reads("feBlend", "in1 in2 mode result", `mode="screen" in="a" in2="b" result="r"`));
test("SVGFEColorMatrixElement", reads("feColorMatrix", "in1 type values", `type="saturate" values=".5"`));
test("SVGFEComponentTransferElement", reads("feComponentTransfer", "in1"));
["feFuncR", "feFuncG", "feFuncB", "feFuncA"].forEach((tag) => test(tag, () => { const one = doc(4, 4, `<filter id="f"><feComponentTransfer><${tag} type="gamma" slope="2" tableValues="1 2"/></feComponentTransfer></filter>`).find(tag);
  return [one.type.baseVal, one.slope.baseVal, one.intercept.baseVal, one.amplitude.baseVal, one.exponent.baseVal, one.offset.baseVal, one.tableValues.baseVal.length].join(" "); }));
test("SVGFECompositeElement", reads("feComposite", "in1 in2 operator k1 k2 k3 k4", `operator="arithmetic" k1="1" k4=".5"`));
test("SVGFEConvolveMatrixElement", reads("feConvolveMatrix", "in1 orderX orderY kernelMatrix divisor bias targetX targetY edgeMode kernelUnitLengthX kernelUnitLengthY preserveAlpha", `order="3 2" kernelMatrix="1 2" preserveAlpha="true" kernelUnitLength="2"`));
test("SVGFEDiffuseLightingElement", reads("feDiffuseLighting", "in1 surfaceScale diffuseConstant kernelUnitLengthX kernelUnitLengthY"));
test("SVGFESpecularLightingElement", reads("feSpecularLighting", "in1 surfaceScale specularConstant specularExponent kernelUnitLengthX kernelUnitLengthY", `kernelUnitLength="1 2"`));
test("SVGFEDisplacementMapElement", reads("feDisplacementMap", "in1 in2 scale xChannelSelector yChannelSelector", `xChannelSelector="B"`));
test("SVGFEDropShadowElement", reads("feDropShadow", "in1 dx dy stdDeviationX stdDeviationY", `stdDeviation="1 2"`));
test("SVGFEDropShadowElement.setStdDeviation", () => { const one = doc(4, 4, `<filter id="f"><feDropShadow/></filter>`).find("feDropShadow"); one.setStdDeviation(3, 4); return one.getAttribute("stdDeviation"); });
test("SVGFEFloodElement", reads("feFlood", "result x y width height", `x="1" result="z"`));
test("SVGFEGaussianBlurElement", reads("feGaussianBlur", "in1 stdDeviationX stdDeviationY edgeMode", `stdDeviation="2" edgeMode="wrap"`));
test("SVGFEGaussianBlurElement.setStdDeviation", () => { const one = doc(4, 4, `<filter id="f"><feGaussianBlur/></filter>`).find("feGaussianBlur"); one.setStdDeviation(1, 2); one.stdDeviationY.baseVal = 5; return one.getAttribute("stdDeviation"); });
test("SVGFEImageElement", reads("feImage", "preserveAspectRatio href", `href="a.png"`));
test("SVGFEMergeNodeElement", () => doc(4, 4, `<filter id="f"><feMerge><feMergeNode in="q"/></feMerge></filter>`).find("feMergeNode").in1.baseVal);
test("SVGFEMorphologyElement", reads("feMorphology", "in1 operator radiusX radiusY", `operator="dilate" radius="1 2"`));
test("SVGFEOffsetElement", reads("feOffset", "in1 dx dy", `dx="4"`));
test("SVGFETileElement", reads("feTile", "in1"));
test("SVGFETurbulenceElement", reads("feTurbulence", "baseFrequencyX baseFrequencyY numOctaves seed stitchTiles type", `baseFrequency=".5" type="fractalNoise"`));
test("light sources", () => ["feDistantLight azimuth='1' elevation='2'", "fePointLight x='1' y='2' z='3'", "feSpotLight x='1' pointsAtZ='4' specularExponent='5' limitingConeAngle='6'"].map((light) => {
  const one = doc(4, 4, `<filter id="f"><feDiffuseLighting><${light}/></feDiffuseLighting></filter>`).find(light.split(" ")[0]);
  return ["azimuth", "elevation", "x", "y", "z", "pointsAtX", "pointsAtY", "pointsAtZ", "specularExponent", "limitingConeAngle"].filter((name) => one[name] !== undefined).map((name) => `${name}=${one[name].baseVal}`).join(" "); }).join(" | "));

internal("between filters", () => {
  const f = (name, ...given) => ({ $: "filter function", name, arguments: given });
  const shadow = (color, x) => f("drop-shadow", { color: { $: "color", space: "srgb", components: color, alpha: 1, form: "rgb" }, "offset-x": { $: "dimension", value: x, unit: "px" }, "offset-y": { $: "dimension", value: 0, unit: "px" }, blur: { $: "dimension", value: 0, unit: "px" } });
  const px = (value) => ({ $: "dimension", value, unit: "px" });
  return [[[f("blur", px(2))], [f("blur", px(4))]], [[f("blur", px(2))], "~none~"], ["~none~", [f("brightness", 3)]], [[f("invert", 1)], [f("invert", 0), f("opacity", .5)]], [[f("invert", 1)], [f("opacity", .5)]], [[shadow([1, 0, 0], 2)], [shadow([0, 0, 1], 4)]],
    [[shadow([1, 0, 0], 2)], "~none~"], [[f("url", "#a")], [f("blur", px(1))]], [[f("hue-rotate", { $: "dimension", value: 90, unit: "deg" })], "~none~"]].map(([a, b]) => ask("InterpolateFilters", a, b, .5)).join("\n");
});
