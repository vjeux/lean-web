// What colors are computed to and written as, how they are mixed, and what a page's own colors are. `color(text)` is what an element with that `color` answers, or "" when the text is no color.
const same = (list) => () => list.map((text) => color(text)).join(" | ");

test("words", same(["red", "Transparent", "REBECCAPURPLE", "currentcolor", "nothing", ""]));
test("digits", same(["#abc", "#abcd", "#A1b2C3", "#a1b2c380", "#ab", "#ggg", "#0000"]));
test("rgb with commas", same(["rgb(1, 2, 3)", "rgba(1, 2, 3, .5)", "rgb(10%, 20%, 30%, 40%)", "rgb(300, -5, 1.5)", "rgb(1, 2%, 3)", "rgb(1, none, 3)", "rgb(1, 2)"]));
test("rgb with spaces", same(["rgb(1 2 3)", "rgb(1 2 3 / 50%)", "rgb(none 2 3)", "rgb(1 2% 3)", "rgb(1.5 2.5 3.5 / 0.999)", "rgb(1 2 3 / none)", "rgb(1 2 3 4)"]));
test("hsl", same(["hsl(120, 100%, 25%)", "hsl(120deg 100% 25%)", "hsl(.5turn 50 50 / 25%)", "hsl(none 50% 50%)", "hsl(400grad, 100%, 50%)", "hsl(3.14159rad 200% 50%)", "hsla(-60, 100%, 50%, 1)", "hsl(120, 100, 25)"]));
test("hwb", same(["hwb(90 10% 20%)", "hwb(90 60% 60%)", "hwb(90 10 20 / .5)", "hwb(none 0% 0%)", "hwb(90, 10%, 20%)"]));
test("lab", same(["lab(50 20 -30)", "lab(50% 50% -50%)", "lab(150 0 0)", "lab(-5 10 10)", "lab(none 1 1 / none)", "lab(0 20 20)", "lab(100 20 20)"]));
test("lch", same(["lch(50 30 120)", "lch(50% 50% 1turn)", "lch(50 -5 120)", "lch(50 0 120)", "lch(100 30 120)"]));
test("oklab", same(["oklab(.5 .1 -.1)", "oklab(50% 50% -50%)", "oklab(2 0 0)", "oklab(.123456789 .000123456789 -.0000001)"]));
test("oklch", same(["oklch(.5 .1 40)", "oklch(50% 50% 400)", "oklch(.5 none none)"]));
test("color()", same(["color(srgb 1 .5 0)", "color(srgb-linear 1 50% 0 / .5)", "color(display-p3 1 2 -1)", "color(a98-rgb .1 .2 .3)", "color(prophoto-rgb .1 .2 .3)", "color(rec2020 .1 .2 .3)", "color(xyz .1 .2 .3)",
  "color(xyz-d50 .1 .2 .3)", "color(xyz-d65 none .2 .3)", "color(srgb 1 1)", "color(nothing 1 1 1)", "color(srgb 1 1 1 1)"]));

const mixes = [
  ["in srgb", "red", "blue"], ["in srgb", "red 25%", "blue"], ["in srgb", "rgb(255 0 0 / .5)", "blue"], ["in srgb", "transparent", "blue"], ["in srgb", "red 10%", "blue 20%"],
  ["in srgb-linear", "red", "blue"], ["in lab", "red", "blue"], ["in lch", "red", "blue"], ["in oklab", "red", "blue"], ["in oklch", "red", "blue"], ["in oklch longer hue", "red", "blue"],
  ["in oklch increasing hue", "red", "blue"], ["in oklch decreasing hue", "red", "blue"], ["in hsl", "red", "lime"], ["in hsl longer hue", "red", "lime"], ["in hwb", "red", "lime"],
  ["in hwb decreasing hue", "red", "lime"], ["in xyz", "red", "blue"], ["in xyz-d50", "red", "blue"], ["in display-p3", "red", "blue"], ["in a98-rgb", "red", "blue"], ["in rec2020", "red", "blue"],
  ["in prophoto-rgb", "red", "blue"], ["in oklch", "oklch(.5 0 40)", "oklch(.7 .1 200)"], ["in oklab", "rgb(none none none / 50%)", "oklab(.5 .1 .1)"], ["in oklch", "gray", "red"],
  ["in lch", "lab(50 none none)", "lch(60 20 30)"], ["in hsl", "color(srgb none 1 0)", "red"], ["in oklab", "oklab(none .1 .1)", "oklab(.5 none .2)"], ["in hsl", "white", "red"], ["in hwb", "black", "red"]];
mixes.forEach(([how, first, second]) => test(`${first} and ${second} ${how}`, () => mixed(how, first, second)));

test("on a canvas", () => {
  const context = new OffscreenCanvas(1, 1).getContext("2d");
  return ["red", "#abc8", "hsl(120 100% 25%)", "rgb(1 2 3 / .5)", "lab(50 20 -30)", "color(srgb 1 .5 0)", "color(display-p3 1 0 0 / .5)", "nothing", "currentcolor"].map((text) => { context.fillStyle = "#010203"; context.fillStyle = text; return context.fillStyle; }).join(" | ");
});

internal("from one space to another", () => {
  const spaces = ["srgb", "srgb-linear", "display-p3", "display-p3-linear", "a98-rgb", "prophoto-rgb", "rec2020", "xyz-d50", "xyz-d65", "lab", "lch", "oklab", "oklch", "hsl", "hwb"];
  const inside = { srgb: [.2, .4, .6], hsl: [210, 50, 40], hwb: [210, 20, 40], lab: [50, 10, -20], lch: [50, 20, 100], oklab: [.5, .05, -.1], oklch: [.5, .1, 100] };
  return spaces.flatMap((from) => spaces.filter((to) => to !== from).map((to) => `${from} ${to} ` + ask("ConvertComponents", inside[from] ?? [.2, .4, .6], from, to))).join("\n");
});
internal("a display and a bitmap of bytes", () => ask("ConvertComponents", [1.5, .5, -1], "srgb-linear", "srgb") + ask("ClippedToTheGamut", [1.5, .5, -1]) + ask("IsAPhysicalOutputSpace", "~a display~") + ask("HasTheWhiteOfD50", "lab"));
internal("the same or not", () => {
  const c = (space, components, alpha = 1) => ({ $: "color", space, components, alpha, form: space === "srgb" ? "rgb" : space });
  const pairs = [[c("srgb", [1, 0, 0]), c("srgb", [1, 0, 0])], [c("srgb", [1, 0, 0]), c("srgb", [1, 0, 0], .5)], [c("srgb", [0, 0, 0]), c("oklab", [0, 0, 0])], [c("oklch", [.5, 0, 40]), c("oklch", [.5, 0, 80])],
    [c("oklch", [.5, 0, "~none~"]), c("lch", [50, 0, 40])], [c("srgb", ["~none~", 0, 0]), c("srgb", [0, 0, 0])]];
  return pairs.map(([a, b]) => ask("DoColorsStayTheSame", a, b, "~no element~")).join(" ");
});
internal("the relative luminance, and the color that contrasts", () => [[1, 1, 1], [0, 0, 0], [.5, .5, .5], [.2, .2, .2]].map((components) => {
  const one = { $: "color", space: "srgb", components, alpha: 1, form: "rgb" };
  return ask("TheRelativeLuminanceOf", one) + ask("TheContrastingColorTo", one);
}).join(" "));
internal("system colors", () => ["accentcolor", "accentcolortext", "activetext", "buttonborder", "buttonface", "buttontext", "canvas", "canvastext", "field", "fieldtext", "graytext", "highlight", "highlighttext", "linktext", "mark",
  "marktext", "selecteditem", "selecteditemtext", "visitedtext"].map((name) => ask("SerializeAColor", { name }) + ["~light~", "~dark~"].map((scheme) => ask("TheCurrentSystemColor", name, scheme)).join("")).join("\n"));
internal("a deprecated system color", () => ["activeborder", "buttonhighlight", "infobackground", "windowtext", "red"].map((name) => ask("TheSystemColorFor", name)).join(" "));
internal("without quirks and with them", () => [["color", "ident", "abc"], ["background-color", "ident", "00ff00"], ["border-color", "number", 123456], ["color", "dimension", 0]].map(([property, type, value]) =>
  ask("TakesAQuirkyColor", property) + ask("TheQuirkyColorOf", { type: `${type}-token`, value, unit: "ff", "type flag": "integer" })).join(" "));
internal("the space of an image", () => [{ width: 10, height: 10 }, { width: 720, height: 480, "is a video": true }, { width: 720, height: 576, "is a video": true }, { width: 1920, height: 1080, "is a video": true },
  { width: 3840, height: 2160, "is a video": true }].map((image) => ask("TheSpaceOfAnImage", image)).join(" "));
internal("opacity", () => [.5, 2, -1, { percentage: 25 }].map((value) => ask("TheOpacityFor", value) + ask("TheComputedOpacityFor", value) + ask("SerializeADeclaredOpacity", value)).join(" "));
internal("for HTML", () => [[1, 0, .5], [0, 0, 0]].map((components) => ask("SerializeAColorForHTML", { $: "color", space: "srgb", components, alpha: 1, form: "rgb" })).join(" ")
  + ask("SerializeAColorForHTML", { $: "color", space: "srgb", components: [1, 0, 0], alpha: .5, form: "rgb" }) + ask("SerializeAColorForHTML", { $: "color", space: "oklab", components: [.5, 0, 0], alpha: 1, form: "oklab" }));
internal("as it was written", () => ["~currentcolor~", { name: "canvas" }, { $: "color", space: "hsl", components: [120, "~none~", 50], alpha: .5, form: "hsl" }].map((value) => ask("SerializeADeclaredColor", value)).join(" "));
