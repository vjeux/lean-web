// How two layers become one: every operator and every mode, for colors with and without alpha, on a canvas and in a document.
const operators = ["source-over", "source-in", "source-out", "source-atop", "destination-over", "destination-in", "destination-out", "destination-atop", "lighter", "copy", "xor", "clear", "plus-lighter"];
const modes = ["normal", "multiply", "screen", "overlay", "darken", "lighten", "color-dodge", "color-burn", "hard-light", "soft-light", "difference", "exclusion", "hue", "saturation", "color", "luminosity"];
const pairs = [["#f80", "#08f"], ["#30f", "#fff"], ["#000", "#4c8"], ["#fff", "#000"], ["#888", "#844"]];
const over = (word, below, above) => {
  const context = new OffscreenCanvas(1, 1).getContext("2d");
  context.fillStyle = below; context.fillRect(0, 0, 1, 1);
  context.globalCompositeOperation = word; context.fillStyle = above; context.fillRect(0, 0, 1, 1);
  return [...context.getImageData(0, 0, 1, 1).data].join(",");
};
operators.forEach((word) => test(word, () => [["#f80", "#08f"], ["#f808", "#08f8"], ["#0000", "#08f8"], ["#f808", "#0000"]].map(([a, b]) => over(word, a, b)).join(" ")));
modes.slice(1).forEach((word) => test(word, () => [...pairs, ["#f808", "#08f8"], ["#0000", "#08f8"]].map(([a, b]) => over(word, a, b)).join(" ")));

const group = (markup) => () => picture(svg(`<svg xmlns="http://www.w3.org/2000/svg" width="3" height="1">${markup}</svg>`), 3, 1);
const [low, high] = [`<rect width="2" height="1" fill="#f80"/>`, `<rect x="1" width="2" height="1" fill="#08f" style="mix-blend-mode: multiply"/>`];
test("a blend on the page", group(low + high));
test("a blend in a group", group(`${low}<g>${high}</g>`));
test("a blend in an isolated group", group(`${low}<g style="isolation: isolate">${high}</g>`));
test("a blend in a group with opacity", group(`${low}<g opacity=".5">${high}</g>`));
test("a group that blends", group(`${low}<g style="mix-blend-mode: difference"><rect x="1" width="1" height="1" fill="#08f"/><rect x="2" width="1" height="1" fill="#08f"/></g>`));
test("a transform in a group", group(`${low}<g transform="translate(1)" style="transform-style: flat"><rect width="1" height="1" fill="#08f" style="mix-blend-mode: screen"/></g>`));
internal("the names", () => [...operators, ...modes, "color-", "auto"].map((word) => ask("IsABlendMode", word) + ask("IsABlendModeOrACompositeMode", word)).join(" "));
internal("the modes of backgrounds", () => ["background-blend-mode", "mix-blend-mode"].map((name) => ask("TheValueAfterTheBackgroundShorthand", name, "multiply")).join(" "));
internal("without a group", () => ask("TheInitialBackdropOfAnIsolatedGroup") + ask("TheInitialBackdrop", true, [1, 0, 0, 1]) + ask("TheInitialBackdrop", false, [1, 0, 0, 1]));
