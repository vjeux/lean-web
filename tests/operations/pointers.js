// What a pointer is over, what can have the focus, and what lies in a rectangle. `hit(root, x, y)` is the name of the element at a point of the picture, and `focusable(element)` says whether it can be focused.
const doc = (markup) => svg(`<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" width="12" height="12">${markup}</svg>`);
const at = (markup, ...points) => () => { const root = doc(markup); return points.map(([x, y]) => hit(root, x, y)).join(" "); };
const all = [[1.5, 1.5], [3.5, 3.5], [5.5, 5.5], [8.5, 1.5]];
test("shapes over each other", at(`<rect id="a" width="6" height="6"/><rect id="b" x="3" y="3" width="6" height="6"/>`, ...all));
test("a group", at(`<g id="g"><rect id="a" width="6" height="6"/></g>`, ...all));
test("a use", at(`<defs><rect id="a" width="3" height="3"/></defs><use id="u" href="#a" x="1" y="1"/>`, ...all));
for (const value of ["auto", "none", "visiblePainted", "visibleFill", "visibleStroke", "visible", "painted", "fill", "stroke", "all", "bounding-box"])
  for (const [name, more] of [["filled", `fill="red" stroke="none"`], ["not filled", `fill="none" stroke="red"`], ["hidden", `fill="red" stroke="red" visibility="hidden"`]])
    test(`pointer-events: ${value}, ${name}`, at(`<rect id="a" x="2" y="2" width="6" height="6" stroke-width="2" ${more} style="pointer-events: ${value}"/>`, [1.5, 1.5], [5.5, 5.5], [2.5, 2.5], [9.5, 9.5]));
test("a clip", at(`<clipPath id="c"><rect width="3" height="3"/></clipPath><rect id="a" width="6" height="6" clip-path="url(#c)"/>`, ...all));
test("a mask", at(`<mask id="c"><rect width="3" height="3" fill="white"/></mask><rect id="a" width="6" height="6" mask="url(#c)"/>`, ...all));
test("a clip on a group", at(`<clipPath id="c"><rect width="3" height="3"/></clipPath><g clip-path="url(#c)"><rect id="a" width="6" height="6"/></g>`, ...all));
test("without opacity", at(`<rect id="a" width="6" height="6" opacity="0"/>`, ...all));
test("not displayed", at(`<rect id="b" width="6" height="6"/><rect id="a" width="6" height="6" display="none"/>`, ...all));
test("a marker", at(`<marker id="m" markerWidth="4" markerHeight="4" markerUnits="userSpaceOnUse"><rect id="r" width="4" height="4"/></marker><path id="a" d="M1 1H3" stroke="red" marker-start="url(#m)"/>`, [1.5, 1.2], [3.5, 3.5]));
test("a turned rect", at(`<rect id="a" width="4" height="4" transform="translate(6 1) rotate(45)"/>`, [1.5, 1.5], [3.4, 3.4], [3.7, 3.7], [5.5, 5.5], [8.5, 1.5], [6, 4]));
test("evenodd", at(`<path id="a" d="M0 0H9V9H0zM3 3H6V6H3z" fill-rule="evenodd"/>`, ...all, [4.5, 4.5]));
test("an image", at(`<image id="a" x="1" y="1" width="4" height="4"/>`, ...all));
test("a foreignObject", at(`<foreignObject id="a" x="1" y="1" width="4" height="4"/>`, ...all));
test("an inner svg", at(`<svg id="s" width="3" height="3"><rect id="a" width="6" height="6"/></svg>`, ...all));

for (const [name, markup] of [["a rect", `<rect id="a" width="2" height="2"/>`], ["with tabindex 0", `<rect id="a" tabindex="0" width="2" height="2"/>`], ["with tabindex -1", `<rect id="a" tabindex="-1" width="2" height="2"/>`], ["with a wrong tabindex", `<rect id="a" tabindex="b" width="2" height="2"/>`],
  ["a link", `<a id="a" href="#b"><rect width="2" height="2"/></a>`], ["a link without href", `<a id="a"><rect width="2" height="2"/></a>`], ["a link by xlink:href", `<a id="a" xlink:href="#b"><rect width="2" height="2"/></a>`], ["not displayed", `<rect id="a" display="none" tabindex="0" width="2" height="2"/>`],
  ["in defs", `<defs><rect id="a" tabindex="0" width="2" height="2"/></defs>`], ["hidden", `<rect id="a" visibility="hidden" tabindex="0" width="2" height="2"/>`], ["a group", `<g id="a" tabindex="0"><rect width="2" height="2"/></g>`]])
  test(`focus on ${name}`, () => String(focusable(doc(markup).getElementById("a"))));

const rect = (root, x, y, width, height) => { const r = root.createSVGRect(); r.x = x; r.y = y; r.width = width; r.height = height; return r; };
const names = (list) => { const all = []; for (let i = 0; i < list.length; i++) all.push(list[i].getAttribute("id")); return all.join(","); };
const scene = `<rect id="a" x="1" y="1" width="3" height="3"/><g id="g"><circle id="b" cx="7" cy="7" r="2"/></g><path id="c" d="M1 9H4" stroke="red"/><rect id="d" x="9" y="1" width="2" height="2" display="none"/><use id="u" href="#a" x="6"/>`;
for (const box of [[0, 0, 5, 5], [2, 2, 1, 1], [0, 0, 12, 12], [6, 6, 1, 1], [0, 8.8, 5, 1], [20, 20, 1, 1], [1, 1, 3, 3]]) {
  test(`what a rectangle ${box} meets`, () => { const root = doc(scene); return names(root.getIntersectionList(rect(root, ...box), null)); });
  test(`what a rectangle ${box} has inside`, () => { const root = doc(scene); return names(root.getEnclosureList(rect(root, ...box), null)); });
  test(`what a rectangle ${box} meets in a group`, () => { const root = doc(scene); return names(root.getIntersectionList(rect(root, ...box), root.find("g"))); });
  test(`whether a rectangle ${box} meets or has one inside`, () => { const root = doc(scene); return ["rect", "g", "circle", "path", "use"].map((name) => `${root.checkIntersection(root.find(name), rect(root, ...box))} ${root.checkEnclosure(root.find(name), rect(root, ...box))}`).join(", "); });
}
