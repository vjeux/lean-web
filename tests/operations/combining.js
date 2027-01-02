// Two values of `transform` together: what is between them, and one added or accumulated to another (CSS Transforms 1 §11 to §13, CSS Transforms 2 §13 to §15), as the elements of a matrix.
// Each function, with each number of its arguments, beside itself, beside `none`, and beside the others of its primitive.
const functions = {
  translate: ["translate(4px)", "translate(4px, 2px)", "translate(50%, 50%)", "translateX(4px)", "translateY(2px)", "translateZ(6px)", "translate3d(2px, 4px, 6px)", "translate(calc(50% + 1px))"],
  scale: ["scale(3)", "scale(3, 2)", "scaleX(3)", "scaleY(3)", "scaleZ(3)", "scale3d(2, 3, 4)", "scale(50%)", "scale(0)"],
  rotate: ["rotate(90deg)", "rotate(30deg)", "rotateZ(60deg)", "rotateX(90deg)", "rotateY(90deg)", "rotate3d(1, 1, 0, 90deg)", "rotate3d(2, 2, 0, 30deg)", "rotate3d(0, 0, 0, 90deg)", "rotate(0deg)"],
  skew: ["skew(20deg)", "skew(20deg, 30deg)"], skewX: ["skewX(45deg)", "skewX(10deg)"], skewY: ["skewY(45deg)"],
  perspective: ["perspective(4px)", "perspective(8px)", "perspective(none)"],
  matrix: ["matrix(2, 0, 0, 2, 1, 0)", "matrix(0, 1, -1, 0, 4, 0)", "matrix(-1, 0, 0, -1, 0, 0)", "matrix(-1, 0, 0, 1, 0, 0)", "matrix(1, 2, 3, 4, 5, 6)", "matrix(1, 0, 1, 1, 0, 2)", "matrix(1, 1, 1, 1, 0, 0)"],
  matrix3d: ["matrix3d(0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 2, 0, 3, 4, 5, 1)", "matrix3d(1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, -0.1, 0, 0, 0, 1)", "matrix3d(1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 2)"],
};
for (const values of Object.values(functions)) for (const [i, a] of values.entries()) {
  for (const b of [...values.slice(i + 1), "none"]) test(`between ${a} and ${b}`, () => combined("between", a, b));
  test(`between none and ${a}`, () => combined("between", "none", a));
  for (const b of values) test(`${b} accumulated to ${a}`, () => combined("accumulate", a, b));
  test(`${a} accumulated to none`, () => combined("accumulate", "none", a));
}
test("between none and none", () => combined("between", "none", "none"));
// Lists that go together for a part of their way, or not at all.
const lists = ["translate(4px) scale(3)", "translate(8px) rotate(90deg)", "translate(2px)", "rotate(30deg) scale(2)", "scale(2) rotate(60deg)", "translate3d(1px, 2px, 3px) scale3d(2, 2, 2)", "skewX(20deg) translate(4px)", "perspective(10px) rotateX(60deg)", "scale(0) translate(2px)", "translate(1px) translate(2px) scale(2)"];
for (const a of lists) for (const b of lists) {
  if (a !== b) test(`between the lists ${a} and ${b}`, () => combined("between", a, b));
  test(`the list ${b} accumulated to ${a}`, () => combined("accumulate", a, b));
}
for (const [a, b] of [["translate(4px)", "scale(2)"], ["scale(2)", "translate(4px)"], ["none", "scale(3)"], ["rotate(90deg)", "none"], ["matrix(2, 0, 0, 2, 1, 0)", "rotateX(60deg)"]]) test(`${b} added to ${a}`, () => combined("add", a, b));
// How far it is: the ends, a little beside them, and beyond.
const pairs = [["matrix(1, 0, 0, 1, 0, 0)", "matrix(-1, 0, 0, -1, 0, 0)"], ["matrix(1, 2, 3, 4, 5, 6)", "matrix(2, 0, 1, 1, 0, 0)"], ["matrix(-1, 0, 0, 1, 0, 0)", "matrix(1, 0, 0, -1, 0, 0)"], ["rotateX(90deg)", "rotateY(90deg)"], ["scale(1)", "scale(-1)"], ["matrix(0, 0, 0, 0, 0, 0)", "matrix(2, 0, 0, 2, 0, 0)"], ["translate(0px) scale(0)", "rotate(90deg)"]];
for (const [a, b] of pairs) for (const p of [0, 0.01, 0.25, 0.49, 0.75, 0.99, 1]) test(`${a} to ${b} at ${p}`, () => combined("between", a, b, p));
// `animate` and `set` of a transform (CSS Transforms 1 §8): each at some moments of its two seconds, on a rectangle with a transform of its own. A commit has these before our steps were asked for them.
const moving = (animation, moments, own = `transform="translate(1)"`) => () => {
  const root = svg(`<svg xmlns="http://www.w3.org/2000/svg" width="8" height="2"><rect width="2" height="2" ${own}>${animation}</rect></svg>`);
  root.pauseAnimations();
  return moments.map((t) => { root.setCurrentTime(t); const m = root.find("rect").getCTM(); return [m.a, m.b, m.c, m.d, m.e, m.f].map((n) => +n.toFixed(4) + 0).join(" "); }).join(" / ");
};
const animated = (attributes, moments, own) => moving(`<animate attributeName="transform" ${attributes} dur="2s"/>`, moments, own);
for (const [attributes, moments, own] of [[`from="translate(0)" to="translate(4)"`, [0, 1]], [`from="translate(0)" to="translate(4) scale(2)"`, [1]], [`from="translate(0) scale(1)" to="translate(4) scale(3)"`, [1]], [`values="rotate(0);rotate(90);rotate(0)"`, [0.5, 1, 1.5]], [`by="translate(4)"`, [0, 1]], [`by="scale(2)"`, [0, 1]], [`by="scale(2)"`, [0, 1], `transform="scale(3)"`], [`to="translate(5)"`, [0, 1]], [`to="translate(5)"`, [0, 1], ""], [`from="translate(1) scale(2)" by="translate(2) scale(3)"`, [0, 1]],
  [`additive="sum" from="translate(0)" to="translate(4)"`, [1]], [`additive="sum" from="scale(1)" to="scale(3)"`, [1], `transform="scale(2)"`], [`accumulate="sum" repeatCount="3" from="scale(1)" to="scale(3)"`, [1, 3, 5]], [`accumulate="sum" repeatCount="3" from="translate(0) scale(1)" to="translate(4) scale(2)"`, [1, 3]], [`accumulate="sum" repeatCount="3" from="rotate(0)" to="rotate(90)"`, [1, 3]], [`accumulate="sum" repeatCount="3" from="rotate(0 1 1)" to="rotate(90 1 1)"`, [1, 3]],
  [`from="translate(2)" to="scale(3)"`, [1]], [`from="" to="translate(4)"`, [1]], [`from="none" to="translate(4)"`, [1]], [`from="rotate(0)" to="rotate(90 1 1)"`, [1]], [`from="matrix(1 0 0 1 0 0)" to="matrix(0 1 -1 0 4 0)"`, [1]], [`from="skewX(0)" to="skewX(45)"`, [1]], [`from="translate(1,2)" to="translate(3)"`, [1]], [`from="translate(0px)" to="translate(4px)"`, [1]], [`from="translateX(0)" to="translateX(4)"`, [1]],
  [`calcMode="discrete" values="translate(0);translate(4)"`, [0.5, 1.5]], [`calcMode="paced" values="translate(0);translate(1);translate(4)"`, [1]], [`calcMode="spline" keySplines="0 0 1 1" keyTimes="0;1" values="translate(0);translate(4)"`, [1]], [`keyTimes="0;0.25;1" values="translate(0);translate(4);translate(8)"`, [0.5, 1]], [`values="scale(2)"`, [1]], [`from="translate(0)" to="translate(4)"`, [3]], [`fill="freeze" from="translate(0)" to="translate(4)"`, [3]]])
  test(`animate ${attributes} ${own === undefined ? "over a translation" : `over “${own.slice(11, -1)}”`} at ${moments.join(" ")}`, animated(attributes, moments, own));
for (const attributes of [`to="translate(4) scale(2)"`, `to="translate(4)" additive="sum"`, `to=""`, `to="none"`, `to="nonsense"`]) test(`set ${attributes}`, moving(`<set attributeName="transform" ${attributes} dur="2s"/>`, [1, 3]));
test("animateTransform above an animate", moving(`<animate attributeName="transform" values="scale(2);scale(2)" dur="4s"/><animateTransform attributeName="transform" type="translate" additive="sum" values="1;1" dur="4s"/>`, [1]));
test("an animate above an animateTransform", moving(`<animateTransform attributeName="transform" type="translate" values="1;1" dur="4s"/><animate attributeName="transform" additive="sum" values="scale(2);scale(2)" dur="4s"/>`, [1]));
// "… p = 0 produces VA and p = 1 produces VB" (CSS Values 4 §3): a matrix that is decomposed comes back as it was, in the plane and in space, and close to it stays close.
for (const [a, b] of [["matrix(1, 2, 3, 4, 5, 6)", "matrix(2, 0, 1, 1, 7, 8)"], ["matrix(1, 0, 1, 1, 10, 0)", "matrix(1, 0, 0, 1, 0, 0)"], ["matrix3d(0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 3, 4, 5, 1)", "matrix3d(1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1)"], ["rotateX(40deg) rotateY(50deg)", "matrix3d(1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1)"], ["skewY(30deg) rotateX(20deg) translateZ(3px)", "matrix3d(1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1)"]])
  for (const p of [0, 0.0001, 0.5, 0.9999, 1]) test(`there and back: ${a} to ${b} at ${p}`, () => combined("between", a, b, p));
// Two that are flipped along different axes, one accumulated to the other.
for (const [a, b] of [["matrix(-1, 0, 0, 1, 0, 0)", "matrix(1, 0, 0, -1, 0, 0)"], ["matrix(1, 0, 0, -1, 0, 0)", "matrix(-1, 0, 0, 1, 0, 0)"], ["matrix(-1, 0, 1, 1, 0, 0)", "matrix(1, 0, 1, -1, 0, 0)"], ["matrix(-2, 0, 0, 1, 3, 0)", "matrix(3, 0, 0, -2, 0, 4)"]]) { test(`flipped: ${b} accumulated to ${a}`, () => combined("accumulate", a, b)); test(`flipped: between ${a} and ${b}`, () => combined("between", a, b)); }
// "In tan(A), if A is one of the asymptote values (such as 90deg, 270deg, etc), the numeric result is implementation-defined" (CSS Values 4 §10.4): the matrix of a skew has a tangent.
for (const a of ["skewX(90deg)", "skewX(-90deg)", "skewX(270deg)", "skewX(450deg)", "skew(90deg, 0deg)", "skewY(90deg)", "skewX(calc(45deg + 45deg))", "skewX(100grad)", "skewX(0.25turn)", "skewX(89.9999deg)", "skewX(180deg)"]) test(`the matrix of ${a}`, () => combined("add", "none", a));
// What can't be decomposed, added up.
for (const [a, b] of [["matrix(0, 0, 0, 0, 1, 2)", "matrix(2, 0, 0, 2, 3, 0)"], ["matrix(2, 0, 0, 2, 3, 0)", "matrix(0, 0, 0, 0, 1, 2)"], ["matrix(1, 2, 2, 4, 1, 0)", "rotate(90deg)"], ["rotateX(90deg) scale(0)", "matrix(2, 0, 0, 2, 3, 0)"]]) test(`without an inverse: ${b} accumulated to ${a}`, () => combined("accumulate", a, b));
// An attribute without a transform is an empty list (CSS Transforms 1 §7.2, "wsp* transforms? wsp*"): what an animation from, to or by one does. And two lists that have nothing in common, two rotations around different points.
for (const [attributes, moments] of [[`from="translate(3)" to=""`, [0, 0.5, 1.5]], [`values=""`, [1]], [`values=";translate(4)"`, [0, 0.5, 1.5]], [`values="translate(4);"`, [0.5, 1.5]], [`values="translate(4);;translate(2)"`, [0.5, 1, 1.5]], [`calcMode="discrete" values=";translate(4)"`, [0.5, 1.5]], [`calcMode="discrete" from="" to="translate(4)"`, [0.5, 1.5]], [`by=""`, [0, 1]], [`from="translate(2)" by=""`, [0, 1]], [`from="" by="translate(4)"`, [0, 1]], [`to=" "`, [1]], [`additive="sum" from="" to="translate(4)"`, [0, 1]],
  [`from="rotate(0 1 1)" to="rotate(90 3 1)"`, [0.5, 1, 1.5]], [`from="rotate(20)" to="rotate(90 1 1)"`, [0, 2 / 3]], [`from="rotate(20 1 1)" to="rotate(90)"`, [0, 2 / 3]], [`values="translate(2);scale(3)"`, [0.5, 1.5]], [`calcMode="discrete" values="translate(2);scale(3)"`, [0.5, 1.5]], [`accumulate="sum" repeatCount="2" from="rotate(0)" to="rotate(90 1 1)"`, [1, 3]]]) test(`animate transform ${attributes} at ${moments.map((t) => +t.toFixed(2)).join(" ")}`, animated(attributes, moments));
for (const [attributes, moments] of [[`to="" additive="sum"`, [1]], [`to=" "`, [1]], [`to="rotate(90 1 1)"`, [1]]]) test(`set transform ${attributes}`, moving(`<set attributeName="transform" ${attributes} dur="2s"/>`, moments));
// `translate`, `rotate` and `scale` by themselves (CSS Transforms 2 §5): "by computed value", "as SLERP", "but see below for none".
const own = { translate: ["none", "0px", "4px", "4px 2px", "4px 2px 6px", "50%", "50% 2px", "calc(50% + 1px) 2px 1px"], rotate: ["none", "0deg", "90deg", "-30deg", "400deg", "x 90deg", "y 90deg", "x 0deg", "1 1 0 60deg", "0 0 -1 60deg", "0 0 0 60deg", "z 90deg"], scale: ["none", "1", "3", "3 2", "3 2 5", "50%", "-1", "0 2"] };
for (const name in own) {
  for (const a of own[name]) for (const b of own[name]) if (a !== b) test(`${name} between ${a} and ${b}`, () => individually("between", name, a, b));
  for (const a of own[name]) for (const b of own[name]) for (const how of ["add", "accumulate"]) test(`${name}: ${b} on top of ${a} by ${how}`, () => individually(how, name, a, b));
}
for (const [name, a, b] of [["translate", "none", "4px 2px 6px"], ["rotate", "x 90deg", "y 90deg"], ["rotate", "none", "x 90deg"], ["rotate", "90deg", "-180deg"], ["scale", "none", "3 2 5"]]) for (const p of [0, 0.25, 0.9999, 1]) test(`${name} between ${a} and ${b} at ${p}`, () => individually("between", name, a, b, p));
// Two turns whose quaternions point away from each other: the pseudo code of §13.1.2 doesn't turn one of them around, and so it goes the long way.
for (const [a, b] of [["rotate3d(1, 0, 0, 170deg)", "rotate3d(-1, 0.1, 0, 170deg)"], ["rotate3d(1, 0, 0, 100deg)", "rotate3d(-1, 1, 0, 120deg)"], ["rotateX(150deg)", "rotateY(150deg)"], ["rotate3d(0, 1, 0, 179deg)", "rotate3d(1, -1, 0, 179deg)"], ["matrix3d(1, 0, 0, 0, 0, -0.985, 0.174, 0, 0, -0.174, -0.985, 0, 0, 0, 0, 1)", "matrix3d(0.96, -0.196, -0.017, 0, -0.196, -0.945, -0.173, 0, 0.017, 0.17, -0.985, 0, 0, 0, 0, 1)"]])
  for (const p of [0.25, 0.5]) { test(`the long way: ${a} to ${b} at ${p}`, () => combined("between", a, b, p)); test(`the long way: ${b} to ${a} at ${p}`, () => combined("between", b, a, p)); }
for (const [a, b] of [["x 170deg", "-1 0.1 0 170deg"], ["x 100deg", "-1 1 0 120deg"], ["y 179deg", "1 -1 0 179deg"]]) for (const p of [0.25, 0.5]) test(`the long way: rotate between ${a} and ${b} at ${p}`, () => individually("between", "rotate", a, b, p));
