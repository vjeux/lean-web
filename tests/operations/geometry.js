// Points, rectangles, quadrilaterals and matrices.
const short = (x) => Object.is(x, -0) ? "-0" : typeof x === "number" ? String(Number(x.toFixed(4))) : String(x);
const all = (object, names) => names.split(" ").map((name) => short(object[name])).join(" ");
const matrix = (m) => all(m, "a b c d e f is2D isIdentity") + " / " + [1, 2, 3, 4].flatMap((i) => [1, 2, 3, 4].map((j) => short(m[`m${i}${j}`]))).join(" ");
const point = (p) => all(p, "x y z w");
const rect = (r) => all(r, "x y width height top right bottom left");
const quad = (q) => ["p1", "p2", "p3", "p4"].map((name) => point(q[name])).join(" ; ");
const throwing = (body) => { try { return body(); } catch (e) { return `${e.name}`; } };

test("points", () => [new DOMPoint(), new DOMPoint(1, 2, 3, 4), new DOMPoint(1), DOMPoint.fromPoint({ x: 5, w: 2 }), DOMPointReadOnly.fromPoint(), new DOMPointReadOnly(NaN, Infinity)].map(point).join(" | "));
test("a point that is set", () => { const p = new DOMPoint(); p.x = 1.5; p.y = -2; p.z = 3; p.w = 0; return point(p) + JSON.stringify(p); });
test("a point through a matrix", () => [new DOMMatrix([1, 2, 3, 4, 5, 6]), { a: 2 }, { m34: 1, is2D: false }, undefined].map((m) => point(new DOMPoint(1, 2, 3).matrixTransform(m))).join(" | "));
test("rectangles", () => [new DOMRect(), new DOMRect(1, 2, 3, 4), new DOMRect(1, 2, -3, -4), DOMRect.fromRect({ width: 5 }), DOMRectReadOnly.fromRect({ x: 1, height: -1 }), new DOMRectReadOnly(0, 0, NaN, 1)].map(rect).join(" | "));
test("a rectangle that is set", () => { const r = new DOMRect(); r.x = 1; r.y = 2; r.width = -3; r.height = 4; return rect(r) + JSON.stringify(r); });
test("quadrilaterals", () => [new DOMQuad(), new DOMQuad({ x: 1 }, { y: 2 }, { z: 3 }, { w: 4 }), DOMQuad.fromRect({ x: 1, y: 2, width: 3, height: 4 }), DOMQuad.fromQuad({ p1: { x: 7 } }), DOMQuad.fromQuad()].map(quad).join(" | "));
test("the bounds of one", () => rect(new DOMQuad({ x: 1, y: 5 }, { x: -2, y: 3 }, { x: 4 }, { y: 9 }).getBounds()) + JSON.stringify(DOMQuad.fromRect({ width: 1, height: 1 })));
test("bounds with NaN", () => rect(new DOMQuad({ x: NaN, y: 1 }, { x: 1 }).getBounds()));
test("matrices of numbers", () => [new DOMMatrix(), new DOMMatrix([1, 2, 3, 4, 5, 6]), new DOMMatrix([1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]), new DOMMatrixReadOnly([2, 0, 0, 2, 0, 0])].map(matrix).join(" | "));
test("a wrong number of numbers", () => [[], [1], [1, 2, 3, 4, 5, 6, 7]].map((list) => throwing(() => matrix(new DOMMatrix(list)))).join(" "));
["none", "", "matrix(1, 2, 3, 4, 5, 6)", "translate(10px, 20px)", "translateX(5px) translateY(6px)", "translate(1in)", "scale(2) scale(1, 3)", "scaleX(2) scaleY(3)", "rotate(90deg)", "rotate(.25turn)", "rotate(100grad)", "rotate(1rad)", "skew(45deg)",
  "skew(10deg, 20deg)", "skewX(45deg) skewY(45deg)", "translate3d(1px, 2px, 3px)", "translateZ(4px)", "scale3d(1, 2, 3)", "scaleZ(2)", "rotate3d(1, 1, 0, 90deg)", "rotateX(90deg)", "rotateY(90deg)", "rotateZ(90deg)", "rotate3d(0, 0, 0, 90deg)",
  "matrix3d(1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1)", "perspective(100px)", "perspective(0px)", "translate(50%)", "translate(1em)", "nothing(1)", "matrix(1, 2)", "rotate(45)", "translate(1cm, 1pt)"]
  .forEach((text) => test(`a matrix of "${text}"`, () => throwing(() => matrix(new DOMMatrix(text)))));
test("from a dictionary", () => [{}, { a: 2, m11: 2 }, { a: 1, m11: 2 }, { m13: 1 }, { m13: 1, is2D: true }, { m33: 2 }, { e: 5, f: 6, is2D: false }].map((d) => throwing(() => matrix(DOMMatrix.fromMatrix(d)))).join(" | "));
test("from typed arrays", () => [new Float32Array([1, 2, 3, 4, 5, 6]), new Float32Array(16)].map((a) => matrix(DOMMatrix.fromFloat32Array(a))).join(" | ") + matrix(DOMMatrixReadOnly.fromFloat64Array(new Float64Array([1, 0, 0, 1, 2, 3])))
  + throwing(() => DOMMatrix.fromFloat64Array(new Float64Array(5))));
test("into typed arrays", () => [...new DOMMatrix([1, 2, 3, 4, 5, 6]).toFloat32Array()].join(" ") + " " + [...new DOMMatrix([1, 2, 3, 4, 5, 6]).toFloat64Array()].join(" "));
test("as text", () => [new DOMMatrix([1, 2, 3, 4, 5, 6.5]), new DOMMatrix("translateZ(1px)")].map((m) => m.toString() + JSON.stringify(m)).join(" | "));
test("as text with NaN", () => throwing(() => new DOMMatrix([NaN, 0, 0, 1, 0, 0]).toString()));
const start = () => new DOMMatrix([1, 2, 3, 5, 7, 11]);
const ways = {
  translate: [[], [1], [1, 2], [1, 2, 3]], scale: [[], [2], [2, 3], [2, 3, 4], [2, 3, 1, 5, 6], [2, 2, 2, 1, 1, 1]], scale3d: [[2], [2, 1, 1, 1]], rotate: [[], [90], [30, 0], [10, 20], [10, 20, 30]], rotateFromVector: [[], [1, 1], [0, 0], [0, -1]],
  rotateAxisAngle: [[], [0, 0, 1, 90], [1, 2, 3, 45], [0, 0, 0, 10]], skewX: [[], [45], [-30]], skewY: [[], [45]], multiply: [[], [{ a: 2, e: 1 }], [{ m13: 1 }]],
};
for (const [name, calls] of Object.entries(ways)) {
  test(name, () => calls.map((given) => matrix(start()[name](...given))).join(" | "));
  test(`${name}Self`, () => calls.map((given) => { const m = start(); const r = m[`${name}Self`](...given); return (r === m) + " " + matrix(m); }).join(" | "));
}
test("scaleNonUniform", () => matrix(start().scaleNonUniform(2, 3)) + matrix(start().scaleNonUniform()));
test("flipX and flipY", () => matrix(start().flipX()) + matrix(start().flipY()));
test("preMultiplySelf", () => matrix(start().preMultiplySelf({ a: 2, f: 3 })) + matrix(start().preMultiplySelf({ m13: 1 })));
test("inverse", () => [start(), new DOMMatrix([1, 1, 1, 1, 0, 0]), new DOMMatrix("rotateX(30deg) translate(1px, 2px)")].map((m) => matrix(m.inverse())).join(" | ") + matrix(start().invertSelf()));
test("transformPoint", () => point(start().transformPoint({ x: 1, y: 2 })) + point(start().transformPoint()));
test("setMatrixValue", () => { const m = start(); m.setMatrixValue("scale(3)"); return matrix(m) + throwing(() => m.setMatrixValue("scale(")) + matrix(m); });
test("elements that are set", () => { const m = start(); m.a = 9; m.m22 = 8; m.e = -1; const two = m.is2D; m.m13 = 0; const still = m.is2D; m.m43 = 1; return [two, still, m.is2D, matrix(m)].join(" "); });
test("elements that are set, all of them", () => { const m = new DOMMatrix(); let n = 0; for (const name of ["a", "b", "c", "d", "e", "f"]) m[name] = ++n; for (const i of [1, 2, 3, 4]) for (const j of [1, 2, 3, 4]) m[`m${i}${j}`] = ++n; return matrix(m); });
test("structured clones", () => structuredClone([new DOMPoint(1, 2, 3, 4), new DOMPointReadOnly(5), new DOMRect(1, 2, 3, 4), new DOMRectReadOnly(0, 0, -1), new DOMMatrix([1, 2, 3, 4, 5, 6]), new DOMMatrix("translateZ(1px)"), new DOMMatrixReadOnly(), DOMQuad.fromRect({ width: 1 })])
  .map((one) => one.constructor.name + " " + (one instanceof DOMPointReadOnly ? point : one instanceof DOMRectReadOnly ? rect : one instanceof DOMQuad ? quad : matrix)(one)).join(" | "));
// Chromium's page ends at this one, so only our side is asked: 1 0 0 1 0 0 false true in Firefox and WebKit.
internal("a matrix of \"perspective(none)\"", () => matrix(new DOMMatrix("perspective(none)")));
