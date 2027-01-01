// The worked examples of SMIL Animation (Sep 4 2001), with the numbers that the text itself gives for them: a case shows `as written` and the numbers when they come out.
const doc = (markup) => svg(`<svg xmlns="http://www.w3.org/2000/svg" width="200" height="200">${markup}</svg>`);
const near = (n) => String(Math.round(n * 1e3) / 1e3 + 0);
const written = (shown, text) => `${shown.join(" ") === text ? "as written" : `not as written, ${text}`}: ${shown.join(" ")}`;
// An attribute of a rect at some moments, each with what the text says of it.
const at = (base, name, attributes, moments) => () => {
  const root = doc(`<rect x="${base}" y="${base}" width="${base}" height="${base}"><animate attributeName="${name}" ${attributes}/></rect>`); root.pauseAnimations();
  return written(moments.map(([t]) => { root.setCurrentTime(t); return near(root.find("rect").getBBox()[name]); }), moments.map(([, text]) => text).join(" "));
};
test("3.2.2, values", at(40, "width", `values="40;100;40" dur="10s"`, [[0, 40], [5, 100], [10, 40]]));
test("3.2.2, from-to animation", at(40, "width", `from="50" to="100" dur="10s" fill="freeze"`, [[0, 50], [10, 100]]));
test("3.2.2, from-by animation", at(40, "width", `from="50" by="25" dur="10s" fill="freeze"`, [[0, 50], [10, 75]]));
test("3.2.2, by animation", at(40, "width", `by="30" dur="10s" fill="freeze"`, [[0, 40], [10, 70]]));
test("3.2.2, to animation", at(40, "width", `to="100" dur="10s" fill="freeze"`, [[0, 40], [10, 100]]));
test("3.2.3, linear", at(1, "x", `dur="10s" values="0; 10; 100" calcMode="linear" fill="freeze"`, [[0, 0], [5, 10], [10, 100]]));
test("3.2.3, paced", at(1, "x", `dur="10s" values="0; 10; 100" calcMode="paced" fill="freeze"`, [[0, 0], [1, 10], [10, 100]]));
test("3.2.3, keyTimes", at(1, "x", `dur="10s" values="0; 50; 100" keyTimes="0; .8; 1" calcMode="linear" fill="freeze"`, [[0, 0], [8, 50], [10, 100]]));
test("3.2.3, keySplines", at(1, "x", `dur="10s" values="0; 50; 100" keyTimes="0; .8; 1" calcMode="spline" keySplines=".5 0 .5 1; 0 0 1 1" fill="freeze"`, [[0, 0], [4, 25], [8, 50], [9, 75], [10, 100]]));
// The table of Figure 2, whose numbers have one digit behind the point.
for (const [splines, text] of [["0 0 1 1", "10.0 12.5 15.0 17.5 20.0"], [".5 0 .5 1", "10.0 11.0 15.0 19.0 20.0"], ["0 .75 .25 1", "10.0 18.0 19.3 19.8 20.0"], ["1 0 .25 .25", "10.0 10.1 10.6 16.9 20.0"]])
  test(`3.2.3, keySplines="${splines}"`, () => {
    const root = doc(`<rect width="1" height="1"><animate attributeName="x" dur="4s" values="10; 20" keyTimes="0; 1" calcMode="spline" keySplines="${splines}" fill="freeze"/></rect>`); root.pauseAnimations();
    return written([0, 1, 2, 3, 4].map((t) => { root.setCurrentTime(t); return root.find("rect").getBBox().x.toFixed(1); }), text);
  });
const ends = (base, attributes, moments) => () => {
  const root = doc(`<rect stroke-linecap="${base}" width="1" height="1"><animate attributeName="stroke-linecap" ${attributes}/></rect>`); root.pauseAnimations();
  return written(moments.map(([t]) => { root.setCurrentTime(t); return style(root.find("rect"), "stroke-linecap"); }), moments.map(([, text]) => text).join(" "));
};
test("3.2.3, a string from and to", ends("butt", `from="round" to="square" dur="10s"`, [[0, "round"], [4.9, "round"], [5, "square"], [9.9, "square"]]));
test("3.2.3, strings", ends("butt", `values="round; square; butt; round" dur="8s"`, [[0, "round"], [2, "square"], [4, "butt"], [6, "round"], [7.9, "round"]]));
test("3.3.1, repeatCount 2", at(1, "x", `from="5" to="10" dur="2.5s" repeatCount="2"`, [[0, 5], [2.5, 5], [5, 1]]));
test("3.3.1, repeatCount 2.5", at(1, "x", `from="0" to="10" dur="3s" repeatCount="2.5"`, [[3, 0], [6, 0], [7.5, 1]]));
test("3.3.1, repeatDur", at(1, "x", `from="0" to="10" dur="2.5s" repeatDur="7s" fill="freeze"`, [[2.5, 0], [5, 0], [7, 8]]));
test("3.3.1, repeatDur shorter than dur", at(1, "x", `from="10" to="20" dur="10s" repeatDur="7s" fill="freeze"`, [[0, 10], [7, 17]]));
test("3.3.1, accumulate with values", at(20, "width", `dur="5s" values="0; 15; 10" additive="sum" accumulate="sum" repeatCount="10" fill="freeze"`, [[0, 20], [2.5, 35], [5, 30], [7.5, 45], [10, 40], [50, 120]]));
test("3.3.1, accumulate without a sum", at(20, "width", `dur="5s" from="10px" to="20px" accumulate="sum" repeatCount="10" fill="freeze"`, [[0, 10], [50, 110]]));
test("3.3.1, accumulate with a sum", at(20, "width", `dur="5s" from="10px" to="20px" accumulate="sum" additive="sum" repeatCount="10" fill="freeze"`, [[0, 30], [50, 130]]));
test("3.3.5, without fill", at(3, "x", `begin="5s" dur="10s" by="100"`, [[0, 3], [5, 3], [15, 3], [99, 3]]));
test("3.3.5, freeze", at(3, "x", `begin="5s" dur="10s" by="100" fill="freeze"`, [[0, 3], [5, 3], [15, 103], [99, 103]]));
test("3.3.5, freeze in a repeat", at(3, "x", `from="10" to="20" dur="4s" repeatCount="2.5" fill="freeze"`, [[10, 15], [99, 15]]));
test("3.3.5, freeze without a duration", at(3, "x", `from="10" to="20" end="10s" fill="freeze"`, [[10, 10], [99, 10]]));
test("3.3.6, a sum", at(20, "width", `from="0" to="10" dur="10s" additive="sum" fill="freeze"`, [[0, 20], [10, 30]]));
test("3.3.6, no sum", at(20, "width", `from="0" to="10" dur="10s" fill="freeze"`, [[0, 0], [10, 10]]));
test("3.3.6, from and by with accumulate", at(1, "x", `dur="10s" repeatDur="indefinite" from="20" by="10" additive="replace" accumulate="sum"`, [[0, 20], [10, 30], [20, 40]]));
test("3.3.6, the table of a to-animation", () => {
  const root = doc(`<rect width="1" height="1"><animate attributeName="x" by="-10" dur="10s" fill="freeze"/><animate attributeName="x" to="10" dur="10s" fill="freeze"/></rect>`); root.pauseAnimations();
  return written([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map((t) => { root.setCurrentTime(t); return near(root.find("rect").getBBox().x); }), "0 0.1 0.4 0.9 1.6 2.5 3.6 4.9 6.4 8.1 10");
});
test("3.3.6, two motions", () => {
  const root = doc(`<g><rect width="1" height="1"/><animateMotion from="0,0" to="100,0" dur="10s"/><animateMotion values="0,0; 0,5; 0,0" dur="1s" repeatDur="10s" additive="sum"/></g>`); root.pauseAnimations();
  return written([0, 2.5, 5, 7.5].map((t) => { root.setCurrentTime(t); const m = root.find("g").getCTM(); return `${near(m.e)},${near(m.f)}`; }), "0,0 25,5 50,0 75,5");
});
// A begin that an event resolves 8 seconds late, for 10 iterations of 3 seconds: the animation is 2 seconds into the third one at the click, and ends 22 seconds behind it.
test("3.2.1, a begin in the past", () => {
  const root = doc(`<rect id="foo" x="100" width="1" height="1"><animate attributeName="x" from="0" to="3" begin="foo.click-8s" dur="3s" repeatCount="10"/></rect>`), r = root.find("rect");
  root.pauseAnimations(); root.setCurrentTime(20); r.dispatchEvent(new Event("click")); const start = root.find("animate").getStartTime();
  return written([near(start), ...[21, 41.5, 42].map((t) => { root.setCurrentTime(t); return near(r.getBBox().x); })], "12 0 2.5 100");
});
for (const [name, clicked, moments] of [["before", 10, [[12, "10"], [29, "10"], [30, "none"]]], ["after", 31, [[32, "none"], [40, "none"]]]])
  test(`3.3.2, an end 30 seconds behind the begin of the document, and a click ${name} it`, () => {
    const root = doc(`<rect width="1" height="1"><animate attributeName="x" from="0" to="1" begin="click" dur="2s" repeatDur="indefinite" end="30s"/></rect>`); root.pauseAnimations(); root.setCurrentTime(clicked); root.find("rect").dispatchEvent(new Event("click"));
    return written(moments.map(([t]) => { root.setCurrentTime(t); return root.find("rect").getBBox().x === 0 && t >= 30 ? "none" : asked(() => near(root.find("animate").getStartTime())); }), moments.map(([, text]) => text).join(" "));
  });
const asked = (body) => { try { return body(); } catch { return "none"; } };
for (const [text, seconds] of [["02:30:03", 9003], ["50:00:10.25", 180010.25], ["02:33", 153], ["00:10.5", 10.5], ["3.2h", 11520], ["45min", 2700], ["30s", 30], ["5ms", 0.005], ["12.467", 12.467], ["00.5s", 0.5], ["00:00.005", 0.005]])
  test(`3.6.7, ${text}`, () => written([near(doc(`<rect><animate attributeName="x" from="0" to="8" dur="${text}"/></rect>`).find("animate").getSimpleDuration())], String(seconds)));
// The cycles of 3.6.8, by the begins of their animations.
const begins = (animations, times) => { const root = doc(`<rect width="1" height="1">${Object.entries(animations).map(([id, attributes], i) => `<animate id="${id}" attributeName="${["x", "y", "width"][i]}" from="0" to="1" ${attributes}/>`).join("")}</rect>`); root.pauseAnimations(); return times.flatMap((t) => { root.setCurrentTime(t); return Object.keys(animations).map((id) => asked(() => near(root.find(`#${id}`).getStartTime()))); }); };
test("3.6.8, two that wait for each other", () => written(begins({ foo: `begin="bar.begin"`, bar: `begin="foo.begin"` }, [0, 5]), "none none none none"));
test("3.6.8, three that wait for each other", () => written(begins({ foo: `begin="joe.end"`, bar: `begin="foo.begin" dur="3s"`, joe: `begin="0" end="bar.end"` }, [0, 5]), "none none 0 none none 0"));
test("3.6.8, a cycle that goes on", () => written(begins({ foo: `begin="0; bar.begin+2s" dur="3s"`, bar: `begin="foo.begin+2s" dur="3s"` }, [1, 4.5]), "0 2 4 2"));
