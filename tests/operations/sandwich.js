// SMIL Animation once more, by its second reader: discrete animations, lists of times, splines, layers of the sandwich, sizes that nobody gave, and attributes with a prefix. Each part has helpers of its own.
const doc = (markup) => svg(`<svg xmlns="http://www.w3.org/2000/svg" width="20" height="20">${markup}</svg>`);
const near = (n) => String(Math.round(n * 1e4) / 1e4 + 0);
const asked = (body) => { try { return body(); } catch (e) { return e.name; } };
const start = (element) => asked(() => near(element.getStartTime()));
const x = (root) => near(root.find("rect").getBBox().x);
const rect = (more) => `<rect id="r" x="1" y="1" width="2" height="2">${more}</rect>`;
const a = (attributes) => `<animate id="a" attributeName="x" from="0" to="8" ${attributes}/>`;
const other = (attributes, id = "b") => `<circle r="1"><animate id="${id}" attributeName="r" to="2" ${attributes}/></circle>`;
const click = (root) => root.find("rect").dispatchEvent(new Event("click", { bubbles: true }));
const at = (times, markup, read = x) => () => { const root = doc(markup); root.pauseAnimations(); return times.map((t) => { root.setCurrentTime(t); return read(root); }).join(" | "); };
const after = (markup, ...own) => () => { const root = doc(markup); return later([() => { root.pauseAnimations(); root.setCurrentTime(0); }, ...own.map(([time, step]) => () => { root.setCurrentTime(time); if (step !== undefined) step(root); })], () => `${x(root)} ${start(root.find("#a"))}`); };

{
  const own = (attributes) => rect(`<animate id="a" attributeName="x" ${attributes}/>`);
  // a discrete to animation, with and without keyTimes, and its frozen value
  test("discrete to", at([0, 1, 2, 3], own(`to="5" calcMode="discrete" dur="4s"`)));
  test("discrete to, frozen at the end", at([4, 5], own(`to="5" calcMode="discrete" dur="4s" fill="freeze"`)));
  test("discrete to, keyTimes of one", at([0, 1, 3], own(`to="5" calcMode="discrete" dur="4s" keyTimes="0"`)));
  test("discrete to, keyTimes of two", at([0, 1, 3], own(`to="5" calcMode="discrete" dur="4s" keyTimes="0;.25"`)));
  test("to, keyTimes of two", at([0, 1, 3], own(`to="5" dur="4s" keyTimes="0;1"`)));
  // by alone, accumulated and added
  test("by, accumulated, over another", at([0, 1, 3, 5, 7], rect(`<animate attributeName="x" from="2" to="6" dur="8s"/><animate id="a" attributeName="x" by="4" dur="2s" repeatCount="3" accumulate="sum"/>`)));
  test("from by, accumulated", at([0, 1, 3, 5, 7], own(`from="2" by="4" dur="2s" repeatCount="3" accumulate="sum" fill="freeze"`)));
  test("values, accumulated and added, frozen at an end", at([0, 1, 3, 5, 7], own(`values="2;6;4" dur="2s" repeatCount="3" accumulate="sum" additive="sum" fill="freeze"`)));
  test("to, accumulate ignored", at([1, 3, 5], own(`to="5" dur="2s" repeatCount="3" accumulate="sum"`)));
  // frozen in the middle and at a multiple
  test("frozen at 2.5 repeats", at([10, 11], own(`from="0" to="8" dur="4s" repeatCount="2.5" fill="freeze"`)));
  test("frozen at 2 repeats", at([8, 9], own(`from="0" to="8" dur="4s" repeatCount="2" fill="freeze"`)));
  test("cut by an end at a multiple", at([8, 9], own(`from="0" to="8" dur="4s" repeatCount="indefinite" end="8s" fill="freeze"`)));
  test("cut by an end at 0", at([0, 1], own(`from="3" to="8" dur="4s" begin="0s" end="0s" fill="freeze"`)));
  test("max cuts, min prolongs", at([3, 5, 7], own(`from="0" to="8" dur="4s" min="6s" fill="freeze"`)));
  test("max cuts", at([1, 2, 3], own(`from="0" to="8" dur="4s" max="2s" fill="freeze"`)));
  test("splines: one value only", at([1], own(`values="5" calcMode="spline" dur="2s"`)));
  test("splines: none given", at([1], own(`from="0" to="8" calcMode="spline" dur="2s"`)));
  test("splines: outside 0 and 1", at([1], own(`from="0" to="8" calcMode="spline" dur="2s" keySplines="0 0 1 1.1"`)));
  test("splines: a trailing semicolon", at([1], own(`from="0" to="8" calcMode="spline" dur="2s" keySplines="0 0 1 1;"`)));
  test("splines in the table", at([1, 2, 3], own(`from="10" to="20" calcMode="spline" dur="4s" keySplines=".5 0 .5 1"`)));
  test("splines in the table, 2", at([1, 2, 3], own(`from="10" to="20" calcMode="spline" dur="4s" keySplines="0 .75 .25 1"`)));
  test("splines in the table, 3", at([1, 2, 3], own(`from="10" to="20" calcMode="spline" dur="4s" keySplines="1 0 .25 .25"`)));
  test("paced of three", at([1, 2, 3], own(`values="0;2;8" calcMode="paced" dur="4s" keyTimes="0;.9;1"`)));
  test("paced with equal values", at([1, 2, 3], own(`values="3;3;3" calcMode="paced" dur="4s"`)));
  test("linear with equal keyTimes", at([1, 2, 3], own(`values="0;2;8" dur="4s" keyTimes="0;0;1"`)));
  test("discrete keyTimes that end early", at([1, 2, 3], own(`values="0;2;8" calcMode="discrete" dur="4s" keyTimes="0;.25;.5"`)));
  test("discrete keyTimes of a list, last is 1", at([1, 3, 4], own(`values="0;2;8" calcMode="discrete" dur="4s" keyTimes="0;.25;1" fill="freeze"`)));
  // repeat events with a late begin, and a repeat value
  test("repeat(1) of another", at([0, 2.5, 4.5, 6.5], rect(a(`begin="b.repeat(1)" dur="4s"`)) + other(`dur="2s" repeatCount="3"`)));
  // a deleted interval and its dependents
  test("an interval that goes", after(rect(a(`begin="b.begin" dur="2s" fill="freeze"`)) + other(`begin="5s" end="r.click-1s;9s" dur="9s"`), [1, click], [5.5], [6]));
  test("whenNotActive, a second click with an end", after(rect(a(`begin="click" dur="9s" end="click" restart="whenNotActive"`)), [2, click], [3, click], [4]));
  test("never, a second click", after(rect(a(`begin="click" dur="2s" restart="never"`)), [2, click], [5, click], [6]));
}

{
  const own = (attributes) => rect(`<animate id="a" attributeName="x" ${attributes}/>`);
  const moved = (root) => { const m = root.find("rect").getCTM(); return `${near(m.e)},${near(m.f)}`; };
  // a begin in the past whose end is an absolute time that is over
  test("late begin, an absolute end that is over, frozen", after(rect(a(`begin="click-5s" dur="10s" end="3s" fill="freeze"`)), [6, click], [6.5], [7]));
  test("late begin, an absolute end that is over", after(rect(a(`begin="click-5s" dur="10s" end="3s"`)), [6, click], [6.5], [7]));
  test("late begin of a syncbase, an absolute end that is over, frozen", after(rect(a(`begin="b.begin-5s" dur="10s" end="3s" fill="freeze"`)) + other(`begin="r.click" dur="9s"`), [6, click], [6.5], [7]));
  test("late begin, an absolute end still to come", after(rect(a(`begin="click-5s" dur="10s" end="8s" fill="freeze"`)), [6, click], [6.5], [9]));
  const heard2 = (attributes) => () => { const root = doc(rect(a(attributes))); let list; return later([() => { root.pauseAnimations(); root.setCurrentTime(1); list = heard(root.find("#a")); }, () => root.setCurrentTime(6), () => click(root), () => root.setCurrentTime(6.5), () => root.setCurrentTime(7)], () => list === undefined ? "-" : `${x(root)} ${list.join(" ")}`); };
  const heard = (element) => { const list = []; for (const type of ["beginEvent", "endEvent", "repeatEvent"]) element.addEventListener(type, () => list.push(type.slice(0, -5))); return list; };
  test("events: late begin, an absolute end that is over, frozen", heard2(`begin="click-5s" dur="10s" end="3s" fill="freeze"`));
  // two motions, the second one a to animation
  test("to motion over another motion", at([1, 2, 3, 5], `<rect x="0" y="0" width="2" height="2"><animateMotion from="0,0" to="10,0" dur="4s" fill="freeze"/><animateMotion to="0,8" begin="1s" dur="4s" fill="freeze"/></rect>`, moved));
  test("to motion alone", at([1, 2, 3, 5], `<rect x="0" y="0" width="2" height="2"><animateMotion to="0,8" begin="1s" dur="4s" fill="freeze"/></rect>`, moved));
  test("by motion over another motion", at([1, 2, 3, 5], `<rect x="0" y="0" width="2" height="2"><animateMotion from="0,0" to="10,0" dur="4s" fill="freeze"/><animateMotion by="0,8" begin="1s" dur="4s" fill="freeze"/></rect>`, moved));
  test("to transform over another transform", at([1, 2, 3, 5], `<rect x="0" y="0" width="2" height="2"><animateTransform attributeName="transform" type="translate" from="0,0" to="10,0" dur="4s" fill="freeze"/><animateTransform attributeName="transform" type="translate" to="0,8" begin="1s" dur="4s" fill="freeze"/></rect>`, moved));
  test("motion accumulated, with rotate", at([1, 3, 5], `<rect x="0" y="0" width="2" height="2"><animateMotion path="M0,0 L4,0 L4,4" dur="2s" repeatCount="3" accumulate="sum" rotate="auto"/></rect>`, moved));
  // keySplines and what stands between the numbers
  for (const s of [".5 0 .5 1", ".5,0,.5,1", ".5 , 0 , .5 , 1", ".5,,0 .5 1", ".5 0 .5 1,", ",.5 0 .5 1", ".5 0 .5+1", ".5 0.5.9", "0.5-0 .5 1", "1e0 0 .5 1", "5e-1 0 .5 1", "+.5 0 .5 1", "50% 0 .5 1", ".5 0 .5"])
    test(`keySplines ${s}`, at([1], own(`from="0" to="8" calcMode="spline" dur="4s" keySplines="${s}"`)));
  for (const s of ["0;1", "0;1;", ";0;1", "0 ; 1", "0;;1", "0;1e0", "+0;+1", "-0;1", "0;1.0", "0;100%", "0,1"])
    test(`keyTimes ${s}`, at([1], own(`from="0" to="8" dur="4s" keyTimes="${s}"`)));
  // a list of values
  for (const s of ["0;8", "0;8;", ";0;8", "0;;8", "", ";", " 0 ; 8 ", "0;8;;"]) test(`values ${JSON.stringify(s)}`, at([1, 3], own(`values="${s}" dur="4s"`)));
  test("values empty beside from and to", at([1, 3], own(`values="" from="0" to="8" dur="4s"`)));
  test("from alone", at([1, 3], own(`from="5" dur="4s"`)));
  test("to and a wrong by", at([1, 3], own(`to="5" by="x" dur="4s"`)));
  test("by and a wrong from", at([1, 3], own(`from="x" by="4" dur="4s"`)));
  test("from and a wrong to beside by", at([1, 3], own(`from="0" to="x" by="4" dur="4s"`)));
}

{
  const own = (attributes) => rect(`<animate id="a" attributeName="x" ${attributes}/>`);
  // a begin that is late, whose active duration `end` cuts
  for (const [name, attributes] of [["an end of the list that is over", `begin="click-5s" dur="10s" end="3s"`], ["an end just over", `begin="click-5s" dur="10s" end="6s"`], ["an end still to come", `begin="click-5s" dur="10s" end="6.25s"`], ["an end before the begin", `begin="click-5s" dur="10s" end=".5s"`], ["a second end that is to come", `begin="click-5s" dur="10s" end="3s;8s"`], ["an end by a click", `begin="click-5s" dur="10s" end="click"`], ["no duration, an end that is over", `begin="click-5s" end="3s"`]])
    for (const fill of ["", ` fill="freeze"`]) test(`late click, ${name}${fill === "" ? "" : ", frozen"}`, after(rect(a(attributes + fill)), [6, click], [6.5], [9]));
  test("keySplines no separators", at([1], own(`from="0" to="8" calcMode="spline" dur="4s" keySplines=".5 0 .5.9"`)));
  test("an unsupported event symbol", after(rect(a(`begin="foo" dur="4s"`)), [1, (root) => root.find("rect").dispatchEvent(new Event("foo"))], [2], [3]));
  // closed cycles
  test("a cycle of two", at([0, 1, 3], rect(a(`id="p" begin="b.end" dur="2s"`).replace('id="a" ', "")) + other(`begin="p.end" dur="2s"`)));
  test("a cycle with a way in", at([0, 1, 3, 5, 7], rect(`<animate id="p" attributeName="x" from="0" to="8" begin="0s;b.end" dur="2s"/>`) + other(`begin="p.end" dur="2s"`)));
  // a frozen to animation over one that goes on, and after
  test("frozen to over one that goes on", at([2, 3, 4, 5], rect(`<animate attributeName="x" from="0" to="4" dur="4s"/><animate attributeName="x" to="9" dur="4s" repeatCount=".5" fill="freeze"/>`)));
}

{
  const own = (attributes) => rect(`<animate id="a" attributeName="x" ${attributes}/>`);
  // keywords with white space around them, and in capitals
  for (const v of ["discrete", " discrete", "discrete ", "\tdiscrete\n", "Discrete"]) test(`calcMode=${JSON.stringify(v)}`, at([1, 3], own(`from="0" to="8" dur="4s" calcMode="${v}"`)));
  for (const v of ["sum", " sum", "sum ", "Sum"]) { test(`additive=${JSON.stringify(v)}`, at([1, 3], own(`from="0" to="8" dur="4s" additive="${v}"`))); test(`accumulate=${JSON.stringify(v)}`, at([1, 5], own(`from="0" to="8" dur="4s" repeatCount="3" accumulate="${v}"`))); }
  for (const v of ["freeze", " freeze", "freeze ", "Freeze"]) test(`fill=${JSON.stringify(v)}`, at([1, 5], own(`from="0" to="8" dur="4s" fill="${v}"`)));
  for (const v of ["never", " never", "never ", "Never"]) test(`restart=${JSON.stringify(v)}`, at([1, 3, 5], own(`from="0" to="8" dur="4s" begin="0s;2s" restart="${v}"`)));
  for (const v of ["2", " 2", "2 ", "+2", "2e0", "2.", "02", "-2", "0", "2 2"]) test(`repeatCount=${JSON.stringify(v)}`, at([1, 5, 9], own(`from="0" to="8" dur="4s" repeatCount="${v}"`)));
  for (const v of [" 4s", "4s ", "4S", "+4s", " indefinite", "media"]) test(`dur=${JSON.stringify(v)}`, at([1, 5], own(`from="0" to="8" dur="${v}"`)));
  for (const v of [" x", "x ", "X"]) test(`attributeName=${JSON.stringify(v)}`, at([1, 5], rect(`<animate attributeName="${v}" from="0" to="8" dur="4s"/>`)));
  // endElementAt and beginElementAt in the past
  const method = (attributes, name, offset) => after(rect(a(attributes)), [2, (root) => root.find("#a")[name](offset)], [2.5], [4]);
  for (const o of [-1, -3, 0, 1]) { test(`endElementAt(${o})`, method(`begin="0s" dur="8s"`, "endElementAt", o)); test(`endElementAt(${o}), frozen`, method(`begin="0s" dur="8s" fill="freeze"`, "endElementAt", o)); test(`beginElementAt(${o})`, method(`begin="indefinite" dur="8s"`, "beginElementAt", o)); }
  // a begin list with a value that is wrong, and one that names nobody
  for (const b of ["nobody.begin;1s", "1s;nobody.begin", "x y;1s", "1s;x y", "nobody.begin", "x y", "indefinite;1s", "1s;indefinite"]) test(`begin=${JSON.stringify(b)}`, at([0, 2, 6], own(`from="0" to="8" dur="4s" begin="${b}"`)));
  for (const e of ["nobody.begin;3s", "x y;3s", "nobody.begin", "x y", "indefinite;3s"]) test(`end=${JSON.stringify(e)}`, at([0, 2, 3.5, 4.5], own(`from="0" to="8" dur="4s" end="${e}"`)));
}

{
  const own = (attributes) => rect(`<animate id="a" attributeName="x" ${attributes}/>`);
  const wide = (root) => style(root.find("rect"), "stroke-width");
  const styled = (own, css = "") => `<style>${css}</style><rect id="r" x="1" y="1" width="2" height="2" ${own}><animate attributeName="stroke-width" from="2px" to="6px" dur="4s"/></rect>`;
  test("property: nothing else", at([0, 1, 4], styled(""), wide));
  test("property: a presentation attribute", at([0, 1, 4], styled(`stroke-width="9px"`), wide));
  test("property: style attribute", at([0, 1, 4], styled(`style="stroke-width: 9px"`), wide));
  test("property: style attribute, important", at([0, 1, 4], styled(`style="stroke-width: 9px !important"`), wide));
  test("property: a rule", at([0, 1, 4], styled("", "#r { stroke-width: 9px }"), wide));
  test("property: a rule, important", at([0, 1, 4], styled("", "#r { stroke-width: 9px !important }"), wide));
  test("property: a rule, important, by", at([0, 1, 4], styled("", "#r { stroke-width: 9px !important }").replace(`from="2px" to="6px"`, `by="4px"`), wide));
  for (const s of ["foo", "onclick", "click", "Click", "beginEvent", "DOMActivate", "a-b", "x y", "focusin", "my:event"]) test(`begin=${JSON.stringify(s)}, and an event of that name`, after(rect(a(`begin="${s}" dur="4s"`)), [1, (root) => root.find("rect").dispatchEvent(new Event(s, { bubbles: true }))], [2], [3]));
  for (const v of [`to="5" by="2"`, `to="5" by=""`, `from="0" to="8" by="x"`, `values="0;8" from="x"`, `values="0;8" to="x"`, `values="0;8" by="x"`, `values="0;8" from="x" to="x"`, `by="4" to=""`]) test(`what is beside: ${v}`, at([1, 3], own(`${v} dur="4s"`)));
  for (const v of ["2 ", " 2", "2\n", "indefinite ", " indefinite"]) test(`repeatCount ${JSON.stringify(v)}`, at([1, 5, 9], own(`from="0" to="8" dur="4s" repeatCount="${v}"`)));
  for (const v of ["6s ", " 6s", "+6s", "indefinite "]) test(`repeatDur ${JSON.stringify(v)}`, at([1, 5, 9], own(`from="0" to="8" dur="4s" repeatDur="${v}"`)));
  for (const v of ["2s ", " 2s", "+2s", "media", "0s"]) { test(`max ${JSON.stringify(v)}`, at([1, 3], own(`from="0" to="8" dur="4s" max="${v}"`))); test(`min ${JSON.stringify(v)}`, at([1, 3], own(`from="0" to="8" dur="4s" end="1s" min="${v}"`))); }
}

{
  const own = (attributes) => rect(`<animate id="a" attributeName="x" ${attributes}/>`);
  const attribute = (name) => (root) => JSON.stringify(root.find("#e")[name].animVal);
  const filter = (more) => `<filter id="f"><feOffset id="e" in="SourceAlpha">${more}</feOffset></filter>`;
  for (const v of [`values=" a ; b "`, `from=" a " to=" b "`, `from="a" to="b"`, `to=" b "`]) test(`a string, ${v}`, at([0, 1, 3], filter(`<animate attributeName="in" ${v} dur="4s"/>`), attribute("in1")));
  test("a string, set with white space", at([1], filter(`<set attributeName="in" to=" b " dur="4s"/>`), attribute("in1")));
  for (const v of [`from=" 0 " to=" 8 "`, `by=" 4 "`]) test(`a number, ${v}`, at([1, 3], own(`${v} dur="4s"`)));
  // important rules of an author against an animation: seen in the box
  const size = (root) => near(root.find("rect").getBBox().width);
  for (const s of ["width: 9px", "width: 9px !important"]) { test(`style="${s}"`, at([1, 3, 5], `<rect id="r" x="1" y="1" width="2" height="2" style="${s}"><animate attributeName="width" from="0" to="8" dur="4s"/></rect>`, size)); test(`style="${s}", by`, at([1, 3, 5], `<rect id="r" x="1" y="1" width="2" height="2" style="${s}"><animate attributeName="width" by="8" dur="4s"/></rect>`, size)); }
  // an interval of no duration at 0, and later
  for (const b of ["0s", "1s"]) for (const e of [`repeatDur="0"`, `end="${b}"`, `dur="0"`]) test(`no duration: begin="${b}" ${e}`, at([0, 1, 2, 3], own(`from="3" to="8" begin="${b}" ${e.startsWith("dur") ? "" : `dur="2s"`} ${e} fill="freeze"`)));
  // set, and the table under "to"
  test("set, repeated", at([1, 3, 5], rect(`<set attributeName="x" to="5" dur="2s" repeatCount="2"/>`)));
  test("set, frozen", at([1, 3, 5], rect(`<set attributeName="x" to="5" dur="2s" fill="freeze"/>`)));
  test("set, additive and accumulate", at([1, 3], rect(`<set attributeName="x" to="5" dur="2s" repeatCount="2" additive="sum" accumulate="sum"/>`)));
  test("the table under to", at([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], `<rect id="r" x="0" y="1" width="2" height="2"><animate attributeName="x" by="-10" dur="10s" fill="freeze"/><animate attributeName="x" to="10" dur="10s" fill="freeze"/></rect>`));
  for (const t of ["XML", "CSS", "auto", "x"]) test(`attributeType=${t}`, at([1], rect(`<animate attributeName="x" attributeType="${t}" from="0" to="8" dur="4s"/>`)));
  // colors out of range between two layers: a sum of 400 that the one above goes away from
  const filled = (root) => style(root.find("rect"), "fill");
  test("colors, the layers from before the page: a sum out of range, and to above it", at([2], `<rect x="1" y="1" width="2" height="2" fill="rgb(200, 0, 0)"><animate attributeName="fill" by="rgb(200, 0, 0)" begin="-4s" dur="4s" fill="freeze"/><animate attributeName="fill" to="rgb(0, 0, 0)" dur="4s"/></rect>`, filled));
  test("colors, the layers from before the page: a sum out of range", at([2], `<rect x="1" y="1" width="2" height="2" fill="rgb(200, 0, 0)"><animate attributeName="fill" by="rgb(200, 0, 0)" begin="-4s" dur="4s" fill="freeze"/></rect>`, filled));
  test("animateColor of a color", at([2], `<rect x="1" y="1" width="2" height="2" fill="rgb(200, 0, 0)"><animateColor attributeName="fill" to="rgb(0, 0, 0)" dur="4s"/></rect>`, filled));
}

{
  const own = (attributes) => rect(`<animate id="a" attributeName="x" ${attributes}/>`);
  const size = (root) => near(root.find("rect").getBBox().width);
  const sized = (more, attributes) => `<rect id="r" x="1" y="1" height="2" ${more}><animate attributeName="width" ${attributes} dur="4s"/></rect>`;
  for (const [name, more] of [["both", `width="2" style="width: 9px"`], ["style alone", `style="width: 9px"`], ["attribute alone", `width="2"`], ["neither", ""]]) for (const v of [`by="8"`, `to="8"`, `from="0" to="8" additive="sum"`, `from="0" to="8"`]) test(`${name}, ${v}`, at([1, 3, 5], sized(more, v), size));
  // the same for a property that is none of geometry: seen where it is inherited
  const wide = (root) => style(root.find("rect"), "stroke-width");
  for (const [name, more] of [["both", `stroke-width="2" style="stroke-width: 9px"`], ["style alone", `style="stroke-width: 9px"`]]) for (const v of [`by="8"`, `to="8"`]) test(`stroke-width, ${name}, ${v}`, at([1, 3, 5], `<rect id="r" x="1" y="1" width="2" height="2" ${more}><animate attributeName="stroke-width" ${v} dur="4s"/></rect>`, wide));
  // attributeName with a prefix
  const href = (root) => JSON.stringify(root.find("use").href.animVal);
  for (const n of ["xlink:href", "href", "foo:href", "xml:lang"]) test(`attributeName=${n}`, () => { const root = svg(`<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" width="20" height="20"><use href="#p"><set attributeName="${n}" to="#q"/></use><rect id="p" width="2" height="2"/><rect id="q" width="4" height="4"/></svg>`); root.pauseAnimations(); root.setCurrentTime(1); return href(root); });
}

{
  const own = (attributes) => rect(`<animate id="a" attributeName="x" ${attributes}/>`);
  const moved = (root) => { const m = root.find("rect").getCTM(); return `${near(m.e)},${near(m.f)}`; };
  const motion = (attributes) => `<rect x="0" y="0" width="2" height="2"><animateMotion ${attributes} dur="4s"/></rect>`;
  for (const p of ["M0,0 L8,0", "M0,0 L8,0 x", "M0,0 L8,0 L", "L8,0", "", "x", "M0,0 L8,0 L8,x"]) test(`motion path=${JSON.stringify(p)}`, at([1, 3], motion(`path="${p}"`), moved));
  test("motion path with an error beside from and to", at([1, 3], motion(`path="x" from="0,0" to="0,8"`), moved));
  // splines of a list, with and without keyTimes
  test("splines of values, no keyTimes", at([1, 2, 3], own(`values="10;20;30" calcMode="spline" dur="4s" keySplines=".5 0 .5 1;.5 0 .5 1"`)));
  test("splines of from and to, keyTimes", at([1, 2, 3], own(`from="10" to="20" calcMode="spline" dur="4s" keyTimes="0;1" keySplines=".5 0 .5 1"`)));
  test("splines of from and by, no keyTimes", at([1, 2, 3], own(`from="10" by="10" calcMode="spline" dur="4s" keySplines=".5 0 .5 1"`)));
  // a prefix, on an element whose attribute has one
  const used = (attributes, name) => () => { const root = svg(`<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" xmlns:q="http://www.w3.org/1999/xlink" width="20" height="20"><use ${attributes}><set attributeName="${name}" to="#q"/></use><rect id="p" width="2" height="2"/><rect id="q" width="4" height="4"/></svg>`); root.pauseAnimations(); root.setCurrentTime(1); return String(root.find("use").href.animVal); };
  for (const u of [`xlink:href="#p"`, `href="#p"`, `href="#p" xlink:href="#p"`, ""]) for (const n of ["xlink:href", "href", "q:href"]) test(`use ${u === "" ? "without" : u}, attributeName=${n}`, used(u, n));
  // the element that SVG has no more
  test("animateColor", at([2], `<rect x="1" y="1" width="2" height="2"><animateColor attributeName="x" from="3" to="5" dur="4s"/></rect>`));
  // a size that isn't there
  const size = (root) => near(root.find("rect").getBBox().width);
  for (const v of [`to="8"`, `by="8"`, `from="0" to="8" additive="sum"`, `from="2" to="8"`]) test(`no width, ${v}`, at([1, 3, 5], `<rect id="r" x="1" y="1" height="2"><animate attributeName="width" ${v} dur="4s"/></rect>`, size));
  for (const v of [`to="8"`, `by="8"`]) test(`no x, ${v}`, at([1, 3, 5], `<rect id="r" y="1" height="2" width="2"><animate attributeName="x" ${v} dur="4s"/></rect>`));
  // what an end gives that is set with a click in front of it
  test("a click list with a wrong one", after(rect(a(`begin="x y;click" dur="4s"`)), [1, click], [2]));
}

{
  const own = (attributes) => rect(`<animate id="a" attributeName="x" ${attributes}/>`);
  for (const k of ["0;1", "0;.5", ".5;1", "0;0", "0;.5;1", "x", "0;x", "", "0", "1;0", "-1;1", "0;2"]) for (const v of [`from="0" to="8"`, `values="0;8"`]) test(`keyTimes="${k}" ${v}`, at([1, 3], own(`${v} dur="4s" keyTimes="${k}"`)));
  for (const k of ["0;.25", "0;1", "0;.5;1", "x"]) for (const v of [`from="0" to="8"`, `values="0;8"`, `from="0" by="8"`]) test(`discrete keyTimes="${k}" ${v}`, at([1, 3], own(`${v} calcMode="discrete" dur="4s" keyTimes="${k}"`)));
  const filled = (root) => style(root.find("rect"), "fill");
  const painted = (fill, more) => `<rect x="1" y="1" width="2" height="2" fill="${fill}">${more}</rect>`;
  test("colors: a sum out of range", at([2], painted("rgb(200, 0, 0)", `<animate attributeName="fill" by="rgb(200, 0, 0)" dur="1s" fill="freeze"/>`), filled));
  test("colors: a sum out of range, and to above it", at([2], painted("rgb(200, 0, 0)", `<animate attributeName="fill" by="rgb(200, 0, 0)" dur="1s" fill="freeze"/><animate attributeName="fill" to="rgb(0, 0, 0)" dur="4s"/>`), filled));
  test("colors: a sum out of range, and a negative one above it", at([2], painted("rgb(200, 0, 0)", `<animate attributeName="fill" by="rgb(200, 0, 0)" dur="1s" fill="freeze"/><animate attributeName="fill" from="rgb(0, 0, 0)" to="rgb(100, 0, 0)" additive="sum" dur="4s"/>`), filled));
  const size = (name) => (root) => near(root.find("#e").getBBox()[name]);
  for (const [tag, name, more, read] of [["rect", "height", `width="2"`, "height"], ["circle", "r", "", "width"], ["ellipse", "rx", `ry="2"`, "width"], ["ellipse", "ry", `rx="2"`, "height"], ["svg", "width", `height="2"`, "width"], ["image", "width", `height="2"`, "width"]]) for (const v of [`to="8"`, `by="8"`]) test(`${tag} without ${name}, ${v}`, at([1, 3], `<${tag} id="e" ${more}><animate attributeName="${name}" ${v} dur="4s"/></${tag}>`, size(read)));
  const sized = (more, attributes) => `<rect id="e" x="1" y="1" height="2" ${more}><animate attributeName="width" ${attributes} dur="4s"/></rect>`;
  for (const v of [`from="0" to="8"`, `by="8"`]) test(`width by a rule of a style sheet, ${v}`, at([1, 3, 5], `<style>#e { width: 9px }</style>${sized(`width="2"`, v)}`, size("width")));
  const other2 = (attributes) => `<circle r="1"><animate id="b" attributeName="r" to="2" ${attributes}/></circle>`;
  test("begin=\"b. click\"", after(rect(a(`begin="b. click" dur="4s"`)) + other2(`dur="1s"`), [1, (root) => root.find("#b").dispatchEvent(new Event("click"))], [2]));
  test("begin=\"b .click\"", after(rect(a(`begin="b .click" dur="4s"`)) + other2(`dur="1s"`), [1, (root) => root.find("#b").dispatchEvent(new Event("click"))], [2]));
}

{
  const own = (attributes) => rect(`<animate id="a" attributeName="x" ${attributes}/>`);
  const spaces = () => { const root = svg(`<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" xmlns:q="http://www.w3.org/1999/xlink" width="20" height="20"><use xlink:href="#p"/></svg>`); return [root.lookupNamespaceURI("xlink"), root.lookupNamespaceURI("q"), [...root.attributes].map((a) => `${a.name}|${a.prefix}|${a.localName}|${a.namespaceURI}`).join(" ")].join(" ; "); };
  test("the namespaces of markup", spaces);
  const made = (prefix) => () => { const S = "http://www.w3.org/2000/svg", L = "http://www.w3.org/1999/xlink"; const root = svg(`<svg xmlns="${S}" width="20" height="20"><use><set to="#q"/></use><rect id="p" width="2" height="2"/><rect id="q" width="4" height="4"/></svg>`); root.setAttributeNS("http://www.w3.org/2000/xmlns/", "xmlns:xlink", L); const use = root.find("use"); use.setAttributeNS(L, "xlink:href", "#p"); root.find("set").setAttribute("attributeName", prefix); root.pauseAnimations(); root.setCurrentTime(1); return String(use.href.animVal); };
  for (const n of ["xlink:href", "href", "q:href"]) test(`made by a script, attributeName=${n}`, made(n));
}

{
  // White space around `from` and `to`, which the rules of the attribute take or don't take, and around a value of `values`.
  const show = (x) => x === null || x === undefined ? String(x) : typeof x !== "object" ? JSON.stringify(x) : "numberOfItems" in x ? `[${[...Array(x.numberOfItems).keys()].map((i) => { const one = x.getItem(i); return "value" in one ? one.value : "x" in one ? `${one.x} ${one.y}` : one.matrix.e; }).join()}]` : String(x);
  for (const [tag, name, a, b, member = name] of [["linearGradient", "gradientUnits", "objectBoundingBox", "userSpaceOnUse"], ["linearGradient", "spreadMethod", "pad", "repeat"], ["text", "lengthAdjust", "spacing", "spacingAndGlyphs"], ["marker", "orient", "0", "90", "orientAngle"], ["text", "rotate", "1", "3"],
    ["polygon", "points", "1,1", "3,3", "animatedPoints"], ["text", "x", "1", "3"], ["rect", "x", "1", "3"], ["rect", "class", "a", "b", "className"], ["a", "target", "a", "b"], ["use", "href", "#a", "#b"], ["feOffset", "result", "a", "b"]])
    for (const v of [`from=" ${a} " to=" ${b} "`, `to=" ${b} "`, `values=" ${a} ; ${b} "`]) test(`white space: ${tag} ${name} ${v}`, at([1, 3], `<filter><${tag} id="e"><animate attributeName="${name}" ${v} dur="4s"/></${tag}></filter>`.slice(...(tag.startsWith("fe") ? [0] : [8, -9])), (root) => { const x = root.find("#e")[member], v = x.animVal ?? x; return member === "orientAngle" ? String(v.value) : typeof v === "object" && "value" in v ? String(v.value) : show(v); }));
  for (const [name, a, b] of [["fill", "red", "lime"], ["visibility", "visible", "hidden"], ["fill-opacity", ".25", ".75"]]) for (const v of [`from=" ${a} " to=" ${b} "`, `to=" ${b} "`]) test(`white space: ${name} ${v}`, at([1, 3], `<rect id="e"><animate attributeName="${name}" ${v} dur="4s"/></rect>`, (root) => style(root.find("#e"), name)));
  for (const v of [`type="translate" from=" 1 " to=" 3 "`, `type="translate" to=" 3 "`]) test(`white space: ${v}`, at([1, 3], `<g id="e"><animateTransform attributeName="transform" ${v} dur="4s"/></g>`, (root) => String(root.find("#e").getCTM().e)));
  for (const v of [`from=" 1,1 " to=" 3,3 "`, `to=" 3,3 "`, `by=" 4,4 "`]) test(`white space: a motion ${v}`, at([1, 3], `<g id="e"><animateMotion ${v} dur="4s"/></g>`, (root) => near(root.find("#e").getCTM().e)));
}

{
  // What a geometry property with a style is animated from: the attribute, also one that isn't there or that is wrong.
  const box = (root) => { const b = root.find("#e").getBBox(); return [b.x, b.y, b.width, b.height].map(near).join(); };
  const base = { rect: `width="3" height="3"`, circle: `r="3"`, ellipse: `rx="3" ry="3"`, image: `width="3" height="3"` };
  for (const [tag, names] of [["rect", ["x", "y", "width", "height"]], ["circle", ["cx", "cy", "r"]], ["ellipse", ["rx", "ry", "cx"]], ["image", ["width"]]]) for (const name of names) for (const given of [`${name}="2" style="${name}: 9px"`, `style="${name}: 9px"`]) for (const v of [`by="4"`, `to="4"`])
    test(`${tag} with ${given}, ${v}`, at([1, 3, 5], `<${tag} id="e" ${base[tag].split(" ").filter((one) => !one.startsWith(`${name}=`)).join(" ")} ${given}><animate attributeName="${name}" ${v} dur="4s"/></${tag}>`, box));
  for (const given of [`x="1em"`, `x="q"`, `x=""`]) for (const s of ["", ` style="x: 9px"`]) test(`a rect with ${given}${s}, by="4"`, at([2, 5], `<rect id="e" width="1" height="1" ${given}${s}><animate attributeName="x" by="4" dur="4s"/></rect>`, box));
  for (const given of [`width="-3"`, `width="q"`, `width="auto"`]) test(`a rect with ${given}, by="4"`, at([2, 5], `<rect id="e" height="1" ${given}><animate attributeName="width" by="4" dur="4s"/></rect>`, (root) => near(root.find("#e").getBBox().width)));
  for (const given of [`fill="red" style="fill: blue"`, `style="fill: blue"`]) test(`a rect with ${given}, by="#020000"`, at([2, 5], `<rect id="e" ${given}><animate attributeName="fill" by="#020000" dur="4s"/></rect>`, (root) => style(root.find("#e"), "fill")));
}

{
  // Lists that an animation with `to` or `by` begins with, where there are none, and where there are fewer.
  const show = (l) => [...Array(l.numberOfItems).keys()].map((i) => { const one = l.getItem(i); return "value" in one ? one.value : `${one.x} ${one.y}`; }).join();
  const inside = (markup) => markup.startsWith("<feFunc") ? `<filter><feComponentTransfer>${markup}</feComponentTransfer></filter>` : markup.startsWith("<fe") ? `<filter>${markup}</filter>` : markup;
  for (const [tag, name, member, values] of [["text", "rotate", "rotate", ["3", "3 6"]], ["text", "x", "x", ["3", "3 6"]], ["text", "dx", "dx", ["3", "3 6"]], ["text", "dy", "dy", ["3"]], ["polygon", "points", "animatedPoints", ["3,3", "3,3 6,6"]], ["feFuncR", "tableValues", "tableValues", ["3", "3 6"]], ["feColorMatrix", "values", "values", ["3", "3 6"]], ["feConvolveMatrix", "kernelMatrix", "kernelMatrix", ["3", "3 6"]]])
    for (const given of ["", `${name}=""`, name === "points" ? `points="5,5"` : `${name}="5"`]) for (const v of values) for (const a of ["to", "by"]) test(`a list: ${tag} ${given || `without ${name}`}, ${a}="${v}"`, at([1, 3], inside(`<${tag} id="e" ${given}><animate attributeName="${name}" ${a}="${v}" dur="4s"/></${tag}>`), (root) => { const m = root.find("#e")[member]; return show(m.animVal ?? m); }));
}

{
  // `href` with and without a prefix, where either is there or both, and where one of them is animated or both.
  const used = (attributes, sets) => () => {
    const root = svg(`<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" width="20" height="20"><use id="e" ${attributes}>${sets.map(([name, to]) => `<set attributeName="${name}" to="${to}"/>`).join("")}</use><rect id="p" width="2" height="2"/><rect id="q" width="4" height="4"/><rect id="r" width="6" height="6"/></svg>`);
    root.pauseAnimations(); root.setCurrentTime(1);
    const e = root.find("#e"); return `${e.href.animVal} ${e.href.baseVal} ${e.getBBox().width}`;
  };
  for (const attributes of ["", `href="#p"`, `xlink:href="#p"`, `href="#p" xlink:href="#r"`]) for (const sets of [[["href", "#q"]], [["xlink:href", "#q"]], [["href", "#q"], ["xlink:href", "#r"]], [["xlink:href", "#r"], ["href", "#q"]]])
    test(`a use ${attributes || "without either"} with ${sets.map((one) => one.join(" ")).join(", ")}`, used(attributes, sets));
}
