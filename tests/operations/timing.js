// What SMIL Animation's sections on times say where the browsers and the steps could go different ways: what is over when it's resolved, what a restart clears, which end an interval keeps, the order of
// two that begin together, and how attributes are written. The clock is stopped and set.
const doc = (markup) => svg(`<svg xmlns="http://www.w3.org/2000/svg" width="20" height="20">${markup}</svg>`);
const near = (n) => String(Math.round(n * 1e4) / 1e4 + 0);
const asked = (body) => { try { return body(); } catch (e) { return e.name; } };
const start = (element) => asked(() => near(element.getStartTime()));
const x = (root) => near(root.find("rect").getBBox().x);
const rect = (more) => `<rect id="r" x="1" y="1" width="2" height="2">${more}</rect>`;
const a = (attributes) => `<animate id="a" attributeName="x" from="0" to="8" ${attributes}/>`;
const other = (attributes, id = "b") => `<circle r="1"><animate id="${id}" attributeName="r" to="2" ${attributes}/></circle>`;
const click = (root) => root.find("rect").dispatchEvent(new Event("click", { bubbles: true }));
// The value at some times, one after the other.
const at = (times, markup, read = x) => () => { const root = doc(markup); root.pauseAnimations(); return times.map((t) => { root.setCurrentTime(t); return read(root); }).join(" | "); };
// The value and the begin after each step, which is a time and what is done then.
const after = (markup, ...own) => () => { const root = doc(markup); return later([() => { root.pauseAnimations(); root.setCurrentTime(0); }, ...own.map(([time, step]) => () => { root.setCurrentTime(time); if (step !== undefined) step(root); })], () => `${x(root)} ${start(root.find("#a"))}`); };
const heard = (element) => { const list = []; for (const type of ["beginEvent", "endEvent", "repeatEvent"]) element.addEventListener(type, () => list.push(type.slice(0, -5))); return list; };

// 3.3.7: “all events and DOM methods calls in the past are cleared”, also when their time is still to come.
test("a past click for a later begin, and a restart between", after(rect(a(`begin="0s;4s;click+5s" dur="2s"`)), [1, click], [4.5], [6.5]));
test("a past click for a later end, and a restart between", after(rect(a(`begin="0s;4s" dur="3s" end="click+5s"`)), [1, click], [4.5], [6.5]));
test("a past beginElementAt for a later begin, and a restart between", after(rect(a(`begin="0s;4s" dur="2s"`)), [1, (root) => root.find("#a").beginElementAt(5)], [4.5], [6.5]));
test("a past endElementAt for a later end, and a restart between", after(rect(a(`begin="0s;4s" dur="3s"`)), [1, (root) => root.find("#a").endElementAt(5)], [4.5], [6.5]));
test("one click for two begins", after(rect(a(`begin="0s;click+2s;click+6s" dur="1s"`)), [1, click], [3.5], [7.5]));
test("one click for two begins, and a begin of the list between", after(rect(a(`begin="0s;click+2s;5s" dur="1s"`)), [1, click], [3.5], [5.5]));

// 3.2.1: a begin that is over when it's resolved.
test("a syncbase that comes too late, frozen", after(rect(a(`begin="b.begin-5s" dur="2s" fill="freeze"`)) + other(`begin="r.click" dur="9s"`), [6, click], [6.5]));
test("a syncbase that comes too late", after(rect(a(`begin="b.begin-5s" dur="2s"`)) + other(`begin="r.click" dur="9s"`), [6, click], [6.5]));
test("a click that comes too late, frozen", after(rect(a(`begin="click-5s" dur="2s" fill="freeze"`)), [6, click], [6.5]));
test("a syncbase that comes late, and not too late", after(rect(a(`begin="b.begin-1s" dur="4s"`)) + other(`begin="r.click" dur="9s"`), [6, click], [6.5]));
test("a syncbase whose own begin was in the past, frozen", after(rect(a(`begin="b.begin" dur="2s" fill="freeze"`)) + other(`begin="r.click-3s" dur="9s"`), [6, click], [6.5]));
test("a syncbase that is known from the start and over, frozen", after(rect(a(`begin="b.begin-5s" dur="2s" fill="freeze"`)) + other(`begin="6s" dur="9s"`), [3], [6.5]));

// 3.6.8: the end that an interval was found with is its end, whatever a change lets look for it again.
const unchanged = (attributes) => () => { const root = doc(rect(a(attributes))); let list; return later([() => { root.pauseAnimations(); root.setCurrentTime(1); }, () => root.setCurrentTime(4.5), () => { list = heard(root.find("#a")); click(root); }, () => root.setCurrentTime(4.8)], () => list === undefined ? "not yet" : `${x(root)} ${start(root.find("#a"))}${list.map((one) => ` ${one}`).join("")}`); };
test("a click that changes nothing in the second interval", unchanged(`begin="0s;2s;click+9s" dur="10s" end="2s;5s"`));
test("a click for a later end in the second interval", unchanged(`begin="0s;2s" dur="10s" end="2s;click+9s;5s"`));
test("a click that changes nothing behind an interval in front of the document's begin", unchanged(`begin="-1s;0s;click+9s" dur="10s" end="0s;5s"`));
test("a click that changes nothing in the third interval", unchanged(`begin="0s;2s;4s;click+9s" dur="10s" end="2s;4s;6s"`));

// 3.6.4: a click while it plays.
test("a click for a later begin while it plays, whenNotActive", after(rect(a(`begin="0s;click+3s" dur="4s" restart="whenNotActive"`)), [2, click], [4.5], [6]));
test("a click for a later begin while it plays, never", after(rect(a(`begin="0s;click+3s" dur="4s" restart="never"`)), [2, click], [4.5], [6]));
test("beginElementAt for a later begin while it plays, whenNotActive", after(rect(a(`begin="0s" dur="4s" restart="whenNotActive"`)), [2, (root) => root.find("#a").beginElementAt(3)], [4.5], [6]));
test("an end before the begin, and a click for an end", after(rect(a(`begin="2s" dur="4s" end="1s;click"`)), [3], [4, click], [5]));

// 3.6.6: an end that changes, and what begins with it.
test("an end that moves into an interval that plays", after(rect(a(`begin="0s;b.end" dur="20s"`)) + other(`begin="0s" dur="9s" end="r.click+1s"`), [3, click], [5], [10]));
test("an end that moves into an interval that plays, whenNotActive", after(rect(a(`begin="0s;b.end" dur="20s" restart="whenNotActive"`)) + other(`begin="0s" dur="9s" end="r.click+1s"`), [3, click], [5], [10]));
test("an end that moves out of an interval", after(rect(a(`begin="0s;b.end" dur="6s"`)) + other(`begin="0s;r.click" dur="5s"`), [3, click], [5.5], [7], [9]));
test("a syncbase that begins while it plays", after(rect(a(`begin="0s;b.begin+2s" dur="20s"`)) + other(`begin="r.click" dur="9s"`), [3, click], [6]));

// 3.5: the order of those that begin together.
const three = (first, second, third) => rect(`<set id="A" attributeName="x" to="5" begin="${first}"/><set id="B" attributeName="x" to="6" begin="${second}"/><set id="C" attributeName="x" to="7" begin="${third}"/>`);
internal("the order of three, the first begins with the third", at([1], three("C.begin", "0s", "0s")));
test("the order of three, the first begins with the second", at([1], three("B.begin", "0s", "0s")));
test("the order of three, the second begins with the third", at([1], three("0s", "C.begin", "0s")));
internal("the order of three at 2 seconds, the first begins with the third", at([3], three("C.begin", "2s", "2s")));
test("the order of two, the first begins with the second", at([1], rect(`<set id="A" attributeName="x" to="5" begin="C.begin"/><set id="C" attributeName="x" to="7" begin="0s"/>`)));
test("the order of one that a click begins in the past", after(rect(`<set attributeName="x" to="5" begin="1s" dur="10s"/><set id="a" attributeName="x" to="6" begin="click-5s" dur="10s"/>`), [3, click], [3.5]));
test("the order of one that a click begins at the same time, first in the document", after(rect(`<set id="a" attributeName="x" to="6" begin="click-2s" dur="10s"/><set attributeName="x" to="5" begin="1s" dur="10s"/>`), [3, click], [3.5]));

// 3.3.3: `min` and a restart.
test("min 6s and a restart in it", at([1, 2.5, 3.5, 4.5], rect(a(`begin="0s;3s" dur="2s" min="6s" fill="freeze"`))));
test("min 5s of two repeats, frozen", at([0.5, 1, 2.5, 5.5], rect(a(`dur="1s" repeatCount="2" min="5s" fill="freeze"`))));
test("max 0 is no value", at([1, 3], rect(a(`dur="4s" max="0"`))));

// 3.2.2, 3.2.3: without a simple duration, and errors.
for (const [name, attributes] of [["splines", `from="0" to="8" keyTimes="0;1" calcMode="spline" keySplines="0 0 1 1"`], ["splines with an error", `from="0" to="8" keyTimes="0;1" calcMode="spline" keySplines="x"`], ["too few splines", `values="5;6;7" calcMode="spline" keySplines="0 0 1 1"`],
  ["no splines", `values="5;6;7" calcMode="spline"`], ["one value and no splines", `values="5" keyTimes="0" calcMode="spline" keySplines=""`], ["keyTimes with an error", `values="5;6;7" keyTimes="x"`], ["too many keyTimes", `values="5;8" keyTimes="0;.5;1"`], ["discrete", `values="5;8" calcMode="discrete"`]])
  test(`no duration, ${name}`, at([1], rect(`<animate attributeName="x" ${attributes}/>`)));
for (const [name, attributes] of [["keySplines with an error, linear", `from="0" to="8" keyTimes="0;1" keySplines="x"`], ["paced with keyTimes that are wrong", `values="0;8" calcMode="paced" keyTimes="x"`], ["paced, the first two are the same", `values="5;5;8" calcMode="paced"`], ["paced, all are the same", `values="5;5;5" calcMode="paced"`],
  ["a to animation with keyTimes, discrete", `to="9" keyTimes="0;.5" calcMode="discrete"`], ["a to animation with one of keyTimes, discrete", `to="9" keyTimes="0" calcMode="discrete"`], ["a to animation with a sum", `to="9" additive="sum"`], ["a by animation that replaces", `by="4" additive="replace"`], ["values that are empty, and from and to", `values="" from="0" to="8"`]])
  test(name, at([1, 2.5, 3], rect(`<animate attributeName="x" ${attributes} dur="4s"/>`)));
for (const values of ["0;8;;4", ";0;8", "0; ;8"]) test(`values=${JSON.stringify(values)}`, at([1, 3], rect(`<animate attributeName="x" values="${values}" dur="4s"/>`)));
for (const splines of [".5 0 .5.9", ".5,0,.5,.9", ".5 , 0 , .5 , .9", ".5,,0,.5,.9", ".5 0 .5 9e-1", "+.5 0 .5 .9", ".5 0 .5 .9,"]) test(`keySplines=${JSON.stringify(splines)}`, at([1], rect(`<animate attributeName="x" from="0" to="8" dur="4s" calcMode="spline" keyTimes="0;1" keySplines="${splines}"/>`)));
for (const times of ["0;+1", "0;1e0", "0;100%", "-0;1", "0;1."]) test(`keyTimes=${JSON.stringify(times)}`, at([1], rect(`<animate attributeName="x" from="0" to="8" dur="4s" keyTimes="${times}"/>`)));

// SVG 2 §4.2: how a word in an attribute is written.
for (const [name, values, attributes, times] of [["additive", ["SUM", " sum", "sum/**/"], `dur="4s"`, [1]], ["accumulate", ["SUM", " sum"], `dur="4s" repeatCount="2"`, [5]], ["restart", ["NEVER", " never", "WhenNotActive"], `begin="0s;2s" dur="4s"`, [3]], ["fill", ["FREEZE", "freeze "], `dur="4s"`, [5]],
  ["dur", ["INDEFINITE", " indefinite "], ``, [1]], ["repeatCount", ["INDEFINITE", " indefinite "], `dur="4s"`, [5]], ["repeatDur", ["INDEFINITE", " indefinite "], `dur="4s"`, [5]], ["max", ["INDEFINITE", " indefinite "], `dur="4s"`, [1]], ["end", ["INDEFINITE", " indefinite "], `dur="4s"`, [1, 5]]])
  for (const value of values) test(`${name}=${JSON.stringify(value)}`, at(times, rect(a(`${attributes} ${name}="${value}"`))));
for (const mode of ["SPLINE", "PACED", " paced", " discrete ", "Discrete"]) test(`calcMode=${JSON.stringify(mode)}`, at([1], rect(`<animate attributeName="x" values="0;1;8" dur="4s" calcMode="${mode}" keyTimes="0;.5;1" keySplines="1 0 0 1;1 0 0 1"/>`)));
for (const type of ["translate", "Translate", "SCALE", " scale"]) test(`type=${JSON.stringify(type)}`, at([1], rect(`<animateTransform attributeName="transform" type="${type}" from="0" to="8" dur="4s"/>`), (root) => { const m = root.find("rect").getCTM(); return [m.a, m.b, m.c, m.d, m.e, m.f].map(near).join(" "); }));

// 3.6.7: clock values, and the parts of a list.
for (const dur of [".5s", ".4min", "1.s", "4.ms", "00:04", "0:04", "0:60", "1:00:04", "4S", "4 s", "4sec", "4m", "+4s", "4e0s", "4.0", "4s "]) test(`dur=${JSON.stringify(dur)}`, at([0.25, 1, 3], rect(a(`dur="${dur}"`))));
for (const begin of ["b .begin", "b. begin", "b.beg in", "b.begin + 1s", "b.begin +1 s", "in definite", "b.begin 1s", "b.begin+", "+", "b.begin+-1s", "b.begin+ +1s", "1;;2", ";", ""]) test(`begin=${JSON.stringify(begin)}`, at([0.5, 2.5], rect(a(`begin="${begin}" dur="4s"`)) + other(`begin="0s" dur="9s"`)));
for (const [name, begin, id] of [["a dot and no backslash", "b.c.begin", "b.c"], ["a dot behind a backslash", "b\\.c.begin", "b.c"], ["a hyphen", "b-c.begin", "b-c"], ["a hyphen behind a backslash", "b\\-c.begin", "b-c"], ["the first part alone", "b.c.begin", "b"],
  ["wallclock", "wallclock.begin", "wallclock"], ["wallclocks", "wallclocks.begin", "wallclocks"], ["indefinite", "indefinite.begin", "indefinite"], ["accessKey", "accessKey.begin", "accessKey"]]) test(`an id with ${name}`, at([1], rect(a(`begin="${begin}" dur="4s"`)) + other(``, id)));
for (const end of ["nosuch.end;1s", "r.end;1s", "nosuch.end;4s"]) test(`begin="2s" end="${end}"`, at([1, 3, 5], rect(a(`begin="2s" dur="4s" end="${end}"`))));

// Asked behind machine's reading: what a negative offset from a syncbase means before its begin, which times a restart clears, and values that no attribute takes.
test("a syncbase that is known from the start, with an offset longer than the duration, and not over", at([0, 0.5, 1, 2], rect(a(`begin="b.begin-2.5s" dur="2s" fill="freeze"`)) + other(`begin="2s" dur="9s"`)));
test("a syncbase that begins later, with an offset longer than the duration, and not over", after(rect(a(`begin="b.begin-3s" dur="2.5s" fill="freeze"`)) + other(`begin="r.click+1s" dur="9s"`), [6, click], [6.2], [7]));
test("an end that moves so that what begins with it is over", after(rect(a(`begin="b.end-5s" dur="2s" fill="freeze"`)) + other(`begin="0s" dur="20s" end="r.click"`), [10, click], [10.5], [16]));
test("an end that is found so late that what begins with it is over", after(rect(a(`begin="b.end-5s" dur="2s" fill="freeze"`)) + other(`begin="0s" end="r.click"`), [10, click], [10.5], [16]));
test("a click that is now and comes again 3 seconds later, the second time", after(rect(a(`begin="click;click+3s" dur="1s"`)), [1, click], [2.5], [10, click], [10.5], [13.5]));
test("a click for an end 3 seconds later, and one that begins again", after(rect(a(`begin="0s;click" dur="8s" end="click+3s"`)), [1, click], [2, click], [4.5], [6]));
test(`no duration, two values at 0`, at([1], rect(`<animate attributeName="x" values="5;6;7" keyTimes="0;0;1"/>`)));
test(`no duration, a discrete one with keyTimes that are wrong`, at([1], rect(`<animate attributeName="x" values="5;6;7" keyTimes="0;2;3" calcMode="discrete"/>`)));
for (const [name, value] of [["x", "b"], ["x", ""], ["x", "4 5"], ["x", "inherit"], ["width", "-1"], ["width", "auto"]]) test(`set ${name} to="${value}"`, at([1], rect(`<animate attributeName="${name}" from="0" to="8" dur="4s"/><set attributeName="${name}" to="${value}"/>`), (root) => near(root.find("rect").getBBox()[name])));
for (const value of ["xyz", "", "inherit", "currentColor", "none"]) test(`set fill to="${value}"`, at([1], `<g fill="blue" color="lime"><rect id="r" width="2" height="2" fill="red"><set attributeName="fill" to="${value}"/></rect></g>`, (root) => style(root.find("rect"), "fill")));
for (const end of ["1s;;", ";1s", "1s; ;", ";", "", "b c", ";b c"]) test(`begin="2s" end=${JSON.stringify(end)}`, at([1, 3, 7], rect(a(`begin="2s" dur="4s" end="${end}"`))));
for (const begin of [";2s", "2s;;", "2s;b c", "b c;2s", " ", "; ;"]) test(`begin=${JSON.stringify(begin)} dur="4s"`, at([1, 3, 7], rect(a(`begin="${begin}" dur="4s"`))));


// 3.6.5: a link to an animation seeks the document to its begin, or begins it now. The first four are the text's own example.
const linked = (markup, link, ...own) => () => { const root = doc(`${markup}<a id="l" href="${link}"><text/></a>`); return later([() => { root.pauseAnimations(); root.setCurrentTime(0); }, ...own.map(([time, step]) => () => { root.setCurrentTime(time); step(root); })], () => `${near(root.getCurrentTime())} ${start(root.find(link))}`); };
const follow = (root) => activate(root.find("#l"));
const abcd = `<rect id="r" width="2" height="2"><animate id="A" attributeName="x" to="9" begin="10s" dur="1s"/><animate id="B" attributeName="x" to="9" begin="A.begin+5s" dur="1s"/><animate id="C" attributeName="x" to="9" begin="click" dur="1s"/><animate id="D" attributeName="x" to="9" begin="C.begin+5s" dur="1s"/></rect>`;
test("a link to one that begins 5 seconds behind another", linked(abcd, "#B", [2, follow]));
test("a link to one that waits for a click", linked(abcd, "#D", [2, follow]));
test("a link to one that waits for a click, behind the click at 25", linked(abcd, "#D", [25, click], [40, follow]));
test("a link to one that waits for a click, behind clicks at 25 and 60", linked(abcd, "#D", [25, click], [60, click], [61, follow]));
test("a link to one that plays", linked(rect(`<set id="D" attributeName="x" to="9" begin="3s;8s" dur="4s"/>`), "#D", [9, follow]));
test("a link to one that is over", linked(rect(`<set id="D" attributeName="x" to="9" begin="3s;8s" dur="1s"/>`), "#D", [12, follow]));
// A seek back behind two clicks: the first one is cleared when the second begins the element again, and its interval plays again.
test("back behind two clicks", after(rect(a(`begin="click" dur="2s"`)), [1, click], [5, click], [0.5], [2], [6]));
test("back behind two clicks that begin and end", after(rect(a(`begin="click" dur="9s" end="click" restart="whenNotActive"`)), [1, click], [3, click], [5, click], [0.5], [2], [4], [6]));
test("back behind two clicks, and what depends on them", after(rect(a(`begin="b.begin+1s" dur="1s"`)) + other(`begin="r.click" dur="1s"`), [1, click], [5, click], [0.5], [2.5], [6.5]));
test("back behind a click that is over, and in front of one for later", after(rect(a(`begin="click;click+4s" dur="2s"`)), [1, click], [2], [5.5], [0.5], [1.5], [5.5]));
test("back behind two clicks, twice", after(rect(a(`begin="click" dur="2s"`)), [1, click], [5, click], [0.5], [2], [6], [0.5], [2], [6]));
