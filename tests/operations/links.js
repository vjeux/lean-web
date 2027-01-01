// The element `a` of SVG (SVG 2, 16.2 and 16.4.1): which one is a link, what its attributes say, and the parts of its address.
const doc = (markup) => svg(`<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" width="40" height="20">${markup}</svg>`);
const link = (attributes, name = "a") => doc(`<a ${attributes}><rect width="10" height="10"/></a>`).find(name);
const all = (e, names) => names.map((name) => { const v = e[name]; return typeof v === "object" && v !== null && "baseVal" in v ? `{${v.baseVal}}` : v === undefined ? "undefined" : JSON.stringify(v); }).join(" ");
const xlink = "http://www.w3.org/1999/xlink";
// Which one is a link.
const kinds = { "no reference": "", "a reference": `href="https://example.org/"`, "an empty reference": `href=""`, "a fragment": `href="#x"`, "a reference that is none": `href="http://["`, "a reference by xlink": `xlink:href="https://example.org/"`, "both": `href="https://example.org/a" xlink:href="https://example.org/b"`, "an empty one and one by xlink": `href="" xlink:href="https://example.org/b"` };
for (const [name, attributes] of Object.entries(kinds)) {
  test(`${name}: a link`, () => { const e = link(attributes); return [":link", ":any-link", ":visited"].map((s) => e.matches(s)).join(); });
  test(`${name}: the focus`, () => `${focusable(link(attributes))} ${link(attributes).tabIndex}`);
  test(`${name}: href`, () => { const e = link(attributes); return `${e.href.baseVal} ${e.href.animVal} ${e.href === e.href}`; });
}
test("the focus with a tabindex", () => `${focusable(link(`tabindex="0"`))} ${focusable(link(`tabindex="-1" href="#x"`))} ${link(`tabindex="3" href="#x"`).tabIndex}`);
test("href set on one without", () => { const e = link(""); e.href.baseVal = "#y"; return `${e.getAttribute("href")} ${e.getAttributeNS(xlink, "href")} ${e.matches(":link")}`; });
test("href set on one by xlink", () => { const e = link(`xlink:href="#x"`); e.href.baseVal = "#y"; return `${e.getAttribute("href")} ${e.getAttributeNS(xlink, "href")}`; });
test("href set on one with both", () => { const e = link(`href="#x" xlink:href="#z"`); e.href.baseVal = "#y"; return `${e.getAttribute("href")} ${e.getAttributeNS(xlink, "href")}`; });
test("href given as a String", () => { const e = link(`href="#x"`); try { e.href = "#y"; } catch (error) { return error.name; } return `${typeof e.href} ${e.getAttribute("href")}`; });
// What its attributes say.
const names = ["target", "download", "ping", "rel", "hreflang", "type", "referrerPolicy"];
test("the attributes of one without any", () => all(link(""), names));
test("the attributes of one with all", () => all(link(`target="_top" download="f" ping="p" rel="a b" hreflang="de" type="text/html" referrerpolicy="origin"`), names));
for (const name of ["download", "ping", "rel", "hreflang", "type"]) test(`${name} is set`, () => { const e = link(""); e[name] = " X "; return JSON.stringify([e.getAttribute(name), e[name]]); });
test("target is set", () => { const e = link(""); e.target.baseVal = "x"; return `${e.getAttribute("target")} ${e.target.animVal} ${e.target === e.target}`; });
for (const value of ["", "origin", "ORIGIN", "unsafe-url", "no-referrer", "strict-origin-when-cross-origin", "same-origin", "nothing", " origin"]) test(`referrerpolicy=${JSON.stringify(value)}`, () => { const e = link(`referrerpolicy="${value}"`); return JSON.stringify(e.referrerPolicy); });
test("referrerPolicy is set", () => { const e = link(""); e.referrerPolicy = "Origin"; return `${e.getAttribute("referrerpolicy")} ${e.referrerPolicy}`; });
test("referrerPolicy is set to one that is none", () => { const e = link(""); e.referrerPolicy = "x"; return `${e.getAttribute("referrerpolicy")} ${JSON.stringify(e.referrerPolicy)}`; });
test("relList", () => { const e = link(`rel="a  b a"`); return `${e.relList.length} ${[...e.relList]} ${e.relList.value} ${e.relList.contains("b")} ${e.relList === e.relList}`; });
test("relList is changed", () => { const e = link(`rel="a  b a"`); e.relList.add("c"); return `${e.getAttribute("rel")} ${e.rel}`; });
test("relList is set", () => { const e = link(""); e.relList = "x  y"; return `${e.getAttribute("rel")} ${e.relList.length}`; });
for (const token of ["noreferrer", "noopener", "opener", "nofollow", "NOOPENER", "x"]) test(`relList.supports ${token}`, () => link("").relList.supports(token));
// The parts of its address.
const parts = ["origin", "protocol", "username", "password", "host", "hostname", "port", "pathname", "search", "hash"];
for (const address of ["https://u:p@example.org:8080/a/b?c#d", "https://example.org:443", "HTTPS://EXAMPLE.org/%7Ea/../b", "mailto:a@b", "http://[", "data:text/plain,x#y", "blob:https://example.org/x"]) {
  test(`the parts of ${address}`, () => all(link(`href="${address}"`), parts));
  test(`the parts of ${address} by xlink`, () => all(link(`xlink:href="${address}"`), parts));
}
test("the parts of no address", () => all(link(""), parts));
const given = { protocol: "ftp", username: "x y", password: "z", host: "example.com:81", hostname: "example.net", port: "82", pathname: "q r", search: "s t", hash: "u v" };
for (const [name, value] of Object.entries(given)) {
  test(`${name} is set`, () => { const e = link(`href="https://u:p@example.org:8080/a/b?c#d"`); e[name] = value; return e.getAttribute("href"); });
  test(`${name} is set, by xlink`, () => { const e = link(`xlink:href="https://u:p@example.org:8080/a/b?c#d"`); e[name] = value; return `${e.getAttribute("href")} ${e.getAttributeNS(xlink, "href")}`; });
}
test("a part is set on one without an address", () => { const e = link(""); e.hash = "x"; return `${e.getAttribute("href")}`; });
test("a part is set on one with an address that is none", () => { const e = link(`href="http://["`); e.hash = "x"; return `${e.getAttribute("href")}`; });
test("an a as a String", () => String(link(`href="https://example.org/"`)));
// A click on it, and what is hit.
test("what is hit in a link", () => { const root = doc(`<a id="l" href="#x"><rect id="r" width="10" height="10"/></a>`); return `${hit(root, 5, 5)} ${hit(root, 15, 5)}`; });
test("a link in a link", () => { const root = doc(`<a id="l" href="#x"><a id="m" href="#y"><rect id="r" width="10" height="10"/></a></a>`); return `${hit(root, 5, 5)} ${root.find("#m").matches(":link")}`; });
test("a click that is heard", () => { const e = link(`href="#x"`), heard = []; e.addEventListener("click", (event) => { heard.push(event.type, event.cancelable, event.bubbles); event.preventDefault(); }); e.find("rect").dispatchEvent(new Event("click", { bubbles: true, cancelable: true })); return heard.join(); });
for (const name of ["view", "script", "image", "use", "linearGradient", "textPath", "feImage", "set", "mpath", "pattern", "filter"]) test(`href of ${name}`, () => { const e = doc(`<${name} href="#a" xlink:href="#b"/>`).find(name); return "href" in e ? `${e.href.baseVal} ${e.href.animVal}` : "none"; });
