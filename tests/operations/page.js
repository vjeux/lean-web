// What a browser runs the scripts with: the same functions as `lean-web-operations` gives them, and one answer for all cases, a line each: script, name, what it shows. A case that only our steps are asked
// has its name there, and no answer.
const files = (new URLSearchParams(location.search).get("files") ?? "shapes,strokes,boxes,markers,reflecting,pointers,paints,masks,filters,effects,backdrops,colors,blending,geometry,canvas,text,animation,smil,transforms,attributes,timing,markup,lists,sandwich,svgtext,textpictures,views,embedded,switches,links,svgscripts,svginterfaces,pathdata,viewspec,combining,styling").split(",");
let cases = [];
globalThis.test = (name, body) => cases.push([name, body]);
globalThis.internal = (name) => cases.push([name, null]);
// A name in a reference means the first element of the document that has it, so each case begins with a page that has nothing of the case before.
const added = [];
globalThis.svg = (markup) => {
  const root = document.importNode(new DOMParser().parseFromString(markup, "image/svg+xml").documentElement, true);
  document.body.append(root);
  added.push(root);
  return root;
};
Element.prototype.find = function (name) { return this.querySelector(name); };
// The color at 7/18 of the width and 19/30 of the height of each pixel, of a picture that is drawn `fine` times as large: no edge of the cases goes through these points, so nothing is mixed there.
let fine = 1, ahem = "";
globalThis.picture = async (element, width, height) => {
  const image = new Image();
  const copy = element.cloneNode(true);
  copy.setAttribute("viewBox", copy.getAttribute("viewBox") ?? `0 0 ${width} ${height}`);
  copy.setAttribute("width", width * fine);
  copy.setAttribute("height", height * fine);
  // A stroke that isn't scaled is measured on the screen, so it is made as many times wider as the picture is larger, and so are its dashes.
  for (const one of copy.querySelectorAll("[vector-effect]")) for (const [name, initial] of [["stroke-width", "1"], ["stroke-dasharray", null], ["stroke-dashoffset", null]]) {
    const given = one.getAttribute(name) ?? initial;
    if (given !== null) one.setAttribute(name, given.split(/[ ,]+/).map((n) => n * fine).join(" "));
  }
  // A picture has only the fonts that are in it.
  const isWritten = ahem !== "" && copy.querySelector("text") !== null;
  if (isWritten) copy.append(Object.assign(document.createElementNS("http://www.w3.org/2000/svg", "style"), { textContent: `@font-face { font-family: Ahem; src: url(${ahem}); }` }));
  image.src = "data:image/svg+xml," + encodeURIComponent(new XMLSerializer().serializeToString(copy));
  await image.decode();
  const canvas = new OffscreenCanvas(width * fine, height * fine);
  const context = canvas.getContext("2d");
  context.drawImage(image, 0, 0);
  if (isWritten) {
    await new Promise((done) => setTimeout(done, 40));
    context.clearRect(0, 0, canvas.width, canvas.height);
    context.drawImage(image, 0, 0);
  }
  const data = context.getImageData(0, 0, canvas.width, canvas.height).data;
  const out = [];
  const [right, down] = fine === 1 ? [0, 0] : [17, 28];
  for (let y = 0; y < height; y++) for (let x = 0; x < width; x++) {
    const at = 4 * ((y * fine + down) * canvas.width + x * fine + right);
    out.push([data[at], data[at + 1], data[at + 2], data[at + 3]].join(","));
  }
  return out.join(" ");
};
// What an `image` shows of a drawing for the fragment identifier in its address.
globalThis.viewed = (markup, fragment, width, height) => {
  const root = svg(`<svg xmlns="http://www.w3.org/2000/svg" width="${width}" height="${height}"><image width="${width}" height="${height}"/></svg>`);
  root.find("image").setAttribute("href", `data:image/svg+xml,${markup.replaceAll("%", "%25").replaceAll("#", "%23")}${fragment}`);
  return picture(root, width, height);
};
globalThis.color = (text) => {
  const one = document.createElement("i");
  one.style.color = "";
  one.style.color = text;
  if (one.style.color === "") return "";
  document.body.append(one);
  const value = getComputedStyle(one).color;
  one.remove();
  return value;
};
// What a property is for the elements with an attribute `t`, with a style sheet in the head, or with the one in the markup where `css` is null.
globalThis.cascaded = (css, markup, name) => {
  const sheet = document.createElement("style"), box = document.createElement("div");
  sheet.textContent = css ?? "";
  box.innerHTML = markup;
  document.head.append(sheet);
  document.body.append(box);
  const values = [...box.querySelectorAll("[t]")].map((e) => getComputedStyle(e).getPropertyValue(name)).join(" ");
  sheet.remove();
  box.remove();
  return values;
};
// The computed values of some properties for the elements with an attribute `t`, a list for each element.
globalThis.computed = (css, markup, names) => {
  const sheet = document.createElement("style"), box = document.createElement("div");
  sheet.textContent = css;
  box.innerHTML = markup;
  document.head.append(sheet);
  document.body.append(box);
  const values = [...box.querySelectorAll("[t]")].map((e) => names.map((name) => getComputedStyle(e).getPropertyValue(name)));
  sheet.remove();
  box.remove();
  return values;
};
// A property of the element `t` at first and after each step, which gets the elements with an `id` by their names.
globalThis.changing = (css, markup, name, steps) => {
  const sheet = document.createElement("style"), box = document.createElement("div");
  sheet.textContent = css;
  box.innerHTML = markup;
  document.head.append(sheet);
  document.body.append(box);
  const own = Object.fromEntries([...box.querySelectorAll("[id]")].map((e) => [e.id, e])), read = () => getComputedStyle(own.t).getPropertyValue(name), said = [read()];
  for (const step of steps) { step(own); said.push(read()); }
  sheet.remove();
  box.remove();
  return said.join(" ");
};
globalThis.mixed = (how, first, second) => color(`color-mix(${how}, ${first}, ${second})`);
// The sixteen elements of the matrix of two values of `transform` together, on a `rect` in a drawing that is 8 wide and 2 high: "between" them, or the second one on top of the first by "add" or "accumulate".
globalThis.combined = (how, first, second, progress = 0.5) => {
  const e = svg(`<svg xmlns="http://www.w3.org/2000/svg" width="8" height="2"><rect width="2" height="2"/></svg>`).find("rect"), isBetween = how === "between";
  if (!isBetween) e.style.transform = first;
  const frames = isBetween ? [{ transform: first }, { transform: second }] : [{ transform: second, composite: how }, { transform: second, composite: how }];
  const moving = e.animate(frames, { duration: 1000, fill: "both" });
  moving.pause();
  moving.currentTime = 1000 * progress;
  const value = getComputedStyle(e).transform;
  moving.cancel();
  return [...new DOMMatrix(value === "none" ? "" : value).toFloat64Array()].map((n) => +n.toFixed(3) + 0).join(" ");
};
// Halfway between two values of `translate`, `rotate` or `scale`, as the computed value is written, with three digits behind the point; or the second one on top of the first.
globalThis.individually = (how, name, first, second, progress = 0.5) => {
  const e = svg(`<svg xmlns="http://www.w3.org/2000/svg" width="8" height="2"><rect width="2" height="2"/></svg>`).find("rect"), isBetween = how === "between";
  if (!isBetween) e.style[name] = first;
  const moving = e.animate(isBetween ? [{ [name]: first }, { [name]: second }] : [{ [name]: second, composite: how }, { [name]: second, composite: how }], { duration: 1000, fill: "both" });
  moving.pause();
  moving.currentTime = 1000 * progress;
  const value = getComputedStyle(e)[name];
  moving.cancel();
  return value.replaceAll(/-?\d+\.\d+/g, (n) => String(+(+n).toFixed(3) + 0));
};
globalThis.hit = (root, x, y) => {
  const place = root.getBoundingClientRect();
  const found = document.elementFromPoint(place.left + x, place.top + y);
  return found === root ? "svg" : root.contains(found) ? found.id : "none";
};
// The language tag of an element and its direction, as selectors find them: no property of an element says either.
const tags = ["de", "fr", "it", "es", "en", "de-at"];
globalThis.languageOf = (element) => { const found = tags.filter((tag) => element.matches(`:lang(${tag})`)); return found.length === 0 ? "" : found.at(-1); };
globalThis.directionOf = (element) => element.matches(":dir(rtl)") ? "rtl" : element.matches(":dir(ltr)") ? "ltr" : "none";
globalThis.activate = (element) => { element.dispatchEvent(new MouseEvent("click", { bubbles: true, cancelable: true })); };
globalThis.focusable = (element) => { element.focus(); const has = document.activeElement === element; element.blur(); return has; };
// What each step gives once its events have come: a browser raises those of an animation some time behind what a script does.
globalThis.later = async (steps, read) => { const said = []; for (const step of steps) { step(); await new Promise((done) => requestAnimationFrame(() => setTimeout(done, 20))); said.push(read()); } return said.join(" | "); };
globalThis.style = (element, name) => getComputedStyle(element).getPropertyValue(name);
// Whether an element of HTML with a style, inside of one with another style, is a stacking context: what has `z-index: 1` in it goes above what stands behind it with `z-index: 0`, or it doesn't.
globalThis.stacks = (around, tag, style) => {
  const page = document.createElement("div");
  page.style.cssText = "position: fixed; left: 0; top: 0; width: 100px; height: 100px; z-index: 5";
  page.innerHTML = `<div style="${around}"><${tag} style="${style}"><b id="inside" style="position: absolute; left: 0; top: 0; width: 50px; height: 50px; z-index: 1"></b></${tag}></div><b id="behind" style="position: absolute; left: 0; top: 0; width: 50px; height: 50px; z-index: 0"></b>`;
  document.body.append(page);
  const found = document.elementFromPoint(25, 25).id;
  page.remove();
  return found === "behind";
};
(async () => {
  const lines = [];
  // What is written in Ahem needs it beside this page: it is `resources/fonts/ahem.ttf` of Skia.
  const inAhem = ["text", "svgtext", "textpictures"];
  let font = "";
  if (files.some((file) => inAhem.includes(file))) {
    document.fonts.add(await new FontFace("Ahem", "url(ahem.ttf)").load());
    const bytes = new Uint8Array(await (await fetch("ahem.ttf")).arrayBuffer());
    font = `data:font/ttf;base64,${btoa(Array.from(bytes, (byte) => String.fromCharCode(byte)).join(""))}`;
  }
  for (const file of files) {
    cases = [];
    ahem = inAhem.includes(file) ? font : "";
    const source = await (await fetch(`${file}.js`)).text();
    try { new Function(source)(); } catch (e) { lines.push([file, "the script", `${e}`].join("\t")); }
    for (const [name, body] of cases) {
      // A filter works on the pixels of the screen, so its pictures aren't drawn larger.
      fine = file === "filters" || file === "attributes" && /kernelMatrix/.test(name) || file === "effects" && /filter|fe[A-Z]|tile/.test(name) ? 1 : 45;
      if (body === null) { lines.push([file, name].join("\t")); continue; }
      while (added.length > 0) added.pop().remove();
      let shown;
      try { shown = String(await body()); } catch (e) { shown = `throws ${e.name}`; }
      lines.push([file, name, shown.replaceAll("\n", "⏎")].join("\t"));
    }
  }
  await fetch("/answer", { method: "POST", body: lines.join("\n") });
})();
