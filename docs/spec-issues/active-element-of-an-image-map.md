# The active element when an `area` has the focus

**Section**: HTML (Review Draft of July 2026) §6.6.2, the table of focusable areas, with §6.6.6, the `activeElement` getter steps, step 1.

**What the text says.** The shapes of `area` elements are focusable areas, and the DOM anchor of each is the `img` element. `activeElement` begins with the DOM anchor of the focused area.

**The problem.** By the text the image is the active element, although `focus` is fired at the `area`. In the browsers the `area` is.

**A program.**

```js
document.body.innerHTML = '<map name="m"><area href="#" coords="0,0,9,9"></map><img usemap="#m" alt="" width="9" height="9" src="data:image/gif;base64,R0lGODlhAQABAAAAACwAAAAAAQABAAA=">';
document.querySelector("area").focus();
console.log(document.activeElement.localName);
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `area`, run on Jan 1 2027. By the text it is `img`. WPT's `dom/nodes/moveBefore/moveBefore-image-map.html` expects the `area`, too.

**What the transcription does.** `activeElement` begins with the `area` of the shape, which has the focus from before its `focus` event is fired. The correction is in `spec-data/html/2026-07/corrections.txt`, `active-element-of-an-image-map`, and [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
