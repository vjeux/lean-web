# An element that does nothing when it is clicked keeps the click all the same

**Section**: DOM (Review Draft of December 2026) §2.9, dispatch, steps 6.5, 6.9.6.1 and 6.9.8.2, with HTML (Review Draft of July 2026) §4.6.4, the activation behavior of an `a` or `area` element, step 1, and §4.11.2, the activation behavior of `summary` elements.

**What the text says.** A click activates one element: the target, or the closest element around it that has activation behavior. Each `a`, `area` and `summary` element has one, whatever its attributes are and wherever it stands. Its steps then ask whether there is something to do: “If _element_ has no `href` attribute, then return”, and “If this `summary` element is not the summary for its parent details, then return”.

**The problem.** So an `a` without `href` in a label, or in a link, swallows the click: nothing happens at all. On the other side every click inside a `summary` opens and closes the `details`, also one on a label or a `select` in it, which have no activation behavior of their own by the text, or one that the text leaves to the platform (§4.10.4).

**A program.**

```js
document.body.innerHTML = '<label><a id="a">an anchor</a><input type="checkbox"></label><details><summary><label id="l">a label</label></summary></details>';
document.getElementById("a").click();
document.getElementById("l").click();
console.log(document.querySelector("input").checked, document.querySelector("details").open);
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `true false`, run on Jan 1 2027. By the text it is `false true`. A `summary` that is for no `details` passes the click on, too, and in a `summary` they keep the clicks on a `label`, a `select`, a `textarea` and an `embed`. On other elements they differ: Chromium's `audio`, `video` and `img` with a map open the `details`, those of the other two don't.

All three also pass on the click on a button or a field that has nothing to do when it stands in a link, such as a `button` with the type `button`. There web-platform-tests assert what the text says (`dom/events/Event-dispatch-single-activation-behavior.html`, a `button` in a `label` in a link), and the transcription stays with the text.

They also go by what there is when the listeners have run, and DOM's steps by what there was before (steps 6.5, 6.9.6.1 and 12.1). A label whose control a listener takes away does nothing, and one that gets its control there clicks it, and not the `summary` or the label around it. Run on Jan 2 2027:

```js
const label = document.body.appendChild(document.createElement("label")), box = document.createElement("input");
box.type = "checkbox";
label.onclick = (event) => { if (event.target === label) label.append(box); };
label.click();
console.log(box.checked);
```

All three log `true`. HTML leaves the activation behavior of a label to the platform, so the text allows it, but DOM would ask before the listener whether there is any.

**What the transcription does.** DOM asks for the activation behavior of an element, and an `a`, `area`, `label` or `summary` element with nothing to do has none when an element around it has one (`GivesItsClickAway` in `spec-data/html/2026-07/clicks.notation`). Behind the listeners it asks once more, from the event's target on (`WhatIsActivatedBehindTheListeners` in `spec-data/dom/2026-12/more.notation`), and a checkbox or radio button is activated only if its steps in front of the listeners have run. That of a `summary` does nothing for a click on a `label`, `select`, `textarea` or `embed` in it. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
