# Which radio button stays checked when several change at once

**Section**: HTML (Review Draft of July 2026) §4.10.5.1.15, the list behind “When any of the following phenomena occur”, with the input activation behavior of the Radio Button state, and §4.10.5, the legacy-canceled-activation behavior for `input` elements, step 2.

**What the text says.** When one of five things happens to a checked radio button (its checkedness is set to true “for whatever reason”, its name, its form owner or its type changes, or it becomes connected), “the checkedness state of all the other elements in the same radio button group must be set to false”. A group has the buttons of one tree, whether that is a document or not. A click fires `input` and `change`, and one that is canceled checks the button again that was checked before, if it is still in the group.

**The problem.** All three browsers do otherwise in four places.

1. Two checked buttons that are inserted together become connected together. By the text the steps for the first one uncheck the second, so the first stays checked. In the browsers it is the last.
2. In a tree that is no document, and without a form, the text has the same rule as in a document. In the browsers only setting the checkedness of one that isn't checked unchecks the others there, and a name, a type or an insertion does nothing.
3. A click on a button that is checked already fires `input` and `change` by the text, and `click` alone in the browsers.
4. A click that is canceled checks the button from before again in the browsers also when it is in another tree by now.

**A program.**

```js
const p = document.createElement("p");
p.innerHTML = '<input type="radio" name="n" checked><input type="radio" name="n" checked>';
console.log([...p.children].map((e) => e.checked));
document.body.append(p);
console.log([...p.children].map((e) => e.checked));
p.lastChild.onchange = () => console.log("change");
p.lastChild.click();
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `[true, true]` and `[false, true]` and no `change`, run on Jan 1 2027. By the text it is `[true, true]`, `[true, false]`, and a `change`.

**What the transcription does.** A button that is still to come with the one whose steps run is left as it is; the phenomena but the first count in a document or a form alone; setting the checkedness to what it is does nothing; a button that was checked tells nobody of a click; and a canceled click asks only for the name and the form. The corrections are in `spec-data/html/2026-07/corrections.txt`, `radio-buttons-that-change-together`, and [DIFFERENCES.md](../../DIFFERENCES.md) lists them.

**Known elsewhere.** Not looked for yet.
