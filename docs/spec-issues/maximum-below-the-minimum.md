# A range whose maximum is below its minimum

**Section**: HTML (Review Draft of July 2026) §4.10.5.1.13, “When the element is suffering from an overflow, if the maximum is not less than the minimum, the user agent must set the element's value to a valid floating-point number that represents the maximum.”

**What the text says.** With `min="10" max="5"` nothing keeps a value of 30 in the range: it is no underflow, and the sentence about the overflow leaves this case out.

**The problem.** The default value is the minimum in this case, “unless the maximum is less than the minimum, in which case the default value is the minimum”, and a value below the minimum becomes the minimum too. Only one above both stays where it is, outside of the slider.

**A program.**

```js
const e = document.createElement("input");
e.type = "range"; e.min = "10"; e.max = "5"; e.value = "30"; log(e.value);
```

Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `10`. Run on Jan 2 2027.

**What the transcription does.** As the browsers: `correction maximum-below-the-minimum` in `spec-data/html/2026-07/corrections.txt`.

**Known elsewhere.** Not looked for yet.
