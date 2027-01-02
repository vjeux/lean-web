# A step of a tenth

**Section**: HTML (Review Draft of July 2026) §4.10.5.3.8, “Constraint validation: When the element has an allowed value step, … and that number subtracted from the step base is not an integral multiple of the allowed value step, the element is suffering from a step mismatch”, and §4.10.5.4, `stepUp()`.

**What the text says.** The step is what the rules for parsing floating-point number values give for the attribute, and those give the IEEE 754 double that is nearest to the decimal (§2.3.4.3).

**The problem.** The double for `0.1` is a little more than a tenth, and the one for `0.3` a little less than three tenths. So with `step="0.1"` no value but 0 is a multiple of the step by the letter of the text, and `0.3` is a step mismatch.

**A program.**

```js
const e = document.createElement("input");
e.type = "number"; e.step = "0.1"; e.value = "0.3";
log(e.validity.stepMismatch); e.stepUp(); log(e.value);
```

Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `false` and `0.4`. Run on Jan 2 2027.

**What the transcription does.** As the browsers: it calculates with the decimal that stands for the double, its shortest one (ECMA-262 §6.1.6.1.20), exactly: `TheNumberThatIsWritten` in `spec-data/html/2026-07/input-values.notation`.

**Known elsewhere.** Not looked for yet.
