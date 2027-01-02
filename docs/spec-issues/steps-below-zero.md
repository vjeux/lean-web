# Steps below zero

**Section**: HTML (Review Draft of July 2026) §4.10.5.4, “The `stepDown`(_n_) and `stepUp`(_n_) methods, when invoked, must run the following algorithm”, steps 7 and 10.

**What the text says.** Step 7: a value that is no step goes to the next one in the direction of the method, whatever _n_ is; one that is a step goes _n_ steps further. Step 10: “If either the method invoked was the `stepDown()` method and _value_ is greater than _valueBeforeStepping_, or the method invoked was the `stepUp()` method and _value_ is less than _valueBeforeStepping_, then return.”

**The problem.** _n_ is a `long` and can be negative. By step 10 `stepUp(-1)` never changes anything, though step 7 has calculated the value one step down. With `n` zero a value between two steps still moves, and with `n` above 1 it moves once.

**A program.**

```js
const go = (how, value, n) => { const e = document.createElement("input"); e.type = "number"; e.step = "2"; e.value = value; e[how](n); return e.value; };
log(go("stepUp", "4", -1), go("stepDown", "4", -1), go("stepUp", "5", 0), go("stepUp", "5", 2), go("stepDown", "5", 2));
```

Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `2 6 5 8 2`. By the text it is `4 4 6 6 4`. Run on Jan 2 2027.

**What the transcription does.** As the browsers: a number below zero goes the other way, zero goes nowhere, and a value between two steps goes to the nearest one as the first of the steps. `correction steps-below-zero` in `spec-data/html/2026-07/corrections.txt`.

**Known elsewhere.** Not looked for yet.
