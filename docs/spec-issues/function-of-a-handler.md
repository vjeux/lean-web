# The function that the text of a content attribute makes

**Section**: HTML (Review Draft of July 2026) §8.1.8.1, get the current value of the event handler, steps 3.7, 3.9, 3.11 and 3.12, beside ECMA-262 §15.2.1 and §20.2.1.1.1, and SVG 2 §15.8.

**What the text says, and what it needs.** The text of `onclick` becomes a function by OrdinaryFunctionCreate. Four things are left out that `new Function` does, or that another sentence says.

| Step | What is there | What is read | What shows it |
|---|---|---|---|
| 3.7 | “If _body_ is not parsable as _FunctionBody_ or if parsing detects an early error” | the rules for the parameters with the body, and for `super`, as well | a function's early errors are those of its whole text (ECMA-262 §15.2.1), and CreateDynamicFunction parses that for them (§20.2.1.1.1, steps 22 to 24). `let event = 1` and `super.x` are bodies without an error |
| 3.9 | the one argument is called `event` | `evt`, for an element of SVG | “the name of the Event object is `evt`” in an event attribute (SVG 2 §15.8), which follows “the same requirements as for event handler content attributes” |
| 3.11 | [[ScriptOrModule]] is set, and nothing more | the function gets its name and is a constructor | “function onclick(event)” in its own text has a name and a `prototype`. OrdinaryFunctionCreate gives neither: what calls it does (ECMA-262 §10.2.3) |
| 3.12 | the value is an `EventHandler` callback function | one of the type that the attribute has | the note in the processing algorithm relies on it: for `onbeforeunload` “the event handler IDL attribute's type will be `OnBeforeUnloadEventHandler`, so _return value_ will have been coerced into either null or a `DOMString`” |

**A program.**

```js
const element = document.createElement("div"), g = document.createElementNS("http://www.w3.org/2000/svg", "g");
element.setAttribute("onclick", "let event = 1");
console.log(element.onclick);
element.setAttribute("onclick", "this.x = 1");
console.log(element.onclick.name, new element.onclick().x);
g.setAttribute("onclick", "this.x = 1");
console.log(String(g.onclick));
document.body.setAttribute("onbeforeunload", "return 5");
const event = document.createEvent("BeforeUnloadEvent");
event.initEvent("beforeunload", false, true);
dispatchEvent(event);
console.log(typeof event.returnValue);
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit report a *SyntaxError* and log `null`, then `onclick 1`, `function onclick(evt) {` with the text and `}` on lines of their own, and `string`. Run on Jan 1 2027.

**What the transcription does.** Each place has its correction in `spec-data/html/2026-07/corrections.txt` under the name of this page. [DIFFERENCES.md](../../DIFFERENCES.md) lists them. One more thing is run without a correction: OrdinaryFunctionCreate takes a _privateEnv_ since ES2022, which the list of arguments doesn't have, and it is *null*.

**Known elsewhere.** Not looked for yet.
