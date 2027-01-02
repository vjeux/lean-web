# An `auxclick` is to activate its target, and DOM activates only for a `click`

**Section**: Pointer Events (Working Draft of December 17 2026) §11.4.1 `auxclick`, beside DOM (Review Draft of December 2026) §2.9 Dispatching events, step 5 of dispatch.

**What the text says.** Under “Typical default actions of the `auxclick` event type” Pointer Events has: “If the target has associated activation behavior, the default action MUST be to execute that activation behavior.” It says the same of `click` (§11.4.2).

**The problem.** What runs an activation behavior is DOM's dispatch, and it does so for one type: “Let _isActivationEvent_ be true, if _event_ is a `MouseEvent` object and _event_'s `type` attribute is ‘`click`’”. No step of either text, and none of HTML, activates something for an `auxclick`. So by one a click with the middle button opens a link, checks a checkbox and resets a form, and by the other it does nothing.

**A program.**

```js
const label = document.createElement("label"), button = label.appendChild(document.createElement("button"));
button.type = "button";
let clicks = 0;
button.onclick = () => clicks++;
document.body.append(label);
label.dispatchEvent(new MouseEvent("auxclick", { bubbles: true, cancelable: true, button: 1 }));
console.log(clicks);
```

**What browsers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 log `0`, and Playwright's build 2413 of WebKit `1`. In the first two nothing is activated: no link, label, `summary`, checkbox, radio button, or button of a form. In WebKit a link, a label, a checkbox and a radio button are, and a `summary` and the buttons of a form aren't. Run on Jan 2 2027.

**What the transcription does.** DOM's steps, which are what the two browsers do. The sentence has this page for its mark (`spec-data/pointerevents/20261217/marks.txt`), and what WebKit does is `webidl/auxclick-on-a-label` in `docs/disagreements.md`.

**Known elsewhere.** Not looked for yet.
