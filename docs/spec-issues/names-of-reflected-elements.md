# Two reflected elements have the name of a content attribute that there is not

**Clause**: HTML (Review Draft of July 2026) §4.10.6 The `button` element, `commandForElement`; §6.12.1 The popover target attributes, `popoverTargetElement`; beside §2.6.2.

**What the text says.** The IDL has

```text
[CEReactions, Reflect] attribute Element? commandForElement;
[CEReactions, Reflect] attribute Element? popoverTargetElement;
```

and §2.6.2 says of `[Reflect]`: “its reflected content attribute name is the string value it takes, if one is provided; otherwise it is the IDL attribute name converted to ASCII lowercase.”

**The problem.** So they would reflect `commandforelement` and `popovertargetelement`. There are no such content attributes: §4.10.6 and §6.12.1 describe `commandfor` and `popovertarget`, and the steps that run when the button is activated get the `commandfor`-associated element and the `popovertarget`-associated element.

**A program**:

```js
const button = document.createElement("button"), other = document.createElement("div");
other.id = "other"; document.documentElement.append(button, other);
button.setAttribute("popovertarget", "other");
console.log(button.popoverTargetElement === other);
button.popoverTargetElement = other;
console.log(button.getAttributeNames().join());
```

With the names of §6.12.1 it prints `true` and `popovertarget`; by §2.6.2 it would be `false` and `popovertarget,popovertargetelement`.

**What engines do.** Chromium 159.0.8154.112 and Firefox 162.0.2, asked on Jan 1 2027, have `commandfor` and `popovertarget` for both. So has the IDL in web-platform-tests of Dec 28 2026 (`interfaces/html.idl`), which says `Reflect="commandfor"` and `Reflect="popovertarget"`.

**What the transcription does.** The two attributes have a getter and a setter of their own with these names (`spec-data/html/2026-07/known-values.notation`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The upstream issues have not been searched yet; that comes before anything is reported (spec 002 FR8).
