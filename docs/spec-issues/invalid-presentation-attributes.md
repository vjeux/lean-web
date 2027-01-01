# SVG 2: an invalid presentation attribute has the initial value

**In:** [SVG 2, 4.2](https://svgwg.org/svg2-draft/types.html#syntax).

## What the text says

"When an attribute fails to parse according to the specified CSS Value Definition Syntax …, the attribute is assumed to have been specified as the given initial value." And for presentation attributes: "Since the use of an invalid value in a presentation attribute will be treated as if the initial value was specified, this value can override values that come from lower priority style sheet rules, such as those from the user agent style sheet. For example, although the user agent style sheet sets the value of the overflow property to hidden for 'svg' elements, specifying an invalid presentation attribute such as overflow="invalid" will result in a rule setting overflow to visible, overriding the user agent style sheet value."

## What browsers do

All three leave such an attribute out, as CSS does with an invalid declaration. `overflow="invalid"` of a `marker` is `hidden`, from the style sheet of the user agent; `fill="xyz"`, `color="xyz"`, `visibility="x"`, `stroke-width="-1"` and `stroke-width="x"` have what the element inherits (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/reflecting.js`, asked on Jan 1 2027).

A geometry property is the exception that SVG 2 makes itself: a negative `width` is as `auto` (7), and there all three do so.

## What we do

The same as browsers: such an attribute is no declaration.

## What we suggest

Say that an invalid presentation attribute is ignored.
