# The declarations at the end of a block are lost

**Section.** CSS Syntax Module Level 3 (Candidate Recommendation Draft, Oct 1 2026), 5.5.5 "Consume a block's contents".

## What the text says

"Let _rules_ be an empty list, containing either rules or lists of declarations. Let _decls_ be an empty list of declarations. Process _input_: … <EOF-token>, <}-token>: Return _rules_."

## The problem

A declaration goes into _decls_, and _decls_ goes into _rules_ only when a rule comes behind it. So what stands behind the last rule of a block is in no result, and that is all of a block without a rule in it.

## A program

```js
const sheet = new CSSStyleSheet();
sheet.replaceSync("a { color: red }");
sheet.cssRules[0].style.color; // The text: "". Browsers: "red".
```

## What browsers do

They keep these declarations: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 give `red` here, and for `a { & b { color: blue } color: red }` a rule of its own with `color: red` behind the nested one (`tests/profiles/css/syntax`, asked on Jan 1 2027). WPT's `css/css-syntax/missing-semicolon.html` asserts it.

## What the transcription does

Where the block ends, _decls_ is appended to _rules_ if it is not empty, as the other three cases do it.

## Known elsewhere

Not looked for.
