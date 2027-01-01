# `:lang("")` matches what has no language, and no browser has it so

**Section.** Selectors Level 4 (Working Draft, Jan 22 2026), 7.2 "The Language Pseudo-class: `:lang()`".

## What the text says

"A language range consisting of an empty string (`:lang("")`) matches (only) elements whose language is not tagged."

## The problem

It matches nothing in two browsers, and the third one refuses it.

## A program

```html
<p></p>
<p lang=""></p>
```

```js
document.querySelectorAll("p:lang('')").length; // By the text: 2. Firefox and WebKit: 0. Chromium: a SyntaxError.
```

## What browsers do

Firefox 162.0.2 and WebKit 2413 find nothing. Chromium 159.0.8154.112 refuses every string in `:lang()`, also `:lang("en")` (`tests/operations/selectors.js`, "languages", Jan 1 2027). WPT has no test for it.

## What the transcription does

The steps compare the empty range with the empty tag. By the correction it matches nothing, in every profile. That Chromium refuses strings is a row in `docs/disagreements.md`.

## Known elsewhere

Not looked for.
