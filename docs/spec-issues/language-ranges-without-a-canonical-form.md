# `:lang()` asks for the canonical form of language tags, and no browser makes one

**Section.** Selectors Level 4 (Working Draft, Jan 22 2026), 7.2 "The Language Pseudo-class: `:lang()`".

## What the text says

"Both the content language and the language range must be canonicalized and converted to extlang form as per section 4.5 of [RFC5646] prior to the extended filtering operation."

## The problem

No browser does that: the tags are compared as they are written.

## A program

```html
<p lang="cmn"></p>
<p lang="zh-cmn"></p>
```

```js
document.querySelectorAll(":lang(zh)").length; // By the text: 2, for `cmn` is `zh-cmn` in extlang form. In all three browsers: 1.
```

## What browsers do

Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 find `zh-cmn` only, and neither `he` for `:lang(iw)`, nor `de-DE` for `:lang(de-DD)`, nor `tlh` for `:lang(i-klingon)` (`tests/operations/selectors.js`, "tags of one language", Jan 1 2027). WPT has no test for it.

## What the transcription does

The steps of `:lang()` ask for the extlang form of both. The correction takes that away, in every profile.

## Known elsewhere

Not looked for.
