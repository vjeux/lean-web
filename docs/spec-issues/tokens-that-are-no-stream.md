# The value of `unicode-range` is read from a list, by an algorithm for token streams

**Section.** CSS Syntax Module Level 3 (Candidate Recommendation Draft, Oct 1 2026), 5.5.11 "Consume the value of a unicode-range descriptor".

## What the text says

"Let _tokens_ be the result of tokenizing _inputString_ with _unicodeRangesAllowed_ set to true. Consume a list of component values from _tokens_, and return the result."

## The problem

"To tokenize" gives "a stream of CSS tokens", and "consume a list of component values" takes "a token stream", the struct of 5.3 with an index and marked indexes. 5.4.1 "normalize into a token stream" makes one of a list, and here nobody calls it.

## A program

```css
@font-face { font-family: a; src: local("b"); unicode-range: U+26 }
```

## What browsers do

They take the descriptor: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 keep `U+26`, `u+0-7F`, `U+4??` and a list of the three (`tests/profiles/css/syntax`, asked on Jan 1 2027), and WPT's `css/css-syntax/urange-parsing.html` asserts such values.

## What the transcription does

The list is normalized into a token stream first.

## Known elsewhere

Not looked for.
