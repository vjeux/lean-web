# What a selector matches in a tree is collected and never returned

**Section.** Selectors Level 4 (Working Draft, Jan 22 2026), 17.3 "Match a Selector Against a Tree".

## What the text says

"This algorithm returns a (possibly empty) list of elements." Its steps fill _selectorMatchList_: "3. Initialize the _selectorMatchList_ to empty. 4. For each _element_ in the set of _candidateElements_: …".

## The problem

No step returns the list.

## A program

```js
document.querySelectorAll("p"); // By the steps: nothing. Meant, and in browsers: the list.
```

## What browsers do

They return the list; nobody has asked them for this page.

## What the transcription does

`return selectorMatchList` stands behind step 4.

## Known elsewhere

Not looked for.
