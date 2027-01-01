# SMIL Animation: a time that names nobody, and the rest of its list

**In:** [SMIL Animation](https://www.w3.org/TR/2001/REC-smil-animation-20010904/), 3.2.1, "Animation function timing", on errors in lists of times.

## What the text says

"If there is such an evaluation error in an individual value in the list of begin or end values, the individual value will be will be treated as though "indefinite" were specified, and the rest of the list will not be processed normally."

## The problem

The two halves don't go together. A value that is taken for `indefinite` leaves the others as they are, and "not be processed normally" says of them neither that they are left out nor what is done with them instead. Two sentences before, a value that isn't legal by its syntax makes the whole list `indefinite`, so this sentence is about the milder case. "will now be processed normally" would say that.

## What browsers do

With `begin="nobody.begin;1s"`, where no element is called `nobody`, all three begin at 1 second (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/animation.js`, asked on Jan 1 2027).

## What we do

The same: the value counts as `indefinite`, and the others count as they stand.

## What we suggest

"… and the rest of the list will be processed normally."
