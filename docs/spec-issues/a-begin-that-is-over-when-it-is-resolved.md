# SMIL Animation: a begin that is over by the time that it is known

**In:** [SMIL Animation](https://www.w3.org/TR/2001/REC-smil-animation-20010904/), 3.2.1, "Handling negative offsets for begin".

## What the text says

A begin with a negative offset that is resolved late may lie in the past, and then "the element begins immediately, but acts as though it had begun at the specified time". The algorithm below this has *o* for the offset, *AD* for the active duration and *rD* for how long ago the event or the syncbase was without the offset, and ends: "If ABS(o) >= AD then the element does not begin."

## The problem

The condition has the offset and not the time that has gone by. Both are the same for an event, which is resolved when it happens. They differ for a syncbase:

- One that is known before it happens. `begin="b.begin-3s" dur="2.5s"`, where `b` begins with a click and one second later: with the click at 6 seconds the begin is at 4, and the element would play until 6.5. The offset is longer than the duration, so by the condition it does not begin.
- One that is itself in the past. `begin="b.begin" dur="2s"`, where `b` has `begin="click-3s"`: with the click at 6 seconds the begin is at 3, and the end at 5 is over. The offset is 0, so by the condition the element begins.

The text has the same condition nowhere for a begin that changes: `begin="b.end-5s"`, where a click ends `b` earlier than it would have ended.

## What browsers do

With `dur="2s" fill="freeze"` and a begin that is over when it is resolved, Chromium 159.0.8154.112 does not begin the element. Firefox 162.0.2 shows the frozen value, and WebKit 27.2 does so once the clock moves (`tests/operations/timing.js`, asked on Jan 1 2027; the rows are in [docs/disagreements.md](../disagreements.md)). For the first of the two above, Firefox and WebKit play the element until 6.5, and Chromium gives the begin and no value. For the second Chromium does not begin it.

## What we do

An element does not begin when the end of its active duration is in front of the moment at which its begin is resolved. That is the condition for an event but for one case, and for a syncbase it is the same with the time that has gone by in the place of the offset. The case is an active duration that ends at that very moment, `begin="click-5s" dur="5s" fill="freeze"`: by the text's ">=" the element does not begin, and in all three browsers it begins, ends and shows the frozen value. The end of the active duration is the one of 3.3.4, which also looks at `end`. A begin of a syncbase that changes is looked at in the same way. A begin that was known in time counts, whatever its offset: `begin="b.begin-2.5s" dur="2s"` with `b` at 2 seconds begins before the document does, and a frozen value stays.

## What we suggest

Write the condition with the time that has gone by, and with a ">": "If rAt - (rTo + o) > AD then the element does not begin."
