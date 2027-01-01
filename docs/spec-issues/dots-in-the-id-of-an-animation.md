# SMIL Animation: `b.c.begin` and `wallclock.begin`

**In:** [SMIL Animation](https://www.w3.org/TR/2001/REC-smil-animation-20010904/), 3.6.7, "Parsing timing specifiers".

## What the text says

- "If the value begins with the token "wallclock", it should be parsed as a wallclock-sync-value." So `begin="wallclock.begin"` is a wrong wallclock value, and `\wallclock.begin` is how to name an element with this ID.
- "Else if the token ends with the string ".begin" or ".end", then the value should be parsed as a syncbase-value." What is in front of that string is the ID, and an ID can have a dot: `b.c.begin` is the begin of the element `b.c`. Above it stands that a backslash "can be used to escape the dot separator within identifier and event-name references", and nothing says that one is needed here.

## What browsers do

- `wallclock.begin` and `indefinite.begin` are the begins of the elements with these IDs, in all three: Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2 (`tests/operations/timing.js`, asked on Jan 1 2027).
- `b.c.begin` doesn't find the element `b.c`, in all three. `b\.c.begin` does.

## What we do

The same as browsers: the first dot without a backslash ends the ID, and `wallclock` is a wallclock value with a parenthesis behind it.

## What we suggest

Say that every dot of an ID needs a backslash, and that only `wallclock(` begins a wallclock value.
