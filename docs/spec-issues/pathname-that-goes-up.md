# A pathname that goes up over its own beginning

**Section**: URL Pattern (Review Draft of September 2026) §3.1, canonicalize a pathname, steps 3 to 9.

**What the text says.** A pathname without a `/` in front gets `/-` there before it is parsed, and when it is serialized, its first two code points are taken away again: “The character inserted after the slash prevents pathnames like `/.` from being shortened.”

**The problem.** The `-` is the beginning of the first segment of the path, and a `..` that goes up over it takes it away. What is taken away at the end are two code points of the pathname itself then. Of `a/../b` the path is `/b`, and nothing is left of it; of `a/../bc` a `c` is left.

**A program.**

```js
console.log(JSON.stringify(new URLPattern({ pathname: "a/../b" }).pathname));
console.log(JSON.stringify(new URLPattern().exec({ protocol: "https", pathname: "a/../b" })?.pathname.input));
```

**What browsers do.** Playwright's build 2413 of WebKit does what the text says and logs `""` twice. Chromium 159.0.8154.112 throws a `TypeError` for the pattern and logs `undefined` for the address. Firefox 162.0.2 logs `"/b"` twice. They were run on Jan 2 2027.

**What the transcription does.** What the text says; the three differ from each other ([docs/disagreements.md](../disagreements.md)).

**Known elsewhere.** Not searched yet.
