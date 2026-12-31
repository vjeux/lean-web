# What Web IDL makes, as three browsers have it

What the suite `idl` compares (spec 020 FR2): `cargo xtask conformance idl` runs the same questions in our machine, with the interfaces of all texts of the web that are here.

| File | What it has |
|---|---|
| `objects.js` | The program that looks at the interface objects, their prototypes and the namespaces of a global object, by the names of its properties. The page runs it, and our machine does |
| `expressions.txt` | Expressions by topic, each with what comes of it: conversions, overloads, iteration, errors, exotic objects, two realms |
| `window.txt`, `worker.txt` | What the global object of a window and of a dedicated worker has, with every member of every interface: `get "get host"/0, set "set host"/1 ec` is an accessor whose functions have these names and lengths, and which is enumerable and configurable |
| `index.html` | The page that asks a browser all of this, and posts what comes out |

**The answers are the browsers' own**, of Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 on Dec 31 2026. A name stands in brackets, `[URL]`, and what is at a path below it on a line of its own. A line without browsers is what all of them say that have the name, `[CookieStore]  (chromium, webkit)` says who has it, and `(chromium)` behind a line who says that. Where they differ, the suite takes what the text says, and `docs/disagreements.md` has the case.

**Bringing them up to date:** open `index.html` in each browser from a server that keeps what is posted to `/answer`, put the three answers into one directory as `chromium.json`, `firefox.json` and `webkit.json`, and run

```
cargo run -p idl-tests -- answers <directory>
```

which writes the three text files anew. A new expression is a line of `expressions.txt` under its topic, and the page asks it the next time. Take each browser's version from its own files, and not from what this page says: the first answers of Firefox were those of 162.0.1, where `Request` has `body` and `duplex`, and 162.0.2 has neither.
