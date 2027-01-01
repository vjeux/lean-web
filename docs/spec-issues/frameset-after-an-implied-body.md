# A template in the head keeps a page from being one of frames

**Section**: HTML (Review Draft of July 2026) §13.2.6.4.6 The "after head" insertion mode, its last case, with §13.2.6.4.4, a start tag `template`, and §13.2.6.4.7, a start tag `frameset`.

**What the text says.** A `frameset` start tag in the body takes the place of the body as long as the frameset-ok flag is "ok". A `template` start tag sets the flag to "not ok", also in the head, and nothing sets it back.

**The problem.** What stands in a template is no content of the page, and the flag is there to keep what a page has shown already. A page with a template in its head can have no frames any more when anything stands in front of its `frameset`, such as `<p>`, that without the template would be dropped.

**A program.**

```js
const text = "<head><template></template></head><p><frameset>";
console.log(new DOMParser().parseFromString(text, "text/html").documentElement.lastChild.localName);
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 print `frameset`, and WPT asks for it (`html/syntax/parsing/resources/template.dat`, three of its cases). They were run on Jan 1 2027. Read as written, it is `body`.

**What the transcription does** (`spec-data/html/2026-07/corrections.txt`, `frameset-after-an-implied-body`). The body that the parser adds by itself sets the flag back to "ok". [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** whatwg/html#3178. The standard has this step since Sep 5 2026.
