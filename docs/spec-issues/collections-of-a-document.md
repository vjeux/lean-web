# A name of several elements gives the same collection each time

**Section**: HTML (Review Draft of July 2026) §3.1.7 DOM tree accessors, to determine the value of a named property of a `Document`, step 4; §16.3.3 Other elements, attributes and APIs, `anchors` and `applets`.

**What the text says.** When several elements have the name, the value is an `HTMLCollection` rooted at the `Document` node, whose filter matches only named elements with that name. `anchors` and `applets` must return an `HTMLCollection` with a filter, too.

**The problem.** `images`, `embeds`, `links`, `forms` and `scripts` have [`SameObject`], and `getElementsByName` says that an earlier object may be returned. Of these three nothing says that. Each time a new object is made, so `document.a === document.a` is *false*.

**A program.**

```js
document.body.innerHTML = "<img name=a><img name=a>";
console.log(document.a === document.a, document.anchors === document.anchors, document.applets === document.applets);
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 print `true true true`, run on Jan 1 2027. A property that a page gives the collection is still there the next time.

**The same for a name of the window** (§7.2.2.3, to determine the value of a named property in a `Window` object, step 4): with two elements `<i id=a>`, `window.a` is the same `HTMLCollection` each time in Chromium and WebKit, and Firefox gives the first element in its place, as long as one of them has the name by its `id`.

**What the transcription does** (`spec-data/html/2026-07/corrections.txt`, `collections-of-a-document`, and `TheCollectionOfADocument` in `document-accessors.notation`). The object is the one that was returned before, for a name of the window, too. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not reported. The living standard has the same words on Jan 1 2027.
