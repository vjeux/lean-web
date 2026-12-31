# The steps for a node that is taken out of an iterator's tree get their two arguments the wrong way round

**Section**: DOM (Review Draft of December 2026) §4.2.3 Mutation algorithms, “remove”, step 4.1, and “move”, step 10.1, with §6.1 `NodeIterator`, “the `NodeIterator` pre-remove steps”.

**What the text says.** §6.1 has “The `NodeIterator` pre-remove steps given _nodeIterator_ (a `NodeIterator` object) and _toBeRemovedNode_ (a node), are:” and both algorithms of §4.2.3 say “For each `NodeIterator` object _iterator_ whose root's node document is _node_'s node document: Run the `NodeIterator` pre-remove steps given _node_ and _iterator_.”

**The problem.** The node comes where the steps take the iterator. They would ask the node for its reference, which only an iterator has.

**A program.**

```js
const root = document.createElement("div");
root.innerHTML = "<p id=a>1</p><p id=b>2</p><p id=c>3</p>";
const iterator = document.createNodeIterator(root, NodeFilter.SHOW_ELEMENT);
iterator.nextNode(); iterator.nextNode(); iterator.nextNode(); // the reference is #b
root.querySelector("#b").remove();
console.log(iterator.referenceNode.data, iterator.pointerBeforeReferenceNode, iterator.nextNode().id);
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 log `1 false c`: the reference goes to the last node in front of the one that is removed, the text in `#a`, as the steps have it when the iterator is their first argument. With `root.moveBefore(b, null)` in the place of `remove()` Chromium and Firefox say `1` and `false` as well; WebKit has no `moveBefore`. They were run on Dec 31 2026.

**What the transcription does.** Both steps give the iterator first (`spec-data/dom/2026-12/corrections.txt`, `pre-remove-steps-of-an-iterator`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
