# Two empty documents are not equal when one is an `XMLDocument`

**Section**: DOM (Review Draft of December 2026) §4.4 Interface `Node`, “A node _A_ equals a node _B_ if all of the following conditions are true”, the first condition.

**What the text says.** “_A_ and _B_ implement the same interfaces.” `createDocument()` makes a document that implements `XMLDocument`, and `createHTMLDocument()` and `new Document()` make one that implements `Document` (§4.5, §4.5.1).

**The problem.** Read as written, a document of the one kind never equals one of the other, whatever is in them. So a shadow root never equals a document fragment, and an element that was upgraded to a custom element never equals one with the same name and attributes that wasn't.

**A program.**

```js
const xml = document.implementation.createDocument(null, "");
console.log(xml.isEqualNode(new Document()), new Document().isEqualNode(xml));
const host = document.createElement("div");
console.log(host.attachShadow({ mode: "open" }).isEqualNode(document.createDocumentFragment()));
class Own extends HTMLElement {}
customElements.define("x-own", Own);
const other = new Document().createElementNS("http://www.w3.org/1999/xhtml", "x-own");
console.log(document.createElement("x-own").isEqualNode(other), other instanceof Own);
```

**What web-platform-tests asserts.** A document from `createDocument()` with a doctype, `html`, `head` and `body` equals one from `createHTMLDocument()` (`dom/nodes/Node-isEqualNode.html`, “documents should not be compared based on properties”).

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 log `true true`, `true`, and `true false`: they compare the type of the node (`nodeType`). A text and a CDATA section are not equal, and neither are an `a` of SVG and one of HTML. They were run on Dec 31 2026.

**What the transcription does.** Two nodes with the same type are compared, whatever they implement (`spec-data/dom/2026-12/corrections.txt`, `equal-nodes-of-different-interfaces`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
