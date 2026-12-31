# An attribute of a processing instruction can have a name and a value that no XML can say

**Section**: DOM (Review Draft of December 2026) §4.13 Interface `ProcessingInstruction`, `setAttribute`, step 1, and `toggleAttribute`, step 1, beside “update attributes from data”.

**What the text says.** Both methods begin with “If _name_ is not a valid attribute local name, then throw an *"InvalidCharacterError"* `DOMException`”, which only refuses ASCII whitespace, U+0000, `/`, `=` and `>` (§1.4). Nothing is asked of the value.

**The problem.** The methods write the attributes into the node's data, and the data is read by the rules for parsing pseudo-attributes from a string (xml-stylesheet §3), where a name matches XML's `Name` and the value is made of XML's `Char`. What is written with the name `a$b` isn't read again: a node that gets its own data as its data has no attributes any more, and a document with it is no XML.

**A program.**

```js
const pi = document.createProcessingInstruction("t", "");
pi.setAttribute("a$b", "1");
pi.data = pi.data;
console.log(pi.getAttribute("a$b"));
```

**What web-platform-tests asserts.** Both methods throw for a name that doesn't match `Name`, and `setAttribute` for a value with a character that isn't a `Char` (`dom/nodes/processing-instruction-attributes.html` of Dec 28 2026, which names the change of the standard that says so: [whatwg/dom#1524](https://github.com/whatwg/dom/pull/1524)).

**What browsers do.** Run on Dec 31 2026: Chromium 159.0.8154.112 does as the Review Draft says, and the program above logs *null*. Firefox 162.0.2 and WebKit 27.2 have none of these methods.

**What the transcription does.** Step 1 of both asks for `Name`, and that of `setAttribute` for the value's characters, too (`spec-data/dom/2026-12/corrections.txt`, `names-of-processing-instruction-attributes`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Changed in the living standard, by what the test says; the next Review Draft will tell.
