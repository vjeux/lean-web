# The trees that HTML's parser makes

What the suite `trees` compares (spec 020 FR4): `cargo xtask conformance trees` gives our parser every text of web-platform-tests' tree construction tests, `html/syntax/parsing/resources/*.dat`, and compares the tree that comes of it with the one that the file has.

| File | What it has |
|---|---|
| `tree.js` | The program that parses a text in a window and writes its tree in the form of the files, which is that of html5lib-tests |

**A case** is called by its file and its number there, `template/45`. A document is parsed by `DOMParser`, and a fragment by `innerHTML` of an element with the name that the case gives, `svg path`; WPT does the same with fragments, and loads documents in a frame. `DOMParser` runs no script, so a case that asks for scripts waits for pages that load documents, and is skipped.

**To see a tree,** run a program in the shell of the web's interfaces:

```
cargo xtask lean-run lean-web-idl Window tests/trees/tree.js <your script>
```

with `print(treeOf("<p>One", null, true))` in your script.
