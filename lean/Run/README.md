# Run

The command-line entry points of the Lean side: the runner and the checker (`Check/`), and the realm with the web's interfaces (`Interfaces.lean`).

## Use it from Lean

**Run a script in a realm with the interfaces of the web.** `Run.Interfaces.ready` links the programs of ECMA-262 and of the web standards that are written, with what these declare in IDL. A realm has a global object
of an interface that they declare, and nothing else of a page: no HTML but its tasks and microtasks, and no network. Each script runs in a task of its own, and the microtasks behind it.

```lean
import Run.Interfaces

open Run.Interfaces

/-- What a script prints in a new realm, and the error that ends it, if one does. -/
def runs (global : String) (script : String) : String := match ready () with
  | .error why => why
  | .ok R => match runScripts R global [script] with
    | (printed, none) => "\n".intercalate printed
    | (printed, some why) => "\n".intercalate (printed ++ [why])

#eval IO.println (runs "Window" "print(new URL('../b?c#d', 'https://example.com/a/').href); print(new TextEncoder().encode('é').length)")
-- https://example.com/b?c#d
-- 2
#eval IO.println (runs "DedicatedWorkerGlobalScope" "print(typeof URL, typeof SVGPoint); URL('a:b')")
-- function
-- throws TypeError: 
```

**A window has a document**, as empty as one that nobody has navigated yet. A program makes nodes in it, listens to events and watches what changes, by the steps of the DOM Standard.

```lean
import Run.Interfaces

open Run.Interfaces

/-- A small tree, two events that rise in it, and one record of what changed. -/
def script := "
const list = document.createElementNS('urn:tea', 'list');
list.addEventListener('poured', (event) => print(event.target.textContent));
for (const name of ['green', 'black']) {
  const tea = list.appendChild(document.createElementNS('urn:tea', 'tea'));
  tea.append(name);
  tea.dispatchEvent(new Event('poured', { bubbles: true }));
}
new MutationObserver((records) => print(records[0].type + ' of ' + records.length)).observe(list, { childList: true });
list.firstChild.remove();
print(list.textContent);
list.firstChild.append(list);"

#eval match ready () with
  | .error why => IO.println why
  | .ok R => match runScripts R "Window" [script] with
    | (printed, why) => (printed ++ why.toList).forM IO.println
-- green
-- black
-- black
-- childList of 1
-- throws DOMException: 
```

**HTML's parser** makes a tree of any text, as the HTML Standard says it step by step: `DOMParser` gives a document, and `innerHTML` what stands in an element. `tests/trees/tree.js`, which the suite `trees` uses too, prints a tree.

```lean
import Run.Interfaces

open Run.Interfaces

/-- What one text of HTML becomes: the parser adds what is missing, and puts what can't stand in a table in front of it. -/
def parsed := "
const show = (node, depth) => {
  for (let child = node.firstChild; child !== null; child = child.nextSibling) {
    print(' '.repeat(depth) + (child.localName || JSON.stringify(child.data)));
    show(child, depth + 1);
  }
};
show(new DOMParser().parseFromString('<table><b>one<tr><td>two', 'text/html'), 0);"

#eval match ready () with
  | .error why => IO.println why
  | .ok R => match runScripts R "Window" [parsed] with
    | (printed, why) => (printed ++ why.toList).forM IO.println
-- html
--  head
--  body
--   b
--    "one"
--   table
--    tbody
--     tr
--      td
--       "two"
```

**A page** with its own scripts is `Run.Page`: HTML's parser makes its tree, a script runs where the parser comes to it, and what the page asks the network for comes from the routes that it is given. The event loop turns until nothing waits any more. `Run.Page.ready` is the program of a
page, `openAt` opens one, `treeOf` writes its tree and `errorsOf` has what nobody caught.

```lean
import Run.Page

open Run Run.Interfaces

/-- A page with a script of its own and one from a file, which writes into it. -/
def page := "<!DOCTYPE html><title>Tea</title><p id=a>green</p><script>a.append(' tea'); addEventListener('load', () => print('load', document.readyState));</script><script src=b.js></script><p>end"

def route (url type body : String) : Web.Route :=
  { method := .ofString "GET", url := .ofString url, responses := [.response { status := 200, headers := [("Content-Type".toUTF8, type.toUTF8)], body := body.toUTF8 }] }

#eval match Page.ready (keeps := true) with
  | .error why => IO.println why
  | .ok R => match Page.openAt R "http://localhost/tea.html" page [route "http://localhost/b.js" "text/javascript" "document.write('<b>black</b>')"] with
    | .error over => IO.println over.why
    | .ok opened => do
      opened.live.state.printed.reverse.forM IO.println
      match Page.treeOf R opened.live with
      | .ok tree => IO.println (tree.replace "<" "\n<")
      | .error over => IO.println over.why
-- load complete
--
-- <!DOCTYPE html>
-- <html>
-- <head>
-- <title>Tea
-- </title>
-- </head>
-- <body>
-- <p id="a">green tea
-- </p>
-- <script>a.append(' tea'); addEventListener('load', () => print('load', document.readyState));
-- </script>
-- <script src="b.js">
-- </script>
-- <b>black
-- </b>
-- <p>end
-- </p>
-- </body>
-- </html>
```

From the command line `lake build lean-web-page`, and then `.lake/build/bin/lean-web-page page.html` opens a page from a file, with the other files of its folder beside it, and prints what its scripts print and its tree. `--eval "document.title"` prints what an expression gives at the end in place of the tree, and
`--throws` names the steps that throw an error.

**A page that runs for hours.** `Run.LongPage` has the same page for a program that reads its files as it goes: modules come from a folder that the page's server shows, steps that are behind it let go of what nothing refers to any
more, and a frame comes when somebody waits for it and nothing else is to be done. `lake build lean-web-gpu` makes the program for WebGPU, whose shaders and draws run in Lean. `.lake/build/bin/lean-web-gpu --folder <folder>
a.js b.mjs` runs scripts and modules one after the other in one window. Before the files `--calls <algorithm>` prints what an algorithm calls, `--unmet` which requirement of WebGPU isn't met, `--throws` where an error
begins, and `--profile` which algorithms the time of the last file goes into, with their steps.
**What a name has by the texts:** `namesUnder` gives the members that the IDL declares under a name, those of mixins and partial interfaces among them.

```lean
import Run.Interfaces

open Run.Interfaces

/-- The members of an interface, a callback interface or a namespace, by the texts that are here. -/
def members (name : String) : List String := match ready () with
  | .error why => [why]
  | .ok R => ((namesUnder R.source.declared.all (textOfString name)).getD []).map fun one => String.ofList (one.map Char.ofNat)

#eval members "URLSearchParams"
-- ["size", "append", "delete", "get", "getAll", "has", "set", "sort", "entries", "forEach", "keys", "values"]
```

**From the command line:** `lake build lean-web-idl`, and then `.lake/build/bin/lean-web-idl Window script.js` runs a script file; `shell` in place of `Window` is a global object of our own, with the interfaces that are
exposed everywhere (`[Exposed=*]`). The suite `idl` asks the same program (`cargo xtask conformance idl`), and [tests/idl](../../tests/idl/README.md) has what three browsers answer.

**Not there yet:** a window whose realm HTML's algorithms make, frames, style sheets and their rules in a page, and every interface that no text here declares yet. A step that needs something of these stops the run with its name.
