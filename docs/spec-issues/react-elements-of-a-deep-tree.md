# A deep tree loses elements, and nothing says so

**In React**: React DOM 19.3.1, `renderNode` of the server renderer (`ReactFizzServer.js`). In the files of the npm package: `react-dom-server-legacy.node.production.js`, lines 5608 to 5718, `react-dom-server.node.production.js`, lines 6151 to 6261, and the same function in the files for browsers, Edge and Bun.

**What the documentation says.** “`renderToString` renders a React tree to an HTML string” (react.dev, *renderToString*). No limit for the depth of a tree is mentioned.

**The problem.** When a tree is deeper than the engine's stack, React catches the *RangeError* and goes on where it was with an empty stack. Sometimes it goes on at the wrong place. Then elements are missing in the HTML, and no error is thrown or reported.

**A program**, for a new Node process:

```js
process.env.NODE_ENV = "production";
const { createElement } = require("react");
const { renderToString } = require("react-dom/server");

let tree = "x";
for (let i = 0; i < 347; i++) tree = createElement("div", null, "a", tree);
console.log(renderToString(tree).split("<div>").length - 1);
```

**What it shows.** `346`, and it should be `347`. With 1,000 in place of 347 it shows `346`, too. In Node 26.15.1 and in Node 22.23.4, with React and React DOM as npm has them.

How much of the stack is in use already changes where it happens, so the same tree can come out otherwise in another program. What the process has done before changes it, too, since compiled code needs less of the stack. Here each tree was rendered by a program given to `node -e`. These are the least numbers of levels with which a new process loses something, and what is left of 1,000 levels:

| A level is | `renderToString` | left of 1,000 | after 2,000 other renders | `renderToPipeableStream` | left of 1,000 | after 2,000 other renders |
|---|---|---|---|---|---|---|
| `<div>` with a text and the next level | 347 | 986 | 1,000 | 336 | 986 | 986 |
| `<div>` with the next level alone | 536 | 978 | 1,000 | 511 | 979 | 979 |
| `<div>` with a `<b>` and the next level | 347 | 346 | 1,000 | 336 | 335 | 335 |
| a component that returns a `<div>` around the next level | 270 | 989 | 1,000 | 257 | 989 | 989 |

With `renderToPipeableStream` neither `onError` nor `onShellError` is called. The 2,000 renders before were those of a small tree with `renderToString`. After them it's rare for that function, and not gone: in a process that had rendered 2,000 pages one of 200 depths gave 980 levels of 1,020.

**In browsers**, with the file of React DOM that is for them, in a page that renders trees of 50, 100, … 6,000 levels one after the other: Chromium 159.0.8154.112 gives 1,009 of 1,050 levels, and is right for the 119 others. Firefox 162.0.2 throws “InternalError: too much recursion” from 1,700 levels on, and WebKit 2413 “RangeError: Maximum call stack size exceeded.” from 5,350 on. So there a program learns of it. React goes on only when the message is V8's, letter for letter.

**Where it comes from.** `renderNode` renders one node, and remembers how many chunks there were before it. When something below throws “Maximum call stack size exceeded”, it takes back the chunks of this node and makes a new task for `task.node`, which begins with an empty stack. But `task.node` is the node that somebody set last, and that is right only where no `renderNode` further in was given up. Where the stack is full, the handler has little of it, too: it calls `resetHooksState`, `spawnNewSuspendedRenderTask`, `createPendingSegment` and `createRenderTask`. When one of these throws the same error, the next `renderNode` outside catches it, and takes back the chunks of its own node, which is the parent. `task.node` is still the child. So React goes on with the child alone, and the parent's tags and its other children are lost.

With `task.node`, `task.childIndex` and the other fields of the task set back to those of this `renderNode` before the new task is made, all levels are there, for each of the first three rows with up to 3,000 levels. We have tried that in a copy, and say nothing about whether it's the right repair: for a promise that is thrown, the inner node is the right one.

**Known elsewhere.** Nobody has sent this to React from here. As far as a search of the web on Jan 1 2027 says, nobody else has reported it. [react/react#38887](https://github.com/react/react/issues/38887) is about development builds, and says that production is unaffected.
