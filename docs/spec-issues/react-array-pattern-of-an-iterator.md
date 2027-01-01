# An array pattern takes the next value of an iterator that was kept

**In React**: React Compiler 1.0.0, `computeSignatureForInstruction` in `InferMutationAliasingEffects.ts`, case `Destructure`. The same in its Rust port, and on `main` of react/react at `599f5cd` (Dec 24 2026).

**What the documentation says.** React Compiler “works with plain JavaScript, and understands the Rules of React” (react.dev, *React Compiler: Introduction*). The component keeps the [Rules of React](https://react.dev/reference/rules): it changes only what it has made itself in this render.

**The problem.** `users.values()` makes an iterator, and the pattern takes a value out of it. For the compiler the pattern only reads, so it keeps the iterator by itself, and runs the pattern in each render. The next render takes the next value out of the same iterator.

**A program**, rendered three times with one Map and another title:

```jsx
export default function First({users, title}) {
  const [first] = users.values();
  return <p>{title}: {first}</p>;
}
const users = new Map([[1, "Ada"], [2, "Grace"]]);
export const renders = [{users, title: "a"}, {users, title: "b"}, {users, title: "c"}];
```

**What each version shows.** `a: Ada`, `b: Ada`, `c: Ada` as it is written, and compiled `a: Ada`, `b: Grace`, `c: `. In Node 26.15.1, Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 alike. `main` at `599f5cd` and the port in react/compiler at `1b02196` were run in Node and show the same.

**Where it comes from.** A spread and a `for` statement with `of` have an effect for what they iterate over (`conditionallyMutateIterator`), and an array pattern has none. With one, the iterator and the pattern are kept together. Arrays, Sets and Maps make a new iterator each time, so nothing changes for them.

**What ours does.** [lean-react-compiler](https://github.com/vjeux/lean-react-compiler) shows what the component shows as it is written. Who takes a value out of an object changes it, and its check lets no block keep an object that is changed after the block (`theorem ReactCompiler.Blocks.check_safe`).

**Known elsewhere.** Not found in the issues and pull requests of react/react and react/compiler on Jan 1 2027, by searches for *iterator*, *destructuring* and *generator*. The change is ready on vjeux's own copies, [vjeux/react#2](https://github.com/vjeux/react/pull/2) and [vjeux/react-compiler#1](https://github.com/vjeux/react-compiler/pull/1), and nothing of it was sent to React.

## How it was run

With React and React DOM 19.3.1, `babel-plugin-react-compiler` 1.0.0, `@babel/core` 8.1.9, `@babel/preset-react` 8.1.5 (`runtime: "automatic"`, `development: false`), `@babel/plugin-transform-modules-commonjs` 8.1.5, and in Node jsdom 31.3.0. The mode is production for the JSX and development for React, without `<StrictMode>`. `node run.js case.jsx` prints both lines:

```js
const {readFileSync} = require("fs"), Module = require("module"), {transformSync} = require("@babel/core"), {JSDOM} = require("jsdom");
const {window} = new JSDOM("");
Object.assign(globalThis, {window, document: window.document, IS_REACT_ACT_ENVIRONMENT: true});
const React = require("react"), {createRoot} = require("react-dom/client");
(async () => {
  for (const plugins of [[], ["babel-plugin-react-compiler"]]) {
    const {code} = transformSync(readFileSync(process.argv[2], "utf8"), {
      configFile: false, babelrc: false, filename: "case.jsx", plugins: [...plugins, "@babel/plugin-transform-modules-commonjs"],
      presets: [["@babel/preset-react", {runtime: "automatic", development: false}]],
    });
    const test = new Module("case"), element = document.createElement("div"), root = createRoot(element), shown = [];
    test.paths = module.paths;
    test._compile(code, "case.js");
    for (const props of test.exports.renders) {
      try { await React.act(() => root.render(React.createElement(test.exports.default, props))); shown.push(element.textContent); }
      catch (error) { shown.push(String(error)); break; }
    }
    console.log(plugins.length ? "compiled:  " : "as written:", shown);
  }
})();
```

In the browsers the same modules, compiled in the same way, were bundled with esbuild 0.28.2 in the production mode of React, and each was rendered with `flushSync` into an element of its own.
