# Two components that are called as functions get each other’s cache

**In React**: React Compiler 1.0.0 and React DOM 19.3.1, `useMemoCache`. The same with the Rust port, and with `main` of react/react at `599f5cd`.

**What the documentation says.** “Never call component functions directly” is one of the Rules of React (react.dev, *React calls Components and Hooks*), so this program breaks one. The documentation says of such code: “it safely skips optimization rather than risk changing your app's behavior” (react.dev, *Debugging and Troubleshooting*).

**The problem.** `First({x})` is called like any function, so what it returns is a part of `Both`. Compiled, `First` and `Second` ask for a cache, and React gives them those of `Both`, in the order in which they ask. In the second render `Both` skips the call of `First`, whose argument hasn't changed. So `Second` is the first one to ask, and gets the cache of `First`. Its argument is 5, as that of `First` was, and it returns the element of `First`.

**A program**, rendered with another `y` in the second render:

```jsx
function First({x}) { return <b>first {x} </b>; }
function Second({y}) { return <i>second {y}</i>; }
export default function Both({x, y}) {
  const a = First({x});
  const b = Second({y});
  return <p>{a}{b}</p>;
}
export const renders = [{x: 5, y: 1}, {x: 5, y: 5}];
```

**What each version shows.** `first 5 second 1`, `first 5 second 5` as it is written, and compiled `first 5 second 1`, `first 5 first 5 `. In Node 26.15.1, Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 alike, with the run of [react-array-pattern-of-an-iterator](react-array-pattern-of-an-iterator.md#how-it-was-run).

**Where it comes from.** React tells caches apart by their order, as it does with hooks, and a call of `c` can be skipped here. The compiler sees the three functions in one module, and compiles them without a word.

**What ours does.** [lean-react-compiler](https://github.com/vjeux/lean-react-compiler) shows what the component shows as it is written. A function that is called like one in its own module, and that isn't a hook by its name, asks for no cache there.

**Known elsewhere.** Not found in the issues and pull requests of react/react on Jan 1 2027.
