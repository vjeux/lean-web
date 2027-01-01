# *0* and *-0* are the same for the compiler’s cache

**In React**: React Compiler 1.0.0, `CodegenReactiveFunction.ts`, where a block is compared with what it depends on. The same in its Rust port, and on `main` of react/react at `599f5cd`.

**What the documentation says.** React Compiler “works with plain JavaScript, and understands the Rules of React” (react.dev, *React Compiler: Introduction*). `useMemo` compares with `Object.is` (react.dev, *useMemo*), and so does React for states, contexts and the dependencies of effects.

**The problem.** A block runs again when something that it depends on is another value by `!==`. `0 !== -0` is *false*, so what was made of *0* is shown for *-0*, too. `NaN !== NaN` is *true*, so a block that depends on *NaN* is never skipped.

**A program**, rendered with *0* and then with *-0*:

```jsx
export default function Zero({x}) {
  const box = {x};
  return <p>{String(1 / box.x)}</p>;
}
export const renders = [{x: 0}, {x: -0}];
```

**What each version shows.** `Infinity`, `-Infinity` as it is written, and compiled `Infinity` twice. In Node 26.15.1, Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 alike, with the run of [react-array-pattern-of-an-iterator](react-array-pattern-of-an-iterator.md#how-it-was-run).

**Where it comes from.** It's a decision: “We considered this early in the design of the compiler and chose to use `===` for performance reasons”, says a maintainer in [#31359](https://github.com/react/react/issues/31359).

**What ours does.** [lean-react-compiler](https://github.com/vjeux/lean-react-compiler) shows what the component shows as it is written. It compares as `Object.is` does, and asks that only where the value can be *0* or *NaN*.

**Known elsewhere.** [react/react#31359](https://github.com/react/react/issues/31359), an issue of Oct 24 2024, closed. [#35854](https://github.com/react/react/issues/35854), an issue of Feb 21 2026 about *NaN*, is open. Two pull requests for `Object.is`, [#35885](https://github.com/react/react/pull/35885) and [#36034](https://github.com/react/react/pull/36034), were closed without being merged.
