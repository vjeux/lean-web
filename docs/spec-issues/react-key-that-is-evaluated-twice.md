# `o[key()] += 1` calls `key` twice

**In React**: React Compiler 1.0.0, `BuildHIR.ts`, `AssignmentExpression` with an operator and `UpdateExpression` with a member, together with `CodegenReactiveFunction.ts`. The same on `main` of react/react at `599f5cd`. The port in react/compiler at `1b02196` has it right.

**What the documentation says.** React Compiler “works with plain JavaScript, and understands the Rules of React” (react.dev, *React Compiler: Introduction*). The component keeps the [Rules of React](https://react.dev/reference/rules): it changes only what it has made itself in this render. ECMA-262 evaluates the left side of `+=` once (ES2026 §13.15.2).

**The problem.** The object and the key are temporary values that are used for the read and for the write, and the text has their expressions in both places: `totals[i++] = totals[i++] + amount`.

**A program**, rendered once:

```jsx
export default function Totals({amounts}) {
  const totals = [0, 0, 0];
  let i = 0;
  for (const amount of amounts) totals[i++] += amount;
  return <p>{totals.join(" ")}</p>;
}
export const renders = [{amounts: [1, 2]}];
```

**What each version shows.** `1 2 0` as it is written, and compiled `1 0 NaN`. In Node 26.15.1, Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 alike, with the run of [react-array-pattern-of-an-iterator](react-array-pattern-of-an-iterator.md#how-it-was-run).

**Where it comes from.** A temporary value without a name is written where it's used, and this one is used twice.

**What ours does.** [lean-react-compiler](https://github.com/vjeux/lean-react-compiler) shows what the component shows as it is written. One instruction reads the property and gives the key, so the key is evaluated once.

**Known elsewhere.** [react/react#38028](https://github.com/react/react/pull/38028), a pull request of Oct 28 2026, open.
