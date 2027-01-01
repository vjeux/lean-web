# `o.n++` appends a 1 to a text

**In React**: React Compiler 1.0.0, `BuildHIR.ts`, `UpdateExpression` with a member. The same on `main` of react/react at `599f5cd`. The port in react/compiler at `1b02196` has it right.

**What the documentation says.** React Compiler “works with plain JavaScript, and understands the Rules of React” (react.dev, *React Compiler: Introduction*). The component keeps the [Rules of React](https://react.dev/reference/rules): it changes only what it has made itself in this render. `++` makes a Number or a BigInt of its operand first (ES2026 §13.4.2.1).

**The problem.** The compiler writes `row.amount = row.amount + 1`. With a text that is a concatenation, as with what somebody has typed into a field. And `o.n++` itself gives the old text in the place of the Number.

**A program**, rendered once:

```jsx
export default function Next({amount}) {
  const row = {amount};
  row.amount++;
  return <p>{row.amount}</p>;
}
export const renders = [{amount: "3"}];
```

**What each version shows.** `4` as it is written, and compiled `31`. With `3n` it's `4` as it is written, and a *TypeError* when it's compiled. In Node 26.15.1, Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 alike, with the run of [react-array-pattern-of-an-iterator](react-array-pattern-of-an-iterator.md#how-it-was-run).

**Where it comes from.** The instruction is a `BinaryExpression` with `+` and the Number 1. A variable has an instruction of its own for this (`PostfixUpdateLocal`), and is right.

**What ours does.** [lean-react-compiler](https://github.com/vjeux/lean-react-compiler) shows what the component shows as it is written. It has an instruction that makes a Number or a BigInt of the old value.

**Known elsewhere.** [react/react#38147](https://github.com/react/react/issues/38147), an issue of Nov 7 2026, closed as *not planned*. The pull requests [#36992](https://github.com/react/react/pull/36992) and [#38153](https://github.com/react/react/pull/38153) were closed without being merged. [#35205](https://github.com/react/react/issues/35205), an issue of Nov 25 2025 about the value of `o.n++`, is open.
