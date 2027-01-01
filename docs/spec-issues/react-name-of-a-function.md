# A function that is kept loses its name

**In React**: React Compiler 1.0.0, `CodegenReactiveFunction.ts`. The same in its Rust port, and on `main` of react/react at `599f5cd`.

**What the documentation says.** React Compiler “works with plain JavaScript, and understands the Rules of React” (react.dev, *React Compiler: Introduction*). An arrow function gets the name of the variable that it is assigned to (ES2026 §8.4.5 NamedEvaluation).

**The problem.** `const save = () => label` becomes `t1 = () => label` and `const save = t1`, so the name of the function is `t1`. Somebody sees it in a stack trace, in a profile, and where a program asks for `name`.

**A program**, rendered once:

```jsx
export default function Save({label}) {
  const save = () => label;
  return <p>{save.name}</p>;
}
export const renders = [{label: "a"}];
```

**What each version shows.** `save` as it is written, and compiled `t1`. In Node 26.15.1, Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 alike, with the run of [react-array-pattern-of-an-iterator](react-array-pattern-of-an-iterator.md#how-it-was-run).

**Where it comes from.** The value of a block is assigned to a variable of its own first.

**What ours does.** [lean-react-compiler](https://github.com/vjeux/lean-react-compiler) shows what the component shows as it is written. It writes the function so that it has its name.

**Known elsewhere.** Not found as such in the issues and pull requests of react/react on Jan 1 2027. The compiler has an option that names functions (`enableNameAnonymousFunctions`), which is off.
