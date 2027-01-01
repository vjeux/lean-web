# A variable loses its value when an assignment in `try` throws

**In React**: React Compiler 1.0.0, `HIRBuilder.push`, `PruneMaybeThrows.ts` and `DeadCodeElimination.ts`. The same in its Rust port, and on `main` of react/react at `599f5cd`.

**What the documentation says.** React Compiler “works with plain JavaScript, and understands the Rules of React” (react.dev, *React Compiler: Introduction*). The component keeps the [Rules of React](https://react.dev/reference/rules): it changes only what it has made itself in this render.

**The problem.** `({size} = null)` throws before anything is assigned, so `size` keeps its value. The compiler drops the value: `let size;`.

**A program**, rendered once:

```jsx
export default function Size() {
  let size = 10;
  try {
    ({size} = null);
  } catch {}
  return <p>{size}</p>;
}
export const renders = [{}];
```

**What each version shows.** `10` as it is written, and nothing when it's compiled. In Node 26.15.1, Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 alike, with the run of [react-array-pattern-of-an-iterator](react-array-pattern-of-an-iterator.md#how-it-was-run).

**Where it comes from.** A block ends after each instruction within `try`, with two ways out of it. The way to `catch` comes after the instruction, when the variable has its new value already. Beside that the way that the old value would take starts at the constant `null`, which can't throw, and is cut. So nobody seems to read the 10. With a value that the compiler doesn't know, such as `({name} = user)`, there is a read before the assignment that can throw, and the component is right. We have found no ordinary component with this mistake.

**What ours does.** [lean-react-compiler](https://github.com/vjeux/lean-react-compiler) shows what the component shows as it is written.

**Known elsewhere.** Not found in the issues and pull requests of react/react on Jan 1 2027.
