# The end of an array pattern that nobody uses is dropped

**In React**: React Compiler 1.0.0, `rewriteInstruction` in `DeadCodeElimination.ts`. The same in its Rust port, and on `main` of react/react at `599f5cd`.

**What the documentation says.** React Compiler “works with plain JavaScript, and understands the Rules of React” (react.dev, *React Compiler: Introduction*). The component keeps the [Rules of React](https://react.dev/reference/rules): it changes only what it has made itself in this render.

**The problem.** `const [first, second] = left` takes two values out of an iterator, also when nobody reads `second`. The compiler makes it `const [first] = left`, and the next pattern gets the second value.

**A program**, rendered once:

```jsx
export default function Third({users}) {
  const left = users.values();
  const [first, second] = left;
  const [third] = left;
  return <p>{first}, {third}</p>;
}
export const renders = [{users: new Map([[1, "Ada"], [2, "Grace"], [3, "Linus"]])}];
```

**What each version shows.** `Ada, Linus` as it is written, and compiled `Ada, Grace`. In Node 26.15.1, Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 alike, with the run of [react-array-pattern-of-an-iterator](react-array-pattern-of-an-iterator.md#how-it-was-run).

**Where it comes from.** “Items at the end can simply be dropped”, says the comment there. That holds for an array. An iterator is asked once for each item (ES2026 §8.6.3 IteratorBindingInitialization), and a generator runs its code up to the next `yield` for it.

**What ours does.** [lean-react-compiler](https://github.com/vjeux/lean-react-compiler) shows what the component shows as it is written. It drops nothing of an array pattern.

**Known elsewhere.** Not found in the issues and pull requests of react/react on Jan 1 2027.
