# A read that nobody uses is dropped, with the error that it throws

**In React**: React Compiler 1.0.0, `pruneableValue` in `DeadCodeElimination.ts`. The same in its Rust port, and on `main` of react/react at `599f5cd`.

**What the documentation says.** React Compiler “works with plain JavaScript, and understands the Rules of React” (react.dev, *React Compiler: Introduction*). The component keeps the [Rules of React](https://react.dev/reference/rules): it changes only what it has made itself in this render.

**The problem.** `user.name;` throws when `user` is *null*, and the error boundary shows its fallback. The compiler drops the read, since its value isn't used, and the component goes on. The same goes for `` `${value}` `` and `value + 1`: “Definitely safe to prune since they are read-only”, says the comment there. A getter that does something isn't called either.

**A program**, rendered with a user and then with *null*:

```jsx
export default function Checked({user}) {
  user.name;
  return <p>{user ? "a user" : "nobody"}</p>;
}
export const renders = [{user: {name: "Ada"}}, {user: null}];
```

**What each version shows.** `a user` and then a *TypeError* as it is written, and compiled `a user`, `nobody`. In Node 26.15.1, Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 alike, with the run of [react-array-pattern-of-an-iterator](react-array-pattern-of-an-iterator.md#how-it-was-run).

**Where it comes from.** The list of instructions that can be dropped has `PropertyLoad`, `BinaryExpression`, `TemplateLiteral` and others that can throw or call code.

**What ours does.** [lean-react-compiler](https://github.com/vjeux/lean-react-compiler) shows what the component shows as it is written. A read that can throw or call a getter is an effect for it.

**Known elsewhere.** Not found in the issues and pull requests of react/react on Jan 1 2027. That may be how it is meant.
