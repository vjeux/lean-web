# A regular expression is kept with the place where it stopped

**In React**: React Compiler 1.0.0, `computeSignatureForInstruction` in `InferMutationAliasingEffects.ts`, case `RegExpLiteral`. The same in its Rust port, and on `main` of react/react at `599f5cd`.

**What the documentation says.** React Compiler “works with plain JavaScript, and understands the Rules of React” (react.dev, *React Compiler: Introduction*). The component keeps the [Rules of React](https://react.dev/reference/rules): it changes only what it has made itself in this render.

**The problem.** A regular expression with the flag `g` or `y` remembers in `lastIndex` where its last match ended. For the compiler a literal is a value like a Number (`ValueKind.Primitive`), which nobody can change. So it keeps the object from the first render on, and each `exec` goes on where the one in an earlier render stopped.

**A program**, rendered three times with another text:

```jsx
export default function FirstWord({text}) {
  const word = /\w+/g;
  const match = word.exec(text);
  return <p>{match ? match[0] : "none"}</p>;
}
export const renders = [{text: "one two"}, {text: "three four"}, {text: "five"}];
```

**What each version shows.** `one`, `three`, `five` as it is written, and compiled `one`, `ee`, `none`. In Node 26.15.1, Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 alike, with the run of [react-array-pattern-of-an-iterator](react-array-pattern-of-an-iterator.md#how-it-was-run).

**Where it comes from.** The instruction creates a primitive value, so for the compiler the call of `exec` changes nothing. A loop that runs until there is no match ends with `lastIndex` at 0, and so is right.

**What ours does.** [lean-react-compiler](https://github.com/vjeux/lean-react-compiler) shows what the component shows as it is written. `exec` changes the object for it, so the literal and the call are kept together.

**Known elsewhere.** [react/react#38949](https://github.com/react/react/pull/38949), a pull request of Dec 26 2026, open. We found it by comparing components made by chance, and looked for it afterwards.
