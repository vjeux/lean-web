# A hook that returns the compiler’s own symbol returns nothing

**In React**: React Compiler 1.0.0, `PropagateEarlyReturns.ts` and `CodegenReactiveFunction.ts`. The same in its Rust port, and on `main` of react/react at `599f5cd`.

**What the documentation says.** React Compiler “works with plain JavaScript, and understands the Rules of React” (react.dev, *React Compiler: Introduction*).

**The problem.** A `return` within a block that is kept becomes a value that is compared with `Symbol.for("react.early_return_sentinel")` afterwards. Any program can make that symbol. A block that returns it has returned nothing for the compiled code. `Symbol.for("react.memo_cache_sentinel")`, for a place of the cache that is empty, is such a symbol, too.

**A program**, rendered once:

```jsx
import {useState} from "react";
const none = Symbol.for("react.early_return_sentinel");
function useNames(isNone) {
  const [name] = useState("Ada");
  const names = [];
  if (isNone) return none;
  names.push(name);
  return names;
}
export default function Names() {
  return <p>{String(useNames(true))}</p>;
}
export const renders = [{}];
```

**What each version shows.** `Symbol(react.early_return_sentinel)` as it is written, and compiled an empty text. In Node 26.15.1, Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 alike, with the run of [react-array-pattern-of-an-iterator](react-array-pattern-of-an-iterator.md#how-it-was-run).

**Where it comes from.** A symbol that only the compiler’s runtime has couldn’t be made by a program. No program does this by accident; the page is here since a proof has to say what it takes for granted.

**What ours does.** [lean-react-compiler](https://github.com/vjeux/lean-react-compiler) shows what the component shows as it is written. It keeps in the cache whether the block has returned.

**Known elsewhere.** Not found in the issues and pull requests of react/react on Jan 1 2027.
