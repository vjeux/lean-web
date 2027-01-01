# React Compiler puts a hook with another name into a block

**Where**: `babel-plugin-react-compiler` 1.0.0, with React and React DOM 19.3.1.

**What the documentation says.** The Rules of React, "React calls Components and Hooks", have the heading "Never pass around Hooks as regular values":

> Hooks should only be called inside of components or Hooks. Never pass it around as a regular value.

And about what happens then:

> Breaking this rule will cause React to not automatically optimize your component.

**The problem.** A variable at the top of a module gets a hook as its value, which breaks this rule. The compiler says nothing and optimizes the component: it takes the call for one of an ordinary function and remembers what it gave. So the hook isn't called again as long as its arguments are the same.

**A program.**

```jsx
import * as React from "react";
const sync = React.useSyncExternalStore;

function Now({store}) {
  return <p>{sync(store.subscribe, store.get)}</p>;
}
```

As it's written it shows each new value of the store. Compiled it shows the first one for as long as it's on the page:

```js
if ($[0] !== store.get || $[1] !== store.subscribe) {
  t1 = sync(store.subscribe, store.get);
```

Each row was rendered with React DOM 19.3.1, as it's written and compiled. A store or a context changed twice. The first row was tried in Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, too: `one, two, three` as it's written, and `one, one, one` compiled.

| How the hook gets its name | The compiler says | Compiled it shows |
|---|---|---|
| `const sync = React.useSyncExternalStore;` in the module | nothing | the first value |
| `const sync = React.useSyncExternalStore \|\| shim;` in the module | nothing | the first value |
| `const { useSyncExternalStore: sync } = React;` in the module | nothing | the first value |
| `const read = (x) => React.useContext(x);` in the module | nothing | the first value |
| `import { useSyncExternalStore as sync } from "react";` | nothing | what it should |
| `const sync = React.useSyncExternalStore;` in the component | that hooks can't be referenced as normal values | it isn't compiled |
| `const { useSyncExternalStore: sync } = React;` in the component | nothing | what it should |
| `const useStore = React.useSyncExternalStore;` in the module | nothing | what it should |

**Both sides.** The program breaks a rule, and for that the compiler promises nothing. But the documentation says that such a component isn't optimized, and here it is. In the component the compiler finds the same mistake and says so. And libraries have such code: `@mui/material` 9.6.0 reads `useSyncExternalStore` from a copy of React into a variable of the module, for versions without that hook. Compiled, such a component of it came out wrong.

**What lean-react-compiler does.** It did the same until Jan 1 2027. Now each name that gets a hook as its value somewhere in a module counts as one, and the component that calls it remembers nothing (`lean/Tests/Hooks.lean`). What can't be seen in the module stays, as a hook in an object that somebody else has made.

**Known elsewhere.** Nobody has sent this to React. We could not search its issues from here, and a search of the web on Jan 1 2027 found nothing about it.
