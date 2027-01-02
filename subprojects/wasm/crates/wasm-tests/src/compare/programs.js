// What an engine makes of programs: a line of JSON for each line of JSON. Each program runs in a realm of its own, behind the prelude, which stands here instead of its name. The
// answer comes when no job waits any more. It runs in Node, and in the shells of SpiderMonkey and JavaScriptCore.
"use strict";

const isNode = typeof process === "object";
const isSpiderMonkey = typeof newGlobal === "function";

const text = "PRELUDE";

// A function that runs scripts in a new realm, and gives what the last one gives.
const realm = () => {
  if (isNode) {
    const vm = require("node:vm");
    const context = vm.createContext(vm.constants.DONT_CONTEXTIFY);
    return (source) => new vm.Script(source).runInContext(context, { displayErrors: false });
  }
  if (isSpiderMonkey) {
    const global = newGlobal();
    return (source) => global.evaluate(source);
  }
  const realm = $.createRealm();
  return (source) => realm.evalScript(source);
};

// Runs a program, and gives a function that says what came of it.
const begin = ({ program }) => {
  const run = realm();
  try {
    run(text);
    run(program);
  } catch (error) {
    return () => ({ stopped: String(error) });
  }
  return () => JSON.parse(run("JSON.stringify({ says: lines })"));
};

if (isNode) {
  // A program can leave a promise that is rejected and that nobody looks at. Node would end for that.
  process.on("unhandledRejection", () => {});
  require("node:readline")
    .createInterface({ input: process.stdin })
    .on("line", (line) => {
      const answer = begin(JSON.parse(line));
      // Every job that there is comes before this.
      setImmediate(() => process.stdout.write(`${JSON.stringify(answer())}\n`));
    });
} else {
  // At the end of the input one of them says `null`, and the other goes on with empty lines.
  for (let line = readline(); line; line = readline()) {
    const answer = begin(JSON.parse(line));
    if (isSpiderMonkey) drainJobQueue();
    else drainMicrotasks();
    print(JSON.stringify(answer()));
  }
}
