// What the realm of our own has for the suite: `load` takes the tests of a file, and `runCase` runs one and prints how it ends, as JSON.
// Nearly every file of tests needs this module with all that it needs, two thirds of their text. What runs loads it once.
import "./webgpu/gpu_test.js";
import { Logger } from "./common/internal/logging/logger.js";
import { parseQuery } from "./common/internal/query/parseQuery.js";
import { globalTestConfig } from "./common/framework/test_config.js";

// Every subcase is over before the next one begins, so that an answer is the same each time.
globalTestConfig.maxSubcasesInFlight = 1;
globalTestConfig.subcasesBetweenAttemptingGC = Infinity;
globalTestConfig.casesBetweenReplacingDevice = 1;
// Nothing here takes longer than it needs: what stops a case is whoever waits for it.
globalTestConfig.noRaceWithRejectOnTimeout = true;

let tests;
globalThis.load = async (file) => {
  tests = (await import(`./webgpu/${file}.spec.js`)).g;
};

globalThis.runCase = async (text) => {
  const query = parseQuery(text);
  for (const test of tests.iterate()) {
    if (test.testPath.join() !== query.testPathParts.join()) continue;
    for (const one of test.iterate(query.params)) {
      const [recorder, result] = new Logger({ overrideDebugMode: false }).record(text);
      await one.run(recorder, query, []);
      print(JSON.stringify({ status: result.status, logs: (result.logs ?? []).map(({ name, message }) => [name, message]) }));
      return;
    }
  }
  throw new Error(`no case ${text}`);
};
