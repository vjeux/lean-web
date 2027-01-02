// What a page of web-platform-tests runs in the place of `resources/testharnessreport.js`, which the suite leaves to whoever runs it (https://web-platform-tests.org/writing-tests/testharness-api.html). It tells the runner of each
// subtest that it begins and what came of it, and says of work that stopped, since it came to a step that nobody has written yet, which subtest it was of. The host gives it functions for that (`lean/Run/Harness.lean`), which are gone
// again when a test runs.
{
  const [begins, ends, tells, says, closes, stops] = ["wptBegins", "wptEnds", "wptTells", "wptSays", "wptCloses", "wptStops"].map((name) => {
    const own = globalThis[name];
    delete globalThis[name];
    return own;
  });
  const { apply } = Reflect, { stringify } = JSON, { defineProperty } = Object;
  const bound = (method) => Function.prototype.call.bind(method);
  const unitAt = bound(String.prototype.charCodeAt), digits = bound(Number.prototype.toString), includes = bound(String.prototype.includes);
  const number = Symbol("number"), stopped = Symbol("stopped"), told = Symbol("told"), thrown = Symbol("thrown");
  // No step of this asks for anything that a page could have changed.
  const all = { __proto__: null, length: 0 };
  const set = (object, key, value) => defineProperty(object, key, { __proto__: null, value, writable: true, configurable: true });
  // A surrogate without its other half is written as the harness writes it: `U+d834`.
  const textOf = (value) => {
    if (value === null || value === undefined) return null;
    const text = `${value}`;
    let all = "";
    for (let i = 0; i < text.length; i++) {
      const unit = unitAt(text, i), next = unitAt(text, i + 1);
      if (unit >= 0xD800 && unit < 0xDC00 && next >= 0xDC00 && next < 0xE000) all += text[i] + text[++i];
      else all += unit >= 0xD800 && unit < 0xE000 ? `U+${digits(unit, 16)}` : text[i];
    }
    return all;
  };
  // An error that a text makes has no message, and then its class says what it is.
  const classOf = (error) => typeof error === "object" && error !== null ? textOf(error.name) : null;

  // A subtest that stopped has no result of its own. What `testharness.js` would make of it afterwards, such as a timeout, is nobody's answer.
  const stop = (test, why) => {
    if (test.phase >= test.phases.HAS_RESULT) return;
    set(test, stopped, why);
    test.set_status(test.FAIL, `stops: ${why}`);
    test.phase = test.phases.HAS_RESULT;
    test.done();
  };
  const tell = (test) => {
    if (test[told]) return;
    set(test, told, true);
    const message = textOf(test.message) || classOf(test[thrown]);
    says(stringify({ __proto__: null, ended: { __proto__: null, name: textOf(test.name), status: test.status, message, stopped: test[stopped] } }));
  };
  // What `f` gives. When its work stops, the run comes back to here, and `instead` hears why.
  const within = (test, self, f, given, instead) => {
    const why = begins(test[number]);
    if (why !== undefined) return instead(why);
    try {
      return apply(f, self, given);
    } finally {
      ends();
    }
  };

  setup({ output: false });
  add_test_state_callback((test) => {
    // Those of a worker or of another window have their steps there.
    if (test[number] !== undefined || typeof test.step !== "function") return;
    set(test, number, `${all.length}`);
    all[all.length++] = test;
    says(stringify({ __proto__: null, began: textOf(test.name) }));
    const { step, _add_cleanup } = test;
    set(test, "step", function (...given) {
      if (this.phase > this.phases.STARTED) return;
      const test = this, f = given[0];
      given[0] = function (...given) {
        try {
          return apply(f, this, given);
        } catch (error) {
          set(test, thrown, error);
          throw error;
        }
      };
      return within(this, this, step, given, (why) => stop(this, why));
    });
    // The steps of a cleanup run behind the result. Whoever comes after a cleanup that stopped has what it left.
    set(test, "_add_cleanup", function (callback) {
      apply(_add_cleanup, this, [(...given) => within(this, undefined, callback, given, (why) => void set(this, stopped, why))]);
    });
  });
  add_result_callback(tell);
  add_completion_callback((tests, status) => {
    for (let i = 0; i < tests.length; i++) tell(tests[i]);
    says(stringify({ __proto__: null, harness: { __proto__: null, status: status.status, message: textOf(status.message) } }));
    closes();
  });
  // Work outside of a step stopped: a listener, a timer, a file that came. `tests` has the numbers of the subtests that it was of.
  tells((why, tests) => {
    for (let i = 0; i < all.length; i++) if (includes(` ${tests} `, ` ${i} `)) stop(all[i], why);
  });
  // `testdriver-vendor.js` takes it from here: nobody tests the functions of the harness.
  set(add_completion_callback, "stops", stops);
}
