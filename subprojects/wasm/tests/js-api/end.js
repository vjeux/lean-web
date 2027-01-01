// Some files of the proposals are older than the harness and use two functions that it had: what is thrown has to be of the class of an error. The messages that they give with it are V8's, and no text says them.
var is_of_the_class_of = (thrown, error) => assert_equals(Object.getPrototypeOf(thrown), typeof error === "function" ? error.prototype : Object.getPrototypeOf(error), "the class of what is thrown");
self.assert_throws = (error, run) => {
  let thrown;
  let has_thrown = false;
  try {
    run();
  } catch (e) {
    [thrown, has_thrown] = [e, true];
  }
  assert_true(has_thrown, "it throws");
  is_of_the_class_of(thrown, error);
};
self.promise_rejects = (test, error, promise) => promise.then(() => assert_unreached("it is rejected"), (thrown) => is_of_the_class_of(thrown, error));
// The harness goes on until `loaded.js` says that the file is read: in a shell it would be at its end as soon as the first test of the file is, for it takes the script that it stands in itself for all there is. In a page it waits
// for the page's own event. `made` counts the tests that the file makes, so that one that comes behind the end is missed.
var ended = null;
var made = 0;
for (const name of ["test", "promise_test", "async_test"]) {
  const real = self[name];
  self[name] = function (...given) {
    made += 1;
    return real.apply(this, given);
  };
}
setup({ output: false, explicit_done: !self.document });
add_completion_callback((tests, status) => {
  ended = { harness: [status.status, status.message], tests: tests.map(({ name, status, message }) => [name, status, message]) };
});
var results = () => JSON.stringify(ended && { made, ...ended });
