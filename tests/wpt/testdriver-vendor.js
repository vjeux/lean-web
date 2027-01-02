// What a page of web-platform-tests runs in the place of `resources/testdriver-vendor.js`, which the suite leaves to whoever runs it (https://web-platform-tests.org/writing-tests/testdriver.html): how a test does what a user
// does, such as a click. None of it is there yet, so each function stops what asks for it, by its name.
{
  const own = globalThis.test_driver_internal;
  const { stops } = globalThis.add_completion_callback ?? {};
  const none = (path) => function () {
    stops(`test_driver.${path}`);
  };
  const replace = (object, path) => {
    for (const key of Object.keys(object)) {
      if (typeof object[key] === "function") object[key] = none(`${path}${key}`);
      else if (typeof object[key] === "object" && object[key] !== null) replace(object[key], `${path}${key}.`);
    }
  };
  if (own !== undefined && stops !== undefined) {
    replace(own, "");
    own.in_automation = true;
  }
}
