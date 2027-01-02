// What the suite asks of a global object and no text of ours has yet: a clock, and the stack of an error, which the suite reads and writes.
globalThis.performance = { now: () => 0 };
Object.defineProperty(Error.prototype, "stack", {
  configurable: true,
  get() {
    return String(this);
  },
  set(value) {
    Object.defineProperty(this, "stack", { configurable: true, writable: true, value });
  },
});
