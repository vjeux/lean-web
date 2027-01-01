// An engine as a runner of spec 004 FR18: it reads one JSON request per line and writes one JSON answer per line,
// as `lean-web-run --batch` does. It runs in Node, and in the shells of SpiderMonkey and JavaScriptCore. Each
// request gets a realm of its own, in which its preludes and its test run as scripts, each followed by the promise
// jobs it left. Between the scripts of a test that has several, the engine also does what garbage collection left to do.
'use strict';

// The text of the global object is up to the host, and in the shells it says what Node's says. A program that goes over
// the properties of an error's constructor does not see what an engine adds to `Error`.
const plain = (global) => {
  Object.defineProperty(global, Symbol.toStringTag, { value: 'Object', configurable: true });
  for (const name of ['stackTraceLimit', 'captureStackTrace']) {
    Object.defineProperty(global.Error, name, { enumerable: false });
  }
  return global;
};

// What each of them has for it: a realm in which `print` is the given function, whether a text is a script, running
// one, which gives its value, running the promise jobs, reading a file, collecting garbage, calling something after the callbacks of finalization
// registries, and answering every line of the input.
const node = () => {
  const [fs, readline, v8, vm] = ['fs', 'readline', 'v8', 'vm'].map((name) => require(`node:${name}`));
  // Only a realm that is made now has it.
  v8.setFlagsFromString('--expose-gc');
  const collect = vm.runInNewContext('gc');
  v8.setFlagsFromString('--no-expose-gc');
  // What a program leaves rejected is its own business, and what a callback of a finalization registry throws; an error of
  // this file is not, and ends the process.
  process.on('unhandledRejection', () => {});
  process.on('uncaughtException', () => {});
  const own = (go) => {
    try {
      go();
    } catch (error) {
      fs.writeSync(2, `${error.stack}\n`);
      process.exit(1);
    }
  };
  return {
    // Its promise jobs run at the end of each script, unless it throws.
    realm: () => plain(vm.createContext(vm.constants.DONT_CONTEXTIFY, { microtaskMode: 'afterEvaluate' })),
    check: (source) => void new vm.Script(source),
    checkModule: (source) => void new vm.SourceTextModule(source),
    // Without `displayErrors: false` it reads `stack` of what is thrown, which a program can see.
    run: (realm, source) => new vm.Script(source).runInContext(realm, { displayErrors: false }),
    // Those of a script that throws are left, and run at the end of the next one.
    finish: (realm) => void new vm.Script('').runInContext(realm),
    read: (file) => fs.readFileSync(file, 'utf8'),
    collect: () => void collect(),
    // The callbacks of each registry are a task of the event loop of their own, and each posts the next one, so a program
    // can have about forty of them.
    later: (next) => {
      const wait = (turns) => void setImmediate(() => (turns === 0 ? own(next) : wait(turns - 1)));
      wait(40);
    },
    // One after the other, for what is between two scripts of a request gives way to the next line.
    serve: (answer) => {
      const lines = readline.createInterface({ input: process.stdin, crlfDelay: Infinity });
      const waiting = [];
      const next = () =>
        own(() => {
          answer(waiting[0], (text) => {
            process.stdout.write(`${text}\n`);
            waiting.shift();
            if (waiting.length > 0) setImmediate(next);
          });
        });
      lines.on('line', (line) => {
        waiting.push(line);
        if (waiting.length === 1) next();
      });
    },
  };
};

const shell = (engine) => {
  const { print, readline, setTimeout } = globalThis;
  return {
    later: (next) => void setTimeout(() => void setTimeout(next, 0), 0),
    serve: (answer) => {
      const go = () => {
        let isWaiting = false;
        let isThere = true;
        const write = (text) => {
          print(text);
          isThere = true;
          if (isWaiting) go();
        };
        while (isThere) {
          // At the end of the input one of them says `null`, and the other goes on with empty lines.
          const line = readline();
          if (!line) return;
          isThere = false;
          answer(line, write);
        }
        isWaiting = true;
      };
      go();
    },
    ...engine,
  };
};

const spidermonkey = ({ compileToStencil, drainJobQueue, gc, newGlobal, os } = globalThis) =>
  shell({
    collect: () => void gc(),
    realm: () => plain(newGlobal()),
    check: (source) => void compileToStencil(source),
    checkModule: (source) => void compileToStencil(source, { module: true }),
    run: (realm, source) => realm.evaluate(source),
    finish: () => drainJobQueue(),
    read: (file) => os.file.readFile(file),
  });

const javascriptcore = (
  { $, checkModuleSyntax, checkScriptSyntax, drainMicrotasks, fullGC, readFile } = globalThis,
) => {
  const realms = new WeakMap();
  // What these throw is a string.
  const syntax = (check, source) => {
    try {
      check(source);
    } catch (error) {
      throw new SyntaxError(String(error));
    }
  };
  // It takes whatever stands on the stack for a reference, also what a call left there that is over. So it is told again when
  // the script and its jobs are done, before any callback of a registry. (It then also takes what the script let go after it
  // had asked.) A callback that throws a value that is no object makes it write that to its output, which is no answer.
  const wipe = (n) => (n === 0 ? [] : [wipe(n - 1), n]);
  let isAsked = false;
  const collect = () => {
    isAsked = true;
    wipe(1000);
    fullGC();
  };
  return shell({
    collect,
    realm: () => {
      const realm = $.createRealm();
      realms.set(realm.global, realm);
      return plain(realm.global);
    },
    check: (source) => syntax(checkScriptSyntax, source),
    checkModule: (source) => syntax(checkModuleSyntax, source),
    run: (realm, source) => realms.get(realm).evalScript(source),
    finish: () => {
      drainMicrotasks();
      if (isAsked) collect();
      isAsked = false;
    },
    read: (file) => readFile(file),
  });
};

const engine =
  typeof process === 'object' ? node() : typeof newGlobal === 'function' ? spidermonkey() : javascriptcore();

// The name of the error's constructor, and its message; what is no error has no name. No getter of the program runs, as in
// the semantics: the jobs that a script left which throws come after this.
const { getOwnPropertyDescriptor, getPrototypeOf } = Object;
const isObject = (value) => (typeof value === 'object' && value !== null) || typeof value === 'function';
const property = (object, key) => {
  for (let o = object; o !== null; o = getPrototypeOf(o)) {
    const found = getOwnPropertyDescriptor(o, key);
    if (found) return found.value;
  }
  return undefined;
};
const show = (error) => {
  if (!isObject(error)) return { name: '', message: String(error) };
  try {
    const kind = property(error, 'constructor');
    const text = (value) => (typeof value === 'string' ? value : '');
    return { name: isObject(kind) ? text(property(kind, 'name')) : '', message: text(property(error, 'message')) };
  } catch {
    return { name: '', message: 'an object that does not say what it is' };
  }
};

// What becomes of a request. Where it yields, the engine goes on with something else first.
const answering = function* ({ test, mode, preludes, steps, parse }) {
  const printed = [];
  let isQuiet = false;
  const ended = (completion, file, error = null) =>
    ({ completion, in: file, error, printed: printed.slice(), async: null, steps: 0, recomputed: 0 });
  // One step is not enough for anything.
  if (steps <= 1) return ended('out-of-steps', null);
  if (parse) {
    const source = (mode === 'strict' ? '"use strict";\n' : '') + engine.read(test);
    try {
      (mode === 'module' ? engine.checkModule : engine.check)(source);
    } catch (error) {
      return ended('parse-error', null, show(error));
    }
    return ended('normal', null);
  }
  if (mode === 'module') return ended('unsupported', null, { name: 'unsupported', message: 'modules' });
  const realm = engine.realm();
  const print = (text) => {
    if (!isQuiet) printed.push(text);
  };
  const host = { print, collect: engine.collect, make: engine.realm, run: engine.run };
  Object.defineProperty(realm, 'host', { value: host, configurable: true });
  engine.run(realm, HOST);
  for (const file of [...preludes, test]) {
    // The first of the preludes is no part of the program.
    if (preludes.length > 1 && file !== preludes[0]) yield;
    const place = file === test ? null : file;
    const source = (file === test && mode === 'strict' ? '"use strict";\n' : '') + engine.read(file);
    try {
      engine.check(source);
    } catch (error) {
      return ended('parse-error', place, show(error));
    }
    try {
      engine.run(realm, source);
    } catch (error) {
      // A script that throws is the end, but the jobs that it left run, as in the shells. What looking at the error runs,
      // where that is a proxy, is not part of what the program did.
      isQuiet = true;
      const shown = show(error);
      isQuiet = false;
      engine.finish(realm);
      return ended('throw', place, shown);
    }
    engine.finish(realm);
  }
  const result = ended('normal', null);
  if (printed.some((line) => line.startsWith('Test262:AsyncTestFailure:'))) result.async = 'failed';
  else if (printed.includes('Test262:AsyncTestComplete')) result.async = 'done';
  return result;
};

// What the test host has too. These are functions of the realm that uses them, for that is where a promise job runs them.
const HOST = `{
  const { print: write, collect, make, run } = host;
  delete globalThis.host;
  const { print, gc } = { print(value) { write(\`\${value}\`); }, gc() { collect(); } };
  const createRealm = () => {
    const global = make();
    return { global, evalScript: (source) => run(global, source) };
  };
  for (const [name, value] of [['print', print], ['$262', { gc, createRealm }]]) {
    Object.defineProperty(globalThis, name, { value, writable: true, enumerable: false, configurable: true });
  }
}`;

// Half a surrogate pair has no place in UTF-8.
const wellFormed = (_, value) => (typeof value === 'string' ? value.toWellFormed() : value);

engine.serve((line, write) => {
  const answer = answering(JSON.parse(line));
  const go = () => {
    const { done, value } = answer.next();
    if (done) write(JSON.stringify(value, wellFormed));
    else engine.later(go);
  };
  go();
});
