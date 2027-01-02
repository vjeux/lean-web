// spec 021 FR25: every module that Node has, and every global, as `test/common` looks at each of them before one of Node's own tests begins. Loading `node:tls` starts a thread that reads the root certificates.
const { builtinModules } = require('node:module');
// Some are deprecated or an experiment, and say so with the number of the process.
process.removeAllListeners('warning');
process.on('warning', ({ name, code, message }) => console.log(name, code, message));
for (const name of builtinModules) console.log(name, typeof require(name), Object.keys(require(name)).length);
for (const name of Object.getOwnPropertyNames(globalThis).sort()) {
  const { get, writable, enumerable, configurable } = Object.getOwnPropertyDescriptor(globalThis, name);
  console.log(name, typeof globalThis[name], typeof get, writable, enumerable, configurable);
}
const { rootCertificates, getCACertificates, getCiphers } = require('node:tls');
console.log(rootCertificates.length, getCACertificates('bundled').length, getCiphers().length);
