// What a `package.json` says to `require`: which file a directory has, what a package exports and imports by name, and what is no such file.
const said = (f) => { try { return f(); } catch (e) { return `${e.code}: ${e.message.split('\n')[0].replaceAll(__dirname, 'here')}`; } };
for (const name of ['plain', 'bom', 'escaped', 'numbers', 'twice']) console.log(name, said(() => require(`./${name}`)));
console.log(require('packages/inner'), require('#own') === require('./inner.js'), said(() => require.resolve('packages/data/one').replace(__dirname, 'here')));
for (const name of ['packages/hidden', 'packages/other', '#none', '#path']) console.log(name, said(() => require(name)));
for (const name of ['trailing', 'comma', 'array', 'empty', 'name', 'unclosed', 'control', 'surrogate']) console.log(name, said(() => require(`./refused/${name}`)));
console.log(require('node:module').findPackageJSON('./plain/there.js', __filename).replace(__dirname, 'here'), module.paths.length > 0);
