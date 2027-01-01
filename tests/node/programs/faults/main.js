// A `package.json` that is no JSON text, with the fault in a value that Node never looks at.
for (const name of ['array', 'object', 'number', 'word', 'escape']) {
  try { console.log(name, require(`./${name}`)); } catch (e) { console.log(name, e.code); }
}
