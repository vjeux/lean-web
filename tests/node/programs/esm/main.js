// ES modules: names and defaults of others, of a CommonJS module and of JSON, a cycle, `import()`, `import.meta` and `await` in the module itself.
import fs, { readFileSync } from 'node:fs';
import * as all from './names.js';
import old, { one, two } from './old.cjs';
import data from './data.json' with { type: 'json' };
import { createRequire, isBuiltin } from 'node:module';
console.log(fs.readFileSync === readFileSync, Object.keys(all), all.default(), all.changed);
all.change();
console.log(all.changed, old, one, two, data.list[1], typeof require, typeof module, this);
console.log(import.meta.url === new URL('main.js', import.meta.url).href, import.meta.filename === process.argv[1], import.meta.dirname.endsWith('esm'), import.meta.main);
console.log(import.meta.resolve('./names.js').endsWith('/esm/names.js'), isBuiltin('node:fs'), createRequire(import.meta.url)('./old.cjs') === old);
const later = await import('./later.js');
console.log(later.default, (await import('./later.js')) === later, await Promise.resolve('awaited'));
for (const name of ['./nobody.js', 'nobody', './data.json']) await import(name).then(console.log, (e) => console.log(name, e.code));
process.on('exit', (code) => console.log('exit', code));
