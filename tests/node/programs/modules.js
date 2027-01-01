// What a program gets by `require`: its own modules, those of Node by both names, and JSON.
const assert = require('node:assert');
assert.strictEqual(require('fs'), require('node:fs'));
console.log(typeof require.resolve, module.id, module.children.length, require.resolve('node:path'), module.paths[0].endsWith('/node_modules'));
try { require('./nobody'); } catch (e) { console.log(e.code, e.message.split('\n')[0]); }
try { assert.strictEqual(1, 2); } catch (e) { console.log(e.code, e.actual, e.expected, e.message); }
const querystring = require('querystring');
console.log(querystring.parse('a=1&b=2&a=3'), querystring.stringify({ x: [1, 2], y: 'z w' }), require('os').EOL === '\n');
const { StringDecoder } = require('string_decoder');
const decoder = new StringDecoder('utf8');
console.log(decoder.write(Buffer.from([0xe2, 0x82])), decoder.write(Buffer.from([0xac])), JSON.stringify(decoder.end()));
console.log(process.version, process.versions.v8, process.argv.length, process.platform, process.arch, process.exitCode);
