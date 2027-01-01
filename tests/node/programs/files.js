// A program from a file reads that file, asks for what is there and what is not, and for a directory.
const fs = require('node:fs');
const path = require('node:path');
const own = fs.readFileSync(__filename, 'utf8');
console.log(path.basename(__filename), own.split('\n').length, own.startsWith('// A program'), require.main === module);
console.log(fs.existsSync(path.join(__dirname, 'nobody')), fs.statSync(__filename).isFile(), fs.statSync(__dirname).isDirectory());
try { fs.readFileSync('/nobody/has/this'); } catch (e) { console.log(e.code, e.syscall, e.errno, e.message); }
console.log(fs.readdirSync(__dirname).includes('files.js'));
const fd = fs.openSync(__filename, 'r');
const head = Buffer.alloc(12);
console.log(fs.readSync(fd, head, 0, 12, 0), head.toString());
fs.closeSync(fd);
