// `node:path`, for POSIX and for Windows.
const path = require('node:path');
console.log(path.join('/a', '..', 'b', './c//d'), path.normalize('/x/../../y/./z/'), path.resolve('/a/b', '../c'));
console.log(path.relative('/data/one/two', '/data/three'), path.basename('/a/b.html', '.html'), path.extname('a.b.c'), path.dirname('/a/b/c'));
console.log(path.parse('/home/u/file.tar.gz'), path.format({ dir: '/d', name: 'n', ext: 'e' }));
console.log(path.win32.join('C:\\a', '..', 'b'), path.win32.parse('C:\\x\\y.txt').root, path.win32.relative('C:\\a\\b', 'C:\\a\\c'));
