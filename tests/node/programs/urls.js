// `URL` and `URLSearchParams` by the URL Standard, and Node's own functions on them.
const url = require('node:url');
const one = new URL('../b/./c?x=1&y=a%20b#top', 'https://user:pass@EXAMPLE.com:443/a/d/');
console.log(one.href, one.host, one.pathname, one.search, one.searchParams.get('y'), one.origin);
one.port = '8080'; one.hash = ''; one.searchParams.append('z', 'é&');
console.log(one.href, [...one.searchParams.keys()]);
console.log(url.fileURLToPath('file:///tmp/a%20b'), url.pathToFileURL('/tmp/a b#c').href, URL.canParse('nothing'));
console.log(new URL('http://bücher.example/ü').href, url.format({ protocol: 'http', host: 'a.b', pathname: '/c' }));
try { new URL('nothing'); } catch (e) { console.log(e.code, e.name, e.message, e.input); }
console.log(new URL('http://a/b?c#d'));
