// Digests: every name that the release has, what each of them gives, and what goes wrong.
const { createHash, getHashes, hash, randomBytes, randomUUID, timingSafeEqual } = require('node:crypto');
const text = Buffer.concat([Buffer.from('abc'), Buffer.alloc(200, 7)]);
console.log(getHashes().length, getHashes().join(' '));
for (const name of getHashes()) {
  const own = createHash(name, name.toLowerCase().startsWith('shake') ? { outputLength: 33 } : undefined);
  console.log(name, own.update(text.subarray(0, 64)).update(text.subarray(64)).digest('hex'));
}
console.log(hash('sha1', 'abc'), hash('md5', text, 'base64url'), hash('sha256', '', 'buffer').length);
const one = createHash('sha512').update('a');
const two = one.copy();
console.log(one.update('b').digest('hex').slice(0, 32), two.digest('hex').slice(0, 32));
for (const wrong of [() => createHash('nope'), () => one.update('c'), () => one.digest(), () => one.copy(), () => createHash('sha256', { outputLength: 31 }), () => createHash(5)]) {
  try { wrong(); console.log('nothing'); } catch (e) { console.log(e.name, e.code, e.message); }
}
console.log(randomBytes(8).length, randomUUID().length, timingSafeEqual(Buffer.from('a'), Buffer.from('a')));
