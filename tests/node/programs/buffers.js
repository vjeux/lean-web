// Buffers by every encoding, and what is no text of one (Node's `buffer`; RFC 4648; Infra §8 for base64).
const { Buffer } = require('node:buffer');
console.log(Buffer.from('€uro, ✓').toString('hex'), Buffer.from('ff00', 'hex'), Buffer.from('f0z1', 'hex'));
console.log(Buffer.from('€uro, ✓').toString('base64'), Buffer.from('4oKsdXJvLCDinJM=', 'base64').toString());
console.log(Buffer.from('a-_=', 'base64url').toString('base64url'), btoa('ab'), atob('YWI='));
for (const text of ['YQ', 'Y Q = =', 'Y', 'YQ=', '=', 'Y*Q=']) {
  try { console.log(JSON.stringify(text), JSON.stringify(atob(text))); } catch (e) { console.log(JSON.stringify(text), e.name); }
  console.log(Buffer.from(text, 'base64'), Buffer.from(text, 'base64url'));
}
const bytes = Buffer.alloc(8);
bytes.writeUInt32BE(0xdeadbeef, 0);
bytes.writeFloatLE(1.5, 4);
console.log(bytes, bytes.readInt16LE(1), Buffer.concat([bytes, Buffer.from('é', 'latin1')]), Buffer.compare(bytes, Buffer.alloc(3)));
console.log(Buffer.from([0xc3, 0x28, 0xe2, 0x82]).toString(), Buffer.from('ab', 'utf16le').equals(Buffer.from([97, 0, 98, 0])), Buffer.byteLength('€'));
