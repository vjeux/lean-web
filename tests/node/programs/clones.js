// Values that are written and read again: by `v8.serialize`, whose objects of their own C++ calls JavaScript for, and by `structuredClone` with what goes from one place to another.
const v8 = require('v8');
const { MessageChannel, MessagePort, receiveMessageOnPort } = require('worker_threads');
const again = (v) => v8.deserialize(v8.serialize(v));
const shared = { n: 1 };
const value = { a: [1, -0, 2.5, NaN, 1n << 70n, 'text', 'ü€'], d: new Date(0), r: /x+/gi, m: new Map([[shared, new Set([1, 'a'])]]), shared, u: undefined, b: new Uint8Array([1, 2, 3]), f: new Float64Array([0.5, -1]) };
value.self = value;
const back = again(value);
console.log(back, back.self === back, back.shared === [...back.m.keys()][0]);
console.log(v8.serialize({ x: [1.5, 'é', new Uint16Array([1, 2])] }).toString('hex'));
class Own extends v8.Serializer {
  _writeHostObject(o) { this.writeUint32(7); this.writeDouble(1.5); this.writeUint64(1, 2); this.writeRawBytes(Buffer.from(o.constructor.name)); }
  _getDataCloneError(message) { return Object.assign(new Error(`mine: ${message}`), { name: 'Mine' }); }
}
const writer = new Own();
writer._setTreatArrayBufferViewsAsHostObjects(true);
writer.writeHeader();
console.log(writer.writeValue({ v: new Int8Array(2) }));
const bytes = writer.releaseBuffer();
console.log(bytes.toString('hex'));
class Other extends v8.Deserializer { _readHostObject() { return [this.readUint32(), this.readDouble(), this.readUint64(), this.readRawBytes(9).toString()]; } }
const reader = new Other(bytes);
console.log(reader.readHeader(), reader.getWireFormatVersion(), reader.readValue());
for (const f of [() => new Own().writeValue(() => 1), () => v8.serialize(Symbol('s')), () => v8.deserialize(Buffer.from('ff0f', 'hex'))]) {
  try { console.log(f()); } catch (e) { console.log(e.name, '-', e.message); }
}
const { port1, port2 } = new MessageChannel();
const buffer = new ArrayBuffer(4);
new Uint8Array(buffer).set([1, 2, 3, 4]);
port1.postMessage({ buffer, when: new Date(5), e: new RangeError('far') }, [buffer]);
const { message } = receiveMessageOnPort(port2);
console.log(buffer.byteLength, message.buffer, message.when, message.e instanceof RangeError, message.e.message);
const sent = new SharedArrayBuffer(2);
port1.postMessage(sent);
new Uint8Array(sent)[1] = 9;
console.log(new Uint8Array(receiveMessageOnPort(port2).message));
const other = new MessageChannel();
port1.postMessage(other.port1, [other.port1]);
const moved = receiveMessageOnPort(port2).message;
console.log(moved instanceof MessagePort);
other.port2.postMessage('through');
console.log(receiveMessageOnPort(moved), receiveMessageOnPort(port2));
try { port1.postMessage(new WeakMap()); } catch (e) { console.log(e.name, '-', e.message, e.code); }
console.log(structuredClone(new Map([[1, { deep: [new Error('e').message] }]])));
for (const p of [port1, moved, other.port2]) p.close();
