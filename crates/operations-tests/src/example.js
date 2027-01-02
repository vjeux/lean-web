// What the script of an example knows besides what a page has (`examples.rs`).
const tell = {
  keydown: (e) => e.key, keypress: (e) => e.key, keyup: (e) => e.key, beforeinput: (e) => `${e.inputType}/${e.data}`, input: (e) => e.inputType === undefined ? e.constructor.name : `${e.inputType}/${e.data}`,
  textInput: (e) => JSON.stringify(e.data), compositionstart: (e) => JSON.stringify(e.data), compositionupdate: (e) => JSON.stringify(e.data), compositionend: (e) => JSON.stringify(e.data),
};
let noted = [], listened = [];
const note = (e) => { const own = e.target === window ? "window" : e.target === document ? "document" : e.target.id || e.target.localName; noted.push(tell[e.type] ? `${e.type} ${own} ${tell[e.type](e)}` : `${e.type} ${own}`); };
const heard = (...types) => { for (const type of types) { listened.push(type); window.addEventListener(type, note, true); } };
const unheard = () => { for (const type of listened) window.removeEventListener(type, note, true); listened = []; noted = []; };
const told = () => { const all = noted.join(", "); noted = []; return all || "nothing"; };
const later = () => new Promise((done) => { setTimeout(() => setTimeout(done, 10), 10); });
