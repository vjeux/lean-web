import EcmaParse.Es2026.AnnexB.Next.Later.Parser
import Run.Interfaces

/-!
# What has to be so of a realm with the interfaces of the web

What no page of a browser is asked: which objects a page may lose while it runs, and what our texts were corrected for. The suite `idl` asks for each by its name.
-/

namespace Run.InterfacesTest

open Ecma Ecma.Machine Run.Interfaces

/-- `(module (import "m" "f" (func $f (result i32))) (table (export "t") 1 funcref) (elem (i32.const 0) $f))`, and two functions that nothing of the language refers to any more once `forget` has run: one is an entry
of the table of an instance, and the other one is nowhere. -/
def begin_ : String := "
  const bytes = Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, 1, 5, 1, 0x60, 0, 1, 0x7f, 2, 7, 1, 1, 0x6d, 1, 0x66, 0, 0, 4, 4, 1, 0x70, 0, 1, 7, 5, 1, 1, 0x74, 1, 0, 9, 7, 1, 0, 0x41, 0, 11, 1, 0);
  var inTheTable = () => 7, nowhere = () => 8;
  const table = new WebAssembly.Instance(new WebAssembly.Module(bytes), { m: { f: inTheTable } }).exports.t;
  const refToTheEntry = new WeakRef(inTheTable), refToTheOther = new WeakRef(nowhere);"

def forget : String := "inTheTable = nowhere = undefined;"

/-- A script that asks a WeakRef for its target, where a collection takes one object. Its value, or none when the object can't be taken, since something that is used refers to it. -/
def losing (R : Ready) (r : Live) (object : Ref) (source : String) : Except String (Option (Value M)) := do
  match activate R.program n%"Idl.RunScript" [r.context, sourceText source] r.store with
  | .error why => .error (shown why)
  | .ok (frame, σ) => match Machine.run budget R.program (host R.source r.agent) ⟨[frame], [], r.agent, σ, r.state, 0⟩ [.collect [object]] with
    | .done (.completion _ v _) _ [] => .ok (some v)
    | .stop .invalidChoice _ _ => .ok none
    | .stop why _ _ => .error (shown why)
    | _ => .error "the script does not end, or asks for no collection"

/-- What a script gives, and the realm behind it. -/
def gives (R : Ready) (r : Live) (source : String) : Except String (Value M × Live) :=
  match r.run R source with
  | .error over => .error over.why
  | .ok (_, v, r) => .ok (v, r)

/-- The end of a job: what WeakRefs have given is no longer kept alive for them (ECMA-262 §9.10.2). -/
def endOfJob (R : Ready) (r : Live) : Except String Live :=
  match call R r.agent n%"ClearKeptObjects" [] r.store r.state with
  | .error over => .error over.why
  | .ok (_, store, state) => .ok { r with store, state }

/-- Whether the entry of the table can be taken, and the other function; what the WeakRef of each gives then; whether the entry could be taken if nobody asked what WebAssembly refers to; and what a call of the
entry gives. -/
def functionsOfATable (R : Ready) : Except String (Bool × Bool × Bool × Bool) := do
  let r ← (Live.new R "ShellGlobalScope").mapError (·.why)
  let (_, r) ← gives R r begin_
  let (.obj entry, r) ← gives R r "inTheTable" | .error "no function"
  let (.obj other, r) ← gives R r "nowhere" | .error "no function"
  let (_, r) ← gives R r forget
  let r ← endOfJob R r
  let ofTheEntry ← losing R r entry "refToTheEntry.deref()"
  let ofTheOther ← losing R r other "refToTheOther.deref()"
  let without := { r with state.page.assembly.hosts := #[] }
  let ofNobody ← losing R without entry "refToTheEntry.deref()"
  let (called, _) ← gives R r "table.get(0)() === 7"
  return (ofTheEntry matches none, ofTheOther matches some .undefined, ofNobody matches some .undefined, called matches .bool true)

/-- spec 013 FR5, spec 016 FR5: a page keeps the functions that only WebAssembly refers to, such as an entry of an instance's table: no collection can take one, while it can take a function that nothing refers to. What keeps
them is that a page is asked for what WebAssembly calls (`Web.State.values`): without that the entry could be taken as well. -/
def a_page_keeps_the_functions_of_a_table (R : Ready) : Bool := functionsOfATable R matches .ok (true, true, true, true)

/-- What an expression gives in a new window, when that is *true*. -/
def isTrueInAWindow (R : Ready) (source : String) : Except String Bool := do
  let r ← (Live.new R "Window").mapError (·.why)
  let (value, _) ← gives R r source
  return value matches .bool true

/-- What an expression gives when a script has run in a new realm and nothing waits any more, when that is *true*. -/
def isTrueAfterwards (R : Ready) (global script source : String) : Except String Bool := do
  let r ← (Live.new R global).mapError (·.why)
  let (_, r) ← gives R r script
  let r ← (r.goOn R (turns := turns)).mapError (·.why)
  let (value, _) ← gives R r source
  return value matches .bool true

/-- spec 020 FR1, spec 002 FR1 (DOM §4.13, `setAttribute`, step 1, as web-platform-tests asserts it): the name of an attribute of a processing instruction matches XML's `Name`, and its value is made of XML's `Char`. The other names and
values are an *"InvalidCharacterError"*, and leave the node's data as it was; an element takes the same names. -/
def names_of_attributes_in_a_processing_instruction (R : Ready) : Bool := isTrueInAWindow R "
  const answer = (name, value) => { const pi = document.createProcessingInstruction('t', ''); try { pi.setAttribute(name, value); return pi.data; } catch (error) { return error.name + pi.data; } };
  const refused = [['a$b', '1'], ['0', '1'], ['-a', '1'], ['a×', '1'], ['', '1'], ['a', '\\f'], ['a', 'x\\u0000'], ['a', '\\ufffe']];
  const element = document.createElementNS(null, 'e');
  element.setAttribute('a$b', '\\f');
  refused.every(([name, value]) => answer(name, value) === 'InvalidCharacterError') && answer('é', '<') === 'é=\"&lt;\"' && answer('a:b', '\\t') === 'a:b=\"\\t\"' && element.getAttribute('a$b') === '\\f'" matches .ok true

/-- spec 020 FR1, spec 002 FR1 (DOM §4.4, a node equals a node, as web-platform-tests asserts it): nodes with one type are compared by what is in them, though the one is an `XMLDocument` and the other a `Document`, or a shadow root and
a document fragment. A CDATA section is no text, though its interface inherits from `Text`. -/
def equal_nodes (R : Ready) : Bool := isTrueInAWindow R "
  const xml = document.implementation.createDocument(null, ''), plain = new Document(), e = document.createElementNS('urn:x', 'e'), f = xml.createElementNS('urn:x', 'e');
  const fragment = document.createDocumentFragment(), text = document.createTextNode('a'), section = xml.createCDATASection('a');
  const before = xml.isEqualNode(plain) && plain.isEqualNode(xml) && e.isEqualNode(f) && !text.isEqualNode(section) && !section.isEqualNode(text) && !fragment.isEqualNode(plain);
  xml.append(f);
  before && !xml.isEqualNode(plain) && (plain.append(plain.importNode(f)), xml.isEqualNode(plain))" matches .ok true

/-- spec 020 FR1 (Fetch §5.1, append a header, step 1, and set; §2.2.6): a header has its value without the white space around it, several values of one name are joined with a comma, and an iterator goes through them by name, with each
`Set-Cookie` alone. A response from a script has the status, the reason and the headers that it was given, and one of `Response.error()` takes no header. -/
def headers_and_responses (R : Ready) : Bool := isTrueInAWindow R "
  const headers = new Headers({ 'X-B': '1' });
  headers.append('a', ' 2\\t'); headers.append('x-b', '3 '); headers.append('Set-Cookie', 'c'); headers.append('set-cookie', 'd');
  const response = new Response(null, { status: 201, statusText: 'made', headers: { a: '\\n b ' } });
  const refuses = (f) => { try { f(); return false; } catch (error) { return error instanceof TypeError; } };
  [...headers].map((pair) => pair.join('=')).join('|') === 'a=2|set-cookie=c|set-cookie=d|x-b=1, 3' && headers.getSetCookie().length === 2 &&
    response.status === 201 && response.statusText === 'made' && response.ok && response.headers.get('A') === 'b' && response.body === null &&
    refuses(() => Response.error().headers.append('a', 'b')) && refuses(() => headers.append('a b', 'c'))" matches .ok true

/-- spec 020 FR1, spec 002 FR7 (HTML §8.1.3.1, an environment settings object; Fetch §5.4, the constructor of `Request`, steps 3 and 7; §5.5, `redirect()`, step 1): a request and a redirect resolve an address against that of the page, a
referrer of another origin is the page itself, and the page of a frame has the same address. -/
def a_page_has_an_address (R : Ready) : Bool := isTrueInAWindow R "
  const page = new Request('').url, other = newRealm();
  page === 'http://localhost/' && new Request('a?b', { referrer: '/c' }).url === page + 'a?b' && new Request('a', { referrer: '/c' }).referrer === page + 'c' &&
    new Request('a', { referrer: 'https://b.example/' }).referrer === 'about:client' && Response.redirect('/d', 303).headers.get('location') === page + 'd' &&
    new other.Request('e').url === page + 'e' && new Request(new other.Request('f')) instanceof Request" matches .ok true

/-- spec 020 FR1, spec 002 FR1 (DOM §6.2, `firstChild()` and its neighbours; §4.5 `importNode()`, step 5.3; §4.4 `compareDocumentPosition()`, step 6): a walker gives the child that it goes to, or null, a node is imported with options that
name no registry, and an attribute without an element has its place beside every other node, which is the other one when both are asked the other way round. -/
def walkers_and_imports (R : Ready) : Bool := isTrueInAWindow R "
  const xml = document.implementation.createDocument('urn:x', 'r'), r = xml.documentElement;
  for (const name of ['a', 'b', 'c']) r.appendChild(xml.createElementNS('urn:x', name));
  const walker = xml.createTreeWalker(r), names = [walker.firstChild(), walker.nextSibling(), walker.nextSibling(), walker.nextSibling(), walker.firstChild(), walker.previousSibling()].map((n) => n && n.nodeName);
  walker.currentNode = r;
  const last = walker.lastChild().nodeName, whole = document.importNode(r, {}), own = document.importNode(r, { selfOnly: true });
  const a = document.createAttribute('a'), b = document.createAttribute('b'), other = (x, y) => (x.compareDocumentPosition(y) & 33) === 33 && ((x.compareDocumentPosition(y) ^ y.compareDocumentPosition(x)) & 6) === 6;
  names.join() === 'a,b,c,,,b' && last === 'c' && whole.childNodes.length === 3 && whole.ownerDocument === document && own.childNodes.length === 0 && other(a, b) && other(a, r) && other(document, a)" matches .ok true

/-- What some steps give in a realm where a script has run, and the realm after them. They run in a task of their own, as `Idl.RunScript` has one: a listener that they call is a script, and what prepares it asks for the task that runs (HTML §8.1.4.3,
prepare to run script, step 2). An event asks for the time when it is made (§2.2), and the clock stands still. -/
def after (R : Ready) (r : Live) (steps : AlgId) (args : List (Value M)) : Except String (Value M × Live) := do
  let .record context := r.context | .error "no context"
  let .record eventLoop := M.field r.store r.agent n%"event loop" | .error "no event loop"
  let (settings, σ) := M.alloc r.store n%"List" []
  let (task, σ) := M.alloc σ n%"task" [(n%"script evaluation environment settings object set", .list settings)]
  let σ := M.setField σ eventLoop n%"currently running task" (.record task)
  match activate R.program steps args σ with
  | .error why => .error (shown why)
  | .ok (frame, σ) => match runAnswering budget R.program (host R.source r.agent) (·.page) id still [] budget ⟨[frame], [context], r.agent, σ, r.state, 0⟩ [] with
    | .done v c _ => return (v, { r with store := M.setField c.store eventLoop n%"currently running task" .null, state := c.host })
    | .stop why c _ => .error (shown why ++ whereItWas c.frames)
    | _ => .error "the steps don't end"

/-- A new object without a tree, with a listener for the event `a` that an expression gives. -/
def listening (R : Ready) (listener : String) : Except String (Value M × Live) := do
  gives R (← (Live.new R "Window").mapError (·.why)) s!"var target = new EventTarget; target.addEventListener('a', {listener}); target"

/-- What dispatching an event at such an object gives, and the Record that was given for the flag which the steps set, afterwards. -/
def dispatched (R : Ready) (listener : String) : Except String (Bool × Bool) := do
  let (target, r) ← listening R listener
  let (event, r) ← gives R r "new Event('a')"
  let (flag, σ) := M.alloc r.store n%"Record" [(n%"value", .bool false)]
  let (v, r) ← after R { r with store := σ } n%"Dispatch" [event, target, .absent, .record flag]
  return (v matches .bool true, M.field r.store flag n%"value" matches .bool true)

/-- Whether an event `a` that is fired at such an object with these attributes goes on: its listener has not canceled it. -/
def fired (R : Ready) (listener : String) (attributes : List Name) : Except String Bool := do
  let (target, r) ← listening R listener
  let (given, σ) := M.alloc r.store n%"Record" (attributes.map fun name => (name, .bool true))
  return (← after R { r with store := σ } n%"FireAnEvent" [.str (M.strLit u%"a"), target, .absent, .record given]).1 matches .bool true

/-- spec 020 FR1 (DOM §2.9, inner invoke, step 2.13.2): whoever dispatches an event can ask afterwards whether a listener has thrown, as Indexed Database does (“If _legacyOutputDidListenersThrowFlag_ is true, then run abort a transaction”). -/
def a_listener_that_throws_is_told (R : Ready) : Bool := dispatched R "() => { throw 1; }" matches .ok (true, true) && dispatched R "() => {}" matches .ok (true, false)

/-- spec 020 FR1, spec 002 FR7 (DOM §2.10, “fire an event … with a description of how IDL attributes are to be initialized”): a listener finds each attribute as whoever fires the event has it, `composed` too, which is a flag of the event
and none of its slots. A listener that cancels an event with all three makes it give *false*; without one of them it gives *true*. -/
def a_fired_event_has_its_attributes (R : Ready) : Bool :=
  let cancels := "(event) => { if (event.bubbles && event.composed) event.preventDefault(); }"
  fired R cancels [n%"bubbles", n%"cancelable", n%"composed"] matches .ok false && fired R cancels [n%"bubbles", n%"cancelable"] matches .ok true && fired R cancels [n%"cancelable", n%"composed"] matches .ok true &&
    fired R cancels [n%"bubbles", n%"composed"] matches .ok true

/-- spec 020 FR1, spec 002 FR7 (DOM §4.3, notify mutation observers, step 7: “Fire an event named `slotchange`, with its `bubbles` attribute set to true, at _slot_”): it comes to the parent of what is in the agent's signal slots. -/
def a_slotchange_bubbles (R : Ready) : Bool :=
  let seen : Except String Bool := do
    let r ← (Live.new R "Window").mapError (·.why)
    let (child, r) ← gives R r "var seen = '', make = () => document.createElementNS('urn:x', 'x'), parent = make(), child = make();
      parent.append(child); parent.addEventListener('slotchange', (event) => { seen += event.type + event.bubbles + event.composed + (event.target === child); }); child"
    let (slots, σ) := M.alloc r.store n%"List" []
    let (_, r) ← after R { r with store := M.setField (M.setElems σ slots [child]) r.agent n%"signal slots" (.list slots) } n%"NotifyMutationObservers" []
    return (← gives R r "seen === 'slotchangetruefalsetrue'").1 matches .bool true
  seen matches .ok true

/-- spec 020 FR1, spec 002 FR7, spec 067 FR1 (WebGPU §22.3, dispatch error, step 3.1.1: “Fire an event named `uncapturederror` … with its `error` attribute initialized to _error_”): a listener finds the error in an event of that text's own interface. -/
def an_uncaptured_error_is_in_its_event (R : Ready) : Bool :=
  let seen : Except String Bool := do
    let (target, r) ← listening R "(event) => { target.seen = event instanceof GPUUncapturedErrorEvent && event.error === target.error && event.error.message; }"
    let (error, r) ← gives R r "target.error = new GPUValidationError('a limit')"
    let (.obj another, r) ← gives R r "new GPUUncapturedErrorEvent('b', { error: new GPUValidationError('another') })" | .error "no event"
    let (given, σ) := M.alloc r.store n%"Record" [(n%"error", error)]
    let (_, r) ← after R { r with store := σ } n%"FireAnEvent" [.str (M.strLit u%"a"), target, M.field σ another n%"PrimaryInterface", .record given]
    return (← gives R r "target.seen === 'a limit'").1 matches .bool true
  seen matches .ok true

/-- spec 016 FR5, spec 020 FR1 (WebAssembly JavaScript Interface, asynchronously compile a WebAssembly module, step 2.2: “Queue a task on _taskSource_, if provided”): `WebAssembly.compile` provides none, and the steps are
queued all the same, as a task of the JavaScript engine's own; a source that is provided is that of the task. It is asked of a worker, whose tasks are of no document. -/
def a_task_source_need_not_be_provided (R : Ready) : Bool :=
  let sources (given : Value M) : Except String (List Name) := do
    let (_, r) ← after R (← (Live.new R "DedicatedWorkerGlobalScope").mapError (·.why)) n%"QueueATaskOnTheSourceIfProvided" [given, .undefined]
    return r.state.page.tasks.map (·.source)
  sources .absent matches .ok [n%"JavaScript engine task source"] && sources (.enum n%"networking task source") matches .ok [n%"networking task source"]

/-- spec 020 FR2, spec 002 FR7 (Web IDL §3.2.22.1, to close an async iterator, step 5: “If _returnMethod_ is undefined, return a promise resolved with `undefined`”, corrected in docs/spec-issues/return-method-that-is-not-there.md):
closing one whose object has no `return` method, or *null*, gives a promise that is fulfilled. -/
def an_iterator_without_a_return_method_closes (R : Ready) : Bool :=
  let closed (object : String) : Except String (Value M) := do
    let (object, r) ← gives R (← (Live.new R "Window").mapError (·.why)) object
    let (record, σ) := M.alloc r.store n%"Record" [(n%"Iterator", object), (n%"NextMethod", .undefined), (n%"Done", .bool false)]
    let (iterator, σ) := M.alloc σ n%"Record" [(n%"underlying record", .record record)]
    let (capability, r) ← after R { r with store := σ } n%"CloseAnAsyncIterator" [.record iterator, .str (M.strLit u%"a reason")]
    let .completion _ (.record capability) _ := capability | .error "no promise"
    let .obj promise := M.field r.store capability n%"Promise" | .error "no promise"
    return M.field r.store promise n%"PromiseState"
  closed "({})" matches .ok (.enum n%"fulfilled") && closed "({ return: null })" matches .ok (.enum n%"fulfilled")

/-- spec 020 FR2, spec 002 FR7 (Web IDL §3.4.7: “If the [`LegacyOverrideBuiltIns`] extended attribute is specified on a partial interface definition, it is considered to appear on the interface itself”), as HTML has it at its part of
`Document`: an element with the name `title` comes before the attribute of the prototype, and one with the name of an interface that overrides nothing does not. -/
def a_name_comes_before_an_attribute (R : Ready) : Bool := isTrueInAWindow R "
  const d = document.implementation.createHTMLDocument('t'), image = d.createElement('img');
  const before = d.title === 't' && !Object.hasOwn(d, 'title');
  image.setAttribute('name', 'title'); d.documentElement.append(image);
  const form = d.createElement('form'); form.setAttribute('id', 'item'); d.documentElement.append(form);
  before && d.title === image && Object.hasOwn(d, 'title') && typeof d.forms.item === 'function' && d.forms.namedItem('item') === form" matches .ok true

/-- What an expression gives in a new realm of the shell, when that is *true*. -/
def isTrueInAShell (R : Ready) (source : String) : Except String Bool := do
  let r ← (Live.new R "ShellGlobalScope").mapError (·.why)
  let (value, _) ← gives R r source
  return value matches .bool true

/-- spec 016 FR5 (WebAssembly's proposal for ECMAScript modules, Modules; Source Phase Imports, %AbstractModuleSource%), as web-platform-tests asserts it: in a realm whose language has the texts after ES2026 the class `Module` inherits
from %AbstractModuleSource%, which is no global name, and its prototype object from that one's, whose getter says of a module object that it is a `WebAssembly.Module` and of another object nothing. In a realm of ES2026 alone it is
a class like any other. -/
def a_module_is_a_source (R : Ready) : Bool :=
  let ofTheClass := "const ofTheClass = Object.getPrototypeOf(WebAssembly.Module), ofItsObjects = Object.getPrototypeOf(WebAssembly.Module.prototype);"
  let withIt := do
    let R ← readyFor Ecma.Gen.Es2026.AnnexB.Next.Later.program EcmaParse.Es2026.AnnexB.Next.Later.edition.ops
    isTrueInAShell R (ofTheClass ++ "
      const tag = Object.getOwnPropertyDescriptor(ofItsObjects, Symbol.toStringTag).get, module = new WebAssembly.Module(Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0));
      typeof AbstractModuleSource === 'undefined' && ofTheClass.name === 'AbstractModuleSource' && ofTheClass.prototype === ofItsObjects && Object.getPrototypeOf(WebAssembly.Instance) === Function.prototype &&
        tag.call(module) === 'WebAssembly.Module' && tag.call({}) === undefined && module instanceof ofTheClass && WebAssembly.Module.prototype.constructor === WebAssembly.Module")
  let without := isTrueInAShell R (ofTheClass ++ " ofTheClass === Function.prototype && ofItsObjects === Object.prototype")
  withIt matches .ok true && without matches .ok true

/-- spec 016 FR5 (the same, The WebAssembly Namespace: “If _namespace_ is not a Module Namespace exotic object with a [[Module]] internal slot, throw a `TypeError` exception”), as web-platform-tests asserts it. -/
def an_instance_is_of_a_namespace (R : Ready) : Bool := isTrueInAShell R "
  [{}, null, undefined, 42, 'not a namespace', [], function () {}].every((value) => { try { WebAssembly.namespaceInstance(value); } catch (error) { return error instanceof TypeError; } })" matches .ok true

/-- spec 020 FR2 (Web IDL §2.13.32): `[AllowShared]` of `AllowSharedBufferSource` holds for the types of that union, so a view of a SharedArrayBuffer is a source of bytes, and `BodyInit` has no such attribute and refuses one. -/
def a_union_keeps_the_attributes_of_its_types (R : Ready) : Bool := isTrueInAWindow R "
  const shared = new Uint8Array(new SharedArrayBuffer(8));
  shared.set([0, 0x61, 0x73, 0x6d, 1, 0, 0, 0]);
  const refused = (() => { try { new Response(shared); return 'taken'; } catch (error) { return error.name; } })();
  WebAssembly.validate(shared) && WebAssembly.validate(shared.buffer) && WebAssembly.validate(new DataView(shared.buffer)) && refused === 'TypeError' && typeof new Response(shared.slice()).body === 'object'" matches .ok true

/-- spec 020 FR2, spec 016 FR5 (Web IDL §2.13.34): a source of bytes has as many as there are now: a view that follows its buffer grows and shrinks with it, one that is out of bounds or detached has none, and no bytes are no
module. -/
def a_source_of_bytes_has_the_length_of_now (R : Ready) : Bool := isTrueInAShell R "
  const module = [0, 0x61, 0x73, 0x6d, 1, 0, 0, 0], valid = WebAssembly.validate;
  const buffer = new ArrayBuffer(8, { maxByteLength: 16 }), growing = new SharedArrayBuffer(8, { maxByteLength: 16 });
  for (const one of [buffer, growing]) new Uint8Array(one).set(module);
  const views = [new Uint8Array(buffer), new DataView(buffer), new Uint8Array(buffer, 0, 8), new DataView(buffer, 0, 8)];
  const first = views.every((one) => valid(one)) && valid(buffer) && valid(growing) && valid(new Uint8Array(growing));
  buffer.resize(12), growing.grow(12);
  const second = views.map((one) => valid(one)).join() + valid(buffer) + valid(growing) + valid(new DataView(growing));
  buffer.resize(4);
  const third = views.some((one) => valid(one));
  const gone = new Uint8Array(module);
  gone.buffer.transfer();
  first && second === 'false,false,true,truefalsefalsefalse' && !third && !valid(gone)" matches .ok true

/-- spec 016 FR5: a memory has one content, whoever writes it: what WebAssembly writes before any program asks for its buffer is there, what a program writes through the buffer is there for WebAssembly, and so it stays when the memory
grows and another buffer takes the place of the first. Here the bytes stand in two places from the time that a buffer is asked for (`Web.Assembly.showMemory`).
`(module (memory (export "m") 1 3) (func (export "set") (param i32 i32) (i32.store8 (local.get 0) (local.get 1))) (func (export "get") (param i32) (result i32) (i32.load8_u (local.get 0)))
(func (export "grow") (param i32) (result i32) (memory.grow (local.get 0))))`. -/
def a_memory_is_what_everyone_writes (R : Ready) : Bool := isTrueInAShell R "
  const bytes = new Uint8Array([0, 97, 115, 109, 1, 0, 0, 0, 1, 16, 3, 96, 2, 127, 127, 0, 96, 1, 127, 1, 127, 96, 1, 127, 1, 127, 3, 4, 3, 0, 1, 2, 5, 4, 1, 1, 1, 3, 7, 24, 4, 1, 109, 2, 0, 3, 115, 101, 116, 0, 0, 3, 103,
    101, 116, 0, 1, 4, 103, 114, 111, 119, 0, 2, 10, 26, 3, 9, 0, 32, 0, 32, 1, 58, 0, 0, 11, 7, 0, 32, 0, 45, 0, 0, 11, 6, 0, 32, 0, 64, 0, 11]);
  const seen = [], made = () => new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports, a = made(), b = made(), c = made();
  a.set(5, 77), b.set(5, 88);
  seen.push(a.get(5), b.get(5));
  const first = new Uint8Array(a.m.buffer);
  seen.push(first[5]), first[6] = 99, seen.push(a.get(6)), a.set(7, 11), seen.push(first[7]);
  seen.push(a.grow(1), first.length, new Uint8Array(a.m.buffer)[6]);
  seen.push(b.grow(1), b.get(5), new Uint8Array(b.m.buffer)[5], b.m.buffer.byteLength);
  c.set(1, 3);
  const resizable = c.m.toResizableBuffer();
  seen.push(new Uint8Array(resizable)[1]), resizable.resize(131072), c.set(70000, 9), seen.push(new Uint8Array(resizable)[70000], c.get(1));
  seen.join() === '77,88,77,99,11,1,0,99,1,88,88,131072,3,9,3'" matches .ok true

/-- spec 016 FR5 (`docs/spec-issues/wasm-js-{order-of-results,index-before-a-value,builtins-in-a-string,exnref-imports}.md`): what `exports` and `imports` give has its members in the order of their declaration; a table says first that it
has no such place, and then what is wrong with the value or with the type of its elements, and one of exceptions does not grow with a value; and a String instead of a list names no builtins.
`(module (import "a" "b" (memory 1)) (table (export "t") 1 exnref) (export "m" (memory 0)))` and `(module (import "wasm:js-string" "length" (func (param externref) (result externref))))`, whose type is not that of the builtin. -/
def what_engines_agree_on (R : Ready) : Bool := isTrueInAShell R "
  const head = [0, 0x61, 0x73, 0x6d, 1, 0, 0, 0], seen = [];
  const gives = (f) => { try { seen.push(String(f())); } catch (error) { seen.push(error.name); } };
  const module = new WebAssembly.Module(Uint8Array.of(...head, 2, 8, 1, 1, 97, 1, 98, 2, 0, 1, 4, 4, 1, 0x69, 0, 1, 7, 9, 2, 1, 116, 1, 0, 1, 109, 2, 0));
  gives(() => JSON.stringify([WebAssembly.Module.exports(module)[1], WebAssembly.Module.imports(module)[0]]));
  const { t } = new WebAssembly.Instance(module, { a: { b: new WebAssembly.Memory({ initial: 1 }) } }).exports;
  const functions = new WebAssembly.Table({ element: 'anyfunc', initial: 1 });
  for (const index of [0, 5]) gives(() => functions.set(index, {})), gives(() => t.get(index)), gives(() => t.set(index, null));
  gives(() => t.get({ valueOf() { throw new EvalError(); } }));
  gives(() => t.grow(1)), gives(() => t.grow(1, null)), gives(() => t.length);
  const other = Uint8Array.of(...head, 1, 6, 1, 0x60, 1, 0x6f, 1, 0x6f, 2, 25, 1, 14, ...[...'wasm:js-string'].map((c) => c.charCodeAt(0)), 6, ...[...'length'].map((c) => c.charCodeAt(0)), 0, 0);
  for (const builtins of [['js-string'], 'js-string', undefined, 1]) gives(() => WebAssembly.validate(other, { builtins }));
  seen.join(' ') === '[{\"name\":\"m\",\"kind\":\"memory\"},{\"module\":\"a\",\"name\":\"b\",\"kind\":\"memory\"}] TypeError TypeError TypeError RangeError RangeError RangeError EvalError 1 TypeError 2 false true true TypeError'" matches .ok true

/-- spec 016 FR5 (`docs/spec-issues/wasm-js-traps-through-javascript.md`): WebAssembly can't catch a trap, also not when a function of JavaScript stands in between, throws its error again later, or rejects with it a promise that an
import waits for; so it is for a full stack, and the error that comes out is the same object. What else JavaScript throws it can catch: a `RuntimeError` of its own, the error of an active segment that goes beyond its memory, and that of too many arguments for a call, of which no text says anything else.
`(module (import "m" "f" (func)) (func (export "trap") unreachable) (func (export "all") (result i32) (block (try_table (catch_all 0) (call 0) (return (i32.const 0)))) (i32.const 1)))` and `(module (memory 1) (data (i32.const 65536) "a"))`. -/
def webassembly_catches_no_trap (R : Ready) : Bool := isTrueAfterwards R "ShellGlobalScope" "
  const head = [0, 97, 115, 109, 1, 0, 0, 0], { Instance, Module, promising, RuntimeError, Suspending } = WebAssembly, seen = [];
  const module = new Module(Uint8Array.of(...head, 1, 8, 2, 96, 0, 0, 96, 0, 1, 127, 2, 7, 1, 1, 109, 1, 102, 0, 0, 3, 3, 2, 0, 1, 7, 14, 2, 4, 116, 114, 97, 112, 0, 1, 3, 97, 108, 108, 0, 2, 10, 24, 2, 3, 0, 0, 11, 18, 0, 2, 64,
    31, 64, 1, 2, 0, 16, 0, 65, 0, 15, 11, 11, 65, 1, 11));
  const made = (f) => new Instance(module, { m: { f } }).exports, thrown = (f) => { try { f(); } catch (error) { return error; } };
  const trap = thrown(() => made(() => {}).trap()), full = thrown(() => { const fills = () => fills(); fills(); });
  const segment = thrown(() => new Instance(new Module(Uint8Array.of(...head, 5, 3, 1, 0, 1, 11, 9, 1, 0, 65, 128, 128, 4, 11, 1, 97))));
  const goesOn = (error) => { try { return made(() => { throw error; }).all(); } catch (other) { return other === error; } };
  seen.push(trap.name, segment.name, full.name, goesOn(trap), goesOn(Object.freeze(trap)), goesOn(full), goesOn(segment), goesOn(new RuntimeError()), goesOn(Object.create(trap)), goesOn(thrown(() => (() => {}).apply(null, { length: 130000 }))), made(() => {}).all());
  promising(made(new Suspending(() => Promise.reject(trap))).all)().then((value) => seen.push(value), (error) => seen.push(error === trap));" "
  seen.join() === 'RuntimeError,RuntimeError,RangeError,true,true,true,1,1,1,1,0,true'" matches .ok true

/-- spec 016 FR5 (the threads proposal's overview, Wait, 16 to 37; ECMA-262 §25.4.3.14, DoWait, step 12): `memory.atomic.wait32` does what `Atomics.wait` does, so where the agent can't suspend it throws a *TypeError*, and a handler of
WebAssembly catches it. `(module (memory 1 1 shared) (func (export "wait") (result i32) (memory.atomic.wait32 (i32.const 0) (i32.const 0) (i64.const 1000)))
(func (export "caught") (result i32) (block (try_table (catch_all 0) (drop (call 0)) (return (i32.const 0)))) (i32.const 1)))`. -/
def a_wait_needs_an_agent_that_can_suspend (R : Ready) : Bool := (do
  let r ← (Live.new R "ShellGlobalScope" { threads := true }).mapError (·.why)
  let r := { r with store := M.setField r.store r.agent n%"CanBlock" (.bool false) }
  let (value, _) ← gives R r "
    const { wait, caught } = new WebAssembly.Instance(new WebAssembly.Module(Uint8Array.of(0, 97, 115, 109, 1, 0, 0, 0, 1, 5, 1, 96, 0, 1, 127, 3, 3, 2, 0, 0, 5, 4, 1, 3, 1, 1, 7, 17, 2, 4, 119, 97, 105, 116, 0, 0, 6, 99, 97, 117, 103, 104, 116, 0, 1,
      10, 35, 2, 13, 0, 65, 0, 65, 0, 66, 232, 7, 254, 1, 2, 0, 11, 19, 0, 2, 64, 31, 64, 1, 2, 0, 16, 0, 26, 65, 0, 15, 11, 11, 65, 1, 11))).exports;
    const error = (() => { try { return wait(); } catch (error) { return error; } })();
    error instanceof TypeError && caught() === 1"
  return value matches .bool true : Except String Bool) matches .ok true

/-- spec 020 FR5 (HTML §2.1.1, §8.1.7): steps in parallel that do not say which task source they use run, and make their objects in the realm that began them: `WebAssembly.compile` gives a module and rejects with an error of its own
realm. -/
def steps_in_parallel_have_a_realm (R : Ready) : Bool := isTrueAfterwards R "ShellGlobalScope" "
  const empty = new Uint8Array([0, 0x61, 0x73, 0x6d, 1, 0, 0, 0]), seen = [];
  WebAssembly.compile(empty).then((module) => seen.push(module instanceof WebAssembly.Module));
  WebAssembly.compile(new Uint8Array(3)).catch((error) => seen.push(error instanceof WebAssembly.CompileError));
  WebAssembly.instantiate(empty).then(({ instance }) => seen.push(instance instanceof WebAssembly.Instance));" "seen.join() === 'true,true,true'" matches .ok true

/-- spec 020 FR5 (HTML §8.1.7.3): the shell's own global object is no event target, so a promise that is rejected there and that nobody handles is told to nobody, and the program goes on. -/
def a_rejected_promise_ends_no_program (R : Ready) : Bool := isTrueAfterwards R "ShellGlobalScope" "
  const seen = [];
  Promise.reject('nobody asks');
  WebAssembly.compile(new Uint8Array(3)).then(null, () => seen.push('later'));" "seen.join() === 'later'" matches .ok true

/- spec 020 FR1: a name that two stand-ins beside the shell have is said, as the linker says it of two programs, and not left to whichever stands first. -/
#guard twice [(n%"A", 1), (n%"B", 2), (n%"A", 3)] == some n%"A"
#guard twice [(n%"A", 1), (n%"B", 2)] == none
#guard match withoutTwice [(n%"CreateACSSStyleSheet", 1), (n%"B", 2), (n%"CreateACSSStyleSheet", 3)] with
  | .error why => why == "CreateACSSStyleSheet is defined twice"
  | .ok _ => false

/-- What has to be so of a realm, each by its name. The compiled program answers them for the suite `idl` (`held/<name>`), and no `#guard` asks here: Lean would have to interpret what links every
algorithm of ECMA-262 and of the web, which takes stock Lean four minutes and the program a second. -/
def all : List (String × (Ready → Bool)) :=
  [("a_page_keeps_the_functions_of_a_table", a_page_keeps_the_functions_of_a_table), ("names_of_attributes_in_a_processing_instruction", names_of_attributes_in_a_processing_instruction),
    ("equal_nodes", equal_nodes), ("headers_and_responses", headers_and_responses), ("a_page_has_an_address", a_page_has_an_address), ("walkers_and_imports", walkers_and_imports), ("a_listener_that_throws_is_told", a_listener_that_throws_is_told),
    ("a_fired_event_has_its_attributes", a_fired_event_has_its_attributes), ("a_slotchange_bubbles", a_slotchange_bubbles), ("an_uncaptured_error_is_in_its_event", an_uncaptured_error_is_in_its_event),
    ("a_task_source_need_not_be_provided", a_task_source_need_not_be_provided), ("an_iterator_without_a_return_method_closes", an_iterator_without_a_return_method_closes),
    ("a_name_comes_before_an_attribute", a_name_comes_before_an_attribute), ("a_module_is_a_source", a_module_is_a_source), ("an_instance_is_of_a_namespace", an_instance_is_of_a_namespace),
    ("a_union_keeps_the_attributes_of_its_types", a_union_keeps_the_attributes_of_its_types), ("a_source_of_bytes_has_the_length_of_now", a_source_of_bytes_has_the_length_of_now),
    ("a_memory_is_what_everyone_writes", a_memory_is_what_everyone_writes), ("what_engines_agree_on", what_engines_agree_on), ("webassembly_catches_no_trap", webassembly_catches_no_trap), ("a_wait_needs_an_agent_that_can_suspend", a_wait_needs_an_agent_that_can_suspend),
    ("steps_in_parallel_have_a_realm", steps_in_parallel_have_a_realm), ("a_rejected_promise_ends_no_program", a_rejected_promise_ends_no_program)]

end Run.InterfacesTest
