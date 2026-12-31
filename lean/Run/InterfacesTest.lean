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

/-- What has to be so of a realm, each by its name. The compiled program answers them for the suite `idl` (`held/<name>`), and no `#guard` asks here: Lean would have to interpret what links every
algorithm of ECMA-262 and of the web, which takes stock Lean four minutes and the program a second. -/
def all : List (String × (Ready → Bool)) :=
  [("a_page_keeps_the_functions_of_a_table", a_page_keeps_the_functions_of_a_table), ("names_of_attributes_in_a_processing_instruction", names_of_attributes_in_a_processing_instruction),
    ("equal_nodes", equal_nodes), ("headers_and_responses", headers_and_responses)]

end Run.InterfacesTest
