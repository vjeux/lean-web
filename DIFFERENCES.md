# Differences from the references

Every intended difference between lean-web's semantics and its references (ECMA-262 with the pinned profile, the pinned WHATWG standards, the pinned Node release) is listed here, in the commit that makes it, with vjeux's approval (spec 002 FR1).

**vjeux's rule for the literal text against what is live.** vjeux, Dec 28 2026, 08:49 Paris, approving the first corrections: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". With his approval of proper tail calls per profile the same morning, it reads: each engine profile (v8, spidermonkey, javascriptcore) does what its live engine does, checked by running it; the test262 profile does what test262 asserts, and follows the text where test262 is silent, apart from the corrections listed here. Where the literal text and all three engines disagree, every profile follows the engines unless test262 asserts the text. Each such difference is listed here, per profile, with these words as its approval and the engine runs that show it. A case this does not settle (an engine that varies between runs or versions), a change that would make the test262 profile fail a test262 test, and any report upstream need his word for that case.

**The same rule for the web.** The decisions inbox applied it on Dec 28 2026 to the browsers, settling it without a further question to him: each browser profile (chromium, firefox, webkit) does what its browser does, checked by running it; the standards profile does what WPT asserts, and follows the text where WPT is silent; when a test asserts one of several behaviors the text allows, the standards profile does the one the test asserts, and the entry says that the text allows more. Where a browser's behavior varies with conditions the model does not track, its profile has a free choice among the behaviors measured, and the entry says that the choice is looser than the browser: proofs hold for every behavior it shows, and the profile also allows combinations it never shows. A profile gets one fixed behavior only after the browser's public source has been read and shows that the behavior depends only on conditions the model tracks; the entry cites that code, with the browser versions, how each condition was produced and how many runs showed it, and is checked again when the profile's browser version changes. An upstream report, to WPT or a standards body, is listed in `docs/spec-issues/` for a later batched question to him.

**Where every browser does the same, and the standard's text says otherwise.** vjeux, Jan 1 2027, 23:24 Paris: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong. Write down the spec." The browsers are followed, and the entry says what the text says, what they do, and the run that shows it. For a format that no browser reads, the programs that read and write it take their place. Where the browsers do not all agree, or only the pinned Node does otherwise, the standard stays the text, and the difference is written down. Such an entry has these words as its approval (spec 002 FR1).

**Where a text contradicts itself, and nothing that is live decides.** The decisions inbox, Dec 31 2026: such a text has no literal reading to fall back on, so we take the reading under which its other statements hold, such as its example, a table, or a property that it states, and write the entry, which says what those statements are and shows the arithmetic both ways. An example does not beat a formula just because it is an example: where one statement stands against one, and nothing else in the text decides, it is asked.

Each entry gives: the reference and the clause or API, what the reference does, what lean-web does, why, the approval, and the tests that pin the difference.

## Web IDL

### An assignment to a legacy platform object has a result (Web IDL §3.9.2, step 3)

- **The reference**: the internal method [[Set]] of a legacy platform object ends with “Perform ? OrdinarySetWithOwnDescriptor(_O_, _P_, _V_, _Receiver_, _ownDesc_)” and returns nothing. An internal method [[Set]] has to return a Boolean (ECMA-262 §10.1).
- **Here** ([result-of-a-legacy-platform-object-set](docs/spec-issues/result-of-a-legacy-platform-object-set.md)): the step returns what OrdinarySetWithOwnDescriptor returns. The correction is in `spec-data/webidl/2026-09/corrections.txt`, and holds in every profile.
- **Why**: read as written, `Reflect.set(document.getElementsByTagName("p"), "x", 1)` has no result, and neither has an assignment in strict mode code, which throws a *TypeError* for *false*.
- **All three browsers** return a Boolean. Firefox 162.0.1 and WebKit 27.2 return the one that the corrected step gives. Chromium 159.0.8154.112 returns *true* also where nothing is set, which its profile does not do yet.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### An interface object gets its slot when it is there (Web IDL §3.7.1, steps 7 and 10)

- **The reference**: step 7 is “Set _F_.[[Unforgeables]] to _unforgeables_”, and step 10 makes _F_.
- **Here** ([function-that-is-not-there-yet](docs/spec-issues/function-that-is-not-there-yet.md)): step 7 does nothing, and step 10 sets the slot. The correction is in `spec-data/webidl/2026-09/corrections.txt`, and holds in every profile.
- **Why**: read as written, no interface object can be made.
- **Browsers**: all three have the interface objects, and `location` of a document can not be configured, as its interface says with `[LegacyUnforgeable]` (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2, Dec 31 2026). The order of the two steps can not be seen.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### A sequence that is read asynchronously asks its own value for the methods (Web IDL §3.2.22, steps 2 and 3.1)

- **The reference**: both steps have GetMethod(obj, …), and nothing says what _obj_ is.
- **Here** ([method-of-an-object-that-has-no-name](docs/spec-issues/method-of-an-object-that-has-no-name.md)): both ask _V_, the value that is converted. The correction is in `spec-data/webidl/2026-09/corrections.txt`, and holds in every profile.
- **Why**: read as written, no value can be converted to such a sequence.
- **Browsers**: `ReadableStream.from` asks the value that it is given for `Symbol.asyncIterator` and, when that is not there, for `Symbol.iterator`, in Firefox 162.0.2 and WebKit 27.2 (Dec 31 2026). Chromium 159.0.8154.112 has no such function, and no other one takes an async sequence.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### A union takes the asynchronous method for an async sequence (Web IDL §3.2.24, step 11.1.1.2)

- **The reference**: the step takes _syncMethod_, which only the next step makes.
- **Here** ([method-of-the-wrong-kind](docs/spec-issues/method-of-the-wrong-kind.md)): it takes _asyncMethod_. The correction is in `spec-data/webidl/2026-09/corrections.txt`, and holds in every profile.
- **Why**: read as written, the step stops for every object with an asynchronous iterator.
- **Browsers**: no page can tell, for nothing that they ship takes a union with an async sequence. An object with an asynchronous iterator is text for `new Response(…)` in all three (Dec 31 2026).
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### The items of a list in JSON are named by Numbers (Infra §6, steps 2.3.1 and 2.3.2)

- **The reference**: ToString is asked for the name of a mathematical value, and it is for values of the language only.
- **Here** ([names-of-the-items-of-a-list](docs/spec-issues/names-of-the-items-of-a-list.md)): for that of the Number with this value. The correction is in `spec-data/infra/2026-07/corrections.txt`, and holds in every profile.
- **Why**: read as written, an assertion of ToString fails for each list in JSON.
- **Browsers**: every one of them reads and writes lists.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `suite operations/speculation`.

### An async iterator without a `return` method closes (Web IDL §3.2.22.1, to close an async iterator, step 5)

- **The reference**: step 5 asks whether _returnMethod_ is *undefined*, which is a Completion Record there, so it never is, and step 6 calls *undefined*.
- **Here** ([return-method-that-is-not-there](docs/spec-issues/return-method-that-is-not-there.md)): step 5 asks for its [[Value]]. The correction is in `spec-data/webidl/2026-09/corrections.txt`, and holds in every profile.
- **Why**: read as written, `cancel()` of a stream from such an iterable is rejected with a *TypeError*, and the step has no use.
- **Browsers**: in Firefox 162.0.2 and WebKit 27.2, run on Jan 1 2027, the promise is resolved, and WPT asserts it. Chromium 159.0.8154.112 has no `ReadableStream.from`.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `TODO suite wpt/streams`.

### The name of a setter is made of its attribute's identifier (Web IDL §3.7.6, the attribute setter, step 5)

- **The reference**: the step uses _id_, an alias of the steps inside of the setter.
- **Here** ([identifier-of-another-function](docs/spec-issues/identifier-of-another-function.md)): it uses the identifier of _attribute_, as the getter's step does. The correction is in `spec-data/webidl/2026-09/corrections.txt`, and holds in every profile.
- **Why**: read as written, no setter can be made.
- **Browsers**: the setter of `Element.prototype.id` has the name `set id` in Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, and that of `HTMLInputElement.prototype.value` is `set value` (Dec 31 2026).
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### Two functions of an observable array are made with their arguments in order (Web IDL §3.10, steps 18 and 20)

- **The reference**: CreateBuiltinFunction gets the List of slots, the length and the name, in this order.
- **Here** ([arguments-in-another-order](docs/spec-issues/arguments-in-another-order.md)): it gets the length, the name and the List, as the six other functions of the same algorithm do. The correction is in `spec-data/webidl/2026-09/corrections.txt`, and holds in every profile.
- **Why**: read as written, the length of a function is a List.
- **Browsers**: an assignment to an index of `document.adoptedStyleSheets` and to its length works in Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 (Dec 31 2026), so the function _set_ takes its four arguments. A page can not reach the functions themselves.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### The interfaces that one inherits from end (Web IDL §2.2, step 3.2)

- **The reference**: the step sets _interface_ to the interface that _I_ inherits from, and _I_ never changes.
- **Here** ([interfaces-that-an-interface-inherits-from](docs/spec-issues/interfaces-that-an-interface-inherits-from.md)): it is the interface that _interface_ inherits from. The correction is in `spec-data/webidl/2026-09/corrections.txt`, and holds in every profile.
- **Why**: read as written, the loop never ends.
- **Browsers**: `toJSON()` of a `PerformanceNavigationTiming` has the attributes of all four interfaces that it goes through, those of `PerformanceEntry` first, in Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 (Dec 31 2026).
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### `[LegacyNullToEmptyString]` holds for a `USVString` (Web IDL §3.2.12, step 1)

- **The reference**: the step converts to a `DOMString` without the extended attribute, which §3.4.6 has for both types.
- **Here** ([null-for-a-usvstring](docs/spec-issues/null-for-a-usvstring.md)): the `DOMString` has the extended attributes of the type. The correction is in `spec-data/webidl/2026-09/corrections.txt`, and holds in every profile.
- **Why**: read as written, the extended attribute does nothing there.
- **Browsers**: no page can tell. No pinned text has the attribute on a `USVString`, and no IDL that web-platform-tests keeps does.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### Each object has its own observable arrays (Web IDL §3.7.6, step 1.8)

- **The reference**: the step gives the array to the object that the attribute is defined on, which is the prototype; the getter asks the object that it is called on.
- **Here** ([observable-arrays-of-a-prototype](docs/spec-issues/observable-arrays-of-a-prototype.md)): an object gets its arrays when it is made. The correction is in `spec-data/webidl/2026-09/corrections.txt`, and holds in every profile.
- **Why**: read as written, `document.adoptedStyleSheets` has no value.
- **Browsers**: each document has an array of its own, the same one each time, and `Document.prototype.adoptedStyleSheets` throws a *TypeError*, in Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 (Dec 31 2026).
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### An overload with a sequence inside of a type is resolved (Web IDL §3.6, step 14)

- **The reference**: the step asserts that the type at the index is a sequence type, and the steps before it come there with a union, a nullable type and an async sequence too.
- **Here** ([overload-with-a-sequence-inside-of-a-type](docs/spec-issues/overload-with-a-sequence-inside-of-a-type.md)): the step is for the sequence type that the type is or has. The correction is in `spec-data/webidl/2026-09/corrections.txt`, and holds in every profile.
- **Why**: read as written, a run stops at the assertion.
- **Browsers**: no page can tell. Where an overloaded operation has a sequence at the deciding place, it has it as it is: `postMessage(message, transfer)` of a `MessagePort`, which takes any iterable in all three, `new MediaStream(tracks)`, `new PresentationRequest(urls)`. `new WebSocket(url, protocols)` has one inside of a union, works, and is not overloaded (Dec 31 2026).
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### A realm has one interface object for each interface (Web IDL §3.7.1, §3.8.2, §3.13.1)

- **The reference**: three places create an interface object, and none looks for one that is there.
- **Here** ([objects-that-a-realm-has-once](docs/spec-issues/objects-that-a-realm-has-once.md)): the realm keeps the first one, and the others ask for it. The correction is in `spec-data/webidl/2026-09/corrections.txt`, and holds in every profile.
- **Why**: read as written, `Text.prototype.constructor` is not `Text`.
- **Browsers**: it is `Text` in Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, the prototype of `Text` is `CharacterData`, and that of a text node is `Text.prototype` (Dec 31 2026).
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### What sentences say of a prototype object is defined with it (Web IDL §3.7.3, §3.7.4, §3.7.8, §3.7.11 to §3.13)

- **The reference**: the class string, the stringifier and what a maplike or setlike declaration brings are in sentences, and the steps that create the object have none of them.
- **Here** ([properties-that-no-step-defines](docs/spec-issues/properties-that-no-step-defines.md)): the last step of each defines them, in this order. The correction is in `spec-data/webidl/2026-09/corrections.txt`, and holds in every profile.
- **Why**: read as written, they would never be there.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 have all of them, on `Text.prototype`, `URL.prototype`, `FontFaceSet.prototype`, `CSS` and `WebAssembly` (Dec 31 2026). In which order the properties stand is each one's own: `docs/disagreements.md` has it.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### Two reflected elements have the names that their sections give (HTML §4.10.6, §6.12.1)

- **The reference**: `[Reflect]` without a name takes the one of the IDL attribute in ASCII lowercase (§2.6.2), which would be `commandforelement` and `popovertargetelement`.
- **Here** ([names-of-reflected-elements](docs/spec-issues/names-of-reflected-elements.md)): `commandForElement` reflects `commandfor` and `popoverTargetElement` reflects `popovertarget`, in every profile (`spec-data/html/2026-07/known-values.notation`).
- **Why**: the sections describe these content attributes and no others, and the steps of a button ask for the elements by these names. Chromium and Firefox do so, and WPT's copy of the IDL has the names.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `elements_reflect` of the suite `idl`.

### An exception that inherits from `DOMException` has its slots (Web IDL §3.8, step 5)

- **The reference**: the step gives [[ErrorData]] to objects of `DOMException` alone, and §3.14.1 says of its prototype object that it has [[ErrorData]] and [[Stack]] “like all built-in exceptions”.
- **Here** ([slots-of-a-domexception](docs/spec-issues/slots-of-a-domexception.md)): every object of `DOMException` or of an interface that inherits from it has both, and the prototype object has neither. The correction is in `spec-data/webidl/2026-09/corrections.txt`, and holds in every profile.
- **Why**: read as written, `Error.isError(new QuotaExceededError)` is *false*, and its serialization stops at a slot that is not there. In Chromium and WebKit it is *true*, and `Error.isError(DOMException.prototype)` is *false* in all three browsers.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### A type in a union keeps its extended attributes (Web IDL §2.13.32, step 3.1)

- **The reference**: the flattened member types of a union are made of the inner types of its members, so none of them has an extended attribute, and a value is converted as if there were none.
- **Here** ([attributes-of-a-union-member](docs/spec-issues/attributes-of-a-union-member.md)): a member type keeps its attributes unless the type inside is a nullable type or a union, which the next two steps take apart. The correction is in `spec-data/webidl/2026-09/corrections.txt`, and holds in every profile.
- **Why**: read as written, `[EnforceRange]` has no effect in `record<DOMString, (GPUSize64 or undefined)>` of WebGPU, and a limit of −1 would be a large number. Chromium and Firefox give a TypeError, and WebGPU's conformance suite asks for it. `[AllowShared]` has no effect in `AllowSharedBufferSource`, and a view of a SharedArrayBuffer would be refused, which all three JavaScript engines take for a module of WebAssembly (Jan 1 2027).
- **Approval**: vjeux's rule for the web above, Dec 28 2026: what the browsers agree on where a text's steps lose what it says elsewhere.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `suite idl`, `held/a_union_keeps_the_attributes_of_its_types`; the case `api/operation/adapter/requestDevice/limit/out_of_range` of `webgpu-cts`.

### The bytes of a view are those that it has now (Web IDL §2.13.34, get a copy of the bytes held by the buffer source, steps 5.3 and 6.2, byte length, step 2, and write, step 2)

- **The reference**: as many as its [[ByteLength]] says. That is ~auto~ for a view that follows a buffer which can be resized, and more than there are when such a buffer has become too short for the view. A SharedArrayBuffer that can grow has no [[ArrayBufferByteLength]].
- **Here** ([length-of-a-view-that-follows-its-buffer](docs/spec-issues/length-of-a-view-that-follows-its-buffer.md)): as many as ECMA-262 computes for the view or the buffer at that moment, and none when it is detached or out of bounds.
- **Why**: read as written, `WebAssembly.validate()` of such a view has no answer.
- **Who does so**: V8, SpiderMonkey and JavaScriptCore, where they take the view at all (Jan 1 2027; `wasm/sources-of-bytes` of the disagreements).
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `suite idl`, `held/a_source_of_bytes_has_the_length_of_now`.

### The `keys` of a setlike interface are a function with that name (Web IDL §3.7.12.4)

- **The reference**: the value of the property `keys` is the function object that is the value of `values`, whose name is `values`.
- **Here** ([keys-of-a-setlike](docs/spec-issues/keys-of-a-setlike.md)): it is a function of its own with the name `keys`, which gives an iterator of the same values. The correction is in `spec-data/webidl/2026-09/corrections.txt`, and holds in every profile.
- **Why**: WPT asserts the name for every interface with a setlike declaration (`resources/idlharness.js`), and the text allows no other than `values`. For `CustomStateSet` and `Highlight` all three browsers have two functions, for `FontFaceSet` Firefox has one.
- **Approval**: vjeux's rule for the web above: the standards profile does what WPT asserts.
- **Tests**: `window/CustomStateSet` in the suite `idl`; `corrections_of_the_web_standards_have_a_page_and_fit`.

### A promise is taken out of the record that stands for it (Web IDL §3.2.24.1, react, step 5, and wait for all, step 9.4)

- **The reference**: a promise is a PromiseCapability Record. To react to one asks the promise in it for its [[Realm]], and to wait for several gives PerformPromiseThen the record.
- **Here** ([promise-of-a-capability](docs/spec-issues/promise-of-a-capability.md)): the realm is that of the function that resolves the promise, which was made with it, and PerformPromiseThen gets the promise. The corrections are in `spec-data/webidl/2026-09/corrections.txt`, and hold in every profile.
- **Why**: no promise has a [[Realm]], so that read as written no reaction to a promise runs, and with it no stream.
- **Browsers**: what `cancel()` of a stream gives, which is the promise of such a reaction, is fulfilled with *undefined* in Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, and a pipe that a signal aborts, which waits for two promises, is rejected with the signal's reason (Jan 1 2027).
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `a_stream_is_read_to_its_end` and `a_pipe_is_aborted` in `lean/Run/StreamsTest.lean`.

## Encoding Standard

### The hooks for other standards take strings and byte sequences (Encoding §6 and §6.1), and three bytes are a queue with an end (§7.6)

- **The reference**: UTF-8 decode, UTF-8 decode without BOM, UTF-8 decode without BOM or fail, UTF-8 encode, decode and encode take an I/O queue and give one back.
- **Here** ([hooks-that-take-queues](docs/spec-issues/hooks-that-take-queues.md)): what is no I/O queue becomes one first, and what comes back is the string or the byte sequence of what was pushed to the output. The lone surrogate at the end of a `TextEncoderStream` becomes the three bytes of U+FFFD with an end-of-queue behind them. The corrections are in `spec-data/encoding/2026-12/corrections.txt`, and hold in every profile.
- **Why**: Infra, URL, Fetch and HTML give these hooks byte sequences and strings and go on with what comes back as a string or a byte sequence, and no text converts them. A page cannot see the queues.
- **Browsers**: what a page sees of the hooks is the same in Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 (Dec 31 2026): `TextEncoderStream` gives the bytes EF BF BD for a lone surrogate at the end, `new URLSearchParams("a=%C3%A9%FF")` has “é�”, and a text that a `Response` is made of comes back with U+FFFD for the lone surrogate.
- **Approval**: vjeux's rule above, Dec 28 2026, as the decisions inbox applied it to the web the same day. Coordinator's decision that it covers this place: Dec 30 2026.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### The queue of a `TextDecoderStream` has an end (Encoding §7.5, set up a text decoder stream, step 6)

- **The reference**: the queue is “a new I/O queue”, and nothing ever pushes end-of-queue to it, so the last read of the first chunk waits for ever.
- **Here** ([stream-decoder-without-an-end](docs/spec-issues/stream-decoder-without-an-end.md)): it begins as « end-of-queue », like the queue of a `TextDecoder`. The correction is in `spec-data/encoding/2026-12/corrections.txt`, and holds in every profile.
- **Why**: read as written, no `TextDecoderStream` gives anything.
- **Who does so**: Chromium, Firefox and WebKit give each chunk what it decodes to, run on Dec 30 2026.
- **Approval**: vjeux's rule above, Dec 28 2026, as the decisions inbox applied it to the web the same day. Coordinator's decision that it covers this place: Dec 30 2026.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

## URL Standard

### The `search` setter gives `searchParams` what the URL's query says (URL §6.1, the `search` setter, step 6)

- **The reference**: the Review Draft of August 2026 parses the value that was given, with its tabs and newlines. The URL parser has taken them out of the query.
- **Here** ([search-setter-parses-the-input](docs/spec-issues/search-setter-parses-the-input.md)): the URL's query is parsed, as the living standard says since. The correction is in `spec-data/url/2026-08/corrections.txt`, and holds in every profile but that of Chromium once there is one.
- **Why**: WPT asserts it in 36 subtests of `url/url-setters-stripping.any.js`.
- **Who does so**: Firefox and WebKit. Chromium does what the Review Draft says when `searchParams` has been asked for before the query is set, and otherwise makes the list from the URL. Run on Dec 31 2026.
- **Approval**: the rule for the web at the top of this page: "the standards profile does what WPT asserts, and follows the text where WPT is silent".
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

## DOM Standard

### The internal `createElementNS` steps use the document that they are given (DOM §4.5, step 2)

- **The reference**: the step flattens the options with “this”, in steps that no method has.
- **Here** ([this-in-internal-steps](docs/spec-issues/this-in-internal-steps.md)): with _document_, their first argument. The correction is in `spec-data/dom/2026-12/corrections.txt`, and holds in every profile.
- **Why**: `createDocument()` runs the same steps, and its “this” is no document. No page sees a difference.
- **Who does so**: Chromium, Firefox and WebKit, run on Dec 30 2026.
- **Approval**: vjeux's rule above, Dec 28 2026, as the decisions inbox applied it to the web the same day. Coordinator's decision that it covers this place: Dec 30 2026.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### A node that leaves a tree moves the iterators in it (DOM §4.2.3, remove, step 4.1, and move, step 10.1)

- **The reference**: both steps run “the `NodeIterator` pre-remove steps given _node_ and _iterator_”, and §6.1 defines these for an iterator and a node, in this order. Read as written, they ask the node for its reference, which it has not.
- **Here** ([pre-remove-steps-of-an-iterator](docs/spec-issues/pre-remove-steps-of-an-iterator.md)): the iterator comes first. The correction is in `spec-data/dom/2026-12/corrections.txt`, and holds in every profile.
- **Why**: the steps of §6.1 then hold as they are written, and give what the browsers give.
- **Who does so**: Chromium, Firefox and WebKit for `remove()`, and the first two for `moveBefore()`, which WebKit has not. Run on Dec 31 2026.
- **Approval**: vjeux's rule above, Dec 28 2026, as the decisions inbox applied it to the web the same day. Coordinator's decision that it covers this place: Dec 31 2026.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### `firstChild()` and its three neighbours of a `TreeWalker` return what they find (DOM §6.2)

- **The reference**: their steps are to "traverse children with this", or siblings, and nothing says that the method returns the result, which the IDL declares.
- **Here** ([result-of-traversing-children](docs/spec-issues/result-of-traversing-children.md)): each returns it. The corrections are in `spec-data/dom/2026-12/corrections.txt`, and hold in every profile.
- **Why**: read as written, the methods have no value, and no program could use them.
- **All three browsers** return it: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, run on Dec 31 2026.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`, and `walkers_and_imports` in `lean/Run/InterfacesTest.lean`.

### A checkbox and a radio button are changed by the first button only (DOM §2.9, dispatch, step 6.12)

- **The reference**: every `MouseEvent` with the type `click` activates its target, whatever `button` it names.
- **Here** ([clicks-of-other-buttons](docs/spec-issues/clicks-of-other-buttons.md)): one with another `button` than 0 activates no checkbox and no radio button, and the click is used up all the same. The correction is in `spec-data/dom/2026-12/corrections.txt`, and holds in every profile.
- **Why**: no browser changes them. Only a program can send such an event, for a browser fires `click` for the first button alone (Pointer Events §11.4.2).
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 2 2027, with the buttons 1, 2, 3 and 5.
- **Approval**: vjeux, Jan 1 2027, 23:24 Paris: where all browsers agree against a standard, they are followed.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `clicks_of_other_buttons` in `lean/Run/ClicksTest.lean`.

### `importNode()` asks only a registry that is there whether it is scoped (DOM §4.5, step 5.3)

- **The reference**: with a dictionary that names no registry, _registry_ is null at this step, which asks for its is scoped.
- **Here** ([importing-without-a-registry](docs/spec-issues/importing-without-a-registry.md)): null is not asked, as in `attachShadow()`. The correction is in `spec-data/dom/2026-12/corrections.txt`, and holds in every profile.
- **Why**: read as written, `importNode(node, {})` has no meaning.
- **All three browsers** copy the node: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, run on Dec 31 2026.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`, and `walkers_and_imports` in `lean/Run/InterfacesTest.lean`.

### Nodes of one type are compared, whatever they implement (DOM §4.4, a node equals a node)

- **The reference**: they are equal only when both "implement the same interfaces", so that no `XMLDocument` equals a `Document`, and no shadow root a document fragment.
- **Here** ([equal-nodes-of-different-interfaces](docs/spec-issues/equal-nodes-of-different-interfaces.md)): both have the same `nodeType`. The correction is in `spec-data/dom/2026-12/corrections.txt`, and holds in every profile.
- **Why**: WPT asserts it for a document that `createDocument()` has made and one of `createHTMLDocument()` (`dom/nodes/Node-isEqualNode.html`).
- **All three browsers** compare the types: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, run on Dec 31 2026.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`, and `equal_nodes` in `lean/Run/InterfacesTest.lean`, which the suite `idl` asks.

### An attribute of a processing instruction has a name and a value of XML (DOM §4.13, `setAttribute` and `toggleAttribute`, step 1)

- **The reference**: the Review Draft of December 2026 takes every valid attribute local name, `a$b` and `0` too, and every value.
- **Here** ([names-of-processing-instruction-attributes](docs/spec-issues/names-of-processing-instruction-attributes.md)): a name that doesn't match XML's `Name` is an *"InvalidCharacterError"*, and so is a value with a character that is no `Char`. The correction is in `spec-data/dom/2026-12/corrections.txt`, and holds in every profile but that of Chromium once there is one.
- **Why**: WPT asserts it in 42 subtests of `dom/nodes/processing-instruction-attributes.html`, for the standard as it changed since.
- **Who does so**: nobody yet. Chromium does what the Review Draft says, and Firefox and WebKit have no such methods. Run on Dec 31 2026.
- **Approval**: the rule for the web at the top of this page: "the standards profile does what WPT asserts, and follows the text where WPT is silent".
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`, and the case `webidl/names-of-attributes-in-a-processing-instruction`.

## Fetch Standard

### The steps for `Location` and `Access-Control-Max-Age` take the value of the header, and not the list of its values (Fetch §2.2.6, the location URL of a response, step 2, and §4.8, step 8.8)

- **The reference**: "extract header list values" returns a list, and the next step asks whether that is a header value, or greater than a number.
- **Here** ([value-of-a-header-that-is-no-list](docs/spec-issues/value-of-a-header-that-is-no-list.md)): the one value of the list. Both headers can have one only, and with several the list is failure. The corrections are in `spec-data/fetch/2026-12/corrections.txt`, and hold in every profile.
- **Why**: read as written, no redirect is ever followed.
- **What runs here today**: these steps by themselves. A whole `fetch("http://localhost/a")` stops in "populate request from client", at the navigable of the window, which nobody has written, and behind that at `ReadableStream`.
- **All three browsers** follow a redirect with one `Location`: run on Dec 31 2026 in Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit. With two that are the same all three follow it too, where the text has a failure, and so a network error; the page has the runs.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `locations` and `preflights` in `lean/Run/FetchTest.lean`, which the suite `idl` asks (`held/…`).

### The URL parser gets the address of a redirect with its bytes above 0x7F percent-encoded (Fetch §2.2.6, the location URL of a response, step 3)

- **The reference**: it gives the header value, a byte sequence, to the URL parser, which takes a string. No step says which string is meant.
- **Here** ([address-of-a-redirect-in-bytes](docs/spec-issues/address-of-a-redirect-in-bytes.md)): a byte up to 0x7F is its character, and one above that is percent-encoded as it is.
- **Why**: read as written, every redirect stops at the URL parser.
- **Who does so**: web-platform-tests asserts it in five cases, `fetch/api/redirect/redirect-location-escape.tentative.any.js`; Chromium 159.0.8154.112 and Firefox 162.0.2, run on Dec 31 2026 and Jan 1 2027, do it. Playwright's build 2413 of WebKit asks for another address when there is a byte above 0x7F; the page has the runs. The text's own change is open as [whatwg/fetch#883](https://github.com/whatwg/fetch/issues/883).
- **Approval**: the rule for the web at the top of this page: "the standards profile does what WPT asserts, and follows the text where WPT is silent".
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `locations` in `lean/Run/FetchTest.lean`.

### A body's stream changes in a task, not in parallel (Fetch §5.2, extract a body with type, step 12; §4.7, HTTP-network fetch, step 18)

- **The reference**: steps in parallel enqueue the bytes of a body into its stream and close or error it. A read request that waits settles its promise then, and "queue a microtask" asserts that it isn't called in parallel.
- **Here** ([streams-that-steps-in-parallel-change](docs/spec-issues/streams-that-steps-in-parallel-change.md)): they do so in a task on the networking task source, for the global object of the stream's realm. Four corrections in `spec-data/fetch/2026-12/corrections.txt`, in every profile.
- **Why**: read as written, `new Response("a").text()` ends the run.
- **Browsers**: none stops. `text()`, `json()` and `bytes()` settle behind a message that was posted before and behind a timer of 0 ms in Chromium 159.0.8154.112 and Firefox 162.0.2. Playwright's build 2413 of WebKit settles them before either (Jan 2 2027).
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; the suite `pages`, `fetching/…`.

### An HTTP quoted string ends with its quotation mark (Fetch §2.2, "collect an HTTP quoted string", step 7)

- **The reference**: it returns the code points from the start to the position, "inclusive", when the position is behind the quotation mark already.
- **Here** ([end-of-a-quoted-string](docs/spec-issues/end-of-a-quoted-string.md)): up to the position, without the one at it.
- **Why**: the table of examples under the algorithm says so in all three rows: for `"Hello" World` it has `"Hello"` and the position 7. As the step is written the output is one character longer, and for the other two rows there is no such character.
- **All three browsers** take a header whose value ends with a quoted string, `text/html;charset="a,b"`: run on Dec 31 2026 in Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit. As written the run would stop there.
- **Approval**: the rule above for a text that contradicts itself, the decisions inbox, Dec 31 2026: its example is what the other statements of the text are here. This lane applied it, and nobody has approved it by itself.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `quoted_strings_and_lists` in `lean/Run/FetchTest.lean`, with the text's rows.

### A keepalive request doesn't count its own body among those in flight (Fetch §4.6, step 8.10.3)

- **The reference**: the records of the fetch group whose request is kept alive and not done. The one of this very request is among them, since "fetch" puts it there before.
- **Here** ([keepalive-request-that-counts-itself](docs/spec-issues/keepalive-request-that-counts-itself.md)): the records of other requests.
- **Why**: WPT asserts that a body of 64 kibibytes goes through (`fetch/api/request/request-keepalive-quota.html`). As written it would be counted twice, and half of that is the most.
- **All three browsers** send a body of 65,536 bytes and refuse one of 65,537: run on Dec 31 2026 in Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit.
- **Approval**: the rule for the web at the top of this page: "the standards profile does what WPT asserts, and follows the text where WPT is silent".
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`, which holds that the correction fits the text. No test runs a keepalive request yet: it needs a network.

### Thirteen places that ask for something that isn't there (Fetch §3.1, §3.5, §4, §4.2, §4.3, §4.6, §4.7, §4.8, §4.11, §4.12, §5.2, §5.3, §5.4, §5.6)

- **The reference**: thirteen places give a body or a `TextDecoderStream` to what wants a stream, name a kind of fetch as nobody else names it, ask null what it contains, compare bytes with a string, read a parameter of a MIME type where it isn't, or give a settings object to what wants a document or a window.
- **Here** ([fetch-slips](docs/spec-issues/fetch-slips.md)): each as the steps around it have it. The page has what shows it for each.
- **Why**: read as written, the first makes every fetch give null, two more stop for most responses, and the others stop where their case comes up.
- **All three browsers** fetch an address, send a `PUT` with cookies, and send a preflight whose answer says nothing of methods or headers. What `fetchLater` counts was run in Chromium, which alone has it. Dec 31 2026 and Jan 1 2027, Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit; the page has the runs.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `overridden_fetches`, `preflights`, `ranges_and_encodings` and `what_requests_have` in `lean/Run/FetchTest.lean`. No test runs the places of §4, §4.3, §4.6 and §4.7, nor step 6 and step 11 of `fetchLater()`: they need a network, a `Blob` or a document with an address.

### A CORS-preflight fetch, and one that revalidates a stale response, have a timing info (Fetch §4.8, step 7, and §4.6)

- **The reference**: both run with "a new fetch params" of which only the request, or the request and the controller, is said. Its timing info has no default, and HTTP-network fetch sets three items of it.
- **Here** ([fetch-params-without-timing-info](docs/spec-issues/fetch-params-without-timing-info.md)): a new fetch timing info, which nobody reads afterwards. The corrections are in `spec-data/fetch/2026-12/corrections.txt`, and hold in every profile.
- **Why**: read as written, no preflight can be sent.
- **What runs here today**: the steps of a preflight behind its answer. What sends it needs a network, which no page here has.
- **All three browsers** send a preflight for a `GET` of another origin with a header `x-a`: run on Dec 31 2026 in Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit. That one of them revalidates a stale response has not been run.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`, which holds that the corrections fit the text. No test runs a preflight yet.

## HTML Standard

What it says of canvases and pictures stands under [Pictures and geometry](#pictures-and-geometry).

### A task is still the running one behind a microtask that ran in it (HTML §8.1.7.3, perform a microtask checkpoint, step 3.4)

- **The reference**: behind each microtask the event loop's currently running task is null, also when the checkpoint was in the middle of a task: behind its first listener or script, where the stack is empty.
- **Here** ([running-task-after-a-checkpoint](docs/spec-issues/running-task-after-a-checkpoint.md)): it is what it was before the microtask. Between two tasks, where the event loop performs the checkpoint itself, that is null. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile, that of the standards too: there the step has no meaning as it is written, for null has no set.
- **Why**: read as written, step 2 of “prepare to run script” asks no task for its set of settings objects when the next script of the same task runs.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, which ran the page's program on Dec 31 2026, run the second listener of an event behind the microtask of the first. What the set has goes from the event loop to “report long tasks”, and nobody has looked yet whether a page that observes long tasks can tell the difference.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`, `a_task_runs_on_behind_a_microtask`.

### What a script has parsed is there when its call returns (HTML §13.2.7, steps 5 to 9; §8.1.7.3, spin the event loop)

- **The reference**: at its end a parser queues a task for `DOMContentLoaded`, spins the event loop until nothing delays the load event, and queues another task that makes the document complete.
- **Here** ([end-of-parsing-in-a-script](docs/spec-issues/end-of-parsing-in-a-script.md)): to spin the event loop until something that already holds is to go on; the steps of `DOMContentLoaded` run in the task that parses; and those that make the document complete do so as well when no window has it. In a window they have a task of their own, as the text says. The corrections are in `spec-data/html/2026-07/corrections.txt`, and hold in every profile.
- **Why**: `document.close()`, `DOMParser` and `innerHTML` run a parser to its end in the middle of a script, and a task that stops there can't give the script its document.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, run on Jan 1 2027, have fired `DOMContentLoaded` when `close()` returns. In a window Chromium and WebKit have fired `load` then, too, and Firefox does so in a later task.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; WPT's tree tests, each of which parses in a script.

### A document that a script opens anew shows its page already, and gets no `load` in `load` (HTML §13.2.7, steps 9.5 to 9.11; §8.4.1, the document open steps, step 16)

- **The reference**: when a parser comes to its end, a task fires `load`, asserts that the page was not showing, and fires `pageshow`. `document.open()` gives a loaded document a new parser, and its page shows already.
- **Here** ([page-showing-when-loaded-again](docs/spec-issues/page-showing-when-loaded-again.md)): `pageshow` is fired when the page was not showing. A parser that was made while the document's `load` event was being fired fires no `load` at its end. The corrections are in `spec-data/html/2026-07/corrections.txt`, and hold in every profile.
- **Why**: read as written, a page that writes itself anew behind its loading fails an assertion, and a listener of `load` that does so would be called without end.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit fire no second `load` there, run on Jan 1 2027. For a document that a timer opens anew all three fire one, Firefox and WebKit without `pageshow`, as here, and Chromium with it.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `tests/pages/writing.txt`, loaded again in load, loaded again later.

### An element of any namespace gives its `id` to the window (HTML §7.2.2.3, the supported property names, and the named objects)

- **The reference**: the `id` of “HTML elements” is a name of the window, and those are the elements in HTML's namespace.
- **Here** ([names-of-elements-in-other-namespaces](docs/spec-issues/names-of-elements-in-other-namespaces.md)): that of every element, such as an `svg`. The corrections are in `spec-data/html/2026-07/corrections.txt`, and hold in every profile.
- **Why**: pages use it.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 1 2027.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `tests/pages/scripts.txt`, names of elements in other namespaces.

### An `iframe` in a document without a window gets none (HTML §4.8.5, the post-connection steps)

- **The reference**: the steps create a child navigable for every `iframe` that becomes connected, also in a document of `DOMParser` or `createHTMLDocument` and in a template's contents, where the element's document has no browsing context to take the group from.
- **Here** ([iframe-without-a-browsing-context](docs/spec-issues/iframe-without-a-browsing-context.md)): they return there, as those of `frame` do. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: read as written, the next step asks null for its group. The standard has the same step since Sep 21 2026.
- **Browsers**: in Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, run on Jan 1 2027, `contentWindow` of such an `iframe` is null.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; WPT's tree tests with an `iframe`.

### A template in the head does not keep a page from having frames (HTML §13.2.6.4.6, the last case)

- **The reference**: a `template` start tag in the head sets the frameset-ok flag to "not ok" for good, so `<head><template></template></head><p><frameset>` has a body and no frames.
- **Here** ([frameset-after-an-implied-body](docs/spec-issues/frameset-after-an-implied-body.md)): the body that the parser adds by itself sets the flag back to "ok". The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: what stands in a template is no content of the page. The standard has the same step since Sep 5 2026.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, run on Jan 1 2027, make a page of frames of it, and WPT asks for that.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; WPT's `template.dat`, three cases.

### The serialization of a fragment begins with the shadow tree of its own node (HTML §13.3, steps 4 and 4.1)

- **The reference**: step 4 asks whether _current node_ is a shadow host, which step 5.1 introduces, for each child of the node.
- **Here** ([serializing-the-shadow-root-of-the-node](docs/spec-issues/serializing-the-shadow-root-of-the-node.md)): steps 4 and 4.1 ask the node that the algorithm is given. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: there is no _current node_ at that step, so read as written it can not run.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, run on Jan 1 2027, write the tree of the host in front of its children.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `suite operations/markup`, the cases with a tree.

### Escaping a string gives the string (HTML §13.3, escaping a string)

- **The reference**: five steps replace characters, and none says what the algorithm returns.
- **Here** ([result-of-escaping-a-string](docs/spec-issues/result-of-escaping-a-string.md)): a step behind them returns the string. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: its callers append “the value … escaped as described below”.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, run on Jan 1 2027, write the string with the replacements.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `suite operations/markup`, the texts and attributes with characters that are escaped.

### The fragment of a range takes its document from the range's start (HTML §8.5.7, step 6)

- **The reference**: without an element around the start, the context is a `body` made “given this's node document”, where _this_ is a `Range`, which has none (DOM §4.4).
- **Here** ([node-document-of-a-range](docs/spec-issues/node-document-of-a-range.md)): it is the node document of the range's start node. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: the document is what the fragment's nodes get, and the step before has the start node already.
- **Browsers**: in Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, run on Jan 1 2027, the fragment belongs to the document of the range's start.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `suite operations/markup`, the ranges.

### A range in a processing instruction is parsed in its parent (HTML §8.5.7, step 5)

- **The reference**: the context is the parent of a `Text` or a `Comment`, and a new `body` for a start in a processing instruction.
- **Here** ([context-of-a-range-in-a-processing-instruction](docs/spec-issues/context-of-a-range-in-a-processing-instruction.md)): it is the parent of any character data. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: read as written, `<td>x` in a row loses its tags there, and not in the comment beside it.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, run on Jan 1 2027, take the parent.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `suite operations/markup`, a range in a processing instruction.

### Every `object` and `embed` gives its name to the document (HTML §3.1.7, _exposed_)

- **The reference**: an `embed` or `object` in an exposed `object` gives none, nor does an `object` that shows its fallback content with one of them in it.
- **Here** ([exposed-objects](docs/spec-issues/exposed-objects.md)): each of them does. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: no browser takes these words into account, and a page would lose the names that it uses.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, run on Jan 1 2027 with 17 pages, give every name, and WPT asks for it.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `suite operations/document`, the names of a document.

### An SVG document without a `title` has the empty string as its title (HTML §3.1.7, the getter of `title`, step 1)

- **The reference**: the child text content of the first `title` that is a child of the `svg` element, with nothing for a document that has none.
- **Here** ([title-of-a-drawing-that-has-none](docs/spec-issues/title-of-a-drawing-that-has-none.md)): the empty string, as step 2 says for HTML's `title`. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: read as written, the getter has no value to go on with.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, run on Jan 1 2027, give the empty string.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `suite operations/document`, the title of SVG.

### A name of several elements, `anchors` and `applets` give the same collection each time (HTML §3.1.7, step 4; §7.2.2.3, step 4; §16.3.3)

- **The reference**: each of them returns an `HTMLCollection`, and nothing says that it is one from before. A name of several elements is one of the document, and one of the window.
- **Here** ([collections-of-a-document](docs/spec-issues/collections-of-a-document.md)): it is the one that was returned before. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: a page can compare the two, and keep something in one of them.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, run on Jan 1 2027, return the same object, but for a name of the window in Firefox, which gives the first element with the `id` in place of a collection.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `suite operations/document`, each time the same object, and a name of several.

### An entry of a later import map goes when it changes what was resolved (HTML §8.1.5.3, merge existing and new import maps, step 6.1.1)

- **The reference**: an entry goes when its name begins with the one that was resolved.
- **Here** ([import-map-entries-that-come-too-late](docs/spec-issues/import-map-entries-that-come-too-late.md)): it goes when it is the resolved name, or a folder that the resolved name is in, as the steps for the scopes have it. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: a module specifier keeps the URL that it was resolved to, which is what these steps are there for. The two names stand the wrong way round.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, run on Jan 1 2027, take out the folder and keep a longer name. Firefox takes out a shorter name without a slash, too.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `suite operations/scripts`, `map: a prefix of what was resolved` and the eight behind it.

### Two import maps together are in the order of one (HTML §8.1.5.3, merge module specifier maps, step 3, and merge existing and new import maps, step 7)

- **The reference**: the entries of the second map come behind those of the first, and resolving takes the first entry that fits.
- **Here** ([import-maps-out-of-order](docs/spec-issues/import-maps-out-of-order.md)): names and scopes are in descending order again once they are merged, as “sort and normalize” puts those of one map. The corrections are in `spec-data/html/2026-07/corrections.txt`, and hold in every profile.
- **Why**: else a longer folder counts only when it comes in the first map.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, run on Jan 1 2027, have both in this order, and WebKit 27.2 the names.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `suite operations/scripts`, the six cases with “in a later map”.

### Slips in the steps that fetch scripts (HTML §8.1.4.2, §8.1.4.3, §8.1.5.3, §8.1.6.7)

- **The reference**: uses _isTopLevel_ and _baseURL_ where nothing gives them, calls a request's parser metadata *"not parser-inserted"*, has a `!` in front of CreateBuiltinFunction and none in front of CreateTextModule, and asks whether _loadState_ is undefined where ECMA-262 gives ~empty~.
- **Here** ([fetching-scripts-slips](docs/spec-issues/fetching-scripts-slips.md)): each place says what it means. The corrections are in `spec-data/html/2026-07/corrections.txt`, and hold in every profile.
- **Why**: a run stops at each of them.
- **Browsers**: nothing of this can be told apart in a page; the living standard has repaired three of them.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `suite operations/scripts`, `import.meta.resolve` and `import() of such a name`; the suite `pages`, `scripts`, a module with text.

### The steps of a task, of a microtask and those in parallel have a realm (HTML §8.1.7.2, queue a global task, step 3, and queue a microtask, step 5; §8.1.4.4, clean up after running script, step 3; §2.1.1, in parallel)

- **The reference**: such steps make exceptions "in the current realm" (Web IDL §3.14.3), and no execution context is on the stack while the event loop performs them, so there is none.
- **Here** ([steps-without-a-realm](docs/spec-issues/steps-without-a-realm.md)): those of a global task run in the realm of its global object, and those of a microtask in the realm that was the current one when it was queued. So do steps in parallel: what `WebAssembly.compile()` of a frame gives is of the frame's realm. The execution context for that does not keep a checkpoint away. What is wrong in the source text of a script or of an import map is an error in the realm that the script is for (§8.1.4.3, creating a classic, a JavaScript module, a WebAssembly module and a JSON module script; §4.12.1.1, prepare the script element). The corrections are in `spec-data/html/2026-07/corrections.txt`, and hold in every profile.
- **Why**: read as written, a fetch that fails has no exception to reject its promise with.
- **Browsers**: the exceptions of `fetch()` and of `AbortSignal.timeout()` of a frame are of the frame's realm in Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, and so are the chunks that `tee()` copies in a microtask (Jan 1 2027).
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`, `a_task_runs_on_behind_a_microtask`; `steps_of_microtasks_have_a_realm` in `lean/Run/StreamsTest.lean`.

### A promise that is resolved in a job takes the current settings object for the incumbent one (HTML §8.1.6.6.6, HostMakeJobCallback, step 1)

- **The reference**: the hook asks for the incumbent settings object, whose algorithm asserts that there is one. When the handler of a promise gives another promise, no script and no callback runs any more, and there is none.
- **Here** ([no-incumbent-in-a-promise-job](docs/spec-issues/no-incumbent-in-a-promise-job.md)): the current settings object there. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: read as written, `p.then(() => q)` ends the run.
- **Browsers**: none stops. Which settings object they take can be seen where the `then` of what a handler gives is a bound `postMessage`: Chromium 159.0.8154.112 gives that of the page around the two frames, Playwright's build 2413 of WebKit that of the window which gets the message, and in Firefox 162.0.2 no message comes (Jan 1 2027). No two agree, so this is the text's own nearest answer, and no profile has its browser's yet.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `a_handler_gives_a_promise` in `lean/Run/StreamsTest.lean`.

### A window's navigable says where it is and whether it is closing (HTML §7.2.2.1, the `closed` getter steps; §7.2.2.4, the `frameElement` getter steps, step 1)

- **The reference**: `frameElement` asks for “this's node navigable”, which only a node has, and `closed` for the “is closing” of a browsing context, which has none.
- **Here** ([navigable-of-a-window](docs/spec-issues/navigable-of-a-window.md)): both ask the window's navigable, as `name`, `top` and `parent` beside them do. The corrections are in `spec-data/html/2026-07/corrections.txt`, and hold in every profile.
- **Why**: read as written, a run has nothing to ask there.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 1 2027, give the `iframe` for the window in it and *null* for the page's own. No window that is closing was tried.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `a_window_has_itself` in `lean/Run/WindowTest.lean`.

### A handler cancels only what can be canceled (HTML §8.1.8.1, the event handler processing algorithm, steps 6.1.1.1, 6.2.1 and 6.3.1)

- **The reference**: a handler that gives *false* sets the event's canceled flag, whether the event can be canceled or not.
- **Here** ([canceled-flag-by-a-handler](docs/spec-issues/canceled-flag-by-a-handler.md)): by DOM's algorithm for the flag, which does nothing for an event that can't be canceled. The corrections are in `spec-data/html/2026-07/corrections.txt`, and hold in every profile.
- **Why**: read as written, `onclick = () => false` cancels what `preventDefault()` can't.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 1 2027, leave such an event as it is.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `handlers_run_in_their_turn` and `handlers_of_a_window` in `lean/Run/HandlersTest.lean`.

### The text of a content attribute makes a whole function (HTML §8.1.8.1, get the current value of the event handler, steps 3.7, 3.9, 3.11 and 3.12)

- **The reference**: the function of `onclick="…"` has no name and no `prototype`, its body is asked for errors without its parameters, its argument is `event` for SVG's elements too, and it is an `EventHandler` also for `onbeforeunload`.
- **Here** ([function-of-a-handler](docs/spec-issues/function-of-a-handler.md)): it gets its name and is a constructor, the whole function is asked for errors, the argument is `evt` for SVG's elements, and the callback function has the type of its attribute. The corrections are in `spec-data/html/2026-07/corrections.txt`, and hold in every profile.
- **Why**: read as written, `let event = 1` is a handler's text, SVG's own examples find no `evt`, and `event.returnValue` is a number.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 1 2027, have all four so.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `texts_are_functions` and `handlers_of_a_window` in `lean/Run/HandlersTest.lean`.

### A handler that is a function runs in a document without a window, and a text there is none (HTML §8.1.8.1, the event handler processing algorithm, step 1, and get the current value of the event handler, step 3.2)

- **The reference**: no handler runs where scripting is disabled, and a text is compiled for whoever asks for the handler, unless the document is sandboxed.
- **Here** ([handlers-in-a-document-without-scripting](docs/spec-issues/handlers-in-a-document-without-scripting.md)): a handler that is a function runs as a listener does, and a text is *null* wherever scripting is disabled for the document. The corrections are in `spec-data/html/2026-07/corrections.txt`, and hold in every profile.
- **Why**: read as written, `onclick` of an element from `createHTMLDocument()` does nothing where a listener runs, and web-platform-tests assert the opposite of both.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 1 2027, do both so.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `handlers_without_a_window` in `lean/Run/ClicksTest.lean`.

### What does nothing when it is clicked leaves the click to what is around it (DOM §2.9, dispatch, steps 6.5, 6.9.6.1 and 6.9.8.2; HTML §4.6.4, step 1, §4.11.2, step 1)

- **The reference**: every `a`, `area` and `summary` element has activation behavior, also one without `href` or without a `details` around it, and the closest element that has it gets the click alone.
- **Here** ([clicks-on-elements-that-do-nothing](docs/spec-issues/clicks-on-elements-that-do-nothing.md)): such a link, `summary` or `label` has none when an element around it has one, and a `summary` does nothing for a click on a `label`, `select`, `textarea` or `embed` in it. Which element is activated is asked again when the listeners have run. `GivesItsClickAway` in `spec-data/html/2026-07/clicks.notation`, the operation above it, and `WhatIsActivatedBehindTheListeners` in `spec-data/dom/2026-12/more.notation` say so, in every profile.
- **Why**: read as written, an anchor in a label keeps the label from working, and a label in a `summary` opens the `details`.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 1 2027, do both so. Buttons and fields with nothing to do pass their clicks on in them too, and stay as the text has them, since web-platform-tests assert that.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `details_open_and_close`, `what_a_listener_takes_away` and `what_a_listener_gives` in `lean/Run/ClicksTest.lean`.

### A program's click on a checkbox or a radio button counts as the user's (HTML §4.10.5, the legacy-pre-activation behavior for `input` elements, steps 1 and 2)

- **The reference**: the dirty checkedness flag is set “whenever the user interacts with the control in a way that changes the checkedness”, and no step of a click sets it.
- **Here** ([clicks-that-make-checkedness-dirty](docs/spec-issues/clicks-that-make-checkedness-dirty.md)): the steps of a click set it, whoever made the click. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: read as written, the `checked` content attribute goes on changing a box that was clicked.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 1 2027, do it so, also where the click was canceled.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `clicks_on_checkboxes` in `lean/Run/ClicksTest.lean`.

### Of several radio buttons the last one stays checked, and a click on a checked one tells nobody (HTML §4.10.5.1.15, the phenomena and the input activation behavior, step 1; §4.10.5, the legacy-canceled-activation behavior, step 2)

- **The reference**: each checked button that is inserted, or whose name, form or type changes, unchecks the others of its group, in any tree; a click fires `input` and `change`; and a canceled one checks the former button again if it is still in the group.
- **Here** ([radio-buttons-that-change-together](docs/spec-issues/radio-buttons-that-change-together.md)): one that is still to come with it is left alone, so the last one stays; these phenomena count in a document or a form only; a click on a button that was checked fires neither; and the former button is checked again also in another tree. The six corrections are in `spec-data/html/2026-07/corrections.txt`, and hold in every profile.
- **Why**: read as written, a page whose form comes in one piece with two checked buttons shows the first one, and every browser the last.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 1 2027, do all four so.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `groups_of_radio_buttons` in `lean/Run/ClicksTest.lean`.

### A timer with a text asks in the call whether the text may become code (HTML §8.7, the timer initialization steps, steps 9.8.1.4 and 9.8.3)

- **The reference**: Trusted Types and the Content Security Policy are asked each time that the timer fires, and nothing says who gets the exception that the first of them throws.
- **Here** ([trusted-types-of-a-timer](docs/spec-issues/trusted-types-of-a-timer.md)): both are asked before a timer is set, so `setTimeout()` throws a *TypeError* itself, or returns 0 where the policy forbids it. The corrections are in `spec-data/html/2026-07/corrections.txt`, and hold in every profile.
- **Why**: read as written, nobody is there to catch the exception, and the default policy of a page is called for each round of `setInterval()`.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 2 2027, ask in the call.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; the page “a timer with a text” in `tests/pages/elements.txt`.

### A field for addresses takes each that parses (HTML §4.10.5.1.4, the constraint validation of the URL state)

- **The reference**: a value that is no valid absolute URL is a type mismatch.
- **Here** ([type-mismatch-of-an-address](docs/spec-issues/type-mismatch-of-an-address.md)): one that the URL parser refuses is. `IsSufferingFromATypeMismatch` in `spec-data/html/2026-07/form-states.notation` says so, in every profile.
- **Why**: a page that takes `http://a/ b` or `http:a` today would refuse its form.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 2 2027, take both, and agree about 33 of 34 values.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: the page “addresses that a field takes” in `tests/pages/elements.txt`.

### `stepUp()` and `stepDown()` with a number below zero (HTML §4.10.5.4)

- **The reference**: `stepUp(-1)` and `stepDown(-1)` change nothing, a value between two steps goes to the next one whatever the number is.
- **Here** ([steps-below-zero](docs/spec-issues/steps-below-zero.md)): a number below zero goes the other way, zero changes nothing, and the nearest step counts as the first of them, in every profile.
- **Why**: a page that steps back with `stepUp(-1)` works in every browser.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 2 2027, do it.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `html/dom-input-stepdown/2` in `tests/expectations/examples/latest.txt`.

### `checkValidity()` and `reportValidity()` of `ElementInternals` return what their steps return (HTML §4.10.21.3)

- **The reference**: the last step of each runs steps that return true or false, and no sentence says that the methods return it.
- **Here** ([what-check-validity-returns](docs/spec-issues/what-check-validity-returns.md)): they return that, in every profile.
- **Why**: the IDL gives both a boolean.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 2 2027, do it.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `html/check-validity-steps/1` and `/2` of the suite `examples`.

### A `fieldset` isn't in its own `elements` (HTML §4.10.15, DOM §4.2.10)

- **The reference**: the collection shows the subtree whose root the `fieldset` is, and a `fieldset` is a listed element, so it has itself.
- **Here** ([a-fieldset-in-its-own-elements](docs/spec-issues/a-fieldset-in-its-own-elements.md)): it has the listed elements in it, in every profile.
- **Why**: a page that goes through `elements` to ask the controls would ask the group.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 2 2027, do it.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `html/dom-fieldset-elements/1` and `/2` of the suite `examples`.

### A range whose maximum is below its minimum has the minimum (HTML §4.10.5.1.13)

- **The reference**: a value above both stays as it is.
- **Here** ([maximum-below-the-minimum](docs/spec-issues/maximum-below-the-minimum.md)): it becomes the minimum, in every profile.
- **Why**: a slider can't show a value outside of it, and every other value becomes the minimum there.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 2 2027, do it.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `html/range-state-(type=range)/requirement-4/2` in `tests/expectations/examples/latest.txt`.

### A step of a tenth is a tenth (HTML §4.10.5.3.8)

- **The reference**: the step is the double that the attribute's number becomes, so that `0.3` is no multiple of a step of `0.1`.
- **Here** ([steps-of-a-tenth](docs/spec-issues/steps-of-a-tenth.md)): it is the decimal that stands for the double, in every profile.
- **Why**: `step="0.1"` and `step="0.01"` are what pages write, and no value but 0 would be valid.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 2 2027, do it for `0.3`, `0.7` and `1.1`.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `html/the-step-attribute/prose-1/2` in `tests/expectations/examples/latest.txt`.

### A number beyond the largest double is no value of an `input` (HTML §2.3.4.3, §4.10.5.1.12)

- **The reference**: `1e400` is a valid floating-point number, so an `input` of the type `number` keeps it, and has no number for it.
- **Here** ([number-beyond-the-largest](docs/spec-issues/number-beyond-the-largest.md)): the value becomes the empty string, in every profile.
- **Why**: the control would have a value that is no number, and `valueAsNumber` nothing to give.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 2 2027, do it.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `html/number-state-(type=number)/prose-4/3` of the suite `examples`.

### `new Option()`, `new Image()` and `new Audio()` return the element that they make (HTML §4.10.10, §4.8.4.1, §4.8.9; Web IDL §3.7.2)

- **The reference**: HTML's steps make an element, and Web IDL returns another object, which has no local name.
- **Here** ([objects-of-factory-functions](docs/spec-issues/objects-of-factory-functions.md)): the object that Web IDL returns becomes the element, in every profile, so that a class that extends `Option` has its prototype.
- **Why**: `new Option('a')` is an `option` in every page.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 2 2027, do it.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `html/dom-option/1` of the suite `examples`.

### A `style` block is updated when its `type` changes (HTML §4.2.6)

- **The reference**: it is updated when its element leaves the parser's stack, becomes connected or disconnected, or gets other children.
- **Here** ([type-of-a-style-block](docs/spec-issues/type-of-a-style-block.md)): also when its `type` is set or removed, as `WhenTheTypeOfAStyleElementIsSet` in `spec-data/html/2026-07/hooks.notation` has it, in every profile.
- **Why**: the algorithm asks for the type, and a page that gives a block another one sees its rules go or come at once.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 2 2027, do it.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `html/the-style-element/prose-26/3` in `tests/expectations/examples/latest.txt`.

### A script waits for the imports of a `style` block, and for nothing else of it (HTML §4.2.7, and §4.2.6, “update a `style` block”)

- **The reference**: a block holds up the scripts behind it until the task with its `load` event, when its element was in the document at the last turn of the event loop.
- **Here** ([scripts-behind-style-sheets](docs/spec-issues/scripts-behind-style-sheets.md)): as long as its style sheet waits for others, also when it stands right before the script. The corrections are in `spec-data/html/2026-07/corrections.txt`, and hold in every profile.
- **Why**: read as written, a script behind a block without imports runs after its `load`, one right behind a block with imports before their rules are there, and a block that is updated twice ends with a false assertion.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 2 2027, wait for the imports alone.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; the pages of `tests/pages/style-blocks.txt` and `tests/pages/style-blocks-that-change.txt`.

### An element that the parser is about to push is on its stack (HTML §13.2.6.1, “insert a foreign element”, step 3)

- **The reference**: the parser inserts an element first and pushes it afterwards, and the insertion steps ask whether it is on the stack.
- **Here** ([elements-before-they-are-on-the-stack](docs/spec-issues/elements-before-they-are-on-the-stack.md)): it counts as being there while it is inserted. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: read as written, each `style` element of a page has its `load` event twice.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 2 2027, fire it once.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `html/the-style-element/prose-24/1` in `tests/expectations/examples/latest.txt`.

### A document of HTML without a body has no active element (HTML §6.6.6, the `activeElement` getter steps, step 6)

- **The reference**: without a body, `document.activeElement` is the root of the document while nothing has the focus.
- **Here** ([active-element-without-a-body](docs/spec-issues/active-element-without-a-body.md)): *null* in a document of HTML or `application/xhtml+xml`, and the root in one of other XML. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: no browser gives the root of such a document.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 1 2027.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `the_body_is_active_at_first` in `lean/Run/FocusTest.lean`.

### The focus of a page with frames, what listeners do with it, and `focusin` (HTML §6.6.4, the focus update steps; the unfocusing steps, step 7)

- **The reference**: the focus goes to the element that was asked for, whatever a listener of `blur` has done. Only its own document learns of it: a frame around it doesn't become the focused area of the page, and a document that the focus leaves keeps its own. Nothing fires `focusin` and `focusout`.
- **Here** ([focus-between-documents](docs/spec-issues/focus-between-documents.md), [listeners-that-move-the-focus](docs/spec-issues/listeners-that-move-the-focus.md), [focusin-and-focusout](docs/spec-issues/focusin-and-focusout.md)): what loses the focus has lost it before its `blur`, in all documents that the focus leaves; the frames around the new element get it; a listener that gives the focus to another element, or takes the new one away, is heard; `focusout` and `focusin` come behind `blur` and `focus`. The corrections are in `spec-data/html/2026-07/corrections.txt`, and hold in every profile.
- **Why**: all three browsers do so, and by the text the search for the currently focused area of a page would end in front of each frame.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 1 2027.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `listeners_that_move_the_focus` and `the_events_of_the_focus` in `lean/Run/FocusTest.lean`.

### `abort` when a load is given up (UI Events §3.2.3.3)

- **The reference**: the event comes whenever the load of a resource is given up, at the element that asked for it or at the window.
- **Here** ([abort-of-a-resource](docs/spec-issues/abort-of-a-resource.md)): a media element gets it, by HTML's steps, and an `XMLHttpRequest`, by its own standard. An image, a script, a style sheet, a frame and a document get none. Nothing is corrected: these steps are HTML's.
- **Why**: no browser fires it there.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 2 2027; a script, an `object` and the document itself in the first two only, since WebKit's build ends on a page with them.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: none yet: a load that lasts is nothing that a page of ours can have.

### `change` of a `textarea` (HTML §4.10.11; §6.6.4, the focus update steps, step 2.1)

- **The reference**: a `change` event comes in front of `blur` where a user has changed an `input`.
- **Here** ([change-of-a-textarea](docs/spec-issues/change-of-a-textarea.md)): where a user has changed a `textarea` as well.
- **Why**: without it a `textarea` has no `change` at all, and every browser fires it.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, where somebody typed on Jan 2 2027.
- **Approval**: vjeux, Jan 1 2027: where all browsers agree against a standard, they are followed.
- **Tests**: `html/the-textarea-element/requirement-3/3` of the suite `examples`.

### Line breaks in a list of email addresses (HTML §4.10.5.1.5, with `multiple`)

- **The reference**: the value is split on commas, and a line break inside of an address stays in it.
- **Here** ([email-list-with-line-breaks](docs/spec-issues/email-list-with-line-breaks.md)): the newlines are stripped first, as in the other states whose value is a text.
- **Why**: the same section doesn't allow a user to write one, and its sanitization without `multiple` strips them.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 2 2027.
- **Approval**: vjeux, Jan 1 2027: where all browsers agree against a standard, they are followed.
- **Tests**: `html/email-state-(type=email):email-state-(type=email)-2/4` of the suite `examples`.

### The keys of a page whose `body` is inert (HTML §6.6.4, “When a key event is to be routed”, step 5)

- **The reference**: a key event whose target is inert is not dispatched, also where that is the `body` because nothing has the focus.
- **Here** ([keys-of-an-inert-page](docs/spec-issues/keys-of-an-inert-page.md)): the `body`, or the root of a page without one, gets it. An inert element that has the focus itself gets none, as the text says. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: a page that is inert while it waits hears of Escape in every browser.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, where somebody pressed F2 on Jan 2 2027.
- **Approval**: vjeux, Jan 1 2027: where all browsers agree against a standard, they are followed.
- **Tests**: `html/focus-processing-model:top-level-traversable/2` of the suite `examples`.

### `keypress` comes before `beforeinput` (UI Events §8.3.2)

- **The reference**: `keypress` comes behind `beforeinput` and in front of `input`.
- **Here** ([keypress-before-beforeinput](docs/spec-issues/keypress-before-beforeinput.md)): in front of both, where the algorithms that are published beside UI Events have a note for it.
- **Why**: the two texts contradict each other, and all browsers do as the algorithms say.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, where somebody pressed a key on Jan 2 2027.
- **Approval**: vjeux, Jan 1 2027: where all browsers agree against a standard, they are followed.
- **Tests**: `uievents/keypress-event-order/requirement-2/1` of the suite `examples`.

### `compositionupdate` comes before `beforeinput` (UI Events §3.6.6)

- **The reference**: `compositionupdate` comes behind `beforeinput` and in front of `input`. The algorithms that are published beside it have it in front of both.
- **Here** ([compositionupdate-before-beforeinput](docs/spec-issues/compositionupdate-before-beforeinput.md)): in front of both, by the algorithms.
- **Why**: two texts of one standard say it differently, and one of them is what browsers do.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, where something was composed on Jan 2 2027; an input method can't be asked for in Playwright's build of WebKit.
- **Approval**: vjeux, Jan 1 2027: where all browsers agree against a standard, they are followed.
- **Tests**: `uievents/events-composition-input-events/requirement-1/1` of the suite `examples`.

### The text of `textInput` when a composition ends (“UI Events Algorithms” §11.9, step 2)

- **The reference**: the event has _data_, which gets its value two steps later.
- **Here** ([text-of-an-accepted-composition](docs/spec-issues/text-of-an-accepted-composition.md)): it has the text that the user accepts. The correction is in `spec-data/uievents/20260221/corrections.txt`, and holds in every profile.
- **Why**: a step can't use what nobody has set.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, with an input method on Jan 2 2027.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `uievents/event-type-compositionend/table-1/1` of the suite `examples`.

### Which elements can have the focus, and what `focus()` and `blur()` do (HTML §6.6.2; §6.6.4, the unfocusing steps, steps 2 and 6; §6.6.6, `activeElement`, step 1, `focus()`, step 2, and `Window`'s `focus()`, step 4)

- **The reference**: an element with `display: contents` or `visibility: hidden` can have the focus. `blur()` does nothing at an element that was disabled or made inert meanwhile, and `focus()` nothing at a label. `window.focus()` takes the focus from an element of its page. Of an `area` with the focus the active element is the image. Behind a modal dialog the viewport is inert, so nothing in the dialog can give up the focus.
- **Here** ([elements-that-can-have-the-focus](docs/spec-issues/elements-that-can-have-the-focus.md), [blur-of-what-can-not-have-the-focus](docs/spec-issues/blur-of-what-can-not-have-the-focus.md), [focus-of-a-label](docs/spec-issues/focus-of-a-label.md), [focus-of-a-window-that-has-it](docs/spec-issues/focus-of-a-window-that-has-it.md), [active-element-of-an-image-map](docs/spec-issues/active-element-of-an-image-map.md), [viewport-behind-a-modal-dialog](docs/spec-issues/viewport-behind-a-modal-dialog.md)): such an element can't have it; `blur()` works at whatever has it; a label gives it to its control; `window.focus()` leaves it in its own page; the active element is the `area`; the viewport isn't inert by a dialog. The corrections are in `spec-data/html/2026-07/corrections.txt`, but for the first, which is a condition of ours (`IsShownForTheFocus`), and hold in every profile.
- **Why**: all three browsers do so.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 1 2027.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `what_can_have_the_focus`, `what_is_hidden_has_no_focus` and `blur_works_at_whatever_has_the_focus` in `lean/Run/FocusTest.lean`. No test runs the page of the modal dialog yet: `showModal()` has no steps here.

### `click()` does nothing at a disabled `option` (HTML §6.5, step 1)

- **The reference**: `click()` does nothing at a form control that is disabled, and an `option` is no form control.
- **Here** ([click-on-a-disabled-option](docs/spec-issues/click-on-a-disabled-option.md)): nothing at a disabled `option` or `optgroup` either. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: no browser fires an event there.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 1 2027.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `a_click_by_a_program` in `lean/Run/ClicksTest.lean`.

### What is sent through a port, and the port itself, go at once (HTML §9.4.4, the transfer steps, steps 1 to 4, and the transfer-receiving steps, steps 2 and 3, of a `MessagePort`; the message port post message steps, steps 5 to 7)

- **The reference**: a port that is sent keeps its messages and its place in the channel until the message that carries it has come, and a message goes to the port that was on the other side before its getters ran.
- **Here** ([ports-on-their-way](docs/spec-issues/ports-on-their-way.md), [target-of-a-message-that-is-being-made](docs/spec-issues/target-of-a-message-that-is-being-made.md)): what is sent takes its messages and its place in the channel along at once, and the old port is one without either; the other side of the channel is asked for when the message is made. The corrections are in `spec-data/html/2026-07/corrections.txt`, and hold in every profile.
- **Why**: read as written, a port goes on working after it was sent away, and messages go to a port that is closed or gone.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 1 2027, do both so, but for what had come to a started port before it was sent: Firefox still gives that to the old one. The page of Chromium crashes where a getter of the message sends away the port that sends.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `a_port_can_be_sent` and `a_message_is_made_first` in `lean/Run/MessagesTest.lean`.

### A port that is closed ends its channel once, and tells nobody (HTML §9.4.4, disentangle, steps 2 and 4)

- **The reference**: who disentangles a port has to find another one, which gets a `close` event.
- **Here** ([ports-that-are-disentangled-twice](docs/spec-issues/ports-that-are-disentangled-twice.md), [close-event-of-a-port](docs/spec-issues/close-event-of-a-port.md)): without another port the steps end, and no event is fired. The corrections are in `spec-data/html/2026-07/corrections.txt`, and hold in every profile.
- **Why**: read as written, every stream that is sent ends in a wrong assertion, and web-platform-tests assert that no such event is fired.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 1 2027, do both so.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `streams_can_be_sent` and `closed_ports_are_silent` in `lean/Run/MessagesTest.lean`.

### Eight slips in the steps of a structured clone (HTML §2.7.3, steps 12, 14.4, 17.4, 18.1 and 18.3; §2.7.6, steps 11, 14 and 15)

- **The reference**: a clone of a RegExp has no [[RegExpRecord]]; the buffer of a view must have a [[Type]], which it has not yet when it is transferred; IsDataDescriptor is asked of *undefined*; an array's length is taken with a `?` from what returns no completion, and given to ArrayCreate as a Number; and two clones of one serialization share their bytes.
- **Here** ([structured-clone-slips](docs/spec-issues/structured-clone-slips.md)): each as ECMA-262's own steps need it, and each buffer has its own copy of the bytes. The page has what shows it for each. The corrections are in `spec-data/html/2026-07/corrections.txt`, and hold in every profile.
- **Why**: read as written, a run ends at `structuredClone([])`, at a clone of `new Error()`, at one of a view whose buffer is transferred, and at the first `exec` of a cloned RegExp.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 1 2027, do all of these, and give two channels two buffers.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `values_are_cloned` and `buffers_are_cloned_and_transferred` in `lean/Run/StructuredTest.lean`. None deserializes one serialization twice yet: `BroadcastChannel` isn't there.

## Streams Standard

### Seven places that ask for something that isn't there (Streams §4.2.5, §4.5.3, §4.7.3, §4.8.3, §4.9.5, §9.1.1)

- **The reference**: an iterator's steps read from *this*, where nothing is; four steps ask an `ArrayBuffer` for the [[ByteLength]] of its views, and one a view for its [[ArrayBuffer]]; and what cancels a byte stream of another text isn't given the reason.
- **Here** ([streams-slips](docs/spec-issues/streams-slips.md)): each as the steps around it have it. The page has what shows it for each. The corrections are in `spec-data/streams/2026-08/corrections.txt`, and hold in every profile.
- **Why**: read as written, `for await` over a stream stops at its first chunk, and every byte stream stops.
- **All three browsers** go through a stream with `for await`, fill a request with `respond()`, and refuse empty views, a buffer that was transferred and one of another length, in Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit (Jan 1 2027); the page has the runs.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `a_stream_is_iterated` and `byte_streams_are_filled_and_read` in `lean/Run/StreamsTest.lean`. No test cancels a byte stream of another text with a reason yet.

### An argument `any` that nobody gives is *undefined* (Streams §4.2.4, §4.3.3, §4.6.3, §4.7.3, §5.2.4, §5.3.3, §5.4.3, §6.3.3)

- **The reference**: eleven methods, among them `cancel()`, `abort()`, `write()`, `enqueue()` and `error()`, have an argument `optional any`, and their steps pass it on without asking whether it is there. Web IDL has “the special value “missing”” for it, which is no value of the language.
- **Here** ([optional-any-without-a-value](docs/spec-issues/optional-any-without-a-value.md)): *undefined*. The corrections are in `spec-data/streams/2026-08/corrections.txt`, and hold in every profile.
- **Why**: read as written, `stream.cancel()` ends the run.
- **All three browsers** take *undefined* in each of the eleven places, in Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit (Jan 1 2027); the page has the program.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `what_nobody_gives_is_undefined` in `lean/Run/StreamsTest.lean`.

## ECMA-262

Each difference here is a correction in `spec-data/ecma262/es2026/corrections.txt`, with the name in brackets: the transcription says what the standard says, and the generated Lean has another step in its place. A page in `docs/spec-issues/` has the steps, a small program and what is known about it upstream. “All three engines” are V8 (Node 26.15.1), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main, which ran the page's program on Dec 28 2026. Each entry holds in every profile unless it says otherwise.

### AsyncBlockStart accepts `empty` (ES2026 §27.7.5.2, step 7)

- **The reference**: step 7 asserts that the first result of an async function's body is “a normal completion with a value of ~unused~”. §27.7.5.3 Await, step 10, gives `empty` in that place.
- **Here** ([async-block-start-awaits](docs/spec-issues/async-block-start-awaits.md)): the step accepts `empty` too, `assert result is ~empty~ or result is a normal(~unused~)`.
- **Why**: the two steps contradict each other, and a run stops at an assertion that fails (spec 010 FR6), so every program with an async function that awaits would stop there. Nothing reads the value, so no program can see the difference.
- **All three engines** run such functions to their end.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; test262: of the 8,458 runs of the async tests in `language/`, 1,356 stop at the assertion without the correction and pass with it.

### No semicolon in front of a slash that divides (ES2026 §12.10.1, the first rule)

- **The reference**: a semicolon is inserted in front of a token that no production allows, behind a line terminator. After `a in b` that is so for `/=`, and what follows the semicolon is read as a regular expression: `a in b⏎/=/` is two statements. The note of §12 says that where the grammar allows division or division-assignment no semicolon is inserted in front of a slash.
- **Here** ([semicolon-before-division-assignment](docs/spec-issues/semicolon-before-division-assignment.md)): none is inserted there (`Divides` in `lean/EcmaParse/Syntax/Meaning.lean`), so the program is a syntax error. It is no step of an algorithm, so `corrections.txt` has nothing of it.
- **Why**: the rule and the note contradict each other, and the note says what is meant.
- **All three engines** refuse such a program.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `EcmaParse.Es2026.Test.no_semicolon_before_a_division`.

### A duplicate parameter is refused in every list that is not simple (ES2026 §15.1.1)

- **The reference**: the rule “It is a Syntax Error if IsSimpleParameterList of |FormalParameterList| is *false* and the BoundNames of |FormalParameterList| contains any duplicate elements” is given for `FormalParameters : FormalParameterList` only. Read as written, `function f(a, ...a) {}` and `function f(a = 0, a,) {}` are allowed outside strict mode code.
- **Here** ([duplicate-parameters-with-rest](docs/spec-issues/duplicate-parameters-with-rest.md)): they are a *SyntaxError*. The three alternatives with a rest parameter or a trailing comma have the same rule.
- **Why**: the rule and the note beside it disagree. The note says that duplicates are “only allowed for functions which have simple parameter lists”.
- **All three engines** refuse them with a *SyntaxError*.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; test262: 40 runs of the tests with “duplicates” in their names, all outside strict mode, that fail without the correction and pass with it. Four of them are in the slices of a landing.

### Zero times a negative number is *-0* (ES2026 §6.1.6.1.4, steps 4 and 5)

- **The reference**: the clause says that Number::multiply “performs multiplication according to the rules of IEEE 754-2019 binary double-precision arithmetic”, where the product of zero and a negative number is *-0*. Its steps have that rule for *-0*𝔽 only: for `0 * -5` the last one returns 𝔽(ℝ(_x_) × ℝ(_y_)), which is *+0*𝔽.
- **Here** ([zero-times-a-negative](docs/spec-issues/zero-times-a-negative.md)): `0 * -5` and `-5 * 0` are *-0*𝔽. Steps 4 and 5 are about zeros of either sign, as the standard has them since December 2026.
- **Why**: the steps contradict the rules that the clause says it follows, and a program can see it: `1 / (0 * -5)`. For every other pair of Numbers the result is the same.
- **All three engines** give *-0* for both.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `EcmaEngine.NumberStepsTest.multiply_steps_are_ieee`, which compares the steps with IEEE 754's product; test262's `language/expressions/multiplication/number-zero-sign.js`, whose 2 runs fail without the correction and pass with it.

### A private name that no class declares is refused in `new Function` (ES2026 §20.2.1.1.1, step 24)

- **The reference**: CreateDynamicFunction parses the parameters, the body and the whole function on their own, and does not ask AllPrivateIdentifiersValid, as the early errors of scripts and modules and PerformEval do. So `new Function("o", "return o.#f")` makes a function, and a call of it stops at an assertion of MakePrivateReference.
- **Here** ([private-names-in-new-function](docs/spec-issues/private-names-in-new-function.md)): making the function is a *SyntaxError*, for a name in the body or in the parameters. Step 24, which throws when the whole function has errors, asks AllPrivateIdentifiersValid of the body and of the parameters too, with an empty List.
- **Why**: the assertion relies on a check that nothing makes. The proposal that brought private names had these steps, and test262 quotes them; they are in no edition.
- **All three engines** throw a *SyntaxError* when the function is made, for a name in the body and for one in the parameters.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; test262's `built-ins/Function/private-identifiers-not-empty.js`, whose 2 runs fail without the correction and pass with it.

### A built-in async function resolves with what it returns (ES2026 §10.3.3, step 10.b.iii)

- **The reference**: a built-in async function hands its result on as a normal completion, and AsyncBlockStart resolves with *undefined* for one of those: only a return completion passes its value on. So `Array.fromAsync([1])` resolves with *undefined*.
- **Here** ([built-in-async-functions](docs/spec-issues/built-in-async-functions.md)): BuiltinCallOrConstruct makes a return completion of a normal one first, as the standard has it since November 2026.
- **Why**: read as written, no built-in async function could give a result.
- **All three engines** resolve with the array.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; test262's `built-ins/Array/fromAsync`: 70 of its 194 runs fail without the correction and pass with it.

### A realm starts with an empty List of modules, by profile (ES2026 §9.3.1, step 4)

- **The reference**: no step gives a Realm Record its [[LoadedModules]]. An `import()` in code of no script and no module, such as `<button onclick="import('./foo.mjs')">`, looks into it.
- **Here** ([loaded-modules-of-a-realm](docs/spec-issues/loaded-modules-of-a-realm.md)): the profiles `v8`, `spidermonkey`, `javascriptcore` and `test262` set it to an empty List, as the standard's draft does. `strict-spec` keeps the text, and a run stops there.
- **Why**: read as written, no such `import()` can end.
- **All three engines** load the module, and give the same one the second time: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 ran a page with it on Dec 29 2026.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `corrections_have_a_page_and_fit`; `EcmaEngine.LaterEditionTest.realms_start_without_modules`. test262 has no test of it, and `tests/profiles/` can't have one, because its programs load no files.

### `==` with a Boolean lets an exception through (ES2026 §7.2.13, steps 9 and 10)

- **The reference**: for `true == o`, IsLooselyEqual calls itself with the Boolean as a Number, and marks that call with `!`, so it can not throw. It can: the call converts _o_, with code of the program.
- **Here** ([loosely-equal-with-a-boolean](docs/spec-issues/loosely-equal-with-a-boolean.md)): both calls have `?`, as in the standard since November 2026.
- **Why**: a run stops at the assertion that `!` stands for (spec 010 FR6), and the program never sees its own exception.
- **All three engines** give the exception to the program.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `EcmaEngine.CorrectionsTest.loosely_equal_throws`, which runs the generated steps. No run of test262's `language/expressions/equals` and `does-not-equals` depends on it.

### `"abc".split("")` gives Strings (ES2026 §22.1.3.23, step 10.d)

- **The reference**: with the empty String as separator, the elements of the Array are “the sequence of code units that are the elements of _head_”. A code unit is a number and no ECMAScript language value, so there is no value to put in the Array.
- **Here** ([split-by-nothing](docs/spec-issues/split-by-nothing.md)): each element is the String that holds the code unit.
- **Why**: CreateArrayFromList takes language values only, and the standard says “the String value consisting of” a code unit everywhere else.
- **All three engines** give `["a", "b", "c"]`.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; test262: 12 runs, in `built-ins/String/prototype/split` and `built-ins/RegExp/escape`, that stop as unsupported at the List of code units without the correction and pass with it.

### A function in a block has no value of its own (ES2026 §10.2.11, §16.1.7 and §19.2.1.3, for Annex B.3.2)

- **The reference**: outside strict mode, the steps that take the place of a function declaration's evaluation in a block return `unused`. The evaluation they replace returns `empty`, which says that a statement has no value.
- **Here** ([function-in-a-block-value](docs/spec-issues/function-in-a-block-value.md)): they return `empty`, in all three operations, as they did in ES2021.
- **Why**: `unused` is no value of the language, and with it `eval("{ function f() { } }")` gives it to the program.
- **All three engines** give *undefined* for that program, and `1` for `eval("1; { function f() { } }")`.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `replaced_evaluations_have_no_value`, `corrections_have_a_page_and_fit`. We found no test262 test for it.

### Two functions of one name in a block also reach the code around it (ES2026 §B.3.2, in §10.2.11, §16.1.7 and §19.2.1.3)

- **The reference**: outside strict mode, a function in a block is also a `var` of the code around it, if replacing its declaration by a `var` “would not produce any Early Errors”. With two of one name in the block, the other one is such an error for each of them, so `{ function f() { return 1; } function f() { return 2; } } f()` throws a *ReferenceError*.
- **Here** ([functions-of-one-name-in-a-block](docs/spec-issues/functions-of-one-name-in-a-block.md)): the question is asked with all functions of that name in the block replaced at once, so `f` is the second one. A declaration of the name further out still stands in the way.
- **Why**: §14.2.1 allows the two functions, and only this question forgets them.
- **All three engines** return `2`.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; test262's `staging/sm/lexical-environment/block-scoped-functions-deprecated-redecl.js`, which fails without the correction and passes with it.

### A function with a label in a block is one of its functions (ES2026 §B.3.2, in §10.2.11, §16.1.7 and §19.2.1.3; §8.2.4, §8.2.5)

- **The reference**: Annex B.3.2 speaks of functions “directly contained in the |StatementList|” of a block, and `l: function f() {}` is not: a |LabelledStatement| is around it. With two labels not even the block declares the function, because LexicallyDeclaredNames and LexicallyScopedDeclarations look through one label only.
- **Here** ([labelled-function-in-a-block](docs/spec-issues/labelled-function-in-a-block.md)): labels change nothing, in all five operations.
- **Why**: §B.3.1 allows the label because programs use it, and at the top of a function or script the text looks through any number of them.
- **All three engines** call the function in both places.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `Ecma.Machine.TreeTest`; test262's `staging/sm/lexical-environment/block-scoped-functions-annex-b-label.js`, which fails without the correction and passes with it.

### A growable SharedArrayBuffer can be made (ES2026 §25.2.2.1, step 9.c)

- **The reference**: AllocateSharedArrayBuffer writes the length of a growable buffer with SetValueInBuffer, and passes it a Shared Data Block where that operation takes a buffer. Its first step reads the [[ArrayBufferData]] of its argument, which a block does not have.
- **Here** ([growable-shared-array-buffer](docs/spec-issues/growable-shared-array-buffer.md)): the argument is a Record whose [[ArrayBufferData]] is that block, so the eight bytes are written like those of a buffer.
- **Why**: read as written, every program that makes such a buffer stops there.
- **All three engines** make such buffers, and `grow` changes their length.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; test262: 18 runs of `built-ins/SharedArrayBuffer` and `built-ins/Atomics`, among them the tests of `grow`, stop at that step without the correction and pass with it.

### The initializer of a field has no `await` and no `yield` (ES2026 §15.7)

- **The reference**: the production of |FieldDefinition| hands the parameters `Yield` and `Await` on to the initializer. So `class { x = await 1; }` in an async function is accepted, and the run stops at an assertion of Await when an object is made, because the initializer is in a function of its own that is not async.
- **Here** ([await-in-field-initializers](docs/spec-issues/await-in-field-initializers.md)): the production has `Initializer[+In, ~Yield, ~Await]`. Such an `await` or `yield` is a *SyntaxError*, and in a script `await` is a name there.
- **Why**: nothing can suspend the function that evaluates an initializer.
- **All three engines** refuse `x = await 1` and `x = yield 1`, and take `x = await` for a name.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `tests/profiles/await-in-a-field.js`; test262: the 3 runs of `staging/sm/fields/await-identifier-script.js` and `await-identifier-module-3.js` fail without the correction and pass with it.

### `await` in the parameters of an async arrow function (ES2026 §15.9.1)

- **The reference**: "It is a Syntax Error if |CoverCallExpressionAndAsyncArrowHead| Contains |AwaitExpression| is *true*." Outside of async functions the cover has `await + a` as a sum, so `async (a = await + a) => a` is accepted, though the |AsyncArrowHead| that it covers has an |AwaitExpression| there.
- **Here** ([await-in-the-parameters-of-an-async-arrow-function](docs/spec-issues/await-in-the-parameters-of-an-async-arrow-function.md)): it is a *SyntaxError* too if the |AsyncArrowHead| contains an |AwaitExpression|.
- **Why**: the parameters are evaluated before the function can wait, and a call would take the running execution context from the stack. The same text is refused inside of async functions, and so is `await a` everywhere.
- **All three engines** refuse it.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". That it covers this case, found on Dec 31, was decided by the project's coordinator on that day.
- **Tests**: `corrections_have_a_page_and_fit`; `tests/profiles/await-in-the-parameters-of-an-async-arrow-function.js`.

### A binary Unicode property in a pattern (ES2026 §22.2.2.9, step 2 for a lone name)

- **The reference**: the rule for `\p{X}` finds out whether _X_ is a value of General_Category by asking UnicodeMatchPropertyValue for it, whose first assertion is that it is one. Every binary property, such as `\p{Alphabetic}`, stops a run there.
- **Here** ([lone-unicode-property](docs/spec-issues/lone-unicode-property.md)): the step only asks whether the name is such a value.
- **Why**: the rule goes on with the binary properties right after that question.
- **All three engines** accept such patterns, and they match the characters with the property.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `tests/profiles/pattern-of-a-lone-property.js`; test262: 244 runs of 122 tests stop at the assertion without the correction, all but 4 of them in `built-ins/RegExp/unicodeSets` and `property-escapes`. With it 156 pass, and 88 run out of the steps of a landing.

### `\p{Lu}` is folded like `\p{gc=Lu}` (ES2026 §22.2.2.9, step 2.a for a lone name)

- **The reference**: with the flags `v` and `i`, `\p{gc=Lu}` gives characters that are case folded, and `\p{Lu}` those of the property as they are. The complement of the second is wrong: `/\P{Lu}/iv.test("a")` is *true*.
- **Here** ([lone-general-category](docs/spec-issues/lone-general-category.md)): both are folded.
- **Why**: `\p{Lu}` is defined as a short way to write the other, and the operations on sets of characters expect folded ones.
- **All three engines** treat both alike.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `tests/profiles/pattern-of-a-lone-property.js`. We found no test262 test for it.

### Modifiers are checked in every pattern (ES2026 §22.2.1.1, §B.1.2.1)

- **The reference**: a modifier that is there twice in `(?ii:a)`, or both added and removed, or a group with neither, is an early error for `Atom`. In Annex B's grammar a pattern without the flags `u` and `v` has |ExtendedAtom| there, for which the annex gives no such rule.
- **Here** ([annex-b-modifier-errors](docs/spec-issues/annex-b-modifier-errors.md)): the two alternatives of |ExtendedAtom| have the same early errors.
- **Why**: without them the pattern is accepted, and a run stops at the assertion of UpdateModifiers when a modifier is added and removed.
- **All three engines** refuse such patterns with a *SyntaxError*, with and without the flag `u`.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `tests/profiles/pattern-errors-of-annex-b.js`; test262: the 64 runs of the 32 tests with “modifiers” in their names in `built-ins/RegExp` and `language/literals/regexp` that fail without the correction and pass with it.

### `[\c]` is no class with the flag `u` (ES2026 §B.1.2)

- **The reference**: Annex B's alternative of |ClassAtomNoDash| for a backslash in front of `c` is not restricted to patterns without the flag, so `/[\c]/u` is a pattern.
- **Here** ([backslash-c-in-a-class](docs/spec-issues/backslash-c-in-a-class.md)): the alternative has `[~UnicodeMode]`.
- **Why**: the clause says that it changes nothing for patterns with the flag.
- **All three engines** refuse it with `u` and with `v`, and accept it without.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `tests/profiles/pattern-errors-of-annex-b.js`; test262: the 6 runs of `built-ins/RegExp/unicode_restricted_identity_escape_c.js`, `unicode_restricted_identity_escape_alpha.js` and `staging/sm/RegExp/unicode-disallow-extended.js` fail without the correction and pass with it.

### A quantifier after a lookahead (ES2026 §B.1.2.5, §B.1.2.7)

- **The reference**: the rule for `Term :: QuantifiableAssertion Quantifier` asks for CompileAtom of |QuantifiableAssertion|, which only has CompileAssertion. A run of `/(?=a)*a/` stops there.
- **Here** ([annex-b-quantified-assertion](docs/spec-issues/annex-b-quantified-assertion.md)): CompileAtom has a rule for the two alternatives of |QuantifiableAssertion|, which returns CompileAssertion of the same node.
- **Why**: the annex accepts these patterns, so they have to mean something.
- **All three engines** accept such patterns without the flags `u` and `v`, and match them so.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `tests/profiles/quantifier-after-a-lookahead.js`; test262: the 4 runs of `annexB/language/literals/regexp/quantifiable-assertion-followed-by.js` and `quantifiable-assertion-not-followed-by.js` stop without the correction and pass with it.

### `[\c1-\c5]` is a range (ES2026 §B.1.2.3)

- **The reference**: Annex B reads `\c1` in a class as one character, and the early errors of a range ask IsCharacterClass of it, which has no answer. A run stops at the pattern.
- **Here** ([control-letter-in-a-range](docs/spec-issues/control-letter-in-a-range.md)): the answer is *false*, as for every other escape of one character.
- **Why**: the annex gives the value of that character, which only a range needs.
- **All three engines** accept such ranges without the flags `u` and `v`.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `tests/profiles/pattern-errors-of-annex-b.js`. We found no test262 test for it.

### A match from inside of a surrogate pair has the whole character (ES2026 §22.2.7.2, step 13.e.i)

- **The reference**: with the flag `u` or `v` and a `lastIndex` between the two halves of a surrogate pair, the match begins at the first half, and its index and its text begin at the second one. For an empty match an assertion fails.
- **Here** ([last-index-inside-a-pair](docs/spec-issues/last-index-inside-a-pair.md)): the index is that of the first half, and the text has the whole character, as the standard has it since December 2026.
- **Why**: a match is made of characters, and the text has no answer for the empty one.
- **The engines**: V8 and SpiderMonkey do the same, and test262 asserts it. JavaScriptCore does not go back to the first half: in its profile the match is tried between the halves, and then at the character after the pair ([empty-match-inside-a-pair](docs/spec-issues/empty-match-inside-a-pair.md)).
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`, `a_match_has_whole_characters`; `tests/profiles/last-index-inside-a-pair.js`; test262: the 8 runs of `u-lastindex-mid-surrogate.js`, `u-lastindex-mid-surrogate-sticky.js`, `u-lastindex-mid-surrogate-indices.js` and `v-lastindex-mid-surrogate-indices.js` in `built-ins/RegExp/prototype/exec` fail without the correction and pass with it.

### `sort` leaves an array of one element alone (ES2026 §23.1.3.30, step 3)

- **The reference**: `Array.prototype.sort` reads and writes the element also when it is the only one, which a getter, a Proxy and a frozen array show.
- **Here** ([sort-of-one-element](docs/spec-issues/sort-of-one-element.md)): when the length is at most 1, the method returns the array, as the standard has it since December 2026.
- **Why**: there is nothing to sort.
- **All three engines** read `length` only, and test262 asserts it.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `tests/profiles/sort-of-one-element.js`; test262: the 2 runs of `built-ins/Array/prototype/sort/precise-length-1-no-access.js` fail without the correction and pass with it.

### `with` and `filter` of BigInts can throw at the end (ES2026 §23.2.3.36, step 12.d, and §23.2.3.10, step 11.a)

- **The reference**: both steps assert that storing an element can not throw. When the arguments of `with`, or the function given to `filter`, make the array shorter, an element that is gone is *undefined*, which is no BigInt. A run stops at the assertion.
- **Here** ([elements-that-are-gone](docs/spec-issues/elements-that-are-gone.md)): the steps let the *TypeError* through, as the standard has them since October 2026.
- **Why**: the assertion is false.
- **All three engines** throw the *TypeError* for `with`. For `filter` V8 and SpiderMonkey do, and JavaScriptCore is the next entry.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `tests/profiles/bigints-that-are-gone.js`; test262: the 8 runs of `callbackfn-shrink-kept-undefined.js` and `callbackfn-detachbuffer-kept-undefined.js` in `built-ins/TypedArray/prototype/filter/BigInt`, and of `index-coercion-shrinks.js` and `value-coercion-shrinks.js` in `with/BigInt`, stop at the assertion without the correction and pass with it.

### `filter` keeps 0 for a BigInt that is gone, by profile (ES2026 §23.2.3.10, step 8.d.i)

- **The reference**: an element that is gone when `filter` reads it is *undefined*, and storing it in an array of BigInts throws a *TypeError*.
- **Here** ([filter-keeps-zero](docs/spec-issues/filter-keeps-zero.md)): with the profile `javascriptcore`, `0n` is stored. The other profiles follow the text.
- **Why**: each engine profile does what its engine does.
- **The engines** JavaScriptCore stores `0n`. V8 and SpiderMonkey throw, and test262 asserts it.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `tests/profiles/bigints-that-are-gone.js`.

### `Atomics.wait` says that the time is up (ES2026 §25.4.3.11, step 8)

- **The reference**: an agent that waits wakes because of a notification or because the time is up, and no step tells the two apart. `Atomics.wait` returns *"ok"* either way, and the agent stays in the list of those that wait.
- **Here** ([atomics-wait-timeout](docs/spec-issues/atomics-wait-timeout.md)): when the agent is in the critical section again and still in the list, nobody notified it: the result is *"timed-out"*, and it leaves the list, as in the job that `Atomics.waitAsync` has for this.
- **Why**: the clause of the function says that the String it returns differentiates the two.
- **All three engines** return *"timed-out"*, and find no one waiting afterwards.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `tests/profiles/atomics-wait-timeout.js`; test262: 80 runs of 40 tests in `built-ins/Atomics` fail without the correction and pass with it.

### Atomics look for a whole element after a buffer became shorter (ES2026 §25.4.3.4, step 5)

- **The reference**: RevalidateAtomicAccess compares the index of the first byte of an element with the length of the buffer. An element that starts in the buffer and ends behind it passes, and the access stops at an assertion.
- **Here** ([atomics-after-a-resize](docs/spec-issues/atomics-after-a-resize.md)): the step adds the size of the element, as the standard has it since October 2026.
- **Why**: read as written, the bytes are not there.
- **All three engines** throw an exception for such an element, each the one it throws for an element that starts behind the end.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `tests/profiles/atomics-after-a-resize.js`; test262: the 18 runs of the 9 tests called `revalidate-range.js` in `built-ins/Atomics` stop at an assertion without the correction and pass with it.

### The error of Atomics for an element that is gone, by profile (ES2026 §25.4.3.4)

- **The reference**: RevalidateAtomicAccess throws a *RangeError* for an element that is gone from an array that follows the length of its buffer.
- **Here** ([atomics-error-after-a-resize](docs/spec-issues/atomics-error-after-a-resize.md)): with the profiles `v8` and `javascriptcore` it is a *TypeError*. `spidermonkey` and `test262` follow the text.
- **Why**: each engine profile does what its engine does.
- **The engines**: V8 and JavaScriptCore throw a *TypeError*. SpiderMonkey throws the *RangeError*, and test262 asserts it.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `tests/profiles/atomics-after-a-resize.js`.

### The length and the start of a DataView that is out of bounds, by profile (ES2026 §25.3.4.2 and §25.3.4.3, step 5)

- **The reference**: `byteLength` and `byteOffset` throw a *TypeError* when the buffer is detached or too short for the view.
- **Here** ([data-view-out-of-bounds](docs/spec-issues/data-view-out-of-bounds.md)): with the profile `test262` they are `0`, as in the standard since October 2026. The other profiles follow the text.
- **Why**: that profile does what test262 asserts.
- **All three engines** throw the *TypeError*.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `tests/profiles/data-view-out-of-bounds.js`; test262: the 12 runs of `detached-buffer.js`, `resizable-array-buffer-auto.js` and `resizable-array-buffer-fixed.js` in `built-ins/DataView/prototype/byteLength` and `byteOffset` fail without the correction and pass with it.

### A limit of `take` and `drop` that is too large, by profile (ES2026 §27.1.3.3.11 and §27.1.3.3.2, step 7)

- **The reference**: a limit is refused only when it is *NaN* or its integer part is negative, and any other is accepted, however large.
- **Here** ([limit-of-an-iterator](docs/spec-issues/limit-of-an-iterator.md)): with the profiles `spidermonkey`, `javascriptcore` and `test262`, a limit that is finite and larger than 2<sup>53</sup> - 1 closes the iterator and is a *RangeError*, as in the text after ES2026. `v8` follows ES2026.
- **Why**: each engine profile does what its engine does, and `test262` what test262 asserts.
- **The engines**: SpiderMonkey and JavaScriptCore throw the *RangeError*. V8 accepts the limit.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `tests/profiles/limit-of-an-iterator.js`; test262: the 12 runs of `limit-rangeerror.js`, `argument-effect-order.js` and `argument-validation-failure-closes-underlying.js` in `built-ins/Iterator/prototype/take` and `drop` fail without the correction and pass with it.

### `Promise.try` gives a promise as it is, by profile (ES2026 §27.2.4.8)

- **The reference**: `Promise.try` makes a promise before it calls the function, and resolves it with what the function gives.
- **Here** ([promise-try-without-a-wrap](docs/spec-issues/promise-try-without-a-wrap.md)): with the profiles `spidermonkey`, `javascriptcore` and `test262` it calls the function first and gives PromiseResolve of the result, as in the text after ES2026: a promise of the same constructor is given as it is. `v8` follows ES2026.
- **Why**: each engine profile does what its engine does, and `test262` what test262 asserts.
- **The engines**: SpiderMonkey and JavaScriptCore give the promise itself. V8 makes another one.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `tests/profiles/promise-try-without-a-wrap.js`; test262: the 4 runs of `built-ins/Promise/try/avoids-wrap.js` and `avoids-wrap-for-subclass.js` fail without the correction and pass with it.

### The text of a built-in function whose name is no property name, by profile (ES2026 §20.2.3.5, step 3)

- **The reference**: the text “must have the syntax of a |NativeFunction|”, and what matches |NativeFunctionAccessor?| |PropertyName| in it must be the function's [[InitialName]]. Both can not hold for the getters of `RegExp`'s `$&`, `$+`, `` $` `` and `$'` (RegExp Legacy Features).
- **Here** ([text-of-an-odd-name](docs/spec-issues/text-of-an-odd-name.md)): with the profiles `test262` and `strict-spec` the text has the syntax and no name, `function () { [native code] }`. The profiles `v8`, `spidermonkey` and `javascriptcore` write the name all the same, as `function get $&() { [native code] }`.
- **Why**: test262 asks for the syntax of every built-in function, and each engine profile does what its engine does.
- **The engines**: all three write the name.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `Run.NativeTextsTest.odd_names`; test262's `built-ins/Function/prototype/toString/built-in-function-object.js`; `tests/profiles/text-of-an-odd-name.js`.

### The name in the text of a bound function, with `javascriptcore` (ES2026 §10.4.1.3, step 2)

- **The reference**: a bound function has no [[InitialName]], so its text is any that has the syntax of a |NativeFunction|.
- **Here** ([name-of-a-bound-function](docs/spec-issues/name-of-a-bound-function.md)): with the profile `javascriptcore` its text has the *"name"* that the target had when it was bound, also where that is no |PropertyName|: `function a b() {`.
- **Why**: JavaScriptCore does so.
- **The engines**: V8 and SpiderMonkey write no name.
- **Approval**: vjeux's rule at the top of this page: each engine profile does what its live engine does, checked by running it.
- **Tests**: `corrections_have_a_page_and_fit`; `profiles_list_corrections_that_ask`; `tests/profiles/text-of-a-bound-function.js`.

### Who called a function, by profile (`get-functionprototypecaller` of Legacy reflection features for functions, step 7)

- **The reference**: it is the function right below on the stack of execution contexts, and *null* when that is a built-in function, `eval`, strict, a generator or an async function, or of another realm.
- **Here** ([caller-of-a-function](docs/spec-issues/caller-of-a-function.md)): with the profiles `v8`, `spidermonkey`, `javascriptcore` and `test262` the getter looks past some of these. What a built-in function, `eval`, a generator, an async function or the initializer of a field in between does to the search is a table per engine (`EcmaEngine.Callers`); `test262` has that of SpiderMonkey. `strict-spec` has no such property.
- **Why**: each engine profile does what its engine does, and `test262` what test262 asserts.
- **The engines**: all three do so, and differ in that table.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `EcmaEngine.CallerTest.callers_by_engine`, `callers_by_the_text`, `never_a_strict_function`; `tests/profiles/caller-of-a-function.js` and `caller-through-functions.js`; test262: 37 runs of 36 tests ask for the two properties (21 in `built-ins/Function`, 2 in `language/arguments-object`, 13 in `staging/sm`), and one of them, `staging/sm/extensions/function-caller-skips-eval-frames.js`, wants to look past `eval`.

### `caller` and `arguments` of `Function.prototype` have setters, and answer across realms, by profile (`isallowedreceiverfunctionforcallerandarguments_func_-_expectedrealm_` of the same, step 3, and the two getters)

- **The reference**: their set accessor functions are *undefined*, and the getters throw for a function of another realm.
- **Here** ([caller-on-the-prototype](docs/spec-issues/caller-on-the-prototype.md)): with the profiles `v8`, `spidermonkey` and `javascriptcore` there are setters, which do nothing for a function that is not strict and throw for any other value, and all four take functions of every realm.
- **Why**: each engine profile does what its engine does.
- **The engines**: all three do so.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `EcmaEngine.ExtensionsTest.caller_by_proposal`; `tests/profiles/caller-of-a-function.js` and `caller-across-realms.js`.

### A function that is not strict has its own `caller` and `arguments`, for test262 (ES2026 §10.2.5, step 3, and §9.3.2 CreateIntrinsics, step 3)

- **The reference**: a function has neither property, and by the proposal nor may one be added: only `Function.prototype` has them.
- **Here** ([own-caller-of-a-function](docs/spec-issues/own-caller-of-a-function.md)): with the profile `test262` `Function.prototype` has the four functions of ES2026, which throw, and a function that is not strict and has [[Construct]] gets both as own accessor properties. No other profile has them.
- **Why**: test262 asks for the functions of ES2026 on `Function.prototype`, and for an answer from `f.caller`: only own properties give both.
- **The engines**: none has own properties; they answer on `Function.prototype`.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `EcmaEngine.ExtensionsTest.caller_by_proposal`; `tests/profiles/caller-of-a-function.js`; the same 37 runs of test262, and `built-ins/ThrowTypeError/unique-per-realm-function-proto.js`.

### RegExp's legacy features stand in the steps of ES2026 (`sec-regexpalloc`, `sec-regexpbuiltinexec`, `sec-regexp.prototype.compile` of RegExp Legacy Features)

- **The reference**: it shows these steps as ES2015 had them, with what is new in bold; three operations end without a result, and SameValue compares two realms.
- **Here** ([legacy-features-in-an-older-edition](docs/spec-issues/legacy-features-in-an-older-edition.md)): what is new stands in the steps of ES2026, the operations return ~unused~, and two realms are the same or not without SameValue.
- **Why**: taken as it stands, regular expressions lose named groups, sets and the indices of a match, and no match would ever be kept.
- **The engines**: all three keep the last match of today's regular expressions.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `EcmaEngine.ProposalsTest.the_last_match_is_written_by_a_match`; `tests/profiles/last-match.js`; test262: `annexB/built-ins/RegExp/legacy-accessors`.

### `compile` asks its object (`sec-regexp.prototype.compile` of RegExp Legacy Features, the last new step)

- **The reference**: it asks _R_, which is no name there.
- **Here** ([compile-asks-another-name](docs/spec-issues/compile-asks-another-name.md)): it asks _O_.
- **Why**: the step cannot be run as it is written.
- **The engines**: JavaScriptCore does so; the other two do not ask (see below).
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; test262: `annexB/built-ins/RegExp/prototype/compile/this-subclass-instance.js`.

### A group without a match has the empty String (UpdateLegacyRegExpStaticProperties of RegExp Legacy Features, steps 5, 9 and 13)

- **The reference**: it asserts that the value of each group is a String.
- **Here** ([groups-without-a-match](docs/spec-issues/groups-without-a-match.md)): where a group took no part in the match, `RegExp.$1` and the others have the empty String.
- **Why**: the assertion is false: such a group has *undefined*.
- **The engines**: all three give the empty String.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `tests/profiles/last-match.js`.

### The last match is that of every regular expression, by profile (`sec-regexpbuiltinexec` of RegExp Legacy Features)

- **The reference**: a match of one of another realm changes nothing, and after one of a subclass the properties throw.
- **Here** ([legacy-features-of-every-match](docs/spec-issues/legacy-features-of-every-match.md)): with the profiles `v8`, `spidermonkey` and `javascriptcore` each match is kept, in the realm whose `exec` runs. `test262` follows the text.
- **Why**: each engine profile does what its engine does.
- **The engines**: all three do so.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `profiles_have_what_their_engines_ship`; `tests/profiles/last-match.js`.

### Any object can ask for the last match, and `compile` takes every regular expression, by profile (RegExp Legacy Features, GetLegacyRegExpStaticProperty, step 2, SetLegacyRegExpStaticProperty, step 2, and `compile`)

- **The reference**: all of them throw a *TypeError* for another *this* value, for a subclass and across realms.
- **Here** ([legacy-features-of-every-object](docs/spec-issues/legacy-features-of-every-object.md)): with the profiles `v8` and `spidermonkey` they do not ask. `javascriptcore` and `test262` follow the text.
- **Why**: each engine profile does what its engine does.
- **The engines**: V8 and SpiderMonkey do so; JavaScriptCore throws.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `profiles_have_what_their_engines_ship`; `tests/profiles/last-match.js`.

### Setters that do nothing for `RegExp.$1` and others, with `v8` (RegExp Legacy Features, additional properties of the RegExp constructor)

- **The reference**: only `input` and `$_` have a setter.
- **Here** ([legacy-setters-in-v8](docs/spec-issues/legacy-setters-in-v8.md)): with the profile `v8` the other seventeen have one as well, which does nothing.
- **Why**: V8 has them.
- **The engines**: SpiderMonkey and JavaScriptCore have none.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `profiles_have_what_their_engines_ship`; `tests/profiles/last-match.js`.

### The legacy properties of `RegExp` with `spidermonkey` (RegExp Legacy Features, `sec-regexp-constructor` and the additional properties)

- **The reference**: they can be configured and not enumerated, have the empty String at first, and a setter returns *undefined*.
- **Here** ([legacy-properties-in-spidermonkey](docs/spec-issues/legacy-properties-in-spidermonkey.md)): with the profile `spidermonkey` none can be configured, those whose name is a word or a number can be enumerated, `lastMatch` is *undefined* before the first match, and the setters return the String.
- **Why**: SpiderMonkey does so.
- **The engines**: V8 and JavaScriptCore follow the text.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `profiles_have_what_their_engines_ship`; `tests/profiles/last-match.js`.

### `RegExp.multiline` with `javascriptcore` (RegExp Legacy Features, `changes.md`)

- **The reference**: it leaves the property out.
- **Here** ([multiline-in-javascriptcore](docs/spec-issues/multiline-in-javascriptcore.md)): with the profile `javascriptcore` `RegExp.multiline` and `RegExp["$*"]` are accessors that keep a Boolean, which nothing asks for.
- **Why**: JavaScriptCore has them.
- **The engines**: V8 and SpiderMonkey do not.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `profiles_have_what_their_engines_ship`; `tests/profiles/last-match.js`.

### `replace` shows its function one match after the other, by profile (ES2026 §22.2.6.11, step 14)

- **The reference**: all matches are found before the function is called for the first one, so that it finds the last one in `RegExp.$1`.
- **Here** ([replace-one-by-one](docs/spec-issues/replace-one-by-one.md)): with the profiles `spidermonkey` and `javascriptcore` it finds its own match there, for a regular expression that is as it was made. `javascriptcore` does so only for `replace` and `replaceAll` of a String ([replace-one-by-one-in-javascriptcore](docs/spec-issues/replace-one-by-one-in-javascriptcore.md)). `v8` and `test262` follow the text.
- **Why**: each engine profile does what its engine does.
- **The engines**: SpiderMonkey and JavaScriptCore do so; V8 follows the text.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `profiles_have_what_their_engines_ship`; `tests/profiles/match-in-a-replacement.js`.

### What the proposal about `caller` changes in the edition is a correction for each sentence (Legacy reflection features for functions)

- **The reference**: it says in sentences that PrepareForOrdinaryCall and CreateUnmappedArgumentsObject take one parameter more, what they do with it, and which other steps change.
- **Here** ([function-reflection-in-sentences](docs/spec-issues/function-reflection-in-sentences.md)): each sentence is a correction of the step of ES2026 that it means, for module contexts as well, which the text does not know.
- **Why**: no steps of the text say it.
- **The engines**: all three have the arguments of a call in `f.arguments`.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `EcmaEngine.ProposalsTest.contexts_have_their_arguments`, `who_makes_unmapped_arguments`, `unmapped_arguments_say_their_callee`; `tests/profiles/caller-of-a-function.js`.

### The arguments of a function of another realm, with `javascriptcore` (`get-functionprototypearguments`, step 10)

- **The reference**: the object is made in the realm of the getter.
- **Here** ([arguments-of-another-realm](docs/spec-issues/arguments-of-another-realm.md)): with the profile `javascriptcore` it is made with the intrinsic objects of the realm of the function.
- **Why**: JavaScriptCore does so.
- **The engines**: V8 and SpiderMonkey follow the text.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `profiles_have_what_their_engines_ship`; `tests/profiles/caller-across-realms.js`.

### A match of nothing between the halves of a surrogate pair, by profile (ES2026 §22.2.7.2, §22.2.2.7.1 and §22.2.6.14)

- **The reference**: with the flag `u` or `v` a String is a list of characters, and a match begins at one of them. `split` asks only at characters.
- **Here** ([empty-match-inside-a-pair](docs/spec-issues/empty-match-inside-a-pair.md)): with the profiles `v8` and `javascriptcore` a match can also begin between the two halves of a pair, where no character is on either side, so only a pattern that matches nothing does. `split` finds such places too, while the RegExp and what it inherits are as they were made (see below). `spidermonkey` and `test262` follow the text.
- **Why**: each engine profile does what its engine does.
- **The engines**: V8 and JavaScriptCore do so. SpiderMonkey does as the text says. test262 has no test for it yet, and an open pull request there asserts the text.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`, `a_match_between_the_halves`; `tests/profiles/empty-match-inside-a-pair.js`, `last-index-inside-a-pair.js`, `place-inside-a-pair.js` and `split-inside-a-pair.js`.

### The whole pair first, by profile (ES2026 §22.2.7.2)

- **The reference**: from a `lastIndex` between the two halves of a pair, a match begins at the first half or at a character after it.
- **Here** ([pair-around-last-index](docs/spec-issues/pair-around-last-index.md)): with the profile `v8` the first half is tried, then the place between the halves, then what comes after.
- **Why**: each engine profile does what its engine does.
- **The engines**: V8 does so. JavaScriptCore does not go back to the first half.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`, `a_match_between_the_halves`; `tests/profiles/last-index-inside-a-pair.js` and `place-inside-a-pair.js`.

### A back reference between the halves of a surrogate pair, by profile (ES2026 §22.2.2.7.2, step 1.g)

- **The reference**: a back reference to a group that has not matched, or has matched nothing, matches nothing, wherever it stands.
- **Here** ([back-reference-inside-a-pair](docs/spec-issues/back-reference-inside-a-pair.md)): with the profile `v8` it does not match between the two halves of a pair, a place that only `v8` and `javascriptcore` have, unless it stands in the group that it is to.
- **Why**: each engine profile does what its engine does.
- **The engines**: V8 does so. JavaScriptCore matches such a back reference.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`, `a_back_reference_between_the_halves`; `tests/profiles/place-inside-a-pair.js`.

### `split` with the flag `v`, by profile (ES2026 §22.2.6.14, step 6)

- **The reference**: `split` goes on by a whole character when the flags have `u` or `v`.
- **Here** ([split-of-a-v-pattern](docs/spec-issues/split-of-a-v-pattern.md)): with the profile `v8` it does so for `u` only, and goes on by one code unit with `v`. The others follow the text.
- **Why**: each engine profile does what its engine does.
- **The engines**: V8 does so. SpiderMonkey and JavaScriptCore do as the text says, and we found no test262 test for it.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `tests/profiles/split-inside-a-pair.js`.

### Which `split` finds places inside of a surrogate pair, by profile (ES2026 §22.2.6.14, steps 11 and 13)

- **The reference**: `split` asks the RegExp that it makes, whatever else the objects are. It does not ask for the `lastIndex` of the RegExp, and its limit is only a limit.
- **Here** ([split-in-v8](docs/spec-issues/split-in-v8.md), [split-in-javascriptcore](docs/spec-issues/split-in-javascriptcore.md)): with the profiles `v8` and `javascriptcore`, `split` finds the places between the halves of a pair only while certain properties of `RegExp`, of `RegExp.prototype`, of the RegExp and, for `javascriptcore`, of `String.prototype` and `Object.prototype` are as they were made. The pages say which: they are not the same for the two. `v8` also asks that the limit and `lastIndex` are integers from 0 to 2<sup>31</sup> - 1. The others never find these places.
- **Why**: each engine profile does what its engine does.
- **The engines**: V8 and JavaScriptCore do so. What they remember of earlier changes, and no object shows, the profiles do not do (`tests/profiles/split-after-a-touch.js`).
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `tests/profiles/split-inside-a-pair.js`, `split-after-a-change.js` and `split-without-a-method.js`.

### `replace` with the flag `y`, by profile (ES2026 §22.1.3.19, step 3.b.i)

- **The reference**: with the flag `y` a match begins at `lastIndex`, which is set to its end, or to 0 when there is none.
- **Here** ([sticky-replace-from-the-start](docs/spec-issues/sticky-replace-from-the-start.md)): with the profile `javascriptcore`, `replace` with `y` and without `g` looks for a match at the start of the String and leaves `lastIndex` alone, while the RegExp and what it inherits are as they were made; its page says what is looked at. The others follow the text.
- **Why**: each engine profile does what its engine does.
- **The engines**: JavaScriptCore does so. V8 and SpiderMonkey do as the text says. test262 has no test for it yet, and an open pull request there asserts the text.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`, `replace_asks_another_regexp`; `tests/profiles/sticky-replace-from-the-start.js`, `split-after-a-change.js` and `split-without-a-method.js`.

### An error of SpiderMonkey's own, `InternalError` (ES2026 §20.5.5, §19.3)

- **The reference**: an implementation throws an instance of one of the six _NativeError_ objects, or of AggregateError, "when an ECMAScript implementation detects a runtime error". The global object has no other error.
- **Here** ([internal-error](docs/spec-issues/internal-error.md)): a realm of the profile `spidermonkey` has `InternalError`, made as the native errors are, and throws it where calls are nested too deep and where a String would be too long, but for `repeat`, `padStart` and `padEnd`. The other profiles have none.
- **Why**: SpiderMonkey does so, and a program can catch it.
- **The engines**: V8 and JavaScriptCore throw a *RangeError* in each of these places.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `limits_are_profile_parameters`, `tail_calls_are_a_profile_parameter`; `tests/profiles/limits-that-throw.js`, `tests/profiles/internal-error.js`.

## The draft after ES2026

Each difference here is a correction in `spec-data/ecma262/next/corrections.txt`, with the name in brackets, of the finished features that the pinned draft of ECMA-262 (Dec 23 2026, commit db75a09a) has and ES2026 has not, which all profiles but `strict-spec` have (spec 010 FR10). “All three engines” are V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main, which ran the page's program on Dec 30 2026.

### A module that awaits disposes of its resources (§16.2.1.7.3.2 of the draft, step 4.b)

- **The reference**: ExecuteModule evaluates a module without `await` and disposes of its resources then. A module with `await` is given to AsyncBlockStart, which evaluates it and settles the promise, and disposes of nothing.
- **Here** ([resources-of-a-module-that-awaits](docs/spec-issues/resources-of-a-module-that-awaits.md)): AsyncBlockStart gets a closure that evaluates the module and disposes of its resources, as the other branch does.
- **Why**: read as written, nothing disposes of what a module declares with `await using`.
- **All three engines** dispose of it when the module ends, and test262 asks for it.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; test262: `language/statements/await-using`, `staging/explicit-resource-management`.

### `await` in parameters is refused behind its cover, too (§13.5 of the draft)

- **The reference**: "It is a Syntax Error if |ArrowParameters| Contains |AwaitExpression| is *true*", and so in the parameters of asynchronous functions. In the draft no node has an |AwaitExpression| as a child: a |CoverAwaitExpressionAndAwaitUsingDeclarationHead| is there, which covers it, and Contains does not look at what a node covers.
- **Here** ([await-behind-its-cover](docs/spec-issues/await-behind-its-cover.md)): Contains has a rule for |UnaryExpression| : |CoverAwaitExpressionAndAwaitUsingDeclarationHead|, which contains an |AwaitExpression| and what the cover contains.
- **Why**: read as written, `await` would be allowed in all these parameters, which ES2026 refuses.
- **All three engines** refuse it, and test262 asks for it.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; test262: `language/expressions/async-generator/early-errors-expression-formals-contains-await-expr.js` and `built-ins/AsyncGeneratorFunction/instance-await-expr-in-param.js`.

### The newest functions of iterators, by profile (§27.1.3.2.4, §27.1.3.2.5 and §27.1.3.3 of the draft)

- **The reference**: `Iterator.zip` and `zipKeyed`, and `chunks`, `includes`, `join` and `windows` of iterators.
- **Here** ([iterators-of-the-draft](docs/spec-issues/iterators-of-the-draft.md)): the profile `v8` has none of the six. `spidermonkey`, `javascriptcore` and `test262` have them all.
- **Why**: each engine profile has what its engine ships turned on.
- **The engines**: SpiderMonkey and JavaScriptCore have them, V8 has not.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`, `profiles_have_what_their_engines_ship`; `tests/profiles/what-came-after-es2026.js`.

## Proposals

Each difference here is a correction in `spec-data/ecma262/<proposal>/corrections.txt`, with the name in brackets, of a proposal of TC39 that no edition has and that an engine ships (spec 010 FR10). `strict-spec` has none of them, and `test262` those that the pinned test262 has tests of. The engines are V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main, which ran the pages' programs on Dec 31 2026.

### Deferred imports, by profile (`sec-imports`, `sec-left-hand-side-expressions` of Deferred Imports Evaluation)

- **The reference**: `import defer * as ns from "m"` and `import.defer("m")` are syntax.
- **Here** ([no-deferred-imports](docs/spec-issues/no-deferred-imports.md)): with the profiles `v8` and `spidermonkey` both are a *SyntaxError*. `javascriptcore` and `test262` have them.
- **Why**: each engine profile has what its engine ships turned on.
- **The engines**: JavaScriptCore alone has them.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`, `profiles_have_what_their_engines_ship`; `tests/profiles/deferred-imports.js`; test262: `language/import/import-defer`, `language/expressions/dynamic-import/import-defer`.

### Three things about deferred imports in JavaScriptCore (`sec-getmodulenamespace`, step 3.c.i, `sec-ContinueDynamicImport`, step 6.d.i, `sec-GatherAsynchronousTransitiveDependencies`, step 6)

- **The reference**: *"then"* is not among the names of a deferred namespace, `import.defer()` of a module that has thrown is fulfilled with the namespace, and that of one that imports a module with `await` that has thrown is rejected.
- **Here** ([deferred-imports-in-javascriptcore](docs/spec-issues/deferred-imports-in-javascriptcore.md)): with the profile `javascriptcore` the name is in the list, the first promise is rejected with the module's error, and the second is fulfilled. `test262` follows the text.
- **Why**: JavaScriptCore does so.
- **The engines**: JavaScriptCore alone has the proposal.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`, `profiles_have_what_their_engines_ship`.

### Source phase imports, by profile (`sec-imports`, `sec-left-hand-side-expressions` of Source Phase Imports)

- **The reference**: `import source s from "m"` and `import.source("m")` are syntax.
- **Here** ([no-source-phase-imports](docs/spec-issues/no-source-phase-imports.md)): with the profiles `v8` and `javascriptcore` both are a *SyntaxError*. `spidermonkey` and `test262` have them.
- **Why**: each engine profile has what its engine ships turned on, and that of V8 stands for Chromium.
- **The engines**: SpiderMonkey and Node have them.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`, `profiles_have_what_their_engines_ship`; `tests/profiles/source-phase-imports.js`; test262: `language/expressions/dynamic-import`, `language/module-code/source-phase-import`.

### Source phase imports in the steps of ES2026 (Source Phase Imports, all clauses that it changes)

- **The reference**: the proposal shows these clauses as ES2022 has them, with five slips in the new steps.
- **Here** ([source-phases-in-an-older-edition](docs/spec-issues/source-phases-in-an-older-edition.md)): what is new goes into the steps of ES2026 and of Deferred Imports Evaluation, where ~source~ is a third phase of a request, and the slips are as they can only be meant.
- **Why**: nothing else is a program with both.
- **The engines**: Node and SpiderMonkey do as the corrected steps say.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`, `requests_have_a_phase`, `sources_are_loaded_alone`, `sources_are_not_linked`; test262: `language/expressions/dynamic-import`, `language/module-code/source-phase-import`, `staging/source-phase-imports`.

### Sources below a deferred import (`sec-GatherAsynchronousTransitiveDependencies`, step 8, `sec-ReadyForSyncExecution`, step 10)

- **The reference**: both go through every module that a module asks for.
- **Here** ([source-phases-below-deferred-imports](docs/spec-issues/source-phases-below-deferred-imports.md)): they leave out one that is imported for its source.
- **Why**: such a module is never linked nor evaluated, and each proposal was written without the other.
- **The engines**: none has both proposals.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`, `sources_are_not_linked`.

### A source that a namespace has (`sec-module-namespace-exotic-objects-get-p-receiver`, step 10)

- **The reference**: [[Get]] has no case for an export that is a source.
- **Here** ([source-of-a-namespace](docs/spec-issues/source-of-a-namespace.md)): it has one, whose value is the [[ModuleSource]] of the module, and a *ReferenceError* when it has none.
- **Why**: without it the step after asks for a binding without a name, and test262 quotes these steps.
- **The engines**: Node gives the object.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`, `exports_of_a_namespace`; test262: `language/module-code/source-phase-import`.

### Modules without a source (`sec-parsemodule`, step 12, `sec-create-default-export-synthetic-module`, step 3)

- **The reference**: every Module Record has a field [[ModuleSource]], and these two steps make one without it.
- **Here** ([module-records-without-a-source](docs/spec-issues/module-records-without-a-source.md)): they give it ~empty~.
- **Why**: it is what the text says of a kind of module without a source.
- **The engines**: `import.source()` of a module of JavaScript is a *SyntaxError* in Node.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`, `modules_have_no_source`; test262: `language/expressions/dynamic-import`.

### An operation that the proposal renames is called by its new name (ES2026 §16.2.1.7.1.2, step 2.d.ii, and §16.2.1.9, step 1)

- **The reference**: InnerModuleLoading and GetImportedModule call ModuleRequestsEqual, which Deferred Imports Evaluation calls ModuleRequestsKeyEqual without showing these two.
- **Here** ([another-name-for-module-requests-equal](docs/spec-issues/another-name-for-module-requests-equal.md)): they call ModuleRequestsKeyEqual.
- **Why**: read as written, they call what is not there.
- **JavaScriptCore** loads a module once for both kinds of import.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; test262: `language/import/import-defer`.

### Two operations of import calls return Completion Records (`sec-import-call-runtime-semantics-EvaluateImportCallSpecifier` and `-EvaluateImportCallOptions` of Deferred Imports Evaluation)

- **The reference**: their headings do not say what they return, and `?` stands in front of both.
- **Here** ([import-calls-without-headers](docs/spec-issues/import-calls-without-headers.md)): both have a header that says it.
- **Why**: read as written, a run stops at each `import()`.
- **All three engines** evaluate the arguments of `import()`, and an exception there is that of the call.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`, `a_mark_needs_a_header`; test262: `language/expressions/dynamic-import`.

### `\A`, `\z` and `\Z`, by profile (`sec-patterns` of RegExp Buffer Boundaries)

- **The reference**: |Assertion| has three more alternatives in patterns with the flag `u` or `v`.
- **Here** ([no-buffer-boundaries](docs/spec-issues/no-buffer-boundaries.md)): with the profiles `v8` and `javascriptcore` each of them is a *SyntaxError*. `spidermonkey` and `test262` have them.
- **Why**: each engine profile has what its engine ships turned on.
- **The engines**: SpiderMonkey alone has them.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`, `profiles_have_what_their_engines_ship`; `tests/profiles/buffer-boundaries.js`; test262: `built-ins/RegExp/buffer-boundaries`.

### The three stand in the grammar of ES2026 (`sec-patterns`, `sec-regular-expressions-patterns` of RegExp Buffer Boundaries)

- **The reference**: it shows |Assertion| as an older edition had it, without [UnicodeSetsMode].
- **Here** ([buffer-boundaries-in-an-older-grammar](docs/spec-issues/buffer-boundaries-in-an-older-grammar.md)): the three alternatives stand behind `$` in the production of ES2026, and in that of Annex B.
- **Why**: taken as it stands, patterns with the flag `v` lose their parameter.
- **SpiderMonkey** has them with both flags.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`, `a_text_can_be_older_than_what_it_changes`; test262: `built-ins/RegExp/buffer-boundaries`.

### `Promise.allKeyed` and `Promise.allSettledKeyed`, by profile (Await Dictionary)

- **The reference**: Promise has both.
- **Here** ([no-keyed-promises](docs/spec-issues/no-keyed-promises.md)): the profiles `v8` and `javascriptcore` have neither. `spidermonkey` and `test262` have both.
- **Why**: each engine profile has what its engine ships turned on.
- **The engines**: SpiderMonkey alone has them.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`, `profiles_have_what_their_engines_ship`; `tests/profiles/keyed-promises.js`; test262: `built-ins/Promise/allKeyed`, `built-ins/Promise/allSettledKeyed`.

### `Error.prototype.stack`, by profile (`sec-get-error.prototype-stack` of the Error Stack Accessor)

- **The reference**: it is an accessor property.
- **Here** ([no-stack-on-the-prototype](docs/spec-issues/no-stack-on-the-prototype.md)): the profiles `v8` and `javascriptcore` do not have it. `spidermonkey` and `test262` do.
- **Why**: each engine profile has what its engine ships turned on.
- **The engines**: SpiderMonkey alone has it; in the other two an error has a property of its own.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`, `profiles_have_what_their_engines_ship`; `tests/profiles/stack-of-an-error.js`; test262: `built-ins/Error/prototype/stack`.

### That accessor in SpiderMonkey (`sec-get-error.prototype.stack`, step 3, `sec-set-error.prototype.stack`, steps 3 and 4)

- **The reference**: the getter returns *undefined* for an object that is no error; the setter throws for what is no String, and for `Error.prototype` itself.
- **Here** ([stack-in-spidermonkey](docs/spec-issues/stack-in-spidermonkey.md)): with the profile `spidermonkey` the getter gives the empty String there, and the setter defines the property with any value, on `Error.prototype` too. `test262` follows the text.
- **Why**: SpiderMonkey does so.
- **The engines**: SpiderMonkey alone has the accessor.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `tests/profiles/stack-of-an-error.js`.

### `Error.captureStackTrace` is not in the profile of test262 (`sec-error.capturestacktrace`)

- **The reference**: Error has the function.
- **Here** ([no-tests-of-captured-stacks](docs/spec-issues/no-tests-of-captured-stacks.md)): `v8`, `spidermonkey` and `javascriptcore` have it, and `test262` has not.
- **Why**: the profile `test262` has the proposals that the pinned test262 has tests of.
- **All three engines** have it.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`, `profiles_have_what_their_engines_ship`; `tests/profiles/captured-stacks.js`.

### The *"length"* of `Error.captureStackTrace` (`sec-error.capturestacktrace`)

- **The reference**: by its heading the second parameter is optional, so the *"length"* is 1.
- **Here** ([capture-stack-trace-takes-two](docs/spec-issues/capture-stack-trace-takes-two.md), [capture-stack-trace-takes-none](docs/spec-issues/capture-stack-trace-takes-none.md)): it is 2 with the profiles `v8` and `spidermonkey`, and 0 with `javascriptcore`.
- **Why**: the engines have it so.
- **V8 and SpiderMonkey** have 2, **JavaScriptCore** 0.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`, `profiles_have_what_their_engines_ship`; `tests/profiles/captured-stacks.js`.

### A captured stack is in the slot that its getter reads (`sec-error.capturestacktrace`, step 7.c)

- **The reference**: the step defines a new internal slot [[StackTrace]], and nothing gives it a value.
- **Here** ([stack-trace-in-its-slot](docs/spec-issues/stack-trace-in-its-slot.md)): the slot gets the String. It is an entry of [[PrivateElements]] that no program can name, for no object gets a slot after it was made (§6.1.7.2).
- **Why**: read as written, the getter returns *undefined*.
- **V8**, which has the accessor, gives the String.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `tests/profiles/captured-stacks.js`.

### V8 defines an accessor for a captured stack (`sec-code-realms`, `sec-error.capturestacktrace`, `sec-error.capturestacktrace-setter`)

- **The reference**: [[ErrorCaptureStackTraceStrategy]] of the realm says whether *"stack"* is an accessor, and nothing says what it is.
- **Here** ([stack-trace-accessor](docs/spec-issues/stack-trace-accessor.md)): it is ~accessor~ with the profile `v8` and ~data-property~ with the others. V8's setter keeps the accessor and changes what the getter gives, both look at the objects that an object inherits from, too, and a Proxy is a *TypeError*.
- **Why**: V8 does so.
- **SpiderMonkey and JavaScriptCore** define a data property.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`, `captured_stacks`; `tests/profiles/captured-stacks.js`.

### JavaScriptCore defines a captured stack without asking the object (`sec-error.capturestacktrace`, step 6.a)

- **The reference**: DefinePropertyOrThrow throws where the object does not allow it.
- **Here** ([stack-trace-without-asking](docs/spec-issues/stack-trace-without-asking.md)): with the profile `javascriptcore` the property is there afterwards also in a frozen object, and a Proxy stays as it is.
- **Why**: JavaScriptCore does so.
- **V8 and SpiderMonkey** throw a *TypeError*.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`; `tests/profiles/captured-stacks.js`.

### Private elements on an object that is not extensible, by profile (`sec-privatefieldadd` and `sec-initializeinstanceelements` of Disallow Adding New Private Fields to Non-extensible Objects)

- **The reference**: a private field is not added to an object that is not extensible, nor are private methods and accessors: a *TypeError*.
- **Here** ([private-elements-of-a-fixed-object](docs/spec-issues/private-elements-of-a-fixed-object.md)): the profiles `v8` and `spidermonkey` add them, as ES2026 does. `javascriptcore` and `test262` follow the proposal.
- **Why**: each engine profile has what its engine ships turned on.
- **The engines**: JavaScriptCore alone has it.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`, `profiles_have_what_their_engines_ship`; `tests/profiles/private-elements-of-a-fixed-object.js`; test262: the tests with the feature `nonextensible-applies-to-private`.

### The assertion of that proposal stands in the steps of ES2026 (`sec-runtime-semantics-classdefinitionevaluation`)

- **The reference**: the proposal shows the whole clause, in the words of a later draft, where the two functions of an accessor are in [[Getter]] and [[Setter]] of a PrivateElement.
- **Here** ([class-definition-of-a-later-draft](docs/spec-issues/class-definition-of-a-later-draft.md)): the steps of ES2026 stay, with the one assertion that is new.
- **Why**: nothing else in ES2026 knows these two fields.
- **All three engines** run such classes, and no program can see an assertion.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`.

## Temporal

Each difference here is a correction in `spec-data/ecma262/temporal/corrections.txt`, with the name in brackets, of the proposal's text of Dec 21 2026, which all profiles but `strict-spec` have (spec 010 FR10). The words of this text are not in the repository (spec 003 FR14), so its sections are named by their ids and its steps by their numbers. A page in `docs/spec-issues/` has what they say in our words, a small program and what is known about it upstream. “All three engines” are V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main, which ran the page's program on Dec 29 2026.

### Numbers are converted where they meet others (ten steps of seven operations, which the page lists)

- **The reference**: these steps give a Number to what takes a mathematical value, compare a BigInt with an integer, or divide two BigInts to get a fraction. ECMA-262 has these conversions written out everywhere (§5.2.6).
- **Here** ([temporal-numbers](docs/spec-issues/temporal-numbers.md)): the conversion stands in each of them, and what was converted to an integer is not made a Number again.
- **Why**: read as they are, the steps have no value, and the quotient of BigInts is 0 for every instant between two others.
- **All three engines** print what the page's program prints with the conversions.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 30 2026.
- **Tests**: `corrections_have_a_page_and_fit`; test262: of the 9,236 runs of `built-ins/Temporal`, 2,746 do not pass without the correction and pass with it.

### A difference in days comes to an end (`sec-temporal-isodatesurpasses`, step 5)

- **The reference**: to find how many days are between two dates, a loop adds one after the other until ISODateSurpasses says that it is too many. That operation never says so when no months are to be added.
- **Here** ([temporal-days-without-months](docs/spec-issues/temporal-days-without-months.md)): it ends there only when no weeks and no days are to be added either.
- **Why**: read as written, every `until` and `since` in days or weeks never ends.
- **All three engines** give the days between the two dates.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 30 2026.
- **Tests**: `corrections_have_a_page_and_fit`; test262: of the 9,236 runs of `built-ins/Temporal`, 470 run out of steps without the correction and pass with it.

### A whole number of months has no week more (`sec-temporal-computenudgewindow`, step 7)

- **The reference**: when the unit that a duration is rounded to is zero, the rounding starts at the beginning of the whole duration, also when a larger unit is not zero.
- **Here** ([temporal-rounding-from-nothing](docs/spec-issues/temporal-rounding-from-nothing.md)): it does so only when all units are zero, and else at the end of the larger ones.
- **Why**: read as written, one month rounded up to weeks is a month and a week. TC39 agreed on this change in May 2026 (tc39/proposal-temporal#3316, #3319), and the text of Dec 21 2026 does not have it yet.
- **All three engines** give a month, and so does test262 ask for it.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 30 2026.
- **Tests**: `corrections_have_a_page_and_fit`; test262: of the 9,236 runs of `built-ins/Temporal`, 20 fail without the correction and pass with it.

### A time keeps the fields that `with` is not given (`sec-temporal.plaintime.prototype.with`, steps 5, 7, 9, 11, 13 and 15)

- **The reference**: `Temporal.PlainTime.prototype.with` asks of each field whether it is *undefined*, and takes that of the old time then. A field that is missing is ~unset~.
- **Here** ([temporal-unset-fields](docs/spec-issues/temporal-unset-fields.md)): it asks whether the field is ~unset~.
- **Why**: read as written, no field of the old time is ever taken, and the calculation stops at ~unset~.
- **All three engines** keep the fields that are not given.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 30 2026.
- **Tests**: `corrections_have_a_page_and_fit`; test262: of the 9,236 runs of `built-ins/Temporal`, 16 do not pass without the correction and pass with it.

### A duration that is too long for a date throws (`sec-temporal.duration.prototype.round`, step 28.d; `sec-temporal.duration.prototype.total`, step 13.d)

- **The reference**: a call that makes a Record of the days of a duration has `!` in front, which says that it does not throw. For a negative duration of almost 2<sup>53</sup> seconds it does: the days are rounded down, and are one too many then.
- **Here** ([temporal-long-durations](docs/spec-issues/temporal-long-durations.md)): the call has `?`, so the *RangeError* reaches the program.
- **Why**: an assertion that is false stops a run (spec 010 FR6).
- **All three engines** throw a *RangeError*, and test262 asks for it.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 30 2026.
- **Tests**: `corrections_have_a_page_and_fit`; test262: of the 9,236 runs of `built-ins/Temporal`, 4 stop without the correction and pass with it.

### A time behind the start of the next day is rounded as the end of its own (`sec-temporal.zoneddatetime.prototype.round`, step 19.f)

- **The reference**: a point in time is asserted to be before the start of the next day. Where clocks go back over midnight that day starts twice, and between the two starts it can be the day before once more.
- **Here** ([temporal-midnight-twice](docs/spec-issues/temporal-midnight-twice.md)): such a point in time counts as the last nanosecond before that start.
- **Why**: an assertion that is false stops a run (spec 010 FR6).
- **All three engines** do so: Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run. TC39 has accepted the same change of the text, and test262 asks for it.
- **Approval**: vjeux's rule of Dec 28 2026 (what is live), as for `temporal-long-durations`; the coordinator's decision that it covers this case, Dec 31 2026.
- **Tests**: `corrections_have_a_page_and_fit`; test262: `intl402/Temporal/ZonedDateTime/prototype/round/same-date-starts-twice.js`, 2 runs, which stop without it and pass with it.

### Dates and times behind the last point in time throw (`sec-temporal-addzoneddatetime`, step 6; `sec-temporal-disambiguatepossibleepochnanoseconds`, step 6; `sec-temporal-getstartofday`, step 5)

- **The reference**: a call that looks for the point in time of a date and a time in a time zone has `!` in front, which says that it does not throw. Dates and times reach a day further than points in time, so for a date in that day it does. The same is said of the times around one that clocks leave out, also for the years behind the last point in time. The first time of a day whose midnight they leave out is taken there without a look at the range.
- **Here** ([temporal-end-of-time](docs/spec-issues/temporal-end-of-time.md)): the calls have `?`, and the first time of a day is asked for as midnight itself is, so a *RangeError* reaches the program.
- **Why**: an assertion that is false stops a run (spec 010 FR6).
- **All three engines** throw a *RangeError*: Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run.
- **Approval**: vjeux's rule of Dec 28 2026 (what is live), as for `temporal-long-durations`; the coordinator's decision that it covers this case, Dec 30 2026, which was about the first of the three places.
- **Tests**: `corrections_have_a_page_and_fit`; `a_day_at_the_end_of_time`; `tests/profiles/time-zone-gap-out-of-range.js`; test262: 16 runs of eight tests stop without the second one and pass with it; and 17,745 operations at both ends of time in all three engines and here, of which 13,485 come to an end here within twelve million steps: none gives an answer that no engine gives.

### A difference goes on where its days are out of order (`sec-temporal-differencezoneddatetime`, step 12; `sec-temporal-combinedateandtimeduration`, step 3; `sec-temporal-nudgetocalendarunit`, steps 5.a.ii, 6.a.ii, 13, 17, 20 and 21.a; `sec-applyunsignedroundingmode`, step 2; `sec-temporal-nudgetozonedtime`, step 8; `sec-temporal-differencetemporalzoneddatetime`, step 10)

- **The reference**: a later date is taken for a later instant. The steps assert that one of three dates does for the days between two points in time, that these days and the time that is left have the same sign, that a point in time is between the two dates that it is rounded to, that these are not the same instant, and that a day goes the way it is counted. A call has `!` in front that throws where the signs differ. None of this holds where clocks went back by a day or left one out.
- **Here** ([temporal-days-out-of-order](docs/spec-issues/temporal-days-out-of-order.md)): with the profiles `v8`, `spidermonkey` and `javascriptcore` the steps go on. A point in time behind the second date is rounded to that date, unless the engine throws before, and different signs in a result are a *RangeError*. With `test262` and `strict-spec` a run stops at the assertion, by its name.
- **Why**: no engine stops there, and the profile of an engine does what the engine does.
- **All three engines** do so: Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run. What each does besides is in the next three entries.
- **Approval**: vjeux's rule of Dec 28 2026 (an engine's profile does what its live engine does, checked by running it); the coordinator's decision about these assertions, Dec 31 2026.
- **Tests**: `corrections_have_a_page_and_fit`; `profiles_list_corrections_that_ask`; `tests/profiles/time-zone-day-that-comes-twice.js`, `time-zone-window-of-a-day.js`, `time-zone-totals-of-a-day-that-comes-twice.js` and `time-zone-hours-of-a-day-left-out.js`; `cargo xtask differential zones`.

### V8 throws where the days between two times are out of order (`sec-temporal-differencezoneddatetime`, step 15; `sec-temporal-nudgetocalendarunit`, steps 5.a.iii, 6.a.iii and 12)

- **The reference**: the same assertions.
- **Here** ([temporal-days-in-v8](docs/spec-issues/temporal-days-in-v8.md)): with the profile `v8`, days and a time with different signs are a *RangeError* before anything is rounded, and a point in time that is not between its two dates, or two dates at the same instant, are an *Error*.
- **Why**: V8 does so.
- **V8** does so, and the other two do not.
- **Approval**: as for `temporal-days-out-of-order`.
- **Tests**: as for `temporal-days-out-of-order`.

### SpiderMonkey takes the next two dates for days and weeks as well (`sec-temporal-differencezoneddatetime`, step 13; `sec-temporal-computenudgewindow`, steps 3.f, 3.g, 4.c and 4.d; `sec-temporal-nudgetocalendarunit`, steps 14 and 15)

- **The reference**: where a point in time is not between its two dates, the next two are taken for months and years only.
- **Here** ([temporal-days-in-spidermonkey](docs/spec-issues/temporal-days-in-spidermonkey.md)): with the profile `spidermonkey` they are taken for days and weeks, too. Two dates at the same instant count as the second one, with a total of 0, and it is a *RangeError* where none of three dates does for the days between two points in time.
- **Why**: SpiderMonkey does so.
- **SpiderMonkey** does so, and the other two do not.
- **Approval**: as for `temporal-days-out-of-order`.
- **Tests**: as for `temporal-days-out-of-order`.

### JavaScriptCore finds a total in its own way (`sec-temporal-nudgetocalendarunit`, step 4; `sec-temporal-totalrelativeduration`, step 1.a)

- **The reference**: a total comes out of the same operation as a rounded difference.
- **Here** ([temporal-days-in-javascriptcore](docs/spec-issues/temporal-days-in-javascriptcore.md)): with the profile `javascriptcore`, a total from a time with a time zone is found by two operations that the text does not have. They give the same number wherever the assertions hold, and another one where the days go in another direction than the instants. Two dates at the same instant are a *RangeError*.
- **Why**: JavaScriptCore does so.
- **JavaScriptCore** does so, and the other two do not.
- **Approval**: as for `temporal-days-out-of-order`.
- **Tests**: as for `temporal-days-out-of-order`.

### A number is read from its own part of a string (`sec-temporal-parsetemporaldurationstring`, steps 12.c and 14.c; `sec-temporal-parseisodatetime`, step 7)

- **The reference**: the fraction of the hours of a duration is whatever fraction stands somewhere in the part with the hours, which has the minutes and the seconds in it; and the minutes, the seconds and their fraction of a time are the first in the whole string, where the offset from UTC has some, too.
- **Here** ([temporal-parts-of-a-string](docs/spec-issues/temporal-parts-of-a-string.md)): the fraction is that of the part itself, and the time is read from what the grammar calls the time.
- **Why**: read as written, `PT1H2.25M` stops at an assertion, and `2020-01-01T12+05:30` is half past twelve.
- **All three engines** read each number from its own part.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 30 2026.
- **Tests**: `corrections_have_a_page_and_fit`; test262: of the 9,236 runs of `built-ins/Temporal`, 56 do not pass without the correction and pass with it.

### An hour alone is a time in one way (`sec-temporal-iso8601grammar`, the production of `TimeSpec`)

- **The reference**: a time is written with colons or without, and the grammar has both. A time that is only an hour is both at once, so that it has two trees.
- **Here** ([temporal-hour-alone](docs/spec-issues/temporal-hour-alone.md)): it is the one with colons.
- **Why**: the operation that parses a string gives one tree (ECMA-262 §11.1.6), and nobody can see which: both have the same hour.
- **All three engines** take such a time.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 30 2026.
- **Tests**: `corrections_have_a_page_and_fit`; test262: of the 9,236 runs of `built-ins/Temporal`, 1,904 cannot be run without the correction, since our parser refuses a text with two trees, and pass with it.

### The space in front of a time is U+0020 (`sec-temporal-iso8601grammar`, the production of `DateTimeSeparator`)

- **The reference**: the production has the abbreviation `<SP>`, which neither ECMA-262 nor the proposal defines.
- **Here** ([temporal-space](docs/spec-issues/temporal-space.md)): it is the character U+0020.
- **Why**: an earlier edition of ECMA-262 had the abbreviation for that character.
- **All three engines** take a space there, and refuse a tab and a no-break space.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 30 2026.
- **Tests**: `corrections_have_a_page_and_fit`; test262: the tests of `built-ins/Temporal` with a space in the place of the `T`. Without the correction nothing is generated.

### The larger of two units is one of the two (`sec-temporal-largeroftwotemporalunits`, step 1)

- **The reference**: the operation returns the first unit in a table that is one of its arguments, and has no step for when neither is there.
- **Here** ([temporal-larger-unit](docs/spec-issues/temporal-larger-unit.md)): an assertion stands after the loop: this is never reached.
- **Why**: every algorithm that returns something has to do so wherever its steps end (spec 010 FR3). Its arguments are always units of the table, so no program can see the difference.
- **All three engines** have the units in this order.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 30 2026. It is of the kind that he approved himself that day: "AsyncBlockStart accepts `empty`" above, where no program can see the difference either.
- **Tests**: `corrections_have_a_page_and_fit`; test262: no run of `built-ins/Temporal` stops at the assertion. Without the correction nothing is generated.

## Intl era and monthCode

The proposal of Mar 18 2026 with the steps of the calendars that Temporal leaves open, which the same profiles have as Temporal (spec 010 FR10). Its corrections are in `spec-data/ecma262/era-monthcode/corrections.txt`, and its words are not in the repository either.

### Three steps that can't run as they are written (`sec-temporal-yearcontainsmonthcode`, step 2; `sec-temporal-monthcodetoordinal`, steps 5 and 9; `sup-temporal-nonisocalendardatetoiso`, step 6)

- **The reference**: one asks for a field that Temporal calls by another name, one takes a row of a table that nine of fifteen calendars don't have, and one asks for the days of a month that the year doesn't have, though the steps before it have chosen another one.
- **Here** ([era-monthcode-steps](docs/spec-issues/era-monthcode-steps.md)): the name that Temporal has; the number in the month code for a calendar without a row; and the days of the month that was chosen. The loop of the second operation ends in an assertion, since the text says that it comes to a result.
- **Why**: read as written, a run stops there (spec 010 FR6).
- **All three engines** give a date for each program of the page.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 30 2026.
- **Tests**: `corrections_have_a_page_and_fit`; `Run.OtherCalendarsTest.clamped_dates`; test262: `intl402/Temporal`.

## ECMA-402

Each difference here is a correction in `spec-data/ecma402/13/corrections.txt`, with the name in brackets, of the 13th edition, which every profile with this text has (spec 017 FR1). The words of this text are not in the repository (spec 003 FR14), so its steps are named by their numbers. A page in `docs/spec-issues/` has what they say in our words, a small program and what is known about it upstream. “All three engines” are V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main, which ran the page's programs on Dec 30 2026.

### Slips in the steps (twenty-four steps of fourteen operations and functions, which the page lists)

- **The reference**: these steps give a String where a List is needed, a mathematical value where a Number is and the other way round, name an object or a value that is not there, ask a String whether it is *true*, or look into a variable that a closure cannot have set.
- **Here** ([intl-slips](docs/spec-issues/intl-slips.md)): each does what another place of the same text says is meant. The page has both places for each.
- **Why**: read as they are, the steps have no value, fail an assertion, or lose what a program asked for.
- **All three engines** print what the page's programs print with the corrections.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 30 2026, for the twenty-one steps that the page had then, and Dec 31 2026 for the other three.
- **Tests**: `corrections_have_a_page_and_fit`.

### A time that is past is written without a minus sign (§18.5.2, step 11)

- **The reference**: the number of a relative time is formatted with its sign, and put into the pattern for what is past.
- **Here** ([intl-relative-time-sign](docs/spec-issues/intl-relative-time-sign.md)): its absolute value is formatted.
- **Why**: the pattern says already that it is past: read as written, three hours ago would be `-3 hours ago`.
- **All three engines** print `3 hours ago`, and test262 asks for it.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 30 2026.
- **Tests**: `corrections_have_a_page_and_fit`.

### A leap month has its mark as a number, too (§11.5.5, step 15.6.11)

- **The reference**: a month as a number is that number and nothing else.
- **Here** ([intl-leap-month-as-a-number](docs/spec-issues/intl-leap-month-as-a-number.md)): the implementation is asked for the string of a leap month.
- **Why**: a leap month has the number of the month before it, so two months of one year would be written the same. The locales have a mark for it.
- **All three engines** write it: `闰2` in Chinese, `2bis` in English.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 30 2026.
- **Tests**: `corrections_have_a_page_and_fit`.

### The first year of an era is a word in Japanese (§11.5.5, step 15.6.8; step 16.6.8 in Temporal's chapter)

- **The reference**: a year as a number is written by a NumberFormat with the numbering system of the formatter: `令和1年`.
- **Here** ([intl-numerals-of-a-pattern](docs/spec-issues/intl-numerals-of-a-pattern.md)): in Japanese, in the Japanese calendar, a year of an era that has `年` right behind it is `元` when it is 1, and any other one has ASCII digits. So it is with styles, in single fields and in ranges, and the part `year` has the value `元`. A year without the word beside it stays a number, `R1/6/1`, and so does one of a Gregorian era.
- **Why**: people write it so. For the styles the locale data ask for it by the numbering system `jpanyear` (UTS #35 Part 4, `#Date_Format_Patterns`), and ECMA-402 doesn't say how the two go together. For single fields and ranges the locale data ask for nothing, and the library of all three engines does it there, too.
- **All three engines** write `令和元年6月1日`. No test of test262 has an era of this calendar in Japanese letters.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Jan 1 2027.
- **Tests**: `corrections_have_a_page_and_fit`, `whichPatternsHaveThem`, `numbersBySystems`; `tests/profiles/first-year-of-a-japanese-era.js`.

### A year before the first one of an era goes on below 1 (§11.5.5, steps 15.6.4, 15.6.9 and 15.8.2)

- **The reference**: a year that is 0 or less is subtracted from 1, in every calendar, so the year before the first one is 1 again. A year of two digits has the last two of its text, so a negative one loses its sign.
- **Here** ([intl-years-before-an-era](docs/spec-issues/intl-years-before-an-era.md)): that is done for an era that counts backwards, as that before Christ does: one that has an end and no start in Unicode's locale data. The years before any other first era are 0, −1, −2, and with two digits `-01`. The year of ISO 8601 beside the name of a year in a cycle can have two digits, too, as the locale data have it for numbers alone.
- **Why**: two years would get the same text, `1 AP` for the first one of the Persian calendar and for the one before it.
- **All three engines** do so: `0 AP` in the year 621, `-621 AP` in the year 0, and the same for the Indian and the Buddhist calendar.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 31 2026: V8 14.6, SpiderMonkey 162.0.2 and JavaScriptCore 331672 write the same for 28 years in these three calendars. The two digits are of the same kind, seen for nine years in eight calendars and ten languages: vjeux's rule above.
- **Tests**: `tests/profiles/years-before-an-era.js`.

### The separator between a second and its fraction is that of the numbering system (§11.5.5, step 15.3.5)

- **The reference**: what stands before the fraction is a literal of the pattern.
- **Here** ([intl-decimal-of-seconds](docs/spec-issues/intl-decimal-of-seconds.md)): behind a second, it is the decimal separator that belongs to the digits.
- **Why**: a pattern is one for a locale, and a program can choose the numbering system. UTS #35 has no such patterns, and says to take the decimal separator.
- **All three engines** do so: `5.25` with Latin digits and `۵٫۲۵` with those of Persian, for the same locale. Where no second is before the fraction, the literal stays: `Thu, 25`.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 30 2026.
- **Tests**: `corrections_have_a_page_and_fit`.

### Two times with the same digits are a range all the same (§11.5.9, step 15.4.4)

- **The reference**: fractions of a second are compared by as many digits as the format shows, so 110 and 140 milliseconds are one time with one digit.
- **Here** ([intl-range-of-equal-digits](docs/spec-issues/intl-range-of-equal-digits.md)): all three digits are compared.
- **Why**: no engine does it as the text says.
- **All three engines** write `0.1 – 0.1`, and a range for each of 3,793 other pairs with the same digits. test262 has no such pair.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 30 2026.
- **Tests**: `corrections_have_a_page_and_fit`.

### What both dates of a range share is written with the last one, where it stands behind it (§11.5.9, step 19.3; Temporal's `sec-partitiondatetimerangepattern`, step 20.3)

- **The reference**: a part that is of both dates is written with the first one.
- **Here** ([intl-shared-parts-of-the-end](docs/spec-issues/intl-shared-parts-of-the-end.md)): with the last one, where the part belongs to the pattern of the last one. It is called `shared` all the same.
- **Why**: the pattern of the locale data has it behind the last date, for that one. `1–10 de la madrugada` would say that ten o'clock is at night.
- **All three engines** write `1–10 de la mañana` for one o'clock to ten in Spanish, and have `shared` for the last words.
- **Approval**: vjeux, Jan 1 2027, 23:24 Paris: where all browsers agree against a standard, they are followed.
- **Tests**: `corrections_have_a_page_and_fit`, `Intl.IntervalsTest.partsForEcma`.

### The width of an hour is that of its cycle (§11.1.2, step 32; §11.5.1, step 4; Temporal's `sec-createdatetimeformat`, step 43.e)

- **The reference**: a format of a locale has one width for the hour, whether it is one of twelve or of twenty-four.
- **Here** ([intl-hour-of-a-cycle](docs/spec-issues/intl-hour-of-a-cycle.md)): a format can have another one for twelve hours, which then takes its place. One that is put together from a date and a time has such a one, too. With Temporal's chapter it takes that place before the formats for Temporal's objects are made from it.
- **Why**: the locales write them so: one o'clock is `1:00 AM` and `01:00` in English.
- **All three engines** do so in each of the 56 languages where the locale data have two widths, of the 245 that all three have. They were run on Dec 31 2026 with `timeStyle`, alone and with `dateStyle`, for `h12` and `h23`. In the other 189 the correction changes nothing: 20 have one digit for both and 169 two, by the text and here. In 164 of these 169, French and German among them, SpiderMonkey writes one digit for twelve hours, which is its row in [disagreements.md](docs/disagreements.md); V8 and JavaScriptCore write what the text says.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 30 2026, for step 32 of §11.1.2, and Dec 31 2026 for the other two steps, for what all three engines do; the others go by profile.
- **Tests**: `corrections_have_a_page_and_fit`; `tests/profiles/twelve-hours-of-a-style.js`; test262: `intl402/DateTimeFormat`.

### The native digits of a locale, by profile (§15.5, NumberingSystemsOfLocale, step 3.d)

- **The reference**: `getNumberingSystems()` gives the one numbering system that a locale has by default.
- **Here** ([intl-native-numbering-systems](docs/spec-issues/intl-native-numbering-systems.md)): with the profile `test262` the system with the native digits of the locale stands behind it, where that is another: `latn` and `arab` for `ar`. The other profiles follow the text.
- **Why**: that profile does what test262 asserts.
- **All three engines** do as the text says.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Jan 1 2027.
- **Tests**: `corrections_have_a_page_and_fit`, `corrections_are_those_of_the_profiles`, `nativeDigits`; `tests/profiles/native-numbering-systems.js`; test262: the 2 runs of `intl402/Locale/prototype/getNumberingSystems/selected-outputs.js` fail without the correction and pass with it.

### The locale of an object inside of another one, by profile (§18.1.1, step 17; §13.5.14, step 6)

- **The reference**: an Intl.RelativeTimeFormat makes an Intl.PluralRules for its locale, and an Intl.DurationFormat an Intl.ListFormat, each of which looks for it among the locales of its own service.
- **Here** ([intl-locale-of-an-inner-object](docs/spec-issues/intl-locale-of-an-inner-object.md)): with the profile `v8` the inner object has the locale of the outer one, whatever its service has. The other profiles follow the text.
- **Why**: each engine profile does what its engine does. V8's services have locales of their own (`locales-of-each-service` in [disagreements.md](docs/disagreements.md)), and by the text a duration in Low German would be a list in English.
- **The engines**: V8 does so. In SpiderMonkey and JavaScriptCore these services have the same locales, so nothing tells the two ways apart.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`, `corrections_are_those_of_the_profiles`; `tests/profiles/locale-of-an-inner-object.js`.

### What ICU makes of a language tag, by profile (§6.2.2, §9.2.1, §12.5.1, §15.1.1, §15.3)

- **The reference**: a tag has the canonical form of UTS #35, by the aliases of the locale data, and an Intl.Locale keeps it.
- **Here** ([intl-identifiers-of-icu](docs/spec-issues/intl-identifiers-of-icu.md)): with the profiles `v8` and `javascriptcore` an Intl.Locale keeps the identifier that ICU makes of a tag, and a tag is written from that one. `javascriptcore` replaces only the old codes of ICU's own tables, so `sh`, `tl` and `en-SU` stay, and `new Intl.Locale("iw").language` is `iw`. `v8` goes by the aliases, too, and has `en-US-u-va-posix` for `en-US-posix`. `spidermonkey` and `test262` follow the text.
- **Why**: each engine profile does what its engine does.
- **The engines**: V8 and JavaScriptCore have both steps from ICU, and SpiderMonkey has tables of its own, made from the locale data.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`, `corrections_are_those_of_the_profiles`, `tables_of_old_codes_are_read`; `lean/Intl/CodesTest.lean`; `tests/profiles/old-codes-of-icu.js`, `tests/profiles/names-of-old-languages.js`, `tests/profiles/old-variants-of-languages.js`.

### `variants` of an Intl.Locale, by profile (§15.1.2, step 8; §15.3.23)

- **The reference**: an Intl.Locale has an accessor and an option of this name.
- **Here** ([no-variants-of-a-locale](docs/spec-issues/no-variants-of-a-locale.md)): the profile `v8` has neither. The other profiles have both.
- **Why**: each engine profile has what its engine ships turned on.
- **The engines**: V8 14.6 has neither; SpiderMonkey and JavaScriptCore have both.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`, `corrections_are_those_of_the_profiles`; `tests/profiles/variants-of-a-locale.js`.

### The direction of a locale, by profile (§15.5.16)

- **The reference**: it is that of the locale's script, or of the likely one, and *undefined* where that is not known.
- **Here** ([intl-direction-by-icu](docs/spec-issues/intl-direction-by-icu.md)): with the profile `v8` it is left to right where it is not known, and with `javascriptcore` it is that of the layout in the data that ICU opens for the locale, and left to right where there is none: so for Dhivehi. `spidermonkey` and `test262` follow the text.
- **Why**: each engine profile does what its engine does.
- **The engines**: V8 and JavaScriptCore have it from two functions of ICU, and SpiderMonkey follows the text.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`, `corrections_are_those_of_the_profiles`, `directionOfLayouts`; `tests/profiles/direction-of-a-locale.js`.

### The calendars `islamic` and `islamic-rgsa`, in V8 (§8.3.2, §11.1.2 as "Intl era and monthCode" has it, and Temporal's operations for dates)

- **The reference**: a formatter takes `islamic-tbla` for `islamic`, the list of calendars has neither of the two, and a date of Temporal must have the calendar of its formatter, or that of ISO 8601.
- **Here** ([intl-hijri-by-moon](docs/spec-issues/intl-hijri-by-moon.md)): with the profile `v8` a formatter keeps both, the list has them, and one of `islamic` takes dates of `islamic-civil`, `islamic-tbla` and `islamic-umalqura`. Their months begin on the day behind a new moon, as ICU finds it. The other profiles follow the text.
- **Why**: each engine profile does what its engine does.
- **The engines**: V8 has both from ICU; SpiderMonkey and JavaScriptCore follow the text.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`, `corrections_are_those_of_the_profiles`, `daysOfIslamic`; `tests/profiles/islamic-calendar-of-a-formatter.js`.

### The time zone of a formatter, by profile (§11.1.2, §6.5.2, with Temporal)

- **The reference**: with Temporal a formatter keeps the name of a time zone that it was given, in the letters of the time zone database. `Intl.supportedValuesOf("timeZone")` has the primary names of all zones.
- **Here** ([intl-zone-of-a-formatter](docs/spec-issues/intl-zone-of-a-formatter.md), [intl-zones-in-regions](docs/spec-issues/intl-zones-in-regions.md)): with the profile `spidermonkey` it has the primary name of the zone, and with `v8` the name that ICU has for it, for which it also knows ICU's own names; the list of `v8` has ICU's names of the zones in countries. `javascriptcore` and `test262` follow the text.
- **Why**: each engine profile does what its engine does.
- **The engines**: for `Asia/Kolkata` and `EST5EDT`, V8 (Node 26.15.1) gives `Asia/Calcutta` and `EST5EDT`, SpiderMonkey 162.0.2 `Asia/Kolkata` and `America/New_York`, and JavaScriptCore 331672@main the two as they are. Of the 639 names that the database and ICU have together, each as it is and in small letters, no engine has another answer than its profile.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`, `corrections_are_those_of_the_profiles`, `zonesOfFormatters`, `zonesOfLists`; `tests/profiles/names-of-a-time-zone.js`, `tests/profiles/zones-in-regions.js`.

### Codes inside the name of a language, in V8 (§12.3.3)

- **The reference**: a language with a part that has no name has no name itself, and the fallback `code` gives its whole code.
- **Here** ([intl-names-with-codes](docs/spec-issues/intl-names-with-codes.md)): with the profile `v8` the code of such a part stands in the place of its name: `English (AA)`. The other profiles follow the text.
- **Why**: each engine profile does what its engine does.
- **The engines**: V8 has it so from ICU; SpiderMonkey and JavaScriptCore follow the text.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_have_a_page_and_fit`, `corrections_are_those_of_the_profiles`, `codesAndVariants`; `tests/profiles/names-with-codes-inside.js`.

### The exponent of a number has the digits of its numbering system (§16.5.5)

- **The reference**: the digits of a number are those of the numbering system, and the exponent behind them has those of ASCII.
- **Here** ([intl-digits-of-an-exponent](docs/spec-issues/intl-digits-of-an-exponent.md)): the exponent has the digits of the numbering system, too, and a mark of direction around its minus sign is a literal of its own.
- **Why**: read as written, 12345 would be `١٫٢٣٥أس4` in Egypt.
- **All three engines** do so.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 31 2026.
- **Tests**: `corrections_have_a_page_and_fit`; `tests/profiles/digits-of-an-exponent.js`.

### Each number has the pattern that its locale has for it (§16.5.4, §16.5.5, §16.5.11, §16.5.12, §16.5.19 to §16.5.21)

- **The reference**: a formatter has one pattern for its numbers, by their sign, and each word in it is asked for by itself.
- **Here** ([intl-pattern-of-a-number](docs/spec-issues/intl-pattern-of-a-number.md)): the implementation has the pattern of each number, by its digits, its plural category and the power of ten beside it, and says which words stand in it; so also for a number that is only near and for a range. The digits are those of the steps. A word that says all without a digit has no minus sign either, though §16.2.3 wants one in each pattern for negative numbers: minus two days are the same word as two in Hebrew.
- **Why**: the locales have such patterns. Two days are one word without a digit in Hebrew.
- **All three engines** write what the locale data have for each number.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 31 2026.
- **Tests**: `corrections_have_a_page_and_fit`; `Intl.Numbers.partsBy_keeps_digits`; `tests/profiles/pattern-of-a-number.js`; test262: `intl402/NumberFormat`.

### Both ends of a range are one number when the numbers are (§16.5.19, step 4; §17.5.4, step 4)

- **The reference**: they are one when their texts are, and the plural category of the range is then that of the number.
- **Here** ([intl-range-of-one-number](docs/spec-issues/intl-range-of-one-number.md)): they are one when their patterns, digits, powers of ten and signs are, or when both are zero. The category is that of the pair of categories.
- **Why**: without signs, three below and three above zero have one text.
- **All three engines** do so.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 31 2026.
- **Tests**: `corrections_have_a_page_and_fit`; `tests/profiles/range-of-one-number.js`; test262: `intl402/PluralRules/prototype/selectRange`.

### Two ranges can have one text (§16.5.21)

- **The reference**: what an implementation leaves out of a range never gives two ranges one text that would have two with nothing left out.
- **Here** ([intl-ambiguous-ranges](docs/spec-issues/intl-ambiguous-ranges.md)): the word for a power of ten is left out where both numbers have it, and a small number has none. `formatRange(1, 2000)` and `formatRange(1000, 2000)` are both `1–2 thousand` in English compact words, and `1–2 Mio.` is two ranges in German.
- **Why**: every engine writes them so.
- **All three engines** were run on Dec 31 2026: Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672@main. The inputs were all pairs of -2, -1, 0, 1, 2, 3, 1000, 1500, 2000, 1000000 and 2000000 in `en`, `de`, `fr` and `ja` with twelve kinds of formatters, 5,808 ranges. In each engine 18 have the text of another one, and the texts of all 5,808 are the same in the three and here.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 31 2026, by the run above.
- **Tests**: `tests/profiles/ranges-with-one-text.js`.

### What no locale's data are like (§11.2.3, §11.2.3.1, §16.2.3)

- **The reference**: a pattern for what is negative has a minus sign, one for twelve hours a word for the half of the day, and every locale has formats with a period of the day for all hours, and with a date without an era for all calendars.
- **Here** ([intl-data-of-a-locale](docs/spec-issues/intl-data-of-a-locale.md)): amounts of money in brackets have no sign, some locales write twelve hours without such a word, a period of the day goes with hours up to 12 alone, and in most calendars a year has its era.
- **Why**: the locale data of Unicode are so, and all engines have them.
- **All three engines** print what the page's program prints here.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 31 2026.
- **Tests**: `other_formats_are_refused`, `other_number_patterns_are_refused`; the suite `locales`.

### The elements of a typed array get the locales, too (§20.5.1)

- **The reference**: `toLocaleString` of an array hands the locales and the options on to each element. Nothing is said of typed arrays, whose method is the one of ECMA-262, without them; a note there says otherwise.
- **Here** ([intl-elements-of-typed-arrays](docs/spec-issues/intl-elements-of-typed-arrays.md)): the method of typed arrays does the same as that of arrays.
- **Why**: read as written, a program would ask for Thai digits and get others.
- **All three engines** do so, and test262 asks for it.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 31 2026.
- **Tests**: `corrections_have_a_page_and_fit`; test262: `intl402/TypedArray/prototype/toLocaleString/calls-toLocaleString-number-elements.js` fails without the correction and passes with it.

### Punctuation is ignored after the letters are found (§10.3.3.2)

- **The reference**: with `ignorePunctuation`, two strings that differ in their punctuation alone are equal.
- **Here** ([intl-punctuation-inside-a-letter](docs/spec-issues/intl-punctuation-inside-a-letter.md)): punctuation still parts the characters of one letter: `c-h` and `ch` are not equal in Czech, and neither are a letter with its accent and the two with a hyphen between them.
- **Why**: by UTS #10 (§4) a collation finds the letters first, and then ignores what is variable. All engines have that from ICU.
- **All three engines** do so: `new Intl.Collator("cs", { ignorePunctuation: true }).compare("c-h", "ch")` is `-1` in Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672@main, and by the text it is 0.
- **Approval**: vjeux's rule above, Dec 28 2026. Coordinator's decision that it covers this case: Jan 1 2027.
- **Tests**: `tests/profiles/punctuation-inside-a-letter.js`; `Intl.LawfulCollator.ignores_punctuation` says what is asked where nothing is parted.

## Unicode's locale data as every engine reads them

UTS #35 says how a value is found in the locale data. ICU finds some by other rules, and all three engines have ICU: V8 (Node 26.15.1) with 78.3, JavaScriptCore 331672@main with 78.2 and SpiderMonkey 162.0.2. Nothing of test262 says otherwise. "By the text" always means by the text with the data that the engine has: where two have CLDR 48.2 and one has 48.1, an engine contradicts the text only if the text gives something else from its own data. Here the rules of UTS #35 are what `Intl.Locales` has by itself, and every profile sets `asIcu` (`Run.implementation`), with which these are as in ICU:

| Where | UTS #35 | ICU, and here in every profile |
|---|---|---|
| Part 3, `#Lateral_Inheritance`, the narrow symbol of a currency | A locale that has the ordinary symbol alone has that one for the narrow one | The parents of the locale are asked for a narrow one first |
| Part 3, `#Currencies`, the spaces between a symbol and what is next to it | Patterns of a second kind, for a currency next to a letter | The rules of `currencySpacing` alone |
| Part 3, `#Compact_Number_Formats`, for a numbering system without patterns of its own | Those of the default numbering system | Those for Latin digits |
| Part 3, `#Currencies`, the pattern for an amount with the name of its currency | That of the numbering system in use | That of the locale's own one, and that of `root` where it has none |
| Part 3, `#heading-330`, steps 4, 8 and 9, the name of a currency and its pattern | They are looked for in every parent but `root`, before the form that no number is said of is taken | `root` is a parent as any other one |
| Part 3, `#Compact_Number_Formats`, a percentage, and an amount in the long form | No locale has compact patterns for them, and what is missing stands for `0`, which is the ordinary form: `1,234%`, `$123,456` | A percentage has the patterns for numbers, and an amount the short ones in each length: `1K%`, `$123K` |
| Part 3, `#Explicit_Plus`, a plus sign for an amount whose pattern for negative ones has brackets | The positive pattern stays as it is | The sign stands in front of it: `+$5.00` |
| Part 3, `#Approximate_Number_Formatting`, the same pattern | It has no place for the sign of an approximate number | The sign stands in front of it: `~$5.00` |
| Part 3, `#Collapsing_Number_Ranges`, what both numbers of a range have | Each token by itself, from the two ends: a sign, a currency or a unit of more than one character is there once, and a compact form twice: `3 million – 5 million`, `2M – 5M EUR` | The sign, the currency's symbol and the compact form are one thing, which is there once where it is the same for both: `3–5 million` |
| Part 3, `#Range_Pattern_Processing`, the space beside the sign of a range | U+00A0, where one of the two characters beside the sign is no digit and the pattern has no white space | U+0020, where anything but digits is left of one of the numbers, and at each side of the sign that has no white space: `-5 – 3`, where the text has `-5–3` |
| Part 3, `#Special_Values`, what is no number | Nothing stands around it: `NaN` | It has the prefix and the suffix of its pattern, which is also what ECMA-402 §16.5.4 says: `NaN%` |
| Part 3, `#Plural_Ranges`, a pair of categories that the data do not have | The category of the end | `other` |
| Part 3, `#Language_Plural_Rules` | The rules are asked from `zero` to `many`, and look at all digits of a number | In the order of the alphabet, which matters for a negative power of ten; and at the last 18 digits of a whole number, and at those behind the point until they are more than 10¹⁸ as a number, both as the nearest Number: 10¹⁸ + 1 is `one` in French, and 123456789012345671 `few` in Russian |
| Part 2, `#Unit_Elements`, a unit beside a compact form | Nothing | Its category is that of the whole number, and per cent is a unit there |
| Part 3, `#Number_Format_Patterns`, an amount that shows no sign | The pattern for accounts, where that is asked for | The standard one |
| Part 1, `#RG_KEY_VALUE`, `#SUBDIVISION_CODE`, a value of `rg` or `sd` that is no subdivision for that key | Nothing | The region of its first two letters, if there is one |
| Part 2, `#ListPatterns`, the last two of a list in Spanish and Hebrew | "o" is "u" before each number that begins with eleven; a hyphen stands before all but Hebrew letters | Before 11 alone or with a space behind it; and none before any character of the Hebrew script |
| Part 4, `#Time_Zone_Goals`, the name of a time zone | A form without a name has another form's; behind the name of a metazone, generic or specific, stands a place, wherever the zone is not the preferred one of the locale's country; countries have their short names | The standard name stands for the generic one where a zone has no daylight saving time, also when the generic one is there; a place stands behind the generic name alone, and only where the clocks show something else than those of the preferred zone; countries have their full names |
| Part 4, `#Time_Zone_Goals`, type fallback, whether a zone has one time all the year | Its offset and that of its daylight saving time are the same for 184 days before and behind | It has no daylight saving time at the last change before and at the next one behind, when these are less than 184 days away |
| Part 4, `#Metazone_Names`, when a zone has the names of its group | From the beginning, or for ever, where the data have no `from` or no `to` | From January 1, 1970 until the last minute of the year 9999: New York has no Eastern Standard Time in 1969 |
| Part 4, `#Metazone_Names`, which time of a zone is the standard one | The data say it for Ireland, Namibia and Vancouver, and for all others it is that of the time zone database | The one in ICU's own data of time zones, where no time is behind it: Ireland was an hour ahead from 1968 to 1971 as its standard time, so it has no Irish Standard Time then |
| Part 4, `#Date_Format_Patterns`, the narrow space in a time | It is written as the data have it, U+202F | An ordinary space |
| Part 2, `#locale_display_name_algorithm`, the name of a language with its script and its region | The longest part of the identifier that has a name gives it: "Traditional Chinese (Hong Kong SAR China)", and "Unknown language" for `und` | Only a name with one of the two is looked for, and where both are there the language's own: "Chinese (Traditional, Hong Kong SAR China)"; `und` has the name that the locale has for `root`, which Kaingang and Nheengatu alone have, and else none |
| Part 2, `#locale_display_name_algorithm`, a language with more than one variant | Each variant has its name | All variants are one, `1994_ROZAJ`, which has no name, and so the language has none: `sl-rozaj-1994` has the fallback, where `sl-rozaj` is "Slovenian (Resian)" |
| Part 1, `#Lateral_Inheritance`, the short name of a region or a language | A locale that has the ordinary name alone has that one for the short one | The parents of the locale are asked for a short one first: `Hongkong` in the Serbian of Kosovo, whose own long name is `SAR Hongkong` |
| Part 2, `#Unit_Elements`, per cent as a unit, in its short and its narrow form | It has the pattern of its unit: `12,5 %` with an ordinary space in German, `%-3` in Turkish | It is written as a percentage: a no-break space, `-%3` |
| Part 2, `#durationUnit`, the hours of a duration | They have two digits where the pattern `hms` has them, which makes "2-digit" of every style (ECMA-402 §13.5.6, step 8): `05:06:07` where the data have it so, in eleven documents, those of Afrikaans, Belarusian and Lithuanian among them, also where words are asked for | They have in no language |
| Part 4, `#dateTimeFormat`, what joins a date and a time | A length of a calendar without a pattern for a certain time inherits one from the parents of the locale | The four lengths are one entry: in a locale that has such a pattern for one of them, the others are joined by its standard pattern, `Śaka 1923 Bhadra 18, 1:46 AN` in Akan |
| Part 1, `#Parent_Locales`, the names of currencies, units and time zones in `sr-Cyrl-ME` | The locale has none itself, so those of its parent `sr-Cyrl`, in Cyrillic letters: `амерички долар` | Those of `sr-Latn-ME`, in Latin ones, `američki dolar`, beside everything else in Cyrillic ones: ICU keeps these names in files of their own, this locale has none there, and `sr_ME`, which is looked for then, is another name for `sr_Latn_ME` |
| Part 1, `#Lateral_Inheritance`, the times of the Chinese calendar | Those of the locale's own Gregorian calendar, by the aliases of `root` | Those of `root`, in a locale that has none of the dates of that calendar |
| Part 4, `#Calendar_Data`, the era of a day in the calendars of China and Korea | The one era that the data have for them, whose number is 0 and which has no name | Each cycle of sixty years is an era, with its number in the digits of the locale; the one that began in 1984 is the 78th |
| Part 4, `#Matching_Skeletons`, which pattern is the closest to the fields that are asked for | Another width and another letter are small differences, each by itself, so the whole name of a time zone has the pattern for the other kind of whole names | The letter and the width of a field count together, and the pattern for short names is closer: that is without the brackets of the other one in Spanish and Catalan, and without its comma in Czech |
| Part 4, `#Missing_Skeleton_Fields`, the fields that the closest pattern does not have | Each of them is put behind it by itself, and the fraction of a second behind the seconds wherever a request has both | One more pattern is put behind it, and what this one lacks is lost: an era, a month and a day of the week are `AD (month: 9)` or `AD Sun`, and an hour with seconds and their fraction has no fraction. Of all 2,047 sets of the eleven fields, 405 lose one or two with hours up to 12 |
| Part 4, `#Matching_Skeletons`, which of two patterns that are as close is taken | Nothing | The first one, by the letter of its first field and then by the name of its skeleton in ASCII: for a short month and a day of two digits Bulgarian has the pattern of `MMMMdd`, `9 сеп`, and not that of `MMMd` |
| Part 4, `#Missing_Skeleton_Fields`, step 2, which of several patterns is taken that have as many of the fields and are as close | The one with the field that comes first in a list of the text: year, month, day, era, week, quarter and weekday, and hour, minute, second, period and zone | The one whose missing fields are the later ones in an order of its own, in which the era is the first and the weekday stands before the day: for an era with a month `AD (month: Sep)`, where the text has `Sep AD` |
| Part 4, `#availableFormats_appendItems`, a year in a calendar whose patterns with a year all have an era, asked for without one | The era is part of the answer: `9.9.2544 BE` in Danish with the Buddhist calendar | It is as the closest pattern has it, and the short style of a date can be that, `9.9.2544` |
| Part 4, `#Matching_Skeletons`, how wide the hours are | As the pattern of the locale has them, unless whoever asks wants something else: `9 AM` in English for `hour: "2-digit"`, too | As they are asked for, which is what the engines ask of ICU: `09 AM` |
| Part 4, `#availableFormats_appendItems`, the period of a day for hours up to 12 | The pattern of the locale says which kind it is, unless one is asked for: in Chinese with traditional characters it is one of the seven that a day has there | It is the half of the day, whatever the pattern has |
| Part 4, `#dateTimeFormat`, what joins a date and a time in a range | The standard pattern of the date's length, `September 9, 2001, 3:00 AM`, where one date has the pattern for a certain time | Two whole dates have that for a certain time. For a date with a range of times it is the standard one of the Gregorian calendar for dates of middle length, whatever the calendar and the length are |
| Part 4, `#intervalFormats`, the letters `L` and `M` in the pattern of a range | One field, so the pattern has two pieces, one for each date | Two fields. A pattern that has the month by both letters and nothing else twice stays in one piece, and the first date is written alone |
| Part 4, `#Interval_Format_Algorithm`, the patterns for ranges that `root` has | None is taken: a locale without one writes two whole dates | They are taken as those of any other parent |
| Part 4, `#Interval_Format_Algorithm`, which pattern for ranges is the closest to what is asked for | The one that a single date would have by `#Matching_Skeletons`, in the widths that are asked for | The one with the smallest difference in the number of letters, and numbers stay as wide as the pattern has them |
| Part 4, `#Interval_Format_Algorithm`, a date with a time where the data have no range for the fields of the time | Two whole dates with their times | The date once, and the two times |
| Part 4, `#Interval_Format_Algorithm`, two dates that differ in a field that nobody asked for | Two whole dates, each as it is alone | Each date has the greatest field that is another one, and all between that and what was asked for |
| Part 4, `#Interval_Format_Algorithm`, two times with other names for their part of the day | That is the greatest difference, if nothing greater is another one | The two halves of a day alone are compared, so that noon and half past twelve are one hour |
| Part 2, `#locale_display_name_algorithm`, brackets in the name that the data have for a language with its script or its region | They become others where the locale has brackets in its pattern for names, also if nothing stands behind this name | They stay; only those in the names of what stands behind become square |

- **All three engines** do so in each line of the cases. Of the 13 lines of the first one 12 would be others by the words of UTS #35; the last one, the space, is a function of its own. For some rows they were run on more, on Dec 31 2026:
  - Of the names of 33 zones in 30 locales, in January and July and in four forms, 7,308 of 7,920 are the same in the three engines, and here, too. 1,523 of these 7,308 would be others by the words of UTS #35. The rest are the names of `Etc/GMT` and the cities of SpiderMonkey, which have their rows in [disagreements.md](docs/disagreements.md).
  - Of 3,675 texts of dates, times and ranges in 245 languages none has U+202F, in no engine and not here. The data of CLDR 48.2 have it beside an hour in 261 documents.
- **Eight rows** are what `cargo xtask differential locales` found, which asks every locale for each name and each pattern of its own document: those about the names of languages and regions, per cent, durations, what joins a date and a time, and the Chinese calendar. In the inputs below, V8 14.6 (Node 26.15.1, CLDR 48.2), SpiderMonkey 162.0.2 (CLDR 48.2) and JavaScriptCore 331672 (CLDR 48.1) write the same, but that JavaScriptCore writes `Haji` with a capital, as it does with names that stand alone. The column in the middle is what the Lean here gives by the words of UTS #35, without `asIcu`; the data that it comes from are the same in 48.1 and 48.2:

| Input | By the text | In each of the three engines |
|---|---|---|
| `new Intl.DateTimeFormat("es", { hour: "numeric", minute: "numeric", second: "numeric", hour12: true, timeZoneName: "long", timeZone: "Europe/Paris" }).format(1782869400000)` | `3:30:00 a. m. (hora de verano de Europa central (Francia))`, by the pattern for `hmsvvvv`, and with the country of a zone that does not stand for Central Europe in Spain | `3:30:00 a. m. hora de verano de Europa central`, by the one for `hmsv` |
| `new Intl.DateTimeFormat("en", { timeZone: "America/New_York", timeZoneName: "long", year: "numeric" }).format(-17193600000)`, June 1969 | `1969, Eastern Daylight Time` | `1969, GMT-04:00` |
| `new Intl.DateTimeFormat("en", { timeZone: "Europe/Dublin", timeZoneName: "long", year: "numeric" }).format(45792000000)`, June 1971 | `1971, Irish Standard Time` | `1971, GMT+01:00` |
| `new Intl.DateTimeFormat("zh-Hant", { hour: "numeric", hour12: true, timeZone: "UTC" }).format(1782869400000)` | `凌晨1時`, by the pattern `Bh時` | `上午1時` |
| `new Intl.DisplayNames("en", { type: "language" }).of("hi-Latn")` | `Hindi [Latin]` | `Hindi (Latin)`, as the data have the name |
| `new Intl.DisplayNames("en", { type: "language" }).of("zh-Hant-HK")` | `Traditional Chinese (Hong Kong SAR China)` | `Chinese (Traditional, Hong Kong SAR China)` |
| `new Intl.DisplayNames("kgp", { type: "language" }).of("und")` | `vẽnhvĩ ki kagtĩg`, the name of a language that nobody knows | `haji`, the name of `root` |
| `new Intl.DisplayNames("sr-Latn-XK", { type: "region", style: "short" }).of("HK")` | `SAR Hongkong` | `Hongkong`, the short name of `sr-Latn` |
| `new Intl.NumberFormat("de", { style: "unit", unit: "percent" }).format(12.5)` | `12,5 %` with U+0020, by the pattern `{0} %` of the unit | `12,5 %` with U+00A0, by the pattern for percentages |
| `new Intl.NumberFormat("en", { notation: "compact", compactDisplay: "long" }).formatRange(3e6, 5e6)` | `3 million – 5 million` with U+00A0: a compact form is never there once | `3–5 million` |
| `new Intl.NumberFormat("en").formatRange(-5, 3)` | `-5–3`: a digit stands on both sides of the sign | `-5 – 3` |
| `new Intl.NumberFormat("en", { style: "percent", notation: "compact" }).format(12.34)` | `1,234%` | `1.2K%` |
| `new Intl.NumberFormat("en", { style: "currency", currency: "USD", currencySign: "accounting", signDisplay: "always" }).format(5)` | `$5.00`: the pattern for negative amounts, `(¤#,##0.00)`, has no place for a sign | `+$5.00` |
| `new Intl.DurationFormat("af", { style: "digital" }).format({ hours: 5, minutes: 6, seconds: 7 })` | `05:06:07`, by the pattern `hh:mm:ss` | `5:06:07` |
| `new Intl.DateTimeFormat("ak", { calendar: "indian", dateStyle: "medium", timeStyle: "short", timeZone: "UTC" }).format(1e12)` | `Śaka 1923 Bhadra 18 1:46 AN`, joined by `{1} {0}`, with U+202F in front of `AN` (the row about the narrow space) | `Śaka 1923 Bhadra 18, 1:46 AN` |
| `new Intl.DateTimeFormat("be", { calendar: "chinese", dateStyle: "medium", timeStyle: "full", timeZone: "UTC" }).format(1e12)` | `2001 7 22 01:46:40, Універсальны каардынаваны час`: the time by the Belarusian `HH:mm:ss, zzzz`, joined by `{1} {0}` | `2001 7 22, 01:46:40 Універсальны каардынаваны час`: the time by that of `root`, `HH:mm:ss zzzz`, joined by `{1}, {0}` |
| `new Intl.DateTimeFormat("en", { calendar: "chinese", era: "short", month: "long", timeZone: "UTC" }).format(486432000000)`, June 1, 1985 | `0 (month: Fourth Month)` | `78 (month: Fourth Month)` |
| `new Intl.DateTimeFormat("en", { calendar: "chinese", year: "numeric", month: "short", day: "numeric", timeZone: "UTC" }).formatRange(423273600000, 491702400000)`, June 1, 1983, and August 1, 1985 | `Mo4 20, gui-hai – Mo6 15, yi-chou`: the years are different, so the interval of the data for that is taken | `Mo4 20, 1983 – Mo6 15, 1985`: the eras are, for which the data have no interval, so each date is as it is alone |

These are ranges from `t`, 1000004400000, which is 3:00 on September 9, 2001, with `range(locale, options, last)` for `new Intl.DateTimeFormat(locale, { timeZone: "UTC", ...options }).formatRange(t, last)`, `h` for an hour and `d` for a day:

| Input | By the text | In each of the three engines |
|---|---|---|
| `range("en", { dateStyle: "long", timeStyle: "short" }, t + 27 * h)` | `September 9, 2001, 3:00 AM – September 10, 2001, 6:00 AM` | `September 9, 2001 at 3:00 AM – September 10, 2001 at 6:00 AM` |
| `range("el", { month: "long", day: "numeric", hour: "numeric", minute: "numeric" }, t + 2 * h)` | `9 Σεπτεμβρίου - 3:00–5:00 π.μ.` | `9 Σεπτεμβρίου, 3:00–5:00 π.μ.` |
| `range("fa", { calendar: "persian", year: "numeric", month: "short" }, t + 40 * d)` | `شهریور تا مهر ۱۳۸۰`, two months | `شهریور ۱۳۸۰`, the first one |
| `range("rof", { year: "numeric", month: "short", day: "numeric" }, t + 3 * d)` | `2001 M9 9 – 2001 M9 12` | `2001 M9 9–12`, by the pattern of `root` |
| `range("en", { year: "numeric", month: "2-digit", day: "2-digit" }, t + 3 * d)` | `09/09/2001 – 09/12/2001` | `9/9/2001 – 9/12/2001` |
| `range("en", { month: "short", day: "numeric", hour: "numeric", minute: "numeric", second: "numeric" }, t + 2 * h)` | `Sep 9, 3:00:00 AM – Sep 9, 5:00:00 AM` | `Sep 9, 3:00:00 AM – 5:00:00 AM` |
| `range("en", { month: "short", day: "numeric" }, t + 400 * d)` | `Sep 9 – Oct 14` | `Sep 9, 2001 – Oct 14, 2002` |
| `range("en", { hour: "numeric", minute: "numeric" }, t + 27 * h)` | `3:00 AM – 6:00 AM` | `9/9/2001, 3:00 AM – 9/10/2001, 6:00 AM` |
| `new Intl.DateTimeFormat("en", { hour: "numeric", dayPeriod: "long", timeZone: "UTC" }).formatRange(t + 9 * h, t + 9.5 * h)` | `12 noon – 12 in the afternoon` | `12 noon` |
| `new Intl.DateTimeFormat("en", { era: "short", month: "short", timeZone: "UTC" }).format(t)` | `Sep AD` | `AD (month: Sep)` |
| `new Intl.DateTimeFormat("da-u-ca-buddhist", { year: "numeric", month: "numeric", day: "numeric", timeZone: "UTC" }).format(t)` | `9.9.2544 BE` | `9.9.2544` |
| `new Intl.DateTimeFormat("en", { hour: "2-digit", timeZone: "UTC" }).format(t)` | `1 AM` | `01 AM` |

- **The seven rows about ranges** are of Jan 2 2027, when the Lean of the text was written from its sentences, and ICU's way beside it. Both were asked for a range in each row of ECMA-402's table of fields: in every locale of V8 with its data, the Gregorian, an Islamic and the Chinese calendar, and every 41st of the 2,047 sets of fields, others in each locale. Where the text and ICU have the same pattern for one date, 410,892 of 678,790 patterns for a range are others: 275,864 for the date that is there once, 79,254 for what joins two whole dates, 33,917 for fields that nobody asked for, 8,787 for what joins a date and a range of times, 4,113 for the parts of a day, and the rest for the closest pattern and those of `root`.

- **The rows about `#Matching_Skeletons` with two kinds of names of a zone, about the period of a day, and about brackets** are what CLDR's own tests have shown, which `cargo xtask conformance cldr` runs by the text (Jan 1 2027).
- **The row about `sr-Cyrl-ME`** is of Jan 1 2027. Every name of Intl.DisplayNames in every locale was asked of the three engines, about 540,000 in each, and no other locale had words that are not its own or its parent's.
- **The two rows about `#Metazone_Names`** are of Jan 1 2027. The words of every zone in January and July of 1969 to 2043, and of every zone of `Intl.supportedValuesOf` at eight times around 1970, are the same in the three engines and here, each with its own data.
- **Patterns for requests**: the Lean of the text was written from its sentences on Jan 2 2027, and ICU's way beside it. Every eleventh of the 2,047 sets of fields, others in each locale of V8, was asked for in the same three calendars, and 236,109 of 505,794 patterns are the same. Of the others 104,829 come of which of several patterns is taken that have as many of the fields, 41,828 of two missing fields that have one pattern, 36,562 of what joins a date and a time, 32,534 of a form that an engine has of its own for a period of the day, 31,288 of fields that are lost, 16,455 of an era beside a year, 4,853 of the width of the hours, 1,165 of which pattern is the closest, and 171 of which period of the day it is.
- **The two rows about `#Time_Zone_Goals`** have their numbers of Jan 2 2027, when the Lean of the text was written from its sentences, and ICU's way beside it. Every 23rd zone of the database, others in each locale of V8, was asked for four forms of its name at twelve times from 1969 to 2031. Of 1,128,816 names 289,058 are others: 184,508 have a place behind them in one of the two, 110,939 of these behind a specific name; 57,863 are the standard name for a generic one that is there; 34,560 come of when a zone is in its group; 6,623 of the 184 days; 368 of which time is the standard one; and 5,136 of another form or of the name of a country.
- **Page**: [uts35-as-icu-finds-it](docs/spec-issues/uts35-as-icu-finds-it.md) has the sentences.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decisions, Dec 31 2026: it covers the first twelve rows, with these numbers, since all three engines have ICU and were run, and the rules of UTS #35 stay behind the switch; and five of the others, where all three do the same. The name of `und`, the short names and the cycles of years were found later that day, and three more rows on Jan 1 2027; they are of the same kind. The rows about ranges are of Jan 2 2027, by the rule of vjeux of Jan 1 2027, 23:24 Paris: where all browsers agree against a standard, they are followed.
- **Tests**: `tests/profiles/locale-data-as-icu-reads-them.js`, `tests/profiles/large-numbers-of-things.js`, `tests/profiles/names-of-longest-parts.js`, `tests/profiles/numbers-as-icu-writes-them.js`, `tests/profiles/patterns-as-icu-finds-them.js`, `tests/profiles/cycles-of-the-chinese-calendar.js`, `tests/profiles/requests-as-icu-answers-them.js`, `tests/profiles/names-of-serbian-in-montenegro.js`, `tests/profiles/groups-of-time-zones.js`, `tests/profiles/ranges-as-icu-finds-them.js`, `tests/profiles/missing-fields-as-icu-finds-them.js`; `Intl.IdentifiersTest` has both ways of the lists, `Intl.BehaviourTest` those of the short names and of the cycles, `Intl.RequestsTest` those of the three rows that CLDR's tests have shown, and `Intl.IntervalsTest` those of the ranges.

## Temporal's changes to ECMA-402

Each difference here is a correction in `spec-data/ecma262/temporal-intl/corrections.txt`, of the chapter `sec-temporal-intl` in the proposal's text of Dec 21 2026. It is in the program that has both texts (`Later.Intl`), which every profile with Annex B runs when it is given the data of the locales (spec 017 FR23). The words of both texts are not in the repository (spec 003 FR14), so its steps are named by their numbers. “All three engines” are V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main, which ran the page's program on Dec 30 2026.

### Slots and names of an older ECMA-402 (eight steps of five operations, which the page lists)

- **The reference**: the chapter was written for ECMA-402 before its 13th edition, and repeats steps that name slots, columns and an operation that are not there any more.
- **Here** ([temporal-amendments](docs/spec-issues/temporal-amendments.md)): each asks for the same thing where the 13th edition has it.
- **Why**: read as they are, the steps have no value.
- **All three engines** print what the page's program prints with the corrections.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 30 2026.
- **Tests**: `corrections_have_a_page_and_fit`.

### A range of plain times has no time zone (`sec-partitiondatetimerangepattern`, steps 6 and 7)

- **The reference**: the days and hours of both ends are taken in the formatter's time zone, also where a plain time is formatted, which has none.
- **Here** ([temporal-amendments](docs/spec-issues/temporal-amendments.md)): plain ones are taken at the offset `+00:00`, as the step that formats a single one has it.
- **Why**: otherwise a formatter for Los Angeles would write both dates for one in the morning and eleven at night of the same day.
- **All three engines** print one date there.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 30 2026.
- **Tests**: `corrections_have_a_page_and_fit`.

### The numeric parts of a duration are there once (`sec-partitiondurationformatpattern`, step 4.5.1)

- **The reference**: they are appended, and then appended again.
- **Here** ([temporal-amendments](docs/spec-issues/temporal-amendments.md)): once.
- **Why**: `1:02:03` would be written twice. ECMA-402 itself has only the second one.
- **All three engines** write it once.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 30 2026.
- **Tests**: `corrections_have_a_page_and_fit`.

### `resolvedOptions` has an hour cycle only with an hour (ECMA-402 §11.3.2, step 5.2.1)

- **The reference**: the chapter gives every formatter an hour cycle, and `resolvedOptions` shows it.
- **Here** ([temporal-amendments](docs/spec-issues/temporal-amendments.md)): it is left out where the format has no hour, as ECMA-402 has it without the chapter.
- **Why**: a formatter of years would say `h12`. test262 asks for *undefined*.
- **All three engines** leave it out.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 30 2026.
- **Tests**: `corrections_have_a_page_and_fit`; test262: `intl402/DateTimeFormat/prototype/resolvedOptions/hourCycle-dateStyle.js`.

### A number is rounded by the String of its formatter (ECMA-402 §16.5.3, step 4)

- **The reference**: a formatter has its rounding mode as a String, and the operation that the chapter puts in the place of ECMA-402's takes one of nine enums.
- **Here** ([temporal-amendments](docs/spec-issues/temporal-amendments.md)): the enum is looked up in Temporal's table of the Strings.
- **Why**: read as it is, no number could be formatted.
- **All three engines** round by the String.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 30 2026.
- **Tests**: `corrections_have_a_page_and_fit`; `a_later_text_corrects_what_it_does_not_speak_of`.

### Five corrections of ECMA-402, once more for the chapter's own steps

- **The reference**: the chapter repeats steps that are corrected in ECMA-402.
- **Here**: they are corrected in the same way: [intl-slips](docs/spec-issues/intl-slips.md), [intl-leap-month-as-a-number](docs/spec-issues/intl-leap-month-as-a-number.md), [intl-decimal-of-seconds](docs/spec-issues/intl-decimal-of-seconds.md), [intl-range-of-equal-digits](docs/spec-issues/intl-range-of-equal-digits.md) and [intl-hour-of-a-cycle](docs/spec-issues/intl-hour-of-a-cycle.md). The last one is for the formats of Temporal's plain times and instants as well.
- **Why**: a clause that takes the place of a corrected one has the same mistake again, and `gen` refuses to lose the correction.
- **All three engines** do what the entries under "ECMA-402" say. For plain times, `5 AM` with twelve hours and `05` with twenty-four.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 30 2026.
- **Tests**: `a_correction_is_not_lost`.

## Proper tail calls, by profile

- **Reference:** ECMA-262, §15.10 and §15.10.3 (PrepareForTailCall). A call in tail position in strict mode code gives up the execution context of the function it ends, so any number of such calls fits on the stack. The same holds for the calls that `Function.prototype.call`, `Function.prototype.apply` and `Reflect.apply` make.
- **What is live:** V8 (Node 26.15.1) and SpiderMonkey (Firefox 162.0.2) have no proper tail calls. After 1,000,000 calls in tail position, made in each of these ways, V8 throws a `RangeError` and SpiderMonkey an `InternalError`. JavaScriptCore (build 331672) finishes them.
- **What lean-web does:** in the `v8` and `spidermonkey` profiles a call in tail position counts like any other. The `javascriptcore` and `test262` profiles do as the standard says.
- **Why:** a program that needs tail calls runs out of stack in Node, Chromium and Firefox, so the semantics of these engines has to say so.
- **Approval:** vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests:** `EcmaEngine.Test.tail_calls_are_a_profile_parameter` (each profile).

## Unicode's version, by profile

- **The reference**: “A conforming implementation of ECMAScript must interpret source text input in conformance with the latest version of the Unicode Standard” (§2). That is 18.0.0 today.
- **Here** ([latest-version-of-unicode](docs/spec-issues/latest-version-of-unicode.md)): every profile uses 17.0.0, `strict-spec` too, because the tables are generated once: for identifiers, case mapping, normalization, white space and the properties of regular expressions. A version set names the version of its profiles beside its own (`[latest.profiles]` in `versions.toml`, spec 003 FR12). The latest version is what Unicode's own algorithms are checked against (spec 061).
- **Why**: an engine brings its Unicode data itself and has the next version only with a later release. All three engines have 17.0.0 (`process.versions.unicode` in Node 26.15.1; each knows 299,382 assigned code points, and 18.0.0 has 312,389), and the tests of test262 are written for it.
- **Approval**: vjeux's rule of Dec 28 2026: each engine profile does what its live engine does, and the `test262` profile what test262 asserts. Coordinator's decision, the same day.
- **Tests**: `tests/profiles/unicode-version.js`, on the four profiles and the three engines; test262's `built-ins/RegExp/property-escapes/generated`.

## Unicode's algorithms

The references are the Unicode Standard and what belongs to it, whose words are not here. A page has what the text says.

### A separator stands before the text in a sort key (UTS #10 §7.3, S3.10)

- **The reference**: the text is appended to the weights of the last level, with nothing between the two.
- **Here** ([sort-keys-without-a-separator](docs/spec-issues/sort-keys-without-a-separator.md)): a 0 is between them, as between two levels.
- **Why**: a character would be compared with a weight, and a difference at the last level would count before one at the level before it. ICU 78.2 and 78.3, the libraries of JavaScriptCore's build 331672 and of Node 26.15.1, have a separator there, and so do appendix A.3.2 of the text itself and the comments of Unicode's test files.
- **Approval**: vjeux's rule above, Dec 28 2026: what is live.
- **Tests**: `Unicode.CollationTest.text_without_a_separator`, `Unicode.Collation.Collator.compare_eq_levels`.

## Compression formats

The references are RFC 1951 (DEFLATE), RFC 7932 (Brotli) and RFC 8878 (Zstandard). Each difference with a page is a correction in `subprojects/compression/spec-data/<text>/<version>/corrections.txt`, by the name of that page: what is generated is from the text with these changes, and so is what the library is held to. An erratum that the RFC Editor verified belongs to the text and is no difference (5948, 6441, 6442, 7297 and 7517). The streams of the pages ran on Dec 29 2026.

### More than 30 distance codes are refused, by profile (RFC 1951 §3.2.7, §3.3)

- **Reference:** a block of DEFLATE says how many distance codes it has in “5 Bits: HDIST, # of Distance codes - 1 (1 - 32)”, and “A compliant decompressor must accept the full range of possible values defined in the previous section” (§3.3). The codes 30 and 31 “will never actually occur in the compressed data” (§3.2.6), but may have a length.
- **What is live:** zlib refuses a block with 31 or 32 distance codes, with the message `too many length or distance symbols`. So do Node 26.15.1 and `DecompressionStream` in Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, which ran the three streams of the test on Dec 28 2026: each decodes the one with 30 codes, and ends with a *TypeError* at the other two.
- **What lean-web does:** how many codes a block may have is a parameter of the decoder. `Deflate.Rules.standard` accepts all 32, as the text says it must; the profiles of Node and the three browsers take `Deflate.Rules.zlib`, which refuses more than 30.
- **Why:** no encoder is known to write such a block, so no page meets one by chance, but a program can see the difference.
- **Approval:** vjeux's rule above, Dec 28 2026; coordinator's decision for this case, Dec 28 2026.
- **Tests:** `Compression.Deflate.Test.distance_codes_by_rules` (each rule); the cases `rfc1951/distance-codes-31` and `rfc1951/distance-codes-32`; `cargo xtask differential compression/node`, whose streams have such blocks.

### The extra bits of a length have their lowest bit first (RFC 1951 §3.2.5)

- **The reference**: their highest bit comes first, “e.g., bits 1110 represent the value 14”.
- **Here** ([deflate-extra-bits](docs/spec-issues/deflate-extra-bits.md)): the lowest one comes first, as erratum 7764 says.
- **Why**: §3.1.1 packs everything but codes “starting with the least-significant bit of the data element”.
- **Who does so**: Node 26.15.1, Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `Compression.Deflate.Test.errata_of_deflate`, `Compression.TextsTest.extra_bits_are_numbers`; `errata/7764` in `compression/vectors`; `corrections_of_compression_have_a_page_and_an_entry`.

### A block without distances has a code length of zero (RFC 1951 §3.2.7)

- **The reference**: “One distance code of zero bits means that there are no distance codes used at all”.
- **Here** ([deflate-no-distance-codes](docs/spec-issues/deflate-no-distance-codes.md)): it is about a code length of zero, as erratum 8429 says, and a block whose distance codes all have that has no distances.
- **Why**: no lengths give a code of zero bits (§3.2.2).
- **Who does so**: Node 26.15.1, Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `Compression.Deflate.Test.errata_of_deflate`; `errata/8429` in `compression/vectors`; `corrections_of_compression_have_a_page_and_an_entry`.

### A distance that is not written takes no new block (RFC 7932 §9.3)

- **The reference**: a new block of distances comes before every distance once the block before is used up.
- **Here** ([brotli-implicit-distances](docs/spec-issues/brotli-implicit-distances.md)): not before an implicit distance, as erratum 6977 says.
- **Why**: the decoding algorithm of §10 has it so.
- **Who does so**: Node 26.15.1, Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `Compression.Brotli.Test.erratum_of_brotli`; `errata/6977` in `compression/vectors`; `corrections_of_compression_have_a_page_and_an_entry`.

### The block type before the first one is 1 (RFC 7932 §10)

- **The reference**: “initialize second-to-last and last block types to 0 and 1”.
- **Here** ([brotli-first-block-types](docs/spec-issues/brotli-first-block-types.md)): to 1 and 0.
- **Why**: §6 says so: “The previous and current block types are initialized to 1 and 0, respectively, at the end of the meta-block header”.
- **Who does so**: Node 26.15.1, Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `Compression.Brotli.Test.block_types_go_back_and_around`; the case `rfc7932/first-block-types`; `corrections_of_compression_have_a_page_and_an_entry`.

### The operation of a transformation stands before its suffix (RFC 9841 §5)

- **The reference**: for each transformation the numbers of its prefix, of its suffix, and of its operation.
- **Here** ([brotli-transform-triplets](docs/spec-issues/brotli-transform-triplets.md)): the prefix, the operation, the suffix.
- **Why**: both programs that are known to read such a dictionary refuse one that is written as the text says.
- **Who does so**: Google's Brotli 1.2.1, which only reads them, and mbrotli 0.5.23, which writes them too. The two are not independent: mbrotli's encoder is a port of the first, and its decoder has it as a reference for the format. No browser takes such a dictionary.
- **The run**: `9100 0000 0103 0001 3c00 0101 0a00 0100 0000`, with the operation in the middle, is taken by both, and `8200 0000 0440 0812 10` gives `Time<` with it. With `01 00 0a` for `01 0a 00`, the order of the text, both refuse it. Dec 31 2026.
- **Approval**: vjeux's rule of Dec 28 2026 for corrections, as the decisions inbox applied it on Dec 31 2026 to formats that no browser reads: the programs that read and write them are the live witnesses (spec 062 DEC-7).
- **Tests**: `Compression.Brotli.ContainerTest.triplets_of_a_transformation`; `triplets/in-the-order-of-the-programs` and `triplets/in-the-order-of-the-text` in `compression/shared`; `xtask differential compression/brotli`; `corrections_of_compression_have_a_page_and_an_entry`.

### A wrong checksum is an error (RFC 8878 §3)

- **The reference**: a decompressor “may also ignore informative fields, such as the checksum”.
- **Here** ([zstandard-checksums](docs/spec-issues/zstandard-checksums.md)): the checksum is checked, as erratum 9228 says, and another one is an error after all of the content.
- **Why**: with a choice there, two decoders would give two results for one frame.
- **Who does so**: The reference decoder 1.6.0 in Node 26.15.1, Chromium 159.0.8154.112 and Firefox 162.0.2. WebKit 2413 decodes no `zstd`.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `Compression.Zstd.Test.every_error_of_zstandard_has_a_frame`; `errata/9228` in `compression/vectors`; `corrections_of_compression_have_a_page_and_an_entry`.

### A dictionary that is not there is an error, whatever its number is (RFC 8878 §3.1.1.1.3)

- **The reference**: “Any payload presented for decompression that references an unregistered reserved dictionary ID results in an error.”
- **Here** ([zstandard-missing-dictionaries](docs/spec-issues/zstandard-missing-dictionaries.md)): so does any that names a dictionary which the decoder does not have, as erratum 9223 says.
- **Why**: there is no register of dictionaries (§7.4), and no decoder can go on without the one that it needs.
- **Who does so**: The reference decoder 1.6.0 in Node 26.15.1, Chromium 159.0.8154.112 and Firefox 162.0.2. WebKit 2413 decodes no `zstd`.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `Compression.Zstd.Test.every_error_of_zstandard_has_a_frame`, `Compression.Zstd.Test.dictionaries_of_zstandard`; `errata/9223` in `compression/vectors`; `corrections_of_compression_have_a_page_and_an_entry`.

### Literals without a tree use that of the last block with one (RFC 8878 §3.1.1.3.1.4)

- **The reference**: the tree is that of “the previously compressed literals block”.
- **Here** ([zstandard-treeless-literals](docs/spec-issues/zstandard-treeless-literals.md)): it is that of the last Compressed_Literals_Block, as erratum 8668 says.
- **Why**: §3.1.1.3.1.1 says so, and no other block has a tree.
- **Who does so**: The reference decoder 1.6.0 in Node 26.15.1, Chromium 159.0.8154.112 and Firefox 162.0.2. WebKit 2413 decodes no `zstd`.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `errata/8668` in `compression/vectors`; `corrections_of_compression_have_a_page_and_an_entry`.

### No sequences are none in two bytes too (RFC 8878 §3.1.1.3.2.1)

- **The reference**: only a first byte of 0 says that “there are no sequences”, and that the section ends there.
- **Here** ([zstandard-no-sequences](docs/spec-issues/zstandard-no-sequences.md)): it ends there whenever the number is 0, as erratum 9267 says, and the tables stay.
- **Why**: the text does not say what follows the number 0 in two bytes.
- **Who does so**: The reference decoder 1.6.0 in Node 26.15.1, Chromium 159.0.8154.112 and Firefox 162.0.2. WebKit 2413 decodes no `zstd`.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `errata/9267` in `compression/vectors`; `corrections_of_compression_have_a_page_and_an_entry`.

### An offset can be as large as the window (RFC 8878 §3.1.1.4)

- **The reference**: “all offsets leading to previously decoded data must be smaller than Window_Size”.
- **Here** ([zstandard-offsets-of-the-window](docs/spec-issues/zstandard-offsets-of-the-window.md)): they must not be larger.
- **Why**: a decoder needs the decoded data “up to a distance of Window_Size” (§3.1.1.3), and the reference encoder writes such offsets.
- **Who does so**: The reference decoder 1.6.0 in Node 26.15.1, Chromium 159.0.8154.112 and Firefox 162.0.2. WebKit 2413 decodes no `zstd`.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `Compression.Zstd.Test.every_error_of_zstandard_has_a_frame`; `zstd/edges/an-offset-of-the-window` in `compression/vectors`; `corrections_of_compression_have_a_page_and_an_entry`.

### An example of offsets follows its rules (RFC 8878 §3.1.1.5, table 18)

- **The reference**: the last row has 3,333 as the third offset.
- **Here** ([zstandard-example-offsets](docs/spec-issues/zstandard-example-offsets.md)): it has 1,111 there, as erratum 8085 says.
- **Why**: the rules above the table give that. No stream is decoded in another way.
- **Who does so**: The reference decoder 1.6.0 in Node 26.15.1, Chromium 159.0.8154.112 and Firefox 162.0.2. WebKit 2413 decodes no `zstd`.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `Compression.TextsTest.offsets_repeat_as_in_the_standard`; `errata/8085` in `compression/vectors`; `corrections_of_compression_have_a_page_and_an_entry`.

### A table can have fewer symbols than there are (RFC 8878 §4.1.1)

- **The reference**: “If the number of symbols decoded is not equal to the expected, the header should be considered corrupt.”
- **Here** ([zstandard-number-of-symbols](docs/spec-issues/zstandard-number-of-symbols.md)): only if there are more.
- **Why**: a description has “all symbols from 0 to the last present one (included)”, and that sentence alone would refuse nearly every compressed frame that exists.
- **Who does so**: The reference decoder 1.6.0 in Node 26.15.1, Chromium 159.0.8154.112 and Firefox 162.0.2. WebKit 2413 decodes no `zstd`.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: the case `rfc8878/fewer-symbols`; `compression/encoders`, whose frames have such tables; `corrections_of_compression_have_a_page_and_an_entry`.

### An example of a stream has the codes of its table (RFC 8878 §4.2.2, table 26)

- **The reference**: the literals 4 and 5 have the codes `0001` and `0000`.
- **Here** ([zstandard-example-stream](docs/spec-issues/zstandard-example-stream.md)): the other way round, as erratum 8195 says, and so in the bytes of the example.
- **Why**: table 25 has them so. No stream is decoded in another way.
- **Who does so**: The reference decoder 1.6.0 in Node 26.15.1, Chromium 159.0.8154.112 and Firefox 162.0.2. WebKit 2413 decodes no `zstd`.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `Compression.TextsTest.symbols_take_all_of_their_stream`; `errata/8195` in `compression/vectors`; `corrections_of_compression_have_a_page_and_an_entry`.

### The first offsets of a dictionary lead into its content (RFC 8878 §5)

- **The reference**: “Each repeat offset must have a value less than the dictionary size.”
- **Here** ([zstandard-dictionary-offsets](docs/spec-issues/zstandard-dictionary-offsets.md)): each is from 1 to the size of the content, as erratum 9266 says.
- **Why**: the size of a dictionary counts its tables, where nothing can be copied from.
- **Who does so**: Zstandard's reference decoder 1.6.0, in Node 26.15.1, is the only witness: no browser reads such a dictionary as one with tables. Erratum 9266 is held for an update of the document.
- **Approval**: vjeux's rule of Dec 28 2026 for corrections, as the decisions inbox applied it on Dec 31 2026 to formats that no browser reads: the programs that read and write them are the live witnesses (spec 062 DEC-7).
- **Tests**: `Compression.Zstd.Test.every_error_of_zstandard_has_a_frame`; `errata/9266-16`, `errata/9266-17` and `errata/9266-0` in `compression/vectors`; `corrections_of_compression_have_a_page_and_an_entry`.

### A client takes a server without context takeover (RFC 7692 §7.1.1.1)

- **The reference**: a client that did not ask for it may refuse a response with “server_no_context_takeover”.
- **Here** ([websocket-no-context-takeover](docs/spec-issues/websocket-no-context-takeover.md)): it takes it, as erratum 4982 says.
- **Why**: a client that keeps its window can read such messages, too, so there is nothing to refuse.
- **Who does so**: Node 26.15.1, Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `Compression.Deflate.NegotiationTest.clients_take_what_they_can_read`; `corrections_of_compression_have_a_page_and_an_entry`.

### An example of a frame says how long it is (RFC 7692 §7.2.3.3)

- **The reference**: the second byte of the frame says that its payload has 7 bytes.
- **Here** ([websocket-payload-length](docs/spec-issues/websocket-payload-length.md)): it has 11, as erratum 8099 says.
- **Why**: “The 3rd to 13th octets consist of the payload data”, which are 11.
- **Who does so**: Node 26.15.1, Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 read a frame by its length.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `Compression.Deflate.MessagesTest.frames_of_the_standard`; `corrections_of_compression_have_a_page_and_an_entry`.

## Network protocols

The references are the RFCs and drafts of spec 069. Each difference with a page is a correction in `subprojects/net/spec-data/<text>/<version>/corrections.txt`, by the name of that page: what is generated is from the text with these changes. An erratum that the RFC Editor verified belongs to the text and is no difference (1585, 2864, 2865, 3122, 3123, 4109 and 4912 of RFC 5246, 4212 of RFC 7366, 7306 of RFC 9110, 6811, 7365, 7861 and 8240 of RFC 9000, 7539 of RFC 9002).

### The ClientHello of DTLS 1.2 has extensions (RFC 6347 §4.2.1, §4.3.2)

- **The reference**: a structure that ends with `compression_methods`.
- **Here** ([dtls-client-hello-extensions](docs/spec-issues/dtls-client-hello-extensions.md)): extensions follow, or nothing, as erratum 3917 says. It is reported and not verified.
- **Why**: TLS 1.2 has them there, and §4.2 has its messages “With these exceptions”, of which this is none.
- **Who does so**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 for WebRTC, as clients and as servers, and OpenSSL 3.5.9. All of them need `use_srtp` there, from which the keys of the media come.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 30 2026.
- **Tests**: `Net.Test.messages_of_dtls_are_those_of_tls`, `Net.Test.OpenSsl.messages_of_openssl`, `Net.Test.Browsers.hellos_have_extensions`, `Net.Test.Browsers.handshakes_of_dtls12`; `corrections_of_network_protocols_have_a_page_and_an_entry`.

### A target has a few characters of the URL Standard that the grammar of an address does not have (RFC 9110 §2.2, RFC 9112 §3.2)

- **The reference**: what stands behind the method of a request has the grammar of RFC 3986, and “A sender MUST NOT generate protocol elements that do not match the grammar defined by the corresponding ABNF rules.” (RFC 9110 §2.2) A server should answer 400 to a first line that does not match it (RFC 9112 §3.2).
- **Here**: `[` and `]` in a path, `[`, `]`, `|`, `\`, `^`, `` ` ``, `{` and `}` in a query, and in both a `%` that begins no escape are sent as they are, and a server takes them, in HTTP/1.1 and in HTTP/2. Others are refused, `|` in a path and `"`, `` ` ``, `{` and `}` in a host among them.
- **Why**: two standards contradict each other. The URL Standard keeps these characters in an address (URL §1.3), and its addresses are those that a page loads and that `URL` in Node gives. By the RFCs alone no request for `http://a.test/?b[]=c` could go out.
- **Who does so**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, asked for each of them by itself with `fetch` over HTTP/1.1, and the client of Node 26.15.1, whose server takes them too. They were run on Dec 31 2026. Nobody was asked over HTTP/2. About those that are refused here the browsers do not agree: Chromium writes `%7C` for `|` in a path, and Chromium and Firefox send no request to such a host, where WebKit does.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers two standards that contradict each other, Dec 31 2026.
- **Tests**: `Net.Test.Http1.addresses_of_the_url_standard`, `tests/profiles/rfc9112/a-target-of-the-url-standard.case`.

### An alert of TLS 1.2 that is always fatal ends no connection when it comes as a warning (RFC 5246 §7.2.2, RFC 6066 §8)

- **The reference**: of sixteen alerts it is said that each “is always fatal”, and a fatal one ends the connection. Of an alert with the level of a warning it is said that “generally the connection can continue normally”. Nothing says what one of the sixteen is that has this level.
- **Here**: the level alone says it. Any alert but `close_notify` that comes as a warning is told to whoever asked, and the connection goes on, before the ServerHello and under keys, at a client and at a server. What goes out has the level that the text gives it.
- **Why**: what has to be fatal is so by who sends it, and all browsers read it so.
- **Who does so**: Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 2413 and the client of Node 26.15.1, on Jan 2 2027. Each met a server here that says 10, 20, 40, 42, 47, 50, 51, 70, 80, 112 and 255 as warnings.
- **Approval**: vjeux, Jan 1 2027: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong. Write down the spec" (spec 002 FR1).
- **Tests**: `Net.Test.Alerts.alerts_of_an_older_peer`, `Net.Test.Tls12Server.ends_of_a_server`, `tests/profiles/rfc5246/an-error-that-only-warns.case`.

### No alert of TLS 1.2 comes in two records (RFC 5246 §6.2.1)

- **The reference**: “a single message MAY be fragmented across several records”, which holds for an alert as for every other type.
- **Here**: a record with one byte of an alert, by itself or behind whole ones, ends the connection with `decode_error`. Several whole ones in a record are read one after the other, as the same sentence has it.
- **Why**: no browser puts two such records together, and RFC 9846 §5.1 forbids them in TLS 1.3.
- **Who does so**: Chromium and Firefox answer `decode_error`, or Firefox `illegal_parameter` before the ServerHello, WebKit ends the connection without an error, and Node answers `unexpected_message`, all on Jan 2 2027.
- **Approval**: vjeux, Jan 1 2027: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong. Write down the spec" (spec 002 FR1).
- **Tests**: `Net.Test.Alerts.alerts_in_their_records`, `Net.Test.Tls12Server.ends_of_a_server`, `tests/profiles/rfc5246/an-alert-in-two-records.case`.

### A suite in CBC mode is used also where the other end does not know `encrypt_then_mac` (RFC 9325 §4.2)

- **The reference**: “A cipher suite that operates in CBC (cipher block chaining) mode (e.g., TLS_ECDHE_RSA_WITH_AES_128_CBC_SHA256) SHOULD NOT be used unless the encrypt_then_mac extension [RFC7366] is also successfully negotiated. This requirement applies to both client and server implementations.”
- **Here**: a client asks for this extension where it offers such a suite, and a server answers it. Where the other end does not have it, and there is no better suite, both go on, and the MAC is encrypted with the content as in RFC 5246 §6.2.3.2. Once a connection has the extension it keeps it (RFC 7366 §3.1). A program can hold either end to the text (`takesMacFirst` of `Net.Tls12.Choices` and `Net.Tls12.Choices.OfServer`): then a client says `handshake_failure` and a server `insufficient_security`.
- **Why**: a page of a server that has only such suites loads in every browser. No browser asks for the extension, so a server that wanted it would turn all of them away. The text says SHOULD NOT.
- **Who does so**: Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 2413 and both ends of Node 26.15.1, on Jan 2 2027. The browsers offer such suites behind all others and never ask for the extension. Node asks for it.
- **Approval**: vjeux, Jan 1 2027: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong. Write down the spec" (spec 002 FR1).
- **Tests**: `Net.Test.EncryptThenMac.connections_with_an_older_end`, `Net.Test.EncryptThenMac.hellos_about_the_mac`, `Net.Test.Tls12Rules.whole_connections`, `tests/profiles/rfc9325/a-mac-that-goes-first-in-browsers.case`, `tests/profiles/rfc9325/a-mac-that-goes-first.case`.

### A warning before the ServerHello ends no connection, also where only TLS 1.3 was offered (RFC 9846 §6)

- **The reference**: an error alert is one “regardless of the AlertLevel in the message”, so that it ends the connection.
- **Here**: until a server has said its version, an alert with the level of a warning ends nothing but for `close_notify`. Behind a HelloRetryRequest, which only TLS 1.3 has, and behind the ServerHello the text holds.
- **Why**: a client that offers both versions doesn't know yet which rule counts. One that offers TLS 1.3 alone does, and browsers make no difference there.
- **Who does so**: Chromium, Firefox, WebKit and Node, with both versions and with TLS 1.3 alone, on Jan 2 2027. Behind a HelloRetryRequest all four end the connection.
- **Approval**: vjeux, Jan 1 2027: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong. Write down the spec" (spec 002 FR1).
- **Tests**: `Net.Test.Alerts.alerts_before_a_version`, `Net.Test.TlsRules.alerts_before_a_server_hello`, `tests/profiles/rfc9846/a-warning-before-the-server-hello.case`.

### `user_canceled` ends a connection of TLS 1.3 when it says that it is fatal (RFC 9846 §6, §6.1)

- **The reference**: “the "level" field can safely be ignored”, and behind this alert one “SHOULD continue to read data from the peer until a "close_notify" is received”.
- **Here**: with the level of a fatal alert it ends the connection, and with every other one a client goes on reading.
- **Why**: “This alert generally has AlertLevel=warning.” Who says otherwise means the end, and all browsers take it so.
- **Who does so**: Chromium, Firefox and WebKit, on Jan 2 2027. Node goes on.
- **Approval**: vjeux, Jan 1 2027: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong. Write down the spec" (spec 002 FR1).
- **Tests**: `Net.Test.Alerts.alerts_of_a_newer_peer`, `Net.Test.TlsRules.records_behind_a_handshake`, `tests/profiles/rfc9846/user-canceled-that-is-fatal.case`.

### A `close_notify` before the ServerHello is not answered (RFC 5246 §7.2.1)

- **The reference**: “The other party MUST respond with a close_notify alert of its own and close down the connection immediately”. Before the ServerHello a client that has offered TLS 1.2 may be talking to a server of that version.
- **Here**: a client reads nothing more, tells the application that the connection has ended, and answers nothing. Once the server has said TLS 1.2, `close_notify` is answered.
- **Why**: no connection was there yet, and RFC 9846 §6.1 asks for no answer.
- **Who does so**: Chromium, Firefox and WebKit, which offer both versions, and Node with both and with TLS 1.2 alone, on Jan 2 2027.
- **Approval**: vjeux, Jan 1 2027: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong. Write down the spec" (spec 002 FR1).
- **Tests**: `Net.Test.Alerts.alerts_before_a_version`, `Net.Test.Tls12Rules.ends_before_a_server_hello`, `tests/profiles/rfc5246/an-end-before-the-server-hello.case`.

### An address of a WebSocket keeps the "?" of a query that is empty (RFC 6455 §3)

- **The reference**: what the handshake asks for is the path and “"?" if the query component is non-empty”, and then the query, so that `ws://a.test/b?` asks for `/b`.
- **Here**: it asks for `/b?`.
- **Why**: an address is asked for as it is written, in HTTP too, and a server sees the "?" of `http://a.test/b?`.
- **Who does so**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, on Jan 2 2027.
- **Approval**: vjeux, Jan 1 2027: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong. Write down the spec" (spec 002 FR1).
- **Tests**: `Net.Test.WebSocket.addresses_of_rfc6455`; `rfc6455/3/9/2` of `cargo xtask conformance net/examples`.

### A cookie with a path goes to what is below it (draft-ietf-httpbis-layered-cookies-02 §5.3.4)

- **The reference**: the last step has the two paths turned around: a `/` is put behind the request's path, and that has to begin with the cookie's, so that a cookie for `/foo` would go to `/foobar`, and not to `/foo/bar`.
- **Here**: it goes to `/foo`, `/foo/` and `/foo/bar`, and not to `/foobar`.
- **Why**: the draft that it replaces says so: the cookie's path is a prefix, and the character behind it is a `/` (draft-ietf-httpbis-rfc6265bis-22 §5.1.4).
- **Who does so**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, on Jan 2 2027.
- **Approval**: vjeux, Jan 1 2027: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong. Write down the spec" (spec 002 FR1).
- **Tests**: `Net.Test.Cookies.paths_of_cookies`; `layered-cookies/5.3.4/12` of `cargo xtask conformance net/examples`.

### `__Http-` is for cookies that no script sees (draft-ietf-httpbis-layered-cookies-02 §5.1.2.1)

- **The reference**: such a cookie is kept when it is secure and scripts may see it.
- **Here**: it is kept when it is secure and its `HttpOnly` is there.
- **Why**: the same draft says in §4.1.3.3 that a server can rely on both attributes when it sees such a name.
- **Who does so**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, on Jan 2 2027.
- **Approval**: vjeux, Jan 1 2027: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong. Write down the spec" (spec 002 FR1).
- **Tests**: `Net.Test.Cookies.prefixes_of_cookies`; `layered-cookies/5.4.3/60`.

### A cookie with the same attributes replaces the one that is there (draft-ietf-httpbis-layered-cookies-02 §5.4.3)

- **The reference**: when `Secure`, `SameSite` and the time are the same, nothing is stored, so that `a=c` would leave `a=b` as it is.
- **Here**: the new value takes the place of the old one.
- **Why**: a server that sets a cookie again means its value, which the step does not look at.
- **Who does so**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, on Jan 2 2027.
- **Approval**: vjeux, Jan 1 2027: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong. Write down the spec" (spec 002 FR1).
- **Tests**: `Net.Test.Cookies.cookies_that_replace_others`; `layered-cookies/5.4.3/75`.

### An attribute that says nothing undoes the one before it (draft-ietf-httpbis-layered-cookies-02 §5.4.2)

- **The reference**: a `Path` that doesn't begin with `/`, and an `Expires` that is no date, are left out, and the one before them stays.
- **Here**: behind `Path=/; Path=x` a cookie has the default path, and behind a date and `Expires=x` it lasts for the session. An empty `Domain` undoes the one before it too.
- **Why**: the last attribute of a name counts, and the older draft says so of `Path` and `Domain` (draft-ietf-httpbis-rfc6265bis-22 §5.6.3, §5.6.4, §5.7).
- **Who does so**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, on Jan 2 2027.
- **Approval**: vjeux, Jan 1 2027: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong. Write down the spec" (spec 002 FR1).
- **Tests**: `Net.Test.Cookies.attributes_of_cookies`; `layered-cookies/5.4.2/64`, `5.4.2/103` and `5.4.2/107`.

### A cookie for `/x` goes before one for `/` (draft-ietf-httpbis-layered-cookies-02 §5.4.5)

- **The reference**: the cookie whose path has the greater size goes first, and the size of a path is how many segments it has, which is one for both.
- **Here**: the longer path goes first, as it is written.
- **Why**: the older draft goes by how long the paths are (draft-ietf-httpbis-rfc6265bis-22 §5.8.3).
- **Who does so**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, on Jan 2 2027.
- **Approval**: vjeux, Jan 1 2027: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong. Write down the spec" (spec 002 FR1).
- **Tests**: `Net.Test.Cookies.order_of_cookies`; `layered-cookies/5.4.5/26`.

### The host of a cookie is compared as it is written (draft-ietf-httpbis-layered-cookies-02 §5.4.2)

- **The reference**: the value of `Domain` goes through the host parser of the URL Standard, for which `%73ite.example` is `site.example`, and `10.1` an address.
- **Here**: it is put in lower case, and nothing else is done to it.
- **Why**: the older draft says so (draft-ietf-httpbis-rfc6265bis-22 §5.6.3).
- **Who does so**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, on Jan 2 2027.
- **Approval**: vjeux, Jan 1 2027: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong. Write down the spec" (spec 002 FR1).
- **Tests**: `Net.Test.Cookies.hosts_of_cookies`; `layered-cookies/5.4.2/101`.

### Dates of cookies have numbers in a few more forms, and fewer signs behind them (draft-ietf-httpbis-layered-cookies-02 §5.3.1)

- **The reference**: a number of a time has one digit or two, a year two to four and not before 1601, and behind a day and a year any sign may stand that is no digit.
- **Here**: zeros may stand in front of a number of a time and of a year, as in `00:00:000` and `01970`; a year before 1601 is read when it has four digits; and a day or a year with a sign of ASCII behind it is none, as in `1st` or `1970x`.
- **Why**: what a date says is only whether a cookie is gone, and a server that writes such a one meets browsers that agree about it.
- **Who does so**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, on Jan 2 2027.
- **Approval**: vjeux, Jan 1 2027: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong. Write down the spec" (spec 002 FR1).
- **Tests**: `Net.Test.Cookies.dates_of_cookies`; `layered-cookies/5.3.1/12`, `5.3.1/15`, `5.3.1/21` and `5.3.1/33`.

### A response of HTTP/3 may be shorter than its `content-length` (RFC 9114 §4.1.2)

- **The reference**: a message whose “value of the Content-Length header field does not equal the sum of the DATA frame lengths received” is malformed.
- **Here**: one whose stream ends before that much has come is a response with what there is. One that is longer is malformed.
- **Why**: the end of a stream says that the server has sent all that it wanted to send, which a connection of HTTP/1.1 cannot say. HTTP/2 keeps the rule (RFC 9113 §8.1.1).
- **Who does so**: Chromium 159.0.8154.112 and Firefox 162.0.2, on Jan 2 2027. WebKit's build for Linux has no HTTP/3.
- **Approval**: vjeux, Jan 1 2027: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong. Write down the spec" (spec 002 FR1).
- **Tests**: `Net.Test.Http3.lengths_of_http3`; `rfc9114/4.1.2/9` of `cargo xtask conformance net/examples`.

### A response of HTTP/3 may have `te: trailers` (RFC 9114 §4.2)

- **The reference**: a message with a field of its connection is malformed, and “The only exception to this is the TE header field, which MAY be present in an HTTP/3 request header”.
- **Here**: a response whose `te` says `trailers` is taken, without that field. With any other value it is malformed.
- **Why**: it says nothing that a client could go by.
- **Who does so**: Chromium 159.0.8154.112 and Firefox 162.0.2, on Jan 2 2027. WebKit's build for Linux has no HTTP/3.
- **Approval**: vjeux, Jan 1 2027: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong. Write down the spec" (spec 002 FR1).
- **Tests**: `Net.Test.Http3.values_of_http3`; `rfc9114/4.2/9`.

### Values of HTTP/3 may have control characters, and a blank in front (RFC 9114 §10.3)

- **The reference**: “Any request or response that contains a character not permitted in a field value MUST be treated as malformed”, and RFC 9110 permits no control character but HTAB, and no blank at either end.
- **Here**: only a NUL, a CR and an LF make a response malformed. Other control characters stay in the value, and blanks at its ends go.
- **Why**: these three are what could make two fields of one where somebody writes the message down for HTTP/1.1.
- **Who does so**: Chromium 159.0.8154.112 and Firefox 162.0.2, on Jan 2 2027. WebKit's build for Linux has no HTTP/3.
- **Approval**: vjeux, Jan 1 2027: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong. Write down the spec" (spec 002 FR1).
- **Tests**: `Net.Test.Http3.values_of_http3`; `rfc9114/10.3/6`.

### A client of HTTP/3 sends a request that is larger than the server says it takes (RFC 9114 §4.2.2)

- **The reference**: an implementation that knows the peer's limit “SHOULD NOT send an HTTP message header that exceeds the indicated size”.
- **Here**: it is sent, and the server says what it makes of it. Whoever asks can see the limit before (`Connection.peer`).
- **Why**: a request that is not sent has no answer that could say why, as 431 does.
- **Who does so**: Chromium 159.0.8154.112 and Firefox 162.0.2, on Jan 2 2027. WebKit's build for Linux has no HTTP/3.
- **Approval**: vjeux, Jan 1 2027: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong. Write down the spec" (spec 002 FR1).
- **Tests**: `Net.Test.Http3.requests_of_http3`; `rfc9114/4.2.2/6`.

## WebAssembly

The reference is the source of the core specification in SpecTec, at the commit of the W3C draft of Dec 11 2026. Where it leaves a function to the document, the reference is the document's chapter on numerics at the same commit, `document/core/exec/numerics.rst`. Each difference here is a correction in `subprojects/wasm/spec-data/wasm/20261211/corrections.txt`, with the name in brackets: the reader reads the source as it is, byte for byte what the official tool reads, and the generated Lean is from the source and the document with these changes. The first one is in the binary format. The next twenty are in the text format, and none of them changes what a module in the binary format means; the ten after them are in the chapter on numerics, and the last one is about the form that the official tool prints. V8 and JavaScriptCore have no parser of the text format. The two that there are, the reference interpreter of the same commit and SpiderMonkey's shell of 162.0.2, read the modules of each page on Dec 29 2026 and agree with what is here; where we found that they differ from each other, the page says so. The interpreter passes all 260 files of the core suite.

### The functions of an element segment (`5.4-binary.modules.spectec`, lines 100 to 108)

- **The reference**: in the four binary forms that have the indices of functions, the instructions `ref.func` for all of them are one expression, so a segment with two functions has one element, and none of it is valid.
- **Here** ([wasm-functions-in-elements](docs/spec-issues/wasm-functions-in-elements.md)): each function is an element, with an expression of its own.
- **Why**: a segment has an expression for each element, and the text format says of the same abbreviation that it has one for each index.
- **Who does so**: V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672, for each of the four forms (in the declarative one each function is declared), and the core suite, whose segments have several functions.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 30 2026.
- **Tests**: `Wasm.Test.Corrections.each_function_is_an_element`; `corrections_have_a_page_and_an_entry`.

### Semicolons and brackets in block comments (`6.0-text.lexical.spectec`, lines 56 to 64)

- **The reference**: `(;;;)` and `(;;(;a;);)` are no comments, and `(;;(;)` is one.
- **Here** ([wasm-block-comments](docs/spec-issues/wasm-block-comments.md)): a comment can end with semicolons, and a comment inside of one is seen after a semicolon too, so the last of the three is not closed.
- **Why**: the document says that comments can be nested and that only well-bracketed uses of their delimiters are allowed.
- **Who does so**: The reference interpreter, SpiderMonkey 162.0.2, and the core suite for a comment of semicolons.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `Wasm.Test.Corrections.comments_can_end_with_semicolons`, `comments_nest_after_a_semicolon`, `comments_are_closed`; `corrections_have_a_page_and_an_entry`.

### The id of an annotation is not empty (`6.0-text.lexical.spectec`, `Tannotid`)

- **The reference**: `(@"")` is an annotation.
- **Here** ([wasm-annotation-ids](docs/spec-issues/wasm-annotation-ids.md)): it is none.
- **Why**: the core suite wants it refused, and the source has the condition for identifiers.
- **Who does so**: `annotations.wast` of the core suite, line 76, the reference interpreter and SpiderMonkey 162.0.2.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `Wasm.Test.Corrections.ids_are_not_empty`; `corrections_have_a_page_and_an_entry`.

### Brackets in an annotation are nested (`6.0-text.lexical.spectec`, `Tannot`)

- **The reference**: a bracket is a token like any other in an annotation, so `(@x ()` and `(@x))` are two.
- **Here** ([wasm-nested-annotations](docs/spec-issues/wasm-nested-annotations.md)): what is in one is a token that is no bracket, white space, or such a sequence in brackets.
- **Why**: the document allows bracketed sequences in annotations “as long as they are well-nested”.
- **Who does so**: `annotations.wast` of the core suite, lines 82 to 89, the reference interpreter and SpiderMonkey 162.0.2.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `Wasm.Test.Corrections.annotations_are_nested`, `annotation_is_balanced`; `corrections_have_a_page_and_an_entry`.

### `0.25` is a quarter (`6.1-text.values.spectec`, lines 40 and 44)

- **The reference**: each digit after the first one of a fraction is divided by the base twice, so `0.25` is 0.205.
- **Here** ([wasm-fraction-digits](docs/spec-issues/wasm-fraction-digits.md)): each digit has its place: `(d + p) / 10`, and `(h + p) / 16` in hexadecimal.
- **Why**: every number with two digits after the point has a wrong value otherwise.
- **Who does so**: The core suite, the reference interpreter and SpiderMonkey 162.0.2.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `Wasm.Test.Corrections.two_digits_are_hundredths`, `two_hexadecimal_digits`; `corrections_have_a_page_and_an_entry`.

### `1e-3` is a thousandth (`6.1-text.values.spectec`, lines 60 and 63)

- **The reference**: the exponent of a power is a natural number in SpecTec, so a number with a negative exponent has no value.
- **Here** ([wasm-negative-exponents](docs/spec-issues/wasm-negative-exponents.md)): a negative exponent divides.
- **Why**: the document computes with real numbers there.
- **Who does so**: The core suite, the reference interpreter and SpiderMonkey 162.0.2.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `Wasm.Test.Corrections.exponents_can_be_negative`; `corrections_have_a_page_and_an_entry`.

### A floating-point number needs no exponent (`6.1-text.values.spectec`, lines 59 to 63)

- **The reference**: the only production has an exponent, so `f64.const 1` has no derivation.
- **Here** ([wasm-optional-exponent](docs/spec-issues/wasm-optional-exponent.md)): the number alone is one too, decimal and hexadecimal.
- **Why**: the text before SpecTec has these productions, and the document's prose asks for no exponent.
- **Who does so**: The core suite, the reference interpreter and SpiderMonkey 162.0.2.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `Wasm.Test.Corrections.exponents_can_be_left_out`; `corrections_have_a_page_and_an_entry`.

### A plus sign in front of an integer (`6.1-text.values.spectec`, lines 30 to 35)

- **The reference**: a number with a sign is a signed one, so `(i32.const +4294967295)` has no derivation.
- **Here** ([wasm-plus-signs](docs/spec-issues/wasm-plus-signs.md)): a plus sign can stand in front of every number that is allowed without one.
- **Why**: both parsers read it so.
- **Who does so**: the reference interpreter and SpiderMonkey 162.0.2, both asked on Jan 2 2027. V8 and JavaScriptCore have no parser of the text format.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md"; Jan 1 2027: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong. Write down the spec" (spec 002 FR1).
- **Tests**: `Wasm.Test.Corrections.plus_signs_change_nothing`, `Wasm.Test.Runs.signs_of_integers`; `corrections_have_a_page_and_an_entry`.

### What has no name has none (`6.1-text.values.spectec`)

- **The reference**: nothing declares a type for the variables `id` and `field`. As SpecTec reads them, an identifier is one character or the empty string, and a context has the fields of exactly one type. `(module (func) (func $foo))` has no derivation.
- **Here** ([wasm-identifiers-are-names](docs/spec-issues/wasm-identifiers-are-names.md)): `id` is a name, and `field` an optional one.
- **Why**: the document says that “unnamed indices are associated with empty (`eps`) entries”, and nearly no module can be read otherwise.
- **Who does so**: The core suite, the reference interpreter and SpiderMonkey 162.0.2.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `Wasm.Test.Corrections.unnamed_memory`, `empty_context_is_ok`, `fields_are_unique_in_a_type`; `corrections_have_a_page_and_an_entry`.

### Parameters that are only counted have no names (`6.2-text.types.spectec`, line 165; `6.3-text.instructions.spectec`, lines 60, 115 and 120)

- **The reference**: an entry without a name is written `(eps)`, which is an entry with the empty name. Two such parameters are one name twice, and a block type with a parameter has no derivation.
- **Here** ([wasm-unnamed-locals](docs/spec-issues/wasm-unnamed-locals.md)): such an entry has no name.
- **Why**: the document says that these contexts “must only contain unnamed entries”.
- **Who does so**: The core suite, the reference interpreter and SpiderMonkey 162.0.2.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `Wasm.Test.Corrections.counted_parameters_have_no_names`; `corrections_have_a_page_and_an_entry`.

### A type use can name any function type (`6.2-text.types.spectec`, lines 161 to 171)

- **The reference**: `(type $t)` can only name a function type that is final and has no supertype.
- **Here** ([wasm-any-function-type](docs/spec-issues/wasm-any-function-type.md)): it can name every function type. Where the index is left out, the type that is found is final, as before.
- **Why**: the document asks for a final type only there.
- **Who does so**: `gc/type-subtyping.wast` of the core suite, the reference interpreter and SpiderMonkey 162.0.2.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `Wasm.Test.Corrections.open_types_can_be_used`; `corrections_have_a_page_and_an_entry`.

### A type that is not there can be named (`6.2-text.types.spectec`, lines 161 to 171; `6.1-text.values.spectec`, line 193)

- **The reference**: `(func (type 4))` has no derivation where there is no type 4, or where it is no function type, since the type use looks the parameters up. The same holds for the index of a field. Such a module would be malformed.
- **Here** ([wasm-unknown-types](docs/spec-issues/wasm-unknown-types.md)): it is read, and is not valid. With parameters or results beside it, such a type use has no derivation, as before, and neither has a function of such a type with a local that has a name.
- **Why**: the core suite wants 11 such modules invalid and not malformed, and one with a parameter beside it malformed.
- **Who does so**: The core suite, the reference interpreter and SpiderMonkey 162.0.2. A function with a named local is read by SpiderMonkey, and refused by the interpreter and here.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `Wasm.Test.Corrections.unknown_types_can_be_used`, `unknown_types_have_no_parameters`, `unknown_types_can_have_locals`, `named_locals_need_a_function_type`, `fields_of_unknown_types`; `corrections_have_a_page_and_an_entry`.

### `(param)` declares no parameters (`6.2-text.types.spectec`, lines 88, 94 and 161 to 171; `6.3-text.instructions.spectec`, lines 56 to 60)

- **The reference**: the grammars have the rules for abbreviations beside the others. Taken as one more rule each, they refuse `(type 0) (param)` where the type 0 has a parameter, and give `(block (param))` a function type.
- **Here** ([wasm-empty-groups](docs/spec-issues/wasm-empty-groups.md)): a group without types stands for nothing, so the first is the type 0, and the block has no function type.
- **Why**: the document says it: abbreviations are expanded “before applying the core grammar rules to construct the abstract syntax”.
- **Who does so**: the reference interpreter in both (Jan 2 2027), and SpiderMonkey 162.0.2 in the block; it refuses the first, which is a row in `docs/disagreements.md`. V8 and JavaScriptCore have no parser of the text format.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". The text itself asks for it.
- **Tests**: `Wasm.Test.Corrections.empty_groups_declare_nothing`, `Wasm.Test.Runs.empty_groups_are_nothing`, `Wasm.Test.Runs.type_uses_are_refused_for_a_reason`; `corrections_have_a_page_and_an_entry`.

### Two parameters of one name where nothing can use them (`6.2-text.types.spectec`, lines 166 to 171)

- **The reference**: the parameters of a type use have different names, also in an import and in a tag.
- **Here** ([wasm-repeated-parameters](docs/spec-issues/wasm-repeated-parameters.md)): only those of a function with a body do.
- **Why**: both parsers read it so, and the source itself takes such names in a function type, where nothing can use them either.
- **Who does so**: the reference interpreter and SpiderMonkey 162.0.2, both asked on Jan 2 2027. V8 and JavaScriptCore have no parser of the text format.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md"; Jan 1 2027: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong. Write down the spec" (spec 002 FR1).
- **Tests**: `Wasm.Test.Corrections.parameters_can_have_one_name`, `Wasm.Test.Runs.type_uses_are_refused_for_a_reason`; `corrections_have_a_page_and_an_entry`.

### `select` and a block without a type have one meaning (`6.3-text.instructions.spectec`, lines 50 and 56 to 60)

- **The reference**: the grammars give two meanings to `select`, the instruction without types and the one with a list of no types, and two to a block without a type, no type and the index of the function type without parameters and results.
- **Here** ([wasm-one-meaning](docs/spec-issues/wasm-one-meaning.md)): each has the first one.
- **Why**: the document says it of blocks: such a type use “is not regarded as an abbreviation for an inline function type”. And it has one attribute for each production.
- **Who does so**: the reference interpreter and SpiderMonkey 162.0.2, both asked on Jan 2 2027, and `select.wast` of the core suite. V8 and JavaScriptCore have no parser of the text format.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". The text itself asks for it of blocks.
- **Tests**: `Wasm.Test.Corrections.one_meaning`; `corrections_have_a_page_and_an_entry`.

### A table without an initializer has one meaning (`6.4-text.modules.spectec`, lines 33 to 41)

- **The reference**: the grammar gives two meanings to `(table 1 funcref)`: a table whose elements are null, and one whose expression has no instructions, which is never valid.
- **Here** ([wasm-omitted-initializer](docs/spec-issues/wasm-omitted-initializer.md)): it has the first one.
- **Why**: the document says what an omitted expression defaults to, and has one attribute for each production.
- **Who does so**: the reference interpreter and SpiderMonkey 162.0.2, both asked on Jan 2 2027. V8 and JavaScriptCore have no parser of the text format.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". The text itself asks for it.
- **Tests**: `Wasm.Test.Corrections.every_table_has_an_initializer`; `corrections_have_a_page_and_an_entry`.

### A block without a name counts for the labels (`6.3-text.instructions.spectec`, line 8)

- **The reference**: a block without a name adds no entry to the labels, so in `(block $l (block (br $l)))` the branch leaves the inner block.
- **Here** ([wasm-unnamed-labels](docs/spec-issues/wasm-unnamed-labels.md)): it adds an entry without a name, and the branch leaves the outer block.
- **Why**: the document says that the new entry “effectively shifts all existing labels up by one”.
- **Who does so**: The core suite, with at least 53 such branches, the reference interpreter and SpiderMonkey 162.0.2.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `Wasm.Test.Corrections.unnamed_blocks_count`; `corrections_have_a_page_and_an_entry`.

### Folded instructions and others can be mixed (`6.3-text.instructions.spectec`, lines 19 to 24)

- **The reference**: either all instructions of a sequence are folded or none is.
- **Here** ([wasm-mixed-instructions](docs/spec-issues/wasm-mixed-instructions.md)): each can follow each.
- **Why**: the document says that a folded instruction “can appear anywhere a regular instruction can”.
- **Who does so**: `token.wast` of the core suite, the reference interpreter and SpiderMonkey 162.0.2.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `Wasm.Test.Corrections.instructions_can_be_mixed`; `corrections_have_a_page_and_an_entry`.

### An `if` without an `else` has its label (`6.3-text.instructions.spectec`, lines 89 and 90)

- **The reference**: the instructions of such an `if` are read without its label, so `if $l br $l end` has no derivation.
- **Here** ([wasm-label-of-an-if](docs/spec-issues/wasm-label-of-an-if.md)): they are read with it.
- **Why**: the rule for the whole `if` has it, and the short form stands for that.
- **Who does so**: `labels.wast` of the core suite, the reference interpreter and SpiderMonkey 162.0.2.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `Wasm.Test.Corrections.if_has_its_label`; `corrections_have_a_page_and_an_entry`.

### Whether the imports come first has one answer (`6.4-text.modules.spectec`, lines 314 to 319)

- **The reference**: `$ordered` is true and false of two imports, and true of an import, a function and an import.
- **Here** ([wasm-imports-first](docs/spec-issues/wasm-imports-first.md)): it is true exactly where no import follows a tag, a global, a memory, a table or a function.
- **Why**: that is what the document says it checks.
- **Who does so**: `imports.wast` of the core suite, the reference interpreter and SpiderMonkey 162.0.2.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `Wasm.Test.Corrections.imports_come_first`, for all declarations; `corrections_have_a_page_and_an_entry`.

### An element segment without `func` can have a name (`6.4-text.modules.spectec`, lines 99 to 101)

- **The reference**: this short form is the only one without an optional identifier, so `(elem $e (i32.const 0) $f)` has no derivation.
- **Here** ([wasm-named-elements](docs/spec-issues/wasm-named-elements.md)): it has one.
- **Why**: the text before SpecTec has it.
- **Who does so**: `elem.wast` of the core suite, the reference interpreter and SpiderMonkey 162.0.2.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `Wasm.Test.Corrections.short_segments_can_have_names`; `corrections_have_a_page_and_an_entry`.

### Exports, data and elements inside a declaration (`6.4-text.modules.spectec`, lines 167 to 250)

- **The reference**: no grammar of a module leads to `(func (export "a"))`, `(memory (data "a"))` or `(table funcref (elem 0))`, as the source says itself of the exports; and one byte of data would need 16 pages.
- **Here** ([wasm-inline-declarations](docs/spec-issues/wasm-inline-declarations.md)): such a declaration stands for several, which name what they declare by its index. An export comes before what it exports. Functions inside of a table have the type of the table.
- **Why**: the document has them, and most modules that people write.
- **Who does so**: The core suite, the reference interpreter and SpiderMonkey 162.0.2, whose order of exports this is.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `Wasm.Test.Corrections.functions_can_be_exported` and the same for the other four kinds, `memories_can_have_data`, `tables_can_have_elements`, `tables_can_have_functions`, `modules_can_have_inline_declarations`; `corrections_have_a_page_and_an_entry`.

### The bits of a number from the last to the first (`numerics.rst`, line 406)

- **The reference**: the bits at the places N - i for i from 0 to N, which are N + 1, and the first of them is not there.
- **Here** ([wasm-bit-reversal](docs/spec-issues/wasm-bit-reversal.md)): those at N - 1 - j for j below N.
- **Why**: the prose says “bitwise reversal”, and the places of a sequence count from 0.
- **Who does so**: The core suite, V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers the corrections of this chapter whose witnesses agree, Dec 29 2026.
- **Tests**: `Wasm.Test.Corrections.bits_are_reversed`; `corrections_have_a_page_and_an_entry`.

### Two Q15 numbers are multiplied with their signs (`numerics.rst`, line 934)

- **The reference**: `\iq15mulrsats` multiplies two numbers without signs and shifts in 16 bits.
- **Here** ([wasm-q15-product](docs/spec-issues/wasm-q15-product.md)): it multiplies what they are with their signs, and shifts in 32 bits.
- **Why**: it is the operator for signed numbers, and the product needs 31 bits.
- **Who does so**: The core suite, V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers the corrections of this chapter whose witnesses agree, Dec 29 2026.
- **Tests**: `Wasm.Test.Corrections.products_have_a_sign`; `corrections_have_a_page_and_an_entry`.

### An operation can give more than one NaN (`numerics.rst`, lines 1060 to 1064)

- **The reference**: the first clause of `\nans` always applies, and gives the positive canonical NaN, in every profile.
- **Here** ([wasm-nan-order](docs/spec-issues/wasm-nan-order.md)): the clauses for the full language come first, and that one is for the deterministic profile.
- **Why**: the prose says that the sign is non-deterministic, and that only the deterministic profile has one NaN.
- **Who does so**: the core suite, which allows both signs, and V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672, which give NaNs with a minus sign.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers the corrections of this chapter whose witnesses agree, Dec 29 2026.
- **Tests**: `Wasm.Test.Corrections.nans_are_several`; `corrections_have_a_page_and_an_entry`.

### A fused multiply-add of infinities and zeroes (`numerics.rst`, lines 1281 to 1299)

- **The reference**: `\fma` has no clause for zero times an infinity in that order, none for an infinite product or an infinite third operand, and gives +0 for `-0 · 2 + -0`.
- **Here** ([wasm-fma-cases](docs/spec-issues/wasm-fma-cases.md)): it has these clauses: a NaN, the infinity, and -0.
- **Why**: the prose has the first one; for the others the document says that the operation is the one of IEEE 754, and `\fmul` and `\fadd` have them.
- **Who does so**: V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672. The core suite has no such operands.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers the corrections of this chapter whose witnesses agree, Dec 29 2026.
- **Tests**: `Wasm.Test.Corrections.zero_times_infinity`, `products_can_be_infinite`, `zeroes_keep_their_sign`; `corrections_have_a_page_and_an_entry`.

### A truncated negative number is one of its type (`numerics.rst`, lines 1867 and 1911)

- **The reference**: `\truncs` gives -1, and `\truncsats` gives -2^31 for minus infinity, which are no numbers from 0 to 2^32 - 1.
- **Here** ([wasm-signed-truncation](docs/spec-issues/wasm-signed-truncation.md)): 2^32 - 1 and 2^31, which are read as those.
- **Why**: the other clause of `\truncsats` and its prose have that.
- **Who does so**: The core suite, V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers the corrections of this chapter whose witnesses agree, Dec 29 2026.
- **Tests**: `Wasm.Test.Corrections.truncated_numbers_have_a_sign`; `corrections_have_a_page_and_an_entry`.

### A canonical NaN stays canonical in another width (`numerics.rst`, lines 1930 and 1953)

- **The reference**: `\promote` and `\demote` ask whether the payload is the canonical one of the width that they lead to.
- **Here** ([wasm-nan-width](docs/spec-issues/wasm-nan-width.md)): whether it is that of the width that the number has.
- **Why**: the prose says “if z is a canonical NaN”.
- **Who does so**: The core suite, V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers the corrections of this chapter whose witnesses agree, Dec 29 2026.
- **Tests**: `Wasm.Test.Corrections.nans_keep_being_canonical`; `corrections_have_a_page_and_an_entry`.

### The NaN of a relaxed minimum has a sign (`numerics.rst`, lines 2403, 2404, 2432 and 2433)

- **The reference**: `\frelaxedmin` and `\frelaxedmax` can give `\NAN(n)`, a magnitude without a sign.
- **Here** ([wasm-relaxed-nan-sign](docs/spec-issues/wasm-relaxed-nan-sign.md)): the NaN that they got, with its sign.
- **Why**: a number has a sign and a magnitude.
- **Who does so**: V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672, wherever they give that NaN.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers the corrections of this chapter whose witnesses agree, Dec 29 2026.
- **Tests**: `Wasm.Test.Corrections.relaxed_nans_have_a_sign`; `corrections_have_a_page_and_an_entry`.

### A relaxed truncation can give every number out of range (`numerics.rst`, lines 2482 and 2505; `3.1-numerics.scalar.spectec`; `3.2-numerics.vector.spectec`)

- **The reference**: the second choice is a set **R** that nothing defines, and the source's function can only give one result or none.
- **Here** ([wasm-relaxed-truncation](docs/spec-issues/wasm-relaxed-truncation.md)): it is the set of all numbers of the type, and the function gives a sequence.
- **Why**: [#1906](https://github.com/WebAssembly/spec/issues/1906) put **R** in the place of fixed values, and in [#2269](https://github.com/WebAssembly/spec/issues/2269) an editor of the specification says that it is the set of the real numbers. Whether two calls can give two of them is open there, and here they can, as the notes of the text have it; the page has both readings.
- **Who does so**: SpiderMonkey 162.0.2 and JavaScriptCore 331672, which give numbers that nothing else would allow. The core suite has no such operands.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers the corrections of this chapter whose witnesses agree, Dec 29 2026.
- **Tests**: `Wasm.Test.Corrections.relaxed_truncation`; `corrections_have_a_page_and_an_entry`.

### The first lane is the lowest bit of a mask (`numerics.rst`, line 2049)

- **The reference**: the document puts the lanes behind 32 - m zeroes, which makes the first one the highest bit.
- **Here** ([wasm-bitmask-order](docs/spec-issues/wasm-bitmask-order.md)): it is the lowest, as in the source.
- **Why**: the document and the source are of one specification and contradict each other.
- **Who does so**: The core suite, V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers the corrections of this chapter whose witnesses agree, Dec 29 2026.
- **Tests**: `Wasm.Test.Corrections.first_lane_is_lowest`; `Wasm.Document.ivbitmask_`, for all vectors; `corrections_have_a_page_and_an_entry`.

### Narrowing takes both vectors (`numerics.rst`, line 2277)

- **The reference**: the document joins the lanes of the first vector with themselves.
- **Here** ([wasm-narrow-second-vector](docs/spec-issues/wasm-narrow-second-vector.md)): with those of the second one, as in the source.
- **Why**: the document and the source are of one specification and contradict each other.
- **Who does so**: The core suite, V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers the corrections of this chapter whose witnesses agree, Dec 29 2026.
- **Tests**: `Wasm.Test.Corrections.both_vectors_are_narrowed`; `Wasm.Document.vnarrowop__`, for all vectors; `corrections_have_a_page_and_an_entry`.

### `80 7F` is -128 (`5.1-binary.values.spectec`, line 16; `6.1-text.values.spectec`, lines 40, 44, 48 and 52)

- **The reference**: the form of the source that the official tool prints converts what is added to a natural number into one. A negative number of more than one byte has no value there, and neither has `1.5` in the text format. The source itself is right.
- **Here** ([wasm-conversions-in-sums](docs/spec-issues/wasm-conversions-in-sums.md)): such a sum is computed in the integers or in the rational numbers, as the source is written.
- **Why**: -1 is no natural number, and the source says `2^7 * i` of an integer `i`.
- **Who does so**: the core suite, which wants -1 for `FF 7F`; V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672, which give -1 for that and -128 for `80 7F`.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 29 2026.
- **Tests**: `Wasm.Test.Conversions.negative_numbers_have_several_bytes`, `sN_differs`, `rest_of_a_fraction`, `fraction_of_a_number`; `cargo xtask gen`, which stops at a conversion of which no theorem says that it changes nothing.

## WebAssembly JavaScript Interface

The reference is the W3C's Candidate Recommendation Draft of Dec 11 2026, and for one entry the Web API's of the same day. Each difference here is a correction in `spec-data/wasm-js-api/20261211/corrections.txt`, or in the Web API's file where the entry says so, and holds in every profile unless its entry names one that does otherwise. The engines are V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672, run on Dec 30 2026 where an entry has no other day.

### WebAssembly keeps -0 for JavaScript (§5.6, ToJSValue, steps 5.3 and 6.3)

- **The reference**: a float becomes 𝔽 of the mathematical value that it stands for, and that of -0 is 0, so +0𝔽 comes out.
- **Here** ([wasm-js-negative-zero](docs/spec-issues/wasm-js-negative-zero.md)): the float is the Number.
- **Who does so**: all three engines, for `f32` and `f64`, in globals and in the results of functions.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### A memory without an object can grow (§5.3, “refresh the memory buffer”, step 2)

- **The reference**: asserts that the grown memory is in the Memory object cache. One that a module neither imports nor exports never is, and an exported one isn't yet while the start function runs.
- **Here** ([wasm-js-memory-without-an-object](docs/spec-issues/wasm-js-memory-without-an-object.md)): without an object there is no buffer to refresh, and the algorithm ends.
- **Why**: read as written, `memory.grow` stops the run for such a memory.
- **Who does so**: all three engines.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### There is one store, and a conversion can change it (§4 “associated store”; §5.4, `grow`, step 3)

- **The reference**: an operation of the core takes a store and returns another one. A step that reads the agent's store, converts a value of the program and puts back a store that was made of the first one loses all that the conversion changed.
- **Here** ([wasm-js-store-is-a-value](docs/spec-issues/wasm-js-store-is-a-value.md)): the agent has one store, on which every operation works as it is then, and `Table.prototype.grow` returns the size that the table had when it grew.
- **Why**: read as written, a table loses entries, and a global its value, while objects still have addresses that are no longer there.
- **Who does so**: all three engines, for `grow`, `get` and `set` of a table, the setter of a global, the call of an Exported Function and the constructor of `Exception`.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### The numbers of a descriptor are converted as they are read (§5.3 and §5.4, the constructors, steps 2 to 5)

- **The reference**: `initial` and `maximum` are of type `any`, so all members of the descriptor are read before AddressValueToU64 converts the first number. The members of a dictionary are read in lexicographical order (Web IDL §3.2.17, step 4.1), so `address` comes before `element`.
- **Here** ([wasm-js-order-of-a-descriptor](docs/spec-issues/wasm-js-order-of-a-descriptor.md)): a number is converted before the next member is read, and `element` comes first. The corrections are in `corrections.txt` of this text and of Web IDL.
- **Why**: the specification's own tests assert both, “Order of evaluation for descriptor” for `Memory` and for `Table`.
- **Who does so**: all three engines for the numbers, V8 and SpiderMonkey for `element` (Jan 1 2027).
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `suite wasm/js-api`, `memory/constructor` and `table/constructor`.

### WebAssembly does not catch a trap that has been through JavaScript (§5.6, “create a host function”, step 3.11; §7)

- **The reference**: what a function of JavaScript throws is an exception for the WebAssembly that called it, also the `RuntimeError` of a trap further in, and a handler catches it. §7 says that WebAssembly has no way to catch a trap. By the notes of the proposal for exceptions (JS API, Traps) no error of a trap is caught, whatever trapped.
- **Here** ([wasm-js-traps-through-javascript](docs/spec-issues/wasm-js-traps-through-javascript.md)): the error of a trap and that of a full stack end the run of WebAssembly wherever JavaScript throws them, and no handler sees them. So it is for an import that waits for a promise, too. The error of an active segment that goes beyond its memory or its table is caught, although that is a trap.
- **Why**: for a trap the three engines agree against the steps, and §7 and the notes say the same as they do. For a full stack the notes say so, and SpiderMonkey departs from them when the error is thrown again. For an active segment the three engines agree against the notes.
- **Who does so**: all three engines for a trap and for an active segment; V8 and JavaScriptCore for a full stack, and SpiderMonkey where it comes (Jan 2 2027, found by `cargo xtask differential wasm/js-promise-integration`).
- **Approval**: vjeux's rule above, Dec 28 2026, and his words of Jan 1 2027: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong."
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `held/webassembly_catches_no_trap`; `differential wasm/js-promise-integration`.

### The results have their members as they are declared (§5, `instantiate`; §5.1, `Module.exports` and `Module.imports`)

- **The reference**: a dictionary becomes an object whose properties come in the lexicographical order of its members (Web IDL §3.2.17, step 3.1): `instance`, `module`, and `kind`, `module`, `name`.
- **Here** ([wasm-js-order-of-results](docs/spec-issues/wasm-js-order-of-results.md)): `module`, `instance`, and `module`, `name`, `kind`, as the text declares them. The correction is in `corrections.txt` of Web IDL, and holds for these three dictionaries only.
- **Why**: the three engines agree against the text.
- **Who does so**: all three engines, and Chromium (Jan 1 2027).
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `differential wasm/js-api`.

### A table says first that it has no such place (§5.4, `get` and `set`, steps 4 to 9)

- **The reference**: a value that is none of the type of the elements is a *TypeError* before the table is asked for the place, and so is every call when the elements are exceptions.
- **Here** ([wasm-js-index-before-a-value](docs/spec-issues/wasm-js-index-before-a-value.md)): the index is converted, an index that the table does not have is a *RangeError*, and then come the other steps.
- **Why**: the three engines agree against the text.
- **Who does so**: all three engines, and Chromium (Jan 1 2027).
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `differential wasm/js-api`.

### A String names no builtins (§5, `WebAssemblyCompileOptions`)

- **The reference**: `builtins` is a sequence, and a String is none, so `{ builtins: "js-string" }` is a *TypeError* (Web IDL §3.2.21, step 1).
- **Here** ([wasm-js-builtins-in-a-string](docs/spec-issues/wasm-js-builtins-in-a-string.md)): it is an empty list.
- **Why**: the three engines agree against the text. For other values that are no list they don't, and the text stands.
- **Who does so**: all three engines, and Chromium (Jan 1 2027).
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `differential wasm/js-api`.

### A module that is compiled already can have options beside it (§5, `instantiate`)

- **The reference**: only the declaration with bytes has a third argument, so a call with a module and three arguments rejects its promise with a *TypeError* (Web IDL §3.6).
- **Here** ([wasm-js-options-beside-a-module](docs/spec-issues/wasm-js-options-beside-a-module.md)): the other declaration has one, too, which no step looks at (`spec-data/wasm-js-api/20261211/corrections-idl.txt`).
- **Why**: the specification's own test asserts it, `constructor/instantiate`, “stray argument: Module argument”.
- **Who does so**: all three engines, when the argument is an object (Jan 1 2027).
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `suite wasm/js-api`, `constructor/instantiate`.

### A global of type `exnref` that gets no `Global` (§5, “read the imports”, step 6.6.2.3)

- **The reference**: a value that is no `Global` is a `LinkError` for a global of type `v128`. For `exnref` and `(ref exn)` nothing is said, and ToWebAssemblyValue asserts that it is never asked for them.
- **Here** ([wasm-js-exnref-imports](docs/spec-issues/wasm-js-exnref-imports.md)): a `LinkError` for these types too. `Table.prototype.grow` with a value, which breaks the same assertion, is a `TypeError` for a table of them, like `set`.
- **Why**: read as written, such an import stops the run at the assertion.
- **Who does so**: V8 and JavaScriptCore, run on Dec 31 2026. SpiderMonkey throws a `TypeError` for both types, and for `v128` too, against the words of the text, unless the value is *null*. Its profile is to do the same, which it does not yet ([disagreements](docs/disagreements.md#webassembly-javascript-interface), `wasm/globals-without-a-javascript-value`). WPT's `wasm/jsapi` has no test of it.
- **Approval**: the rule above for a text that contradicts itself (Dec 31 2026), by the coordinator's decision of the same day: the assertion of ToWebAssemblyValue holds only when these steps refuse the value first, and each refusal of a value in step 6.6.2 is a `LinkError`, that of `v128` by name.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `tests/profiles/wasm/globals-without-a-javascript-value.js`.

### `customSections` gives what stands behind the name (§5.1, `customSections`, step 3.3.1)

- **The reference**: the buffer has the bytes that the production `customsec` matches, which begin at the id of the section.
- **Here** ([wasm-js-custom-sections](docs/spec-issues/wasm-js-custom-sections.md)): it has the bytes behind the name.
- **Who does so**: all three engines, run on Dec 31 2026, and the suite asserts it (`wasm/jsapi/module/customSections.any.js`).
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### A clone of a module has its bytes (WebAssembly Web API §3, the serialization steps, step 2, and the deserialization steps, step 1)

- **The reference**: the steps give the bytes to a sub-serialization, which takes a JavaScript value (HTML §2.7.3), and a byte sequence is none.
- **Here** ([bytes-of-a-cloned-module](docs/spec-issues/bytes-of-a-cloned-module.md)): the bytes are kept as they are. The corrections are in `spec-data/wasm-web-api/20261211/corrections.txt`, and hold in every profile.
- **Why**: read as written, `structuredClone(module)` ends the run.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 1 2027, clone a module.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; `objects_of_the_platform_are_cloned` in `lean/Run/StructuredTest.lean`.

### A source that is no `Response` rejects the promise (WebAssembly Web API, §2, “compile a potential WebAssembly response”, step 2)

- **The reference**: the value of the promise is converted to a `Response` inside of the reaction. When that throws, the promise that the program has got stays pending.
- **Here** ([wasm-web-source-without-a-response](docs/spec-issues/wasm-web-source-without-a-response.md)): it is rejected with the `TypeError` of the conversion. The correction is in `spec-data/wasm-web-api/20261211/corrections.txt`.
- **Who does so**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, run on Dec 31 2026, for `compileStreaming` and `instantiateStreaming`. The suite asserts it (`wasm/webapi/invalid-args.any.js`).
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### Compilation asks the host first (WebAssembly's proposal for Content Security Policy, `document/js-api/index.bs`, The WebAssembly Namespace)

- **The reference**: the published text asks nobody. The proposal at its commit of Jun 23 2026 asks in “compile a WebAssembly module” and once more in `instantiate`, so that `validate` would throw, `instantiate` ask twice, and `compileStreaming` ask only behind its checks of the response.
- **Here** ([wasm-js-asks-to-compile](docs/spec-issues/wasm-js-asks-to-compile.md)): `new Module`, `compile`, `instantiate` with bytes, `compileStreaming` and `instantiateStreaming` ask once, as the first of their steps, and `validate` does not.
- **Who does so**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, run on Dec 31 2026 with a policy that blocks; Chromium and Firefox also with one that only reports, which shows how often each call asks.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### WebAssembly that waits for a promise (WebAssembly's proposal for JavaScript Promise Integration, `document/js-api/index.bs`, JavaScript Promise Integration, 16 to 19, and Exported Functions, 4 to 7)

- **The reference**: the proposal at its commit of Jun 23 2026. Its steps give the program a Record in the place of the promise, reject with the core's exception, throw the promise and not what it was rejected with, and convert a Completion Record. Their exceptions have no address, and `v128` and `exnref` end at an assertion.
- **Here** ([wasm-js-promise-integration](docs/spec-issues/wasm-js-promise-integration.md)): the program gets the promise, fulfilled with the converted result or rejected with the value that JavaScript has for the exception. WebAssembly can catch what the promise was rejected with, what the function threw and what the conversion threw. `v128` and `exnref` are a `TypeError` before the call.
- **Who does so**: all three engines, asked on Dec 31 2026. SpiderMonkey calls the function before it refuses a `v128` among the results.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### Imports of one WebAssembly module from another (WebAssembly's proposal for ECMAScript modules, `document/js-api/index.bs`, Integration with ECMAScript modules)

- **The reference**: the proposal at its commit of Dec 16 2026. ExecuteModule wants the type that is asked for to be a subtype of the exported one, and takes the exported one from the module's declarations. Its Records have fields and values that ES2026 does not have, and names where ES2026 has ModuleRequest Records.
- **Here** ([wasm-modules-in-a-graph](docs/spec-issues/wasm-modules-in-a-graph.md)): what is exported has to match what is asked for, by the type that it has when the import is read, so that a memory that has grown counts with its pages. The Records and requests are those of ES2026.
- **Who does so**: both engines that load such modules, Node 26.15.1 and JavaScriptCore 331672, run on Dec 31 2026.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### Buffers of a shared memory (the threads proposal, `document/js-api/index.bs`, Memories, 6, 8, 12, 17 and 19)

- **The reference**: the proposal at its commit of Jul 30 2026, cited by section and place. A growable buffer of a shared memory has no block with its length, so ECMA-262 takes it for no growable one; `toFixedLengthBuffer` gives back a growable buffer; and growing a buffer that no memory has as its object stops the run.
- **Here** ([wasm-js-shared-memories](docs/spec-issues/wasm-js-shared-memories.md)): a growable buffer has the block with the length, `toFixedLengthBuffer` makes one of fixed length, growing finds the memory by its block, and a buffer that is no memory's is left to ECMA-262.
- **Who does so**: all three engines, asked on Dec 31 2026.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

## WebAssembly's proposals

The reference for each is the proposal's own document or source at its pin. Each difference is in the change that brings the proposal into the core's source, `subprojects/wasm/spec-data/wasm/20261211/proposals.txt`. None of them is in what release 3.0 has.

### The opcodes of wide arithmetic (`5.3-binary.instructions`, `Binstr/num-wide`), and two slips beside them

- **The reference**: `0xFC` 13 to 16 in the proposal's source, which are four other instructions of release 3.0. The proposal's own overview has 19 to 22, so its two parts disagree.
- **Here** ([wasm-wide-arithmetic](docs/spec-issues/wasm-wide-arithmetic.md)): 19 to 22. The page has the two others that the results show, a number of 64 bits where one of 128 has to be, and one result where there are two. The third one no program can see: it is in [open-points](docs/open-points.md#webassemblys-proposals).
- **Who does so**: SpiderMonkey 162.0.2 and JavaScriptCore 331672, both without a flag, run on Dec 31 2026. They validate a module with each of the four numbers of the overview and give the sum, the difference and the two products, and to both 13 to 16 are `elem.drop`, `table.copy`, `table.grow` and `table.size`. V8 (Node 26.15.1) has no such proposal and refuses the modules, so its profile is without it (spec 016 FR4).
- **Approval**: vjeux's rule above, Dec 28 2026. The decisions inbox, Dec 31 2026: it covers a proposal where every engine that has it agrees.
- **Tests**: `Wasm.Test.Proposals.wide_arithmetic`, `Wasm.Sentences.wide_addition`, `wide_subtraction`, `wide_multiplication`.

### Several imports with one type have no identifier (the proposal for compact imports, `6.4-text.modules.spectec`, lines 142 to 144)

- **The reference**: the identifier of an external type that stands behind several items is that of each of the imports.
- **Here** ([wasm-one-type-for-several-imports](docs/spec-issues/wasm-one-type-for-several-imports.md)): there can't be one, also where there is one item or none.
- **Why**: the proposal's own tests want it refused, with the words “Shared-type form does not allow identifiers”.
- **Who does so**: SpiderMonkey 162.0.2, asked on Jan 2 2027, which alone has the proposal and a parser of the text format.
- **Approval**: vjeux's rule above, Dec 28 2026. The decisions inbox, Dec 31 2026: it covers a proposal where every engine that has it agrees.
- **Tests**: `Wasm.Test.Proposals.one_type_has_no_name`; the three texts are in the suite `wasm/proposals`.

### How far a delegated exception goes (the document on legacy exceptions, `exec.rst`), and three slips beside it

- **The reference**: by the formula `delegate 1` throws inside of block 0. A clause that catches everything has a tag, a clause holds the address of its tag and is compared as if it were an index, and what comes out of a call is the address of the tag.
- **Here** ([wasm-legacy-exceptions](docs/spec-issues/wasm-legacy-exceptions.md)): it throws outside of block 0, as the index says; a clause has the index of its tag, or none; and the exception comes out. What the page has of the text format, no engine shows: it is in [open-points](docs/open-points.md#webassemblys-proposals).
- **Who does so**: V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672, run on Dec 31 2026, for all four; and the suite beside the document.
- **Approval**: vjeux's rule above, Dec 28 2026. Coordinator's decision that it covers this case, Dec 31 2026.
- **Tests**: `Wasm.Test.Proposals.legacy_exceptions`.

### Lengths, waits and results of shared memories (the threads proposal, `document/core/`)

- **The reference**: a new shared memory has its length in pages, and accesses compare it with bytes; its type gets a length in bytes, where limits are in pages; it grows above its maximum; a read-modify-write gives the new value; a wait without an end runs out of time at once; and waking gives the length of the memory. In each of these the proposal says something else in another place, which the page names.
- **Here** ([wasm-threads-slips](docs/spec-issues/wasm-threads-slips.md)): a length is in bytes and a type in pages, a memory grows to its maximum, the value that was read is given, such a wait ends only when somebody wakes the thread, and a wake gives the number of threads. What the page has beside these and no program can see is in [open-points](docs/open-points.md#webassemblys-proposals).
- **Who does so**: V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672, run on Dec 31 2026 with a program for each place, the wait with a second thread.
- **Approval**: vjeux's rule above, Dec 28 2026. Coordinator's decision that it covers this case, Dec 31 2026.
- **Tests**: `Wasm.Test.Proposals.threads`, `waiting_alone_traps`, `Wasm.Test.Threads.a_lock_has_one_owner`.

## AV1

The reference is AV1's specification, last modified on 2023-06-12. It may not be quoted here, so an entry says in our words what is there, with its section. A slip of the text is a correction in `subprojects/codecs/crates/codecs-notation/src/corrections.txt`, or in `readings.txt` beside it for a sentence, by its place and with the name of its page: the reader reads the text as it is, prints it back with its slips, and the generated Lean is from the text with these changes. What decoders do otherwise than a clear text is in [docs/disagreements.md](docs/disagreements.md#av1): it is a rule of our decoder, and the text's rules are the default.

### Marks that do not match in pseudo-code (AV1 §5.11.15, §5.11.45, §8.3.2, §9.3)

- **The reference**: two closing marks too many, and one closing brace and one comma too few.
- **Here** ([av1-braces](docs/spec-issues/av1-braces.md)): the four pieces without them, and with those that are missing.
- **Why**: the pieces have no meaning by the text's own rules (§4.8). A mark in another place gives the same function, or one that streams tell apart.
- **Who does so**: libdav1d 1.5.4 and libaom 3.15.3, run on Dec 30 2026 on dav1d's test data. The page has two streams that decode to their samples with these readings alone.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 30 2026.
- **Tests**: the suite `codecs/av1`, with both streams of the page; `slips_are_corrected`, `corrections_of_av1_have_a_page_and_an_entry`; `cargo xtask gen --check` (every piece prints back, and every table has its sizes); the suite `codecs/notation`.

### Wrong names and signs in the processes (AV1 §7.11.2.4, §7.11.3.3, §7.11.3.6, §7.16, §7.18.2, §7.18.3.1)

- **The reference**: six places with a name that stands for nothing, a sign too much, or a case or an index in the wrong place.
- **Here** ([av1-slips](docs/spec-issues/av1-slips.md)): the names and signs that are meant, each by its place in `readings.txt` and `corrections.txt`.
- **Why**: four have no meaning as they are written. The other two would let a warp be done that is not allowed, and read a plane with rows and columns exchanged.
- **Who does so**: libdav1d 1.5.4 and libaom 3.15.3, run on Dec 30 2026 on dav1d's test data. The page has a stream for each place that decodes to their samples with this reading, and not as the text is written.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 30 2026.
- **Tests**: the suite `codecs/av1`, with the six streams of the page; `corrections_of_av1_have_a_page_and_an_entry`, `readings_have_their_places`.

### Superresolution leaves a frame 16 samples wide, for who asks for the libraries' rules (AV1 §5.9.8, §7.16)

- **The reference**: a frame with superresolution is coded with a width that follows from the one it is shown with, and no width is the least one there. No level allows one below 16 (§A.3).
- **Here** ([av1-narrow-frames](docs/spec-issues/av1-narrow-frames.md)): the text's width by default. With `Rules.libraries` a frame keeps 16 samples, or all of them when it has fewer, and nothing is scaled where the width stays the same. Pictures in AVIF files, which are for browsers, are decoded with these rules.
- **Why**: a frame of dav1d's test data has such a width, and the sum beside it is that of the libraries' picture.
- **Who does so**: libaom 3.15.3 and libdav1d 1.5.4, run on Dec 30 2026, and so every browser that shows AV1.
- **Approval**: vjeux's rule of Jan 1 2027, 23:24 Paris: "we should follow what all the browsers agree on if they do and the spec is wrong".
- **Tests**: the suite `codecs/av1` with `dav1d/8-bit/issues/issue_322`.

## VP9

The reference is VP9's specification, version 0.7 of 22 February 2017. It may not be quoted here, so an entry says in our words what is there, with its section. A slip of the text is a correction in `subprojects/codecs/crates/codecs-notation/src/vp9/corrections.txt`, or in `readings.txt` beside it for a sentence, by its place and with the name of its page, as for AV1. What decoders do otherwise than a clear text is in [docs/disagreements.md](docs/disagreements.md#vp9).

### Wrong names and signs in nine places (VP9 §6.3.2, §6.4.7, §6.4.8, §7.4.16, §8.5.2.3, §8.8.4, §9.3.2)

- **The reference**: nine places with a name that stands for nothing or for something else, a sign too much, an index too few, or two cases that are exchanged.
- **Here** ([vp9-slips](docs/spec-issues/vp9-slips.md)): the names and signs that are meant, each by its place in `corrections.txt` and `readings.txt`.
- **Why**: as they are written, six of them give no program at all, two ask for a value that is not there, and one reads key frames with the table of the other frames.
- **Who does so**: libvpx 1.17.0 and FFmpeg 7.1.5's own decoder, run on Dec 30 2026. The page has one key frame of 226 bytes that shows all nine: both give the samples that we have with these readings.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 30 2026.
- **Tests**: the suite `codecs/vp9` with `vp9-bitstream/key-frame`; `corrections_of_vp9_have_a_page_and_an_entry`; `cargo xtask gen --check` (every piece prints back, and nothing is open); the suite `codecs/notation`.

### How a block was divided, behind its parts (VP9 §6.4.3)

- **The reference**: behind the parts of a block it asks for a syntax element that each of the parts has read again.
- **Here** ([vp9-partition-behind-its-parts](docs/spec-issues/vp9-partition-behind-its-parts.md)): the size of the parts is asked for, which is the function's own and says the same.
- **Why**: otherwise a block writes the size of its smallest parts over what those parts have written, and what is read behind it goes by another probability.
- **Who does so**: libvpx 1.17.0 and FFmpeg 7.1.5's own decoder, run on Dec 30 2026 on the key frame of the entry above, and libvpx by its source.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 30 2026.
- **Tests**: the suite `codecs/vp9` with `vp9-bitstream/key-frame`; `corrections_of_vp9_have_a_page_and_an_entry`.

### The levels of a frame whose loop filter has no deltas (VP9 §8.8.1)

- **The reference**: a frame without deltas keeps the levels of a frame before it, when the last frame that had deltas gave new ones.
- **Here** ([vp9-levels-without-deltas](docs/spec-issues/vp9-levels-without-deltas.md)): every frame without deltas has its own level for all blocks.
- **Why**: the condition asks for an element that such a frame does not have.
- **Who does so**: libvpx 1.17.0 and FFmpeg 7.1.5's own decoder, run on Dec 30 2026 on the stream of the page, and libvpx by its source. No encoder wrote that stream: one bit of a header was changed by hand.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision that it covers this case, Dec 30 2026.
- **Tests**: the suite `codecs/vp9` with `vp9-bitstream/levels-without-deltas`; `corrections_of_vp9_have_a_page_and_an_entry`.

## H.264

The reference is ITU-T H.264, edition of June 2026. It may not be quoted here, so an entry says in our words what is there, with its section. A slip of the text is a correction in `subprojects/codecs/crates/codecs-notation/src/h264/corrections.txt`, by its place and with the name of its page, as for AV1. What programs do otherwise than a clear text is in [docs/disagreements.md](docs/disagreements.md#itu-t-h264).

### Signs too many or too few, and wrong names (H.264 §7.3.5.3, §7.4.2.1.1, §8.3.5, §8.4.2.2, §8.5.11, §8.5.11.2, §8.5.13.1, §8.5.14, §8.6.1.2, §9.3.3.1.1.7, §9.3.3.1.1.9, §D.1.1)

- **The reference**: seventeen places of its notation with a brace or a parenthesis too much or too few, with another name or section than the one that is meant, with two names exchanged, or with an `else` that has nothing under it.
- **Here** ([h264-slips](docs/spec-issues/h264-slips.md)): the signs and names that are meant, each by its place in `corrections.txt` or `readings.txt`.
- **Why**: as they are written, those with signs too many or too few give no program at all, five of the names have no value, and the others a wrong one.
- **Who does so**: the JM reference software 19.1 and FFmpeg 9.1's own decoder, run on Dec 31 2026 and Jan 1 2027, on four streams of ITU-T H.264.1 that come to six of these places, and on small pictures of our own that come to the others. Both give the same bytes.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_of_h264_have_a_page_and_an_entry`; `cargo xtask gen --check` (every piece that is read prints back); the suites `codecs/notation` and `codecs/examples`.

### The number of a context, and the block that a flag is asked of (H.264 §9.3.1.1, §9.3.3.1.1.9)

- **The reference**: in Table 9-26 the line between the contexts 540 and 542 has the number 641. And in 4:4:4 the process that finds the context of a block's flag asks the macroblock beside whether the block with the number of the current one is coded, where it then takes the flag of the block beside.
- **Here** ([h264-context-numbers](docs/spec-issues/h264-context-numbers.md), [h264-flags-beside](docs/spec-issues/h264-flags-beside.md)): 541, and the number of the block beside, as for blocks of 4×4 samples.
- **Why**: as it is written, 541 has no values and 641 has two; and 71 of 1,000 random pictures come to a flag that was never there.
- **Who does so**: the JM reference software 19.1 and FFmpeg 9.1's own decoder, run on Jan 1 2027 on these pictures. Both give for each the samples that it has without CABAC.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_of_h264_have_a_page_and_an_entry`; the suite `codecs/examples` with `h264/9.3.3.1.1.9/50`, `h264/9.3.3.1.1.9/65` and `h264/9.3.3.1.1.9/80`.

### The place of a macroblock in a frame with pairs (H.264 §6.4.1)

- **The reference**: in a frame whose macroblocks go by pairs, each a frame's or two fields, the place of a macroblock follows from the kind of the current one, also when it is a neighbour's place that is asked for.
- **Here** ([h264-place-of-a-neighbour](docs/spec-issues/h264-place-of-a-neighbour.md)): from the kind of the macroblock whose place it is.
- **Why**: as it is written, intra prediction takes other samples than those beside the macroblock wherever two pairs of different kinds meet.
- **Who does so**: the JM reference software 19.1 and FFmpeg 9.1's own decoder, run on Jan 1 2027 on 414 random streams, and the published samples of the ITU's conformance suite.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_of_h264_have_a_page_and_an_entry`; the suite `codecs/examples` with `h264/6.4.1/14` and `h264/8.3.1.2/25`.

### Chroma between samples stays in the range of chroma (H.264 §8.4.2.2.1)

- **The reference**: in 4:4:4 the samples of Cb and Cr between others are made by the process for luma, which cuts them to the range of luma (§8.4.2.2, units 41 and 42, and §8.4.2.2.1, units 24, 29 and 31). Nothing says that chroma's range takes its place, as the text does for intra prediction and residuals.
- **Here** ([h264-clip-of-chroma](docs/spec-issues/h264-clip-of-chroma.md)): they are cut to the range of chroma.
- **Why**: luma and chroma can have two depths, and with fewer bits for luma each such sample of chroma would be cut to a fraction of what it is.
- **Who does so**: the JM reference software 19.1, run on Jan 2 2027 on 1,400 random streams with two depths: all 626 that keep to the text have the same samples here. FFmpeg 9.1 refuses two depths.
- **Approval**: vjeux's rule of Jan 1 2027, 23:24 Paris: "we should follow what all the browsers agree on if they do and the spec is wrong". For streams the decoders take the place of the browsers, as the coordinator said with it, and JM is the only one of the two that has such pictures.
- **Tests**: the suite `codecs/examples` with `h264/8.4.2.2.1/24`, `h264/8.4.2.2.1/29` and `h264/8.4.2.2.1/31`.

### The chroma of SP and SI slices: an index, a sign and a scale (H.264 §8.6.1.2, §8.6.2.2)

- **The reference**: the four DC coefficients of a chroma plane go line by line into a 2×2 matrix, and the levels are taken and the results put back column by column (Equations 8-428, 8-431, 8-440, 8-441). The sign of a coefficient is multiplied in before the shift, where luma has it behind (8-425, 8-429, 8-435, 8-439). In pictures that switch, the DC coefficients are copied without a scale (8-441).
- **Here** ([h264-switching-chroma](docs/spec-issues/h264-switching-chroma.md)): line by line in all of them, the sign behind the shift, and the scale that an ordinary SP picture has (8-431).
- **Why**: as it stands, the text exchanges two blocks of each chroma plane. `sp1_bt_a` of ITU's conformance suite has the suite's samples only with the index and the sign read like this, and a picture that switches gives the samples of an ordinary SP picture, which is what it is for (§8.6), only with all three.
- **Who does so**: whoever made the decoded pictures of the conformance suite, for the 800 pictures of `sp1_bt_a` and `sp2_bt_b`. The JM reference software 19.1 has the sign and the scale like this, and one of the indices as the text has it, so its pictures differ from the suite's. FFmpeg 9.1 has none of these transforms.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris, of slips of the texts in general: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator, Jan 1 2027: the suite's own pictures count. vjeux has not seen this entry yet.
- **Tests**: `corrections_of_h264_have_a_page_and_an_entry`; `pictures_that_switch_give_the_same_samples`; the suite `codecs/examples`.

### Frames that fill a gap can have the order counts of other frames (H.264 §8.2.1, §8.2.1.2, §8.2.5.2)

- **The reference**: among the pictures since the last one that began anew no two fields of one kind have the same order count, and nothing stands between the two counts of a frame (§8.2.1, units 25 to 27). With counts of the types 1 and 2 the frames that fill a gap in the numbers are among them (unit 22).
- **Here** ([h264-frames-that-stand-in](docs/spec-issues/h264-frames-that-stand-in.md)): this is asked of the pictures that a stream has, and not of the frames that only stand in.
- **Why**: the stream `MR5_TANDBERG_C` of ITU's conformance suite has such frames with the counts of others. With the condition as it stands the stream ends at its 24th picture.
- **Who does so**: the JM reference software 19.1 and FFmpeg 9.1, run on Jan 1 2027: both decode the 300 pictures of that stream with the samples that the suite has beside it.
- **Approval**: coordinator's decision, Jan 1 2027: the suite's own stream has to decode, and the condition goes for these frames alone. vjeux has not seen it yet.
- **Tests**: `frames_that_stand_in_can_have_the_counts_of_others`.

### In 4:4:4 a picture with groups of slices can have slices that begin before others (H.264 §7.4.3)

- **The reference**: only the baseline and the extended profile have groups of slices and slices in any order (§A.2). In all others no slice of a picture, or of a plane that is coded apart, begins at a smaller address than one before it (§7.4.3, units 3 to 5).
- **Here** ([h264-groups-in-444](docs/spec-issues/h264-groups-in-444.md)): in the profiles 44 and 244 that is not asked of a picture that has groups of slices.
- **Why**: three streams of ITU's conformance suite in these profiles have three groups, one behind the other. With the condition as it stands each stops in its first picture.
- **Who does so**: the JM reference software 19.1, run on Jan 1 2027: it decodes the 100 pictures of each. FFmpeg 9.1 decodes no stream of that kind.
- **Approval**: vjeux's rule of Jan 1 2027, 23:24 Paris: "we should follow what all the browsers agree on if they do and the spec is wrong". For streams the decoders take the place of the browsers, as the coordinator said with it, and the only one of the two that has groups of slices shows these.
- **Tests**: `groups_in_444_come_one_behind_another`; the suite `codecs/h264` with the three streams.

### A unit of a byte stream can begin and end with fewer zeros than the text wants (H.264 §B.1.2, §B.2)

- **The reference**: one more zero stands before the start code of a parameter set and of the first unit of a picture (§B.1.2, units 6 to 8). A unit goes up to the next three bytes `00 00 00` or `00 00 01`, or to the end of the stream (§B.2, units 11 to 14), and its last byte is not zero (§7.4.1, unit 75).
- **Here** ([h264-zero-byte](docs/spec-issues/h264-zero-byte.md), [h264-zeros-at-the-end](docs/spec-issues/h264-zeros-at-the-end.md)): a unit begins behind three bytes, with or without the fourth, and zeros at the end of a stream are none of its last unit.
- **Why**: three streams of ITU's conformance suite lack the fourth byte before a parameter set, and end with two zeros, and 14 others lack it before the pictures. Without this they have no pictures.
- **Who does so**: FFmpeg 9.1 and the JM reference software 19.1, run on Jan 1 2027.
- **Approval**: vjeux's rule of Jan 1 2027, 23:24 Paris, for what all agree on against the text; for streams the decoders take the place of the browsers, as the coordinator said with it.
- **Tests**: `zeros_behind_the_last_unit_are_none_of_it`; the suite `codecs/h264` with the 17 streams; the suite `codecs/examples` with `h264/B.1.2/7` and `h264/B.1.2/8` for who holds a stream to its text.

### A power is done before the minus sign in front of it (H.264 §5.8)

- **The reference**: a table with the order of operations has the minus sign of one operand above the power, and the text has many ranges that begin with such a sign and a power of two.
- **Here** ([h264-minus-before-a-power](docs/spec-issues/h264-minus-before-a-power.md)): the power first, so that these ranges begin below zero. All other rows of the table are as they stand (`Codecs.Notation.Expr.isOrdered`).
- **Why**: by the table no level at all would be allowed for samples of 9 bits, not even 0.
- **Who does so**: the JM reference software 19.1 and FFmpeg 9.1, run on Jan 2 2027 on a picture with 9 bits whose levels are the largest and the least one. Both give the samples that we have.
- **Approval**: vjeux's rule of Jan 1 2027, 23:24 Paris: "we should follow what all the browsers agree on if they do and the spec is wrong". For media the decoders are in the place of the browsers.
- **Tests**: the examples of §8.5.12.1, unit 5; the suite `codecs/notation`, which asks each tree for the order of its operations.

### Each loop of a message counts the buffers of its own set (H.264 §D.1.2)

- **The reference**: a message at the start of a period has numbers for the buffers of one set of parameters and then of another. Both loops of its syntax end at the same element, which by then has the count of the set that was read last.
- **Here** ([h264-two-counts](docs/spec-issues/h264-two-counts.md)): each loop ends at the count of its own set.
- **Why**: with two counts that differ the message could not be read as §E.2.2 and its own semantics describe it.
- **Who does so**: the JM reference software 19.1 and FFmpeg 9.1's reader of headers, run on Jan 2 2027 on two such streams. FFmpeg's decoder, by its source, has the last count in both, and uses none of the numbers.
- **Approval**: vjeux's rule of Jan 1 2027, 23:24 Paris, for what all agree on against the text; for streams the decoders take the place of the browsers, as the coordinator said with it.
- **Tests**: the suite `codecs/examples` with `h264/D.1.2/1`, `h264/D.2.2/10` and `h264/D.2.2/13`.

### A decoder does not ask whether a stream keeps to its level (H.264 §A.2.3, §A.3)

- **The reference**: a sequence says which profiles and which level it keeps to, and each has limits for the vectors, the slices and the bits of macroblocks.
- **Here** ([h264-streams-beyond-their-level](docs/spec-issues/h264-streams-beyond-their-level.md)): a decoder shows the pictures of a stream that is beyond them. Who holds a stream to its text is told of it.
- **Why**: streams of ITU's conformance suite are beyond theirs, and the ITU says what they look like.
- **Who does so**: FFmpeg 9.1 and the JM reference software 19.1, run on Jan 1 2027.
- **Approval**: vjeux's rule of Jan 1 2027, 23:24 Paris, for what all agree on against the text; for streams the decoders take the place of the browsers, as the coordinator said with it.
- **Tests**: the suite `codecs/h264`, whose streams are all shown; the suite `codecs/held`, which has what each of them is beyond; the suite `codecs/examples` with `h264/A.3.2/19`, `h264/A.3.3/7` and `h264/A.3.3/8`.

### A message that says another size than it has changes no picture (H.264 §7.4.2.3.1)

- **The reference**: the size that a message says is the number of its bytes (§7.4.2.3.1, unit 3).
- **Here**: a decoder takes the next message from where the size says it is, and shows the pictures. Who holds a stream to its text is told of it.
- **Why**: no sample depends on a message.
- **Who does so**: FFmpeg 9.1 and the JM reference software 19.1, run on Jan 2 2027, for messages that are shorter or longer than their type has. Where a message says more bytes than its unit has, FFmpeg passes over it, and JM did not come to an end.
- **Approval**: vjeux's rule of Jan 1 2027, 23:24 Paris, for what all agree on against the text; for streams the decoders take the place of the browsers, as the coordinator said with it.
- **Tests**: the suite `codecs/examples` with `h264/7.4.2.3.1/3`.

### A decoder does not ask how many decisions the bytes of a picture allow (H.264 §7.4.2.10)

- **The reference**: a picture with CABAC has at most so many decisions as its bytes allow (§7.4.2.10, unit 4). A stream that has more does not conform, and nothing says what a decoder does with it.
- **Here** ([h264-more-decisions-than-bytes](docs/spec-issues/h264-more-decisions-than-bytes.md)): it shows the pictures. Who holds a stream to its text is told of it.
- **Why**: a stream of ITU's conformance suite has more in 8 of its 10 pictures, and another one in 2 of 28. The ITU says what those of the first look like.
- **Who does so**: FFmpeg 9.1 and the JM reference software 19.1, run on Jan 1 2027.
- **Approval**: vjeux's rule of Jan 1 2027, 23:24 Paris, for what all agree on against the text; for streams the decoders take the place of the browsers, as the coordinator said with it.
- **Tests**: `decoders_show_pictures_with_many_decisions`; the suites `codecs/h264` and `codecs/held` with the streams `HCAFR4_HHI_A` and `PPH444P9_Mitsubishi_A`.

### A decoder does not ask how large a picture is that nobody spoke of (H.264 §E.2.1)

- **The reference**: where a sequence says nothing about the size of its pictures, none of them may have more than half of the bytes that its samples have without compression (§E.2.1, units 262 to 269).
- **Here** ([h264-bytes-that-nobody-promised](docs/spec-issues/h264-bytes-that-nobody-promised.md)): it shows them, as it does whatever a sequence says of its colors, its clock and its buffers. Who holds a stream to its text is told of it.
- **Why**: two streams of ITU's conformance suite have samples without compression and no such parameters, and all of their 32 pictures are larger. So are 9 of a third one.
- **Who does so**: FFmpeg 9.1 and the JM reference software 19.1, run on Jan 1 2027.
- **Approval**: vjeux's rule of Jan 1 2027, 23:24 Paris, for what all agree on against the text; for streams the decoders take the place of the browsers, as the coordinator said with it.
- **Tests**: the suite `codecs/h264` with the streams `CVPCMNL1_SVA_C` and `CVPCMNL2_SVA_C`; the suite `codecs/examples` with `h264/E.2.1/267` and `h264/E.2.1/268`.

### The transform of film grain goes from frequencies to samples (H.264 §D.2.21)

- **The reference**: a block of random numbers of which only some frequencies are left is made into samples by an inverse cosine transform, which is written as the matrix, the block and the transposed matrix (D-24). With the matrix that is given (D-25) that is the forward transform.
- **Here** ([h264-grain-transform](docs/spec-issues/h264-grain-transform.md)): the transposed matrix, the block and the matrix, which is the inverse one.
- **Why**: the text contradicts itself. Its words, and the two numbers that say from which frequencies on nothing is left, hold for the inverse transform alone.
- **Who does so**: FFmpeg 9.1, run on Jan 2 2027, whose grain is smooth when only low frequencies are left and rough with the high ones. It has a fixed program for it and not the text's one, so no sample can be compared. The JM reference software 19.1 puts no grain in.
- **Approval**: coordinator, Jan 1 2027, 23:27 Paris, with vjeux's rule of that evening: where a text contradicts itself and nothing live decides, the reading that the rest of it supports.
- **Tests**: `one_frequency_is_even`, `the_matrix_is_orthogonal`, `frequencies_make_grain`.

### A field without the other one of its frame is shown in the size of a frame (H.264 §C.4.5.3)

- **The reference**: a field whose frame never gets its other one is given out by itself, and has half the lines of the other pictures (§C.4.5.3, units 24 and 27).
- **Here** ([h264-field-alone](docs/spec-issues/h264-field-alone.md)): the same field, each of its lines twice.
- **Why**: what shows a video needs one size for all of its pictures, and the text doesn't say how a field is shown between frames.
- **Who does so**: FFmpeg 9.1's own decoder, run on Jan 1 2027, where it shows such a field at all: it leaves out the first two in a row. The JM reference software 19.1 shows each of them, with gray lines between its own.
- **Approval**: vjeux's rule of Jan 1 2027, 23:24 Paris. What both programs agree on goes before the text: a picture of a frame's size, with the lines of the field at their places. Where they differ the text stays: every field is shown. It says nothing about the lines between, which are FFmpeg's here.
- **Tests**: `two_fields_make_a_frame`; the suite `codecs/examples` with `h264/C.4.5.3/33/1` and `h264/C.4.5.3/36/3`.

## VP8

The reference is RFC 6386, and in it the program of §20, which defines the format (§1). Each difference is a correction in `subprojects/codecs/spec-data/rfc6386/2011-11/corrections.txt`, by the name of its page, and the generated Lean is from the program with these changes. An erratum that the RFC Editor verified belongs to the text and is no difference (3395).

### Quantizers go back to the plain ones when the deltas do (RFC 6386 §20.4)

- **The reference**: `dequant_init` keeps the factors of the frame before when the index is the same and no delta is set, also when that frame had deltas.
- **Here** ([rfc6386-unchanged-deltas](docs/spec-issues/rfc6386-unchanged-deltas.md)): the factors are made new for each frame, as erratum 8717 says.
- **Why**: a delta without its flag is 0 (§9.6), so the factors are others than those of the frame before.
- **Who does so**: libvpx 1.14.1 and FFmpeg 7.1.5, run on Dec 30 2026 on 170 streams that show it.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision, Dec 30 2026, that it covers a correction for which decoders were run that show the reading.
- **Tests**: `Codecs.Vp8.DecodeTest.deltas_go_back`; `corrections_of_vp8_have_a_page_and_an_entry`.

### The name of a format has both of its underscores (RFC 6386 §20.23)

- **The reference**: `vpx_image.h` calls a format `VPX_IMGFMT_RGB555`, and `vpx_image.c` asks for `VPX_IMG_FMT_RGB555`.
- **Here** ([rfc6386-name-of-a-format](docs/spec-issues/rfc6386-name-of-a-format.md)): both have the second name.
- **Why**: nothing defines the second one, so the program as it is printed has no meaning.
- **Who does so**: libvpx has the name so. The RFC's program with it gives the frames of libvpx 1.14.1 for all of its test vectors, run on Dec 30 2026.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision, Dec 30 2026, that it covers a correction for which decoders were run that show the reading.
- **Tests**: the suite `codecs/vp8`; `corrections_of_vp8_have_a_page_and_an_entry`.

### A frame without skip flags skips nothing (RFC 6386 §20.11)

- **The reference**: when a frame has no flags for macroblocks without coefficients, each macroblock keeps the flag that it had last.
- **Here** ([rfc6386-skip-of-the-frame-before](docs/spec-issues/rfc6386-skip-of-the-frame-before.md)): it has 0, as §11.1 says.
- **Why**: a macroblock that is skipped by mistake has its coefficients read as those of the next one.
- **Who does so**: libvpx 1.14.1 and FFmpeg 7.1.5, run on Dec 30 2026 on 1,580 streams that show it.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision, Dec 30 2026, that it covers a correction for which decoders were run that show the reading.
- **Tests**: the case `rfc6386/skip-of-the-frame-before`; `corrections_of_vp8_have_a_page_and_an_entry`.

### A frame without segments has one quantizer (RFC 6386 §20.16)

- **The reference**: the factors are those of the segment that a macroblock had last, also when segments are off.
- **Here** ([rfc6386-segments-that-are-off](docs/spec-issues/rfc6386-segments-that-are-off.md)): they are those of the frame then.
- **Why**: “the frame-level dequantization factors” are used without segments (§14.1), and the others are left from a frame before.
- **Who does so**: libvpx 1.14.1 and FFmpeg 7.1.5, run on Dec 30 2026 on 567 streams that show it.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision, Dec 30 2026, that it covers a correction for which decoders were run that show the reading.
- **Tests**: the case `rfc6386/segments-that-are-off`; `corrections_of_vp8_have_a_page_and_an_entry`.

### A delta of the loop filter stays when a frame does not name it (RFC 6386 §20.4)

- **The reference**: a frame that updates one delta sets all others to 0 that it does not update.
- **Here** ([rfc6386-loop-filter-deltas](docs/spec-issues/rfc6386-loop-filter-deltas.md)): they stay as they are.
- **Why**: each delta has a bit “to indicate if the particular value is updated” (§9.4).
- **Who does so**: libvpx 1.14.1 and FFmpeg 7.1.5, run on Dec 30 2026 on 230 streams that show it.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision, Dec 30 2026, that it covers a correction for which decoders were run that show the reading.
- **Tests**: the case `rfc6386/loop-filter-deltas`; `corrections_of_vp8_have_a_page_and_an_entry`.

### The filter between samples is that of the frame's version (RFC 6386 §20.14)

- **The reference**: the filter is chosen when the size of the frames changes.
- **Here** ([rfc6386-version-of-a-frame](docs/spec-issues/rfc6386-version-of-a-frame.md)): it is chosen for each frame.
- **Why**: each frame has a version, which says what the filter is (§9.1).
- **Who does so**: libvpx 1.14.1 and FFmpeg 7.1.5, run on Dec 30 2026 on 1,373 streams that show it.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision, Dec 30 2026, that it covers a correction for which decoders were run that show the reading.
- **Tests**: the case `rfc6386/version-of-a-frame`; `corrections_of_vp8_have_a_page_and_an_entry`.

### A later frame can have more partitions (RFC 6386 §20.16)

- **The reference**: there is room for the coefficients of as many partitions as the first frame of a size has, and the program writes at the address 0 for one more.
- **Here** ([rfc6386-more-partitions](docs/spec-issues/rfc6386-more-partitions.md)): there is room for eight, the most that there can be.
- **Why**: each frame says how many it has (§9.5).
- **Who does so**: libvpx 1.14.1 and FFmpeg 7.1.5, run on Dec 30 2026 on 1,080 streams that show it.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision, Dec 30 2026, that it covers a correction for which decoders were run that show the reading.
- **Tests**: the case `rfc6386/more-partitions`; `corrections_of_vp8_have_a_page_and_an_entry`.

### The two bits before the segments refuse nothing (RFC 6386 §20.4)

- **The reference**: a key frame is refused when its color space or its clamping type is 1.
- **Here** ([rfc6386-clamping-type](docs/spec-issues/rfc6386-clamping-type.md)): both are read, and nothing depends on them.
- **Why**: a clamping type of 1 says that “no clamping is necessary” (§9.2), so clamping changes nothing.
- **Who does so**: libvpx 1.14.1 and FFmpeg 7.1.5, run on Dec 30 2026 on 1,378 streams that show it.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision, Dec 30 2026, that it covers a correction for which decoders were run that show the reading.
- **Tests**: the case `rfc6386/clamping-type`; `corrections_of_vp8_have_a_page_and_an_entry`.

### A partition of one byte has a byte (RFC 6386 §20.2)

- **The reference**: a partition is read from its third byte on, and one of a single byte like one that is empty.
- **Here** ([rfc6386-partitions-of-one-byte](docs/spec-issues/rfc6386-partitions-of-one-byte.md)): the byte is read, with zeros behind it.
- **Why**: behind the end of a partition there are zeros, so one of one byte is the same as with a second byte of 0.
- **Who does so**: libvpx 1.14.1 and FFmpeg 7.1.5, run on Dec 30 2026 on 668 streams that show it.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision, Dec 30 2026, that it covers a correction for which decoders were run that show the reading.
- **Tests**: the case `rfc6386/partitions-of-one-byte`; `corrections_of_vp8_have_a_page_and_an_entry`.

### Frames that are no key frames can be shorter than ten bytes (RFC 6386 §20.4)

- **The reference**: every frame below ten bytes is refused.
- **Here** ([rfc6386-short-frames](docs/spec-issues/rfc6386-short-frames.md)): ten bytes are asked of key frames, and three of the others.
- **Why**: the seven bytes behind the frame tag are those of key frames (§9.1).
- **Who does so**: libvpx 1.14.1 and FFmpeg 7.1.5, run on Dec 30 2026 on the stream of the page.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Coordinator's decision, Dec 30 2026, that it covers a correction for which decoders were run that show the reading.
- **Tests**: the case `rfc6386/short-frames`; `corrections_of_vp8_have_a_page_and_an_entry`.

### The C before the program (RFC 6386 §6, §10, §12.3, §15.2, §16.3, §16.4, §17.1, §17.2)

- **The reference**: some of it is no C, and some of it names what nothing defines, as `svg2p` in §12.3.
- **Here** ([rfc6386-slips-of-the-narrative](docs/spec-issues/rfc6386-slips-of-the-narrative.md)): it is what the program does there. No decoder uses it: it's only held against the program.
- **Why**: “the calculation effected by any of the algorithms described here is identical to that effected by the corresponding portion of the reference decoder” (§6).
- **Who does so**: the program of §20 itself, on the same random bytes in each of 31 comparisons.
- **Approval**: the text itself says which of the two counts: “If there are any conflicts between this narrative and the reference source code, the reference source code should be considered correct.” (§1). The runs above are how the conflicts were found.
- **Tests**: `Codecs.C.NarrativeTest.what_is_shown_twice_is_the_same`; `corrections_of_vp8_have_a_page_and_an_entry`.

## PNG

The reference is PNG's third edition of June 24 2025. What the browsers do each in its own way is in [docs/disagreements.md](docs/disagreements.md#png-3-the-third-edition): there the text's answer stays.

### An animation goes on behind a frame with too few data, with too many, or with another check value (PNG 3 §13.1)

- **The reference**: “It is strongly recommended that when any error is encountered decoders should discard all subsequent frames, stop the animation, and revert to displaying the static image.”
- **Here**: a frame whose zlib datastream is over ends nothing. It shows the rows that came, and the next frame comes. What ends the animation as before is a datastream that can't be decompressed or is cut off, a filter type that there is none of, and a chunk that is missing or out of order.
- **Why**: no browser stops there.
- **All three browsers** play on: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, run on Jan 2 2027 with 28,549 small files. What they show of such a frame differs, and is in the rows `png/frames-behind-wrong-data` and `png/first-frame-with-a-row-too-few`.
- **Approval**: vjeux, Jan 1 2027: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong. Write down the spec" (spec 002 FR1).
- **Tests**: `animations_go_on_behind_wrong_data`; `tests/profiles/png/frames-behind-wrong-data.case`, `tests/profiles/png/first-frame-with-a-row-too-few.case`, `tests/profiles/png/first-frame-with-too-few-data.case`.

### A first frame that can't be decompressed is shown with what there is of it (PNG 3 §13.1)

- **The reference**: “A decoder which detects an error before the animation has started should display the static image.”
- **Here**: the first frame has the rows that came before the error, and the animation ends with it. Where its data are cut off, the static image is shown, as the text says: there the browsers differ.
- **Why**: no browser goes back to the static image for such an error.
- **All three browsers** show that frame: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, run on Jan 2 2027 with 28,549 small files. What comes behind it differs, and is in the row `png/first-frame-that-cannot-be-decompressed`.
- **Approval**: vjeux, Jan 1 2027: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong. Write down the spec" (spec 002 FR1).
- **Tests**: `first_frames_are_shown_when_they_are_damaged`; `tests/profiles/png/first-frame-that-cannot-be-decompressed.case`.

### A second `fcTL` in front of the image data ends no animation (PNG 3 §5.6 and §13.1)

- **The reference**: of `fcTL` “One may occur before IDAT; all others shall be after IDAT”, and “Decoders shall treat out-of-order APNG chunks as an error”.
- **Here**: each takes its sequence number, and the last one is that of the first frame. Of a file that is checked it is said as before that it has one too many.
- **Why**: read as written, the next chunk has a wrong number, and the animation ends.
- **All three browsers** play such a file: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, run on Jan 2 2027 with 28,549 small files. In Chromium and WebKit the last one counts, in Firefox the first one, which is in the row `png/two-controls-in-front-of-the-image`.
- **Approval**: vjeux, Jan 1 2027: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong. Write down the spec" (spec 002 FR1).
- **Tests**: `the_last_control_in_front_of_the_image_counts`; `tests/profiles/png/two-controls-in-front-of-the-image.case`.

## Exif

The reference is CIPA DC-008, edition 2024, whose sentences are called by their numbers, for the text may not be quoted. What the browsers do each in its own way is in [docs/disagreements.md](docs/disagreements.md#cipa-dc-008-exif): there the text's answer stays.

### A picture is not cut to the valid size that Exif gives (CIPA DC-008 4.8.1.2)

- **The reference**: it is recommended that a reader cuts a picture on the right and below, where the width and the height that Exif gives are smaller than those of the file (units 1 to 3).
- **Here**: the whole picture is shown. The two numbers count only where they go with the resolution (HTML §4.8.4.3.6), and then an element has that size.
- **Why**: no browser cuts it.
- **All three browsers** show all of it: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, run on Jan 2 2027 with a picture of 24 by 16 pixels for which Exif says 20 by 12.
- **Approval**: vjeux, Jan 1 2027: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong. Write down the spec" (spec 002 FR1).
- **Tests**: `cipa-dc-008/4.8.1.2/3/1` of the suite `images/examples`.

## Pictures and geometry

### `fromFloat64Array` takes 16 numbers (Geometry Interfaces 1 §6.3, step 2)

- **The reference**: step 2 of `DOMMatrix.fromFloat64Array` and `DOMMatrixReadOnly.fromFloat64Array` asks whether _array32_ has 16 elements. The methods have _array64_ only.
- **Here** ([matrix-from-float64-array](docs/spec-issues/matrix-from-float64-array.md)): the step asks for the length of _array64_. The correction is in `spec-data/geometry/20251204/corrections.txt`, and holds in every profile.
- **Why**: read as written, nothing says what happens for an array with 16 elements. The draft after this version has it so.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, which ran the page's program on Dec 29 2026, make a 3D matrix of 16 numbers.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### The string of a 3D matrix has sixteen numbers (Geometry Interfaces 1 §6.5, step 4)

- **The reference**: the string of a matrix that is not 2D has `m11` to `m24` and `m41` to `m44`.
- **Here** ([dommatrix-string](docs/spec-issues/dommatrix-string.md)): it has `m31` to `m34` too. The correction is in `spec-data/geometry/20251204/corrections.txt`, and holds in every profile.
- **Why**: read as written, the string is no transform of CSS, though the text says that it is one. The draft after this version has it so.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, which ran the page's program on Dec 30 2026, write all sixteen.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### `SVGPoint`, `SVGRect` and `SVGMatrix` are interfaces of their own (Geometry Interfaces 1 §2, §3 and §6)

- **The reference**: `DOMPoint`, `DOMRect` and `DOMMatrix` have these names as `[LegacyWindowAlias]`, and web-platform-tests asserts it (`resources/idlharness.js` with `interfaces/geometry.idl`).
- **Here**: they are the interfaces that SVG has, in every profile. SVG 2 of October 2026 took back that they are other names of the three (appendix K.2.5), as no engine had followed. Geometry 1 of December 2025 still has it.
- **Why**: two texts of the W3C say the opposite, and the newer one gives what engines do as its reason. `WebKitCSSMatrix` is another name of `DOMMatrix` in both, and here.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 answered on Dec 31 2026: `SVGPoint === DOMPoint`, `SVGRect === DOMRect` and `SVGMatrix === DOMMatrix` are *false*.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `tests/profiles/webidl/interfaces-with-the-names-of-svg.case`.

### A quad without a point has the origin there (Geometry Interfaces 1 §5, steps 1 to 4)

- **The reference**: each point of a quad is made of a member of the dictionary “if it exists”. Nothing says what it is when it does not.
- **Here** ([domquad-without-points](docs/spec-issues/domquad-without-points.md)): it is a new `DOMPoint`. The correction is in `spec-data/geometry/20251204/corrections.txt`, and holds in every profile.
- **Why**: the dictionary requires none of its members, and the attributes of a quad are points and never *null*.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, which ran the page's program on Dec 30 2026, have (0, 0, 0, 1) for each point that is not given.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### The text of a canvas takes the language and direction of its own context (HTML §4.12.5.1.5, steps 5.1 and 7.3.1)

- **The reference**: for *"inherit"*, the text preparation algorithm asks for “_object_'s font style source object”, and has no _object_.
- **Here** ([canvas-text-source-object](docs/spec-issues/canvas-text-source-object.md)): the steps ask _target_, the context whose text is drawn. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: read as written, no text can be drawn with the values that a context starts with. The newest text of the standard has it so.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, which ran the page's program on Dec 29 2026, draw text from right to left on a canvas with `direction: rtl`.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### Every subpath of a canvas has its dashes (HTML §4.12.5.1.4, trace a path, step 8.20)

- **The reference**: a subpath that ends in a gap ends the loop over all subpaths, so those behind it stay solid.
- **Here** ([canvas-dashes-of-later-subpaths](docs/spec-issues/canvas-dashes-of-later-subpaths.md)): the loop goes on with the next subpath. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: the substep for a dash that goes beyond the end says it so. A change of the standard with the same words is open.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, which ran the page's program on Dec 30 2026, dash the second line as the first one.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### A canvas has no dots at the ends of a line (HTML §4.12.5.1.4, trace a path, steps 8.10, 8.16 and 8.17)

- **The reference**: a dash of length 0 at the end of a line is a point with two caps, and so is what is left where a gap begins in front of a line.
- **Here** ([canvas-dots-outside-of-a-line](docs/spec-issues/canvas-dots-outside-of-a-line.md)): neither is there, and a gap that ends where a line begins cuts nothing. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: vjeux's rule for what all browsers do against a text.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, which ran the page's program on Dec 31 2026, and WebKit 27.2 in the same cases of `tests/profiles/canvas/strokes`.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `Run.StrokesTest.strokes_are_those_of_the_engines` (the suite `operations`), `corrections_of_the_web_standards_have_a_page_and_fit`.

### `strokeRect` without a width draws a closed line (HTML §4.12.5.1.11)

- **The reference**: a rectangle with one size of 0 has a path of two points that isn't closed, so its stroke has caps.
- **Here** ([canvas-stroke-rect-of-a-line](docs/spec-issues/canvas-stroke-rect-of-a-line.md)): the path is closed, and has joins at both ends. It is in `ThePathOfTheRectangle`, and holds in every profile.
- **Why**: vjeux's rule for what all browsers do against a text. The Web Platform Tests ask for it.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, which ran the page's program on Dec 31 2026, and WebKit 27.2 in the same cases of `tests/profiles/canvas/strokes`.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `Run.StrokesTest.strokes_are_those_of_the_engines` (the suite `operations`).

### The line around a text that is made less wide is made less wide, too (HTML §4.12.5.1.5, step 9; §4.12.5.1.12)

- **The reference**: `strokeText` with a width that is too small takes a narrower font, whose shapes it traces with lines as wide as `lineWidth` says.
- **Here** ([canvas-stroke-of-a-text-with-a-width](docs/spec-issues/canvas-stroke-of-a-text-with-a-width.md)): a glyph is traced as wide as it was, and the outcome is made less wide: a line of 4 pixels around a glyph that is made half as wide has 2 at its sides and 4 above and below. It is in `TracedShapes`, and holds in every profile.
- **Why**: vjeux's rule for what all browsers do against a text. Web-platform-tests have no such case.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit (Playwright's build 2413), on Jan 1 2027.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite operations/text`, strokeText that is made half as wide, strokeText with dashes that is made half as wide.

### Dashes of length 0 only are none (HTML §4.12.5.1.4, trace a path, step 6)

- **The reference**: a dash list with zeros only is not empty, and the substeps for the dashes never end.
- **Here** ([canvas-dashes-of-zero](docs/spec-issues/canvas-dashes-of-zero.md)): the path is traced without dashes. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: read as written, `setLineDash([0, 0])` stops a page for ever. A change of the standard with the same words is open.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, which ran the page's program on Dec 30 2026, draw a solid line.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### A canvas path without subpaths begins with the next line or curve (HTML §4.12.5.1.6, `lineTo`, `quadraticCurveTo`, `bezierCurveTo`, `arcTo`, step 2)

- **The reference**: the need new subpath flag of a path is set when the path is created, and only “ensure there is a subpath” unsets it. So the first curve behind a `moveTo` begins a subpath of its own, and behind a path that began with `lineTo` or a curve, `beginPath` leaves a path that gets no lines any more.
- **Here** ([canvas-need-new-subpath](docs/spec-issues/canvas-need-new-subpath.md)): the four methods ask whether the path has no subpaths, and begin one then. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: read as written, a curve begins at its control point and not at the point that `moveTo` gave, and a second path that is made of lines draws nothing.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, which ran the page's programs on Dec 30 2026, begin the curve at the last point, in an empty path at the control point, and draw the second path.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### A `Path2D` goes on from the path that it was made from (HTML §4.12.5.1.7, `Path2D(path)`, steps 5 and 7, `addPath`, steps 6 and 8)

- **The reference**: behind the subpaths of path data, and behind those that `addPath` adds, there is a new subpath with their last point.
- **Here** ([canvas-path-of-a-path](docs/spec-issues/canvas-path-of-a-path.md)): there is none. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: read as written, `closePath` closes a subpath with one point, a line that follows has no join with the last one, and empty path data has no last point.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, which ran the page's program on Dec 30 2026, close the subpath of the path data, and begin with the first `lineTo` behind empty data.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### `ImageData(data, sw)` is as high as its data (HTML §8.11.1, step 8)

- **The reference**: the last step passes on _sh_, which can be missing, and not the _height_ that it has computed.
- **Here** ([canvas-image-data-height](docs/spec-issues/canvas-image-data-height.md)): it passes on _height_. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: read as written, the object has no height. The newest text of the standard has it so.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, which ran the page's program on Dec 30 2026, take the height from the data.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### `getImageData` gives an image of a positive size (HTML §4.12.5.1.16, step 4)

- **The reference**: a negative width or height is passed on to an algorithm that takes positive ones.
- **Here** ([canvas-get-image-data-negative](docs/spec-issues/canvas-get-image-data-negative.md)): it gets the absolute magnitude of both. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: an image has no negative number of pixels. The newest text of the standard takes the absolute magnitude, too.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, which ran the page's program on Dec 30 2026, give an image of the rectangle's size.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### `createImageBitmap` takes an `OffscreenCanvas` (HTML §8.11, step 6)

- **The reference**: its argument can be an `OffscreenCanvas`, and none of the cases is for one.
- **Here** ([canvas-image-bitmap-of-an-offscreen-canvas](docs/spec-issues/canvas-image-bitmap-of-an-offscreen-canvas.md)): the case of a `canvas` element is for both. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: read as written, nothing ever resolves the promise.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, which ran the page's program on Dec 30 2026, resolve it with a copy of the canvas.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### A 2D context draws on the new bitmap behind `transferToImageBitmap` (HTML §4.12.5.3, step 4)

- **The reference**: the canvas gets a new bitmap, and its context keeps the one that the image has now.
- **Here** ([canvas-transfer-keeps-the-context](docs/spec-issues/canvas-transfer-keeps-the-context.md)): the context gets the new one, too. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: read as written, all later drawing changes the image that was given away, and the canvas stays empty for ever.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, which ran the page's program on Dec 30 2026, leave the image as it was and draw on the canvas.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### Text for which there is no room is nothing to draw (HTML §4.12.5.1.5, step 1)

- **The reference**: for a width of 0 or less, the text preparation algorithm returns an empty array, where its callers take three things out of what it returns.
- **Here** ([canvas-text-without-width](docs/spec-issues/canvas-text-without-width.md)): it returns an empty array, left as the alignment, and no box. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: nothing asks for the last two then, and no program can see them.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, which ran the page's program on Dec 30 2026, draw nothing and throw nothing.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### `createImageData(imageData)` takes the color space of its argument (HTML §4.12.5.1.16, step 2)

- **The reference**: the color space and the pixel format of the new object are “this's”, and a context has neither attribute.
- **Here** ([canvas-create-image-data](docs/spec-issues/canvas-create-image-data.md)): they are those of _imageData_. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: read as written, the step asks for something that is not there. The introduction of the method says it so, and the standard has the words of the correction since Oct 25 2026.
- **Browsers**: Chromium 159.0.8154.112, which ran the page's program on Dec 30 2026, takes the color space of the argument. Firefox 162.0.2 has no color spaces in `ImageData`.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### A constructor's steps change the new object itself (Geometry Interfaces 1 §2, §3, §5, §6.3; HTML §4.12.5.1.7)

- **The reference**: the steps of eight constructors make an object of their own and return it. Web IDL has made the object already, runs the steps with it as _this_, and drops what they return.
- **Here** ([constructors-that-return-an-object](docs/spec-issues/constructors-that-return-an-object.md)): the steps change _this_. The corrections are in the `corrections.txt` of `spec-data/geometry/20251204/` and `spec-data/html/2026-07/`, and hold in every profile.
- **Why**: read as written, `new DOMPoint(3).x` is 0.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, which ran the page's program on Dec 30 2026, give the values of the arguments, also in an object of a subclass.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### `roundRect` with a negative side is flipped (HTML §4.12.5.1.6, step 11)

- **The reference**: the radii are scaled by the least of _w_ / _top_, _h_ / _right_, _w_ / _bottom_ and _h_ / _left_, which is negative for a negative side, and the points of the arcs lie outside of the rectangle.
- **Here** ([canvas-round-rect-negative](docs/spec-issues/canvas-round-rect-negative.md)): the ratios are of the absolute values, and the radii along a negative side go the other way. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: the introduction of the method says that the rectangle is flipped, and the steps draw something else.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, which ran the page's program on Dec 30 2026, draw the rectangle flipped, with the first radius at the corner (_x_, _y_).
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### An arc whose end is whole turns behind its start is a circle (HTML §4.12.5.1.6, the ellipse method steps, step 4)

- **The reference**: an arc from `2 * Math.PI` to 0 goes on from its start point to its end point, which are the same but for the last bit of the double: it covers 2.4 · 10⁻¹⁶.
- **Here** ([canvas-arc-behind-its-start](docs/spec-issues/canvas-arc-behind-its-start.md)): single precision says whether such an arc is a whole circle or nothing. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: pages draw their circles like this, and by the text they would not see them.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 draw the same for 798 of 800 arcs, which they ran on Dec 30 2026, and so does this. The other two are in `docs/disagreements.md`.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `Web.Html.CanvasTest.arcs_go_on_to_an_end_behind_their_start`; `corrections_of_the_web_standards_have_a_page_and_fit`.

### An ellipse with a radius of 0 is a line (HTML §4.12.5.1.6, the determine the point on an ellipse steps, step 4)

- **The reference**: a point on an ellipse is found by its eccentric circle, whose radius is that of the major axis. When this is 0, each angle gives the center.
- **Here** ([canvas-ellipse-without-a-radius](docs/spec-issues/canvas-ellipse-without-a-radius.md)): the point is at the minor-axis radius times the sine of the angle along the other axis. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: for every radius that is not 0 the steps give this point, and with a _radiusY_ of 0 as well.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, which ran the page's program on Dec 30 2026, end the arc there.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### Under a matrix without an inverse a canvas draws nothing (HTML §4.12.5.1.10, §4.12.5.1.13, §4.12.5.1.22)

- **The reference**: only radial gradients and repeated patterns are transparent black under a singular matrix: “Linear gradients and solid colors always define all points even with singular transformation matrices.”
- **Here** ([canvas-singular-matrix](docs/spec-issues/canvas-singular-matrix.md)): painting a shape or an image does nothing then, and no point is in a path or a stroke. The corrections are in `spec-data/html/2026-07/corrections.txt`, and hold in every profile.
- **Why**: all three engines agree on it, and the text gives a linear gradient no points beside its line.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, which ran the page's program on Dec 30 2026, leave the bitmap as it was with every method that draws and every style, and answer *false* to both questions about points.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### A canvas without pixels has none to transfer (HTML §4.12.5.3, `transferToImageBitmap`, step 3)

- **The reference**: the result is an `ImageBitmap` with the canvas's bitmap, also where that has a width or a height of 0.
- **Here** ([canvas-transfer-without-pixels](docs/spec-issues/canvas-transfer-without-pixels.md)): an "UnknownError" `DOMException`. The correction is in `spec-data/html/2026-07/corrections.txt`, and holds in every profile.
- **Why**: WebGPU's conformance suite asks for an exception, and an `ImageBitmap` without pixels can be made in no other way.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, which ran the page's program on Dec 31 2026, throw this one.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### An image can be asked for without an orientation (HTML §8.11.2, `ImageOrientation`)

- **The reference**: the enumeration has *"from-image"* and *"flipY"*, so `createImageBitmap(image, { imageOrientation: "none" })` gives a promise that is rejected with a *TypeError*.
- **Here** ([image-orientation-none](docs/spec-issues/image-orientation-none.md)): the enumeration has *"none"*, too, which does what *"from-image"* does. The correction is in `spec-data/html/2026-07/corrections-idl.txt`, and holds in every profile.
- **Why**: web-platform-tests have a page that asks for *"none"*, WebGPU's conformance suite does in most of its tests with an `ImageBitmap`, and both browsers take it.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, which ran the page's program on Jan 1 2027, make the bitmap, and give a JPEG with an orientation the same pixels with both values.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`, `corrections_of_the_idl_are_about_what_is_there`.

### A translation keeps the elements that it doesn't change (Geometry Interfaces 1 §6.6, `translateSelf`, step 1, `scaleSelf`, step 3)

- **The reference**: the matrix is multiplied by that of a translation or a scaling. When an element is infinite or NaN, the products with 0 make others NaN.
- **Here** ([dommatrix-that-is-not-finite](docs/spec-issues/dommatrix-that-is-not-finite.md)): a translation computes the last column only, and a scaling multiplies each column by its factor. The corrections are in `spec-data/geometry/20251204/corrections.txt`, and hold in every profile.
- **Why**: for finite elements both are the same. The page has the translations for which all three engines agree on it, and `scale(2)` of a 2D matrix with an infinite `e`.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, which ran the page's program on Dec 30 2026, give `1 0 0 1 Infinity 0` for `translate(1, 0)` of a matrix whose `e` is infinite, where the formula gives NaN for `a` and `c`.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### A percentage of a length is no matrix (Geometry Interfaces 1 §6.2, parse a string into an abstract matrix, step 2)

- **The reference**: a string is refused if a function has a length without an absolute unit. `translate(10%)` has a percentage, which is none.
- **Here** ([dommatrix-percentages](docs/spec-issues/dommatrix-percentages.md)): it is refused, too. The correction is in `spec-data/geometry/20251204/corrections.txt`, and holds in every profile.
- **Why**: nothing is there that the percentage could be of.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, which ran the page's program on Dec 30 2026, throw a SyntaxError for `translate(10%)` and take `scale(50%)`.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### A `DOMRectList` has an index for each rectangle (Geometry Interfaces 1 §4)

- **The reference**: the interface has an indexed property getter, and nothing says which indices it supports, though Web IDL asks each such interface for that.
- **Here** ([domrectlist-indices](docs/spec-issues/domrectlist-indices.md)): they are the numbers from 0 to one less than the number of rectangles. It is a definition in `spec-data/geometry/20251204/definitions.notation`, and holds in every profile.
- **Why**: without them `list[0]` is *undefined*. DOM has the same sentence for each of its lists.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, which ran the page's program on Dec 30 2026, have `list[0]`, and `0` among the keys.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### `checkIntersection` and `checkEnclosure` look for their own names (SVG 2 §5.13.2, step 1)

- **The reference**: the steps of both methods find descendants “depending on what method we are in”, with cases for `getIntersectionList` and `getEnclosureList` only.
- **Here** ([svg-check-intersection](docs/spec-issues/svg-check-intersection.md)): the cases are the two methods themselves. The correction is in `spec-data/svg2/20261006/corrections.txt`, and holds in every profile.
- **Why**: read as written, both return *false* for every element that draws something.
- **Browsers**: Chromium 159.0.8154.112, which ran the page's program on Dec 29 2026, answers by the two methods. Firefox 162.0.2 has neither of them.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### `selectSubString` can select the last character (SVG 2 §11.13.1, step 4)

- **The reference**: the method throws an IndexSizeError when _charnum_ + _nchars_ is the number of characters or more.
- **Here** ([svg-select-sub-string](docs/spec-issues/svg-select-sub-string.md)): it throws only when _charnum_ is, and a selection stops at the last character. The correction is in `spec-data/svg2/20261006/corrections.txt`, and holds in every profile.
- **Why**: read as written, the last character of a text can not be selected.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, which ran the page's program on Dec 29 2026, do this, also for `selectSubString(0, 10)` of six characters.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### The layout of SVG's text uses the names that its steps have made (SVG 2 §11.5)

- **The reference**: eight steps name something that is not there or that belongs to another step: _new_check_count_, `dy` for `dx`, a loop's variable outside of the loop, 1 for the first character. Others take away that a chunk begins at a character, drop `dx` and `dy` where there is an `x`, begin a `textPath` where the text before it ended, or divide by 0 for a single character.
- **Here** ([svg-text-layout](docs/spec-issues/svg-text-layout.md)): each has the name that is meant; the page lists them. The correction is in `spec-data/svg2/20261006/corrections.txt`, and holds in every profile.
- **Also here**, by the same page: `text-anchor` centers a text without an `x`; `dx` and `dy` count beside `x` and `y`; a `textPath` begins at its path, and a chunk ends with it; past its end `rotate` keeps its last number; `textLength` is read from a `textPath`, too, and spreads the characters in the order in which they stand, where a descendant with a length of its own moves as one. All three browsers do these, but for the last two, where Chromium and WebKit do, or the text says it elsewhere.
- **Why**: read as written, a run stops at the first text, and with that name put right the `x` and `y` of a first character would do nothing.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, which ran the page's program on Dec 29 2026, place characters by `x`, `dx`, `dy` and `rotate` as the corrected steps do. Firefox adds `y` for text on a horizontal path, which the text ignores and Chromium too. Both and WebKit 27.2 (Playwright's build 2413) were asked `tests/operations/svgtext.js` on Jan 1 2027.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### The characters of an SVG text, their lengths, their angles and how they are painted (SVG 2 §11.9, §11.10.3.2, §11.13.1)

- **The reference**: a text in `defs`, `clipPath`, `mask`, `marker`, `pattern` or `symbol` has no characters; `getComputedTextLength()` of a text without characters throws; `getRotationOfChar()` is the direction of the advance, 90 degrees for a letter that stands upright in a line that goes down; `xml:space="default"` removes line feeds; and all letters of a chunk are painted as one path, also those of several elements.
- **Here** ([a-text-that-is-not-drawn](docs/spec-issues/a-text-that-is-not-drawn.md), [the-length-of-a-text-without-characters](docs/spec-issues/the-length-of-a-text-without-characters.md), [the-rotation-of-a-character-that-stands-upright](docs/spec-issues/the-rotation-of-a-character-that-stands-upright.md), [a-line-feed-in-a-text](docs/spec-issues/a-line-feed-in-a-text.md), [the-painting-of-a-chunk](docs/spec-issues/the-painting-of-a-chunk.md)): such a text is laid out; the length is 0; the angle is that of the glyph; a line feed is a space; and each element's letters are painted by themselves, and each letter that `dx`, `dy` or `rotate` moves. The steps are in `spec-data/svg2/20261006/`, and hold in every profile.
- **Why**: the three engines agree against the text, and for the length, the angle and the line feed web-platform-tests asserts it. WebKit removes line feeds, as the text says.
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 (Playwright's build 2413), asked with `tests/operations/svgtext.js` and `textpictures.js` on Jan 1 2027.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite operations/svgtext`, `operations/textpictures`.

### The stroke of an SVG shape is as wide as `stroke-width` (SVG 2 §13.5.7)

- **The reference**: a stroke has all points within `stroke-width` of the path; it is made as the union with a shape that is not there; `pathLength` makes a dash shorter where it is to make it longer; a closed subpath without dashes gets two caps and no join at its start; the line join region is asked for where none was made.
- **Here** ([svg-stroke-shape](docs/spec-issues/svg-stroke-shape.md)): half of the width on each side, the union of the dashes, `pathLength` the other way around, a join and no caps for a closed subpath without dashes, and the miter only for `miter`. The correction is in `spec-data/svg2/20261006/corrections.txt`, and holds in every profile.
- **Why**: read as written, a run stops, and the shape is not that of the text's own properties `stroke-width`, `stroke-linecap` and `pathLength`.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, which ran the page's program on Dec 29 2026, answer `isPointInStroke` as the corrected steps do.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### `getCharNumAtPosition` goes through all characters (SVG 2 §11.13.1, step 5)

- **The reference**: a loop “while _charnum_ < _last_” has no step that changes _charnum_, and _last_ is the index of the last character. Step 1 counts each character in the DOM, and the methods beside it count the addressable ones.
- **Here** ([svg-get-char-num-at-position](docs/spec-issues/svg-get-char-num-at-position.md)): it goes on up to _last_, and adds 1 each time, and the addressable characters have the indices. The corrections are in `spec-data/svg2/20261006/corrections.txt`, and hold in every profile.
- **Why**: read as written, the method never ends for a text with two characters or more, and gives indices that `getExtentOfChar` refuses.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, which ran the page's program on Dec 30 2026, find each of six characters, and -1 beside them.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### `consolidate` multiplies the transforms before it removes them (SVG 2 §8.14.2, steps 3 and 5)

- **The reference**: step 3 empties the list, and step 5 multiplies the matrices of all transforms in it.
- **Here** ([svg-consolidate](docs/spec-issues/svg-consolidate.md)): the product is made before the list is emptied. The correction is in `spec-data/svg2/20261006/corrections.txt`, and holds in every profile.
- **Why**: read as written, the product is always the identity matrix. A change of the text with the same order is open.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, which ran the page's program on Dec 30 2026, give the product of both transforms. Chromium leaves the attribute as it was, which the text does not.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### `removeItem` changes the attribute (SVG 2 §4.5.4)

- **The reference**: `removeItem` detaches an item and removes it from the list. Every other method that changes the list reserializes the attribute.
- **Here** ([svg-remove-item](docs/spec-issues/svg-remove-item.md)): so does `removeItem`. The correction is in `spec-data/svg2/20261006/corrections.txt`, and holds in every profile.
- **Why**: read as written, the attribute has an item more than the list that reflects it. A change of the text with this step is open.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, which ran the page's program on Dec 30 2026, change the attribute, for points, lengths and transforms.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### Four things that SVG 2 asks for and no browser does (SVG 2 §5.4.1, §5.5, §8.10, §11.8.2)

- **The reference**: a script can read the shadow tree of a `use` element and gets an error when it changes it; `refX` and `refY` move a `symbol`; a `use` that references nothing has a box at its `x` and `y`; `method="stretch"` bends the glyphs of a text along its path.
- **Here** ([use-element-shadow-tree](docs/spec-issues/use-element-shadow-tree.md), [symbol-reference-point](docs/spec-issues/symbol-reference-point.md), [bounding-box-of-an-unresolved-reference](docs/spec-issues/bounding-box-of-an-unresolved-reference.md), [text-path-method-stretch](docs/spec-issues/text-path-method-stretch.md)): none of it, in every profile.
- **Why**: the three engines agree against the text.
- **Browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, asked with the pages of `tests/profiles/svg/svg2-checks`, `svg2-behavior` and `svg2-text` on Dec 31 2026.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### Markers, gradients and paths where no browser does as SVG 2 says (SVG 2 §4.4.3, §8.10, §9.3.4, §9.4, §13.7, §14.2)

- **The reference**: `refX` and `refY` of a marker have keywords; every shape has markers; a segment without a length has the direction of its neighbor; a radial gradient whose two circles are the same paints nothing; the tables of gradients and patterns give `<length>` where their own initial values are percentages; a second closepath makes a subpath of one point, which has caps; every point of a path is inside of it; a rendered path without data has a point for `getPointAtLength`; and a hidden group has a box in the example and none in the algorithm.
- **Here** ([marker-reference-keywords](docs/spec-issues/marker-reference-keywords.md), [markers-on-basic-shapes](docs/spec-issues/markers-on-basic-shapes.md), [markers-beside-no-length](docs/spec-issues/markers-beside-no-length.md), [radial-gradient-without-a-radius](docs/spec-issues/radial-gradient-without-a-radius.md), [svg-attribute-tables](docs/spec-issues/svg-attribute-tables.md), [svg-closepath-twice](docs/spec-issues/svg-closepath-twice.md), [points-on-a-path-without-an-area](docs/spec-issues/points-on-a-path-without-an-area.md), [svg-point-of-an-empty-path](docs/spec-issues/svg-point-of-an-empty-path.md), [box-of-a-hidden-container](docs/spec-issues/box-of-a-hidden-container.md)): a keyword is 0; `rect`, `circle` and `ellipse` have no markers; for a marker such a segment points along the x-axis; the last color is painted; these attributes take percentages and numbers; the second closepath has no caps; three steps say which points of the path are inside; such a path is an *InvalidStateError*; and a hidden group has no box, nor has what is hidden itself, as web-platform-tests asserts. All of it is in the steps under `spec-data/svg2/20261006/`, and holds in every profile.
- **Why**: the three engines agree against the text, but for the boxes, where the text says two things and Chromium does something else than Firefox and WebKit.
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, asked with the scripts of `tests/operations/` on Dec 31 2026.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: the suite `operations` (`markers.js`, `paints.js`, `effects.js`, `strokes.js` and `boxes.js` in `tests/operations/`).

### An object of an SVG attribute that is changed (SVG 2 §4.5.2 to §4.5.4)

- **The reference**: setting `value` of a length or an angle makes it a number without a unit; `valueInSpecifiedUnits`, `valueAsString` and the two methods for units don't write a presentation attribute back; and the numbers, points and transforms of an animated list can be changed.
- **Here** ([svg-value-keeps-its-unit](docs/spec-issues/svg-value-keeps-its-unit.md), [svg-length-of-a-property](docs/spec-issues/svg-length-of-a-property.md), [svg-items-of-animated-lists](docs/spec-issues/svg-items-of-animated-lists.md)): the unit stays, all of these write the attribute back, and every item of an animated list is read only. The corrections are in `spec-data/svg2/20261006/corrections.txt`, and hold in every profile.
- **Why**: the three engines agree against the text.
- **All three browsers**: the same three, asked with `tests/operations/reflecting.js` on Dec 31 2026.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: the suite `operations` (`tests/operations/reflecting.js`).

### What CSS Masking asks for and no browser does (CSS Masking 1 §6.1, §7.1, §8, §9.1, appendix B; SVG 2 §16.1.7)

- **The reference**: an element whose `mask` refers to nothing isn't drawn; a `mask` that gives nothing of its region has none; `mask-border` applies to elements of SVG; `stroke-box` is made from half of the stroke width, multiplied by the miter limit where a join is a miter; a `clipPath` with a `use` of a group is ignored; and a reference that leads back to itself is invalid, without a word on which one of a `clipPath` that clips itself.
- **Here** ([mask-reference-to-nothing](docs/spec-issues/mask-reference-to-nothing.md), [mask-without-a-region](docs/spec-issues/mask-without-a-region.md), [clip-path-of-an-indirect-use](docs/spec-issues/clip-path-of-an-indirect-use.md), [mask-border-of-an-svg-element](docs/spec-issues/mask-border-of-an-svg-element.md), [stroke-bounding-box-by-half-widths](docs/spec-issues/stroke-bounding-box-by-half-widths.md), [clip-path-of-a-clip-path-by-itself](docs/spec-issues/clip-path-of-a-clip-path-by-itself.md)): such an element of SVG is drawn as without a mask, the region is then −10% and 120%, a `use` of a group gives nothing to its `clipPath`, `mask-border` does nothing for an element of SVG, `stroke-box` is SVG 2's stroke bounding box, and only the inner reference of a `clipPath` or a `mask` is left out. All of it is in the steps of `spec-data/css-masking/20210805/masking.notation`, and holds in every profile.
- **Why**: the three engines agree against the text.
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, asked with the pages of `tests/profiles/svg/masks`, `masks-2` and `masks-3` on Dec 31 2026.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: the suite `operations` (`tests/operations/masks.js`, `effects.js`).

### The declarations at the end of a block, and the tokens of `unicode-range` (CSS Syntax 3 §5.5.5, §5.5.11)

- **The reference**: a block gives back the rules in it, with the declarations in front of each; those behind the last rule are in no result. The value of `unicode-range` is consumed from a list of tokens, by an algorithm that takes a token stream.
- **Here** ([last-declarations-of-a-block](docs/spec-issues/last-declarations-of-a-block.md), [tokens-that-are-no-stream](docs/spec-issues/tokens-that-are-no-stream.md)): the last declarations are appended where the block ends, and the list is made a token stream first. Both corrections are in `spec-data/css-syntax-3/20261001/corrections.txt`, and hold in every profile.
- **Why**: by the text, `a { color: red }` has no declaration, and no `unicode-range` can be read. The three engines agree against it, and WPT with them (`css/css-syntax/missing-semicolon.html`, `urange-parsing.html`).
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, asked with the page of `tests/profiles/css/syntax` on Jan 1 2027.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `lean/Web/CssSyntaxTest.lean`, `cases` and `asked`.

### Calculations that the text leaves without a result, a sum that is subtracted, and `-0` (CSS Values 4 §10.9.1, §10.10.1, §10.13)

- **The reference**: the steps that simplify a calculation tree have none for a function that can't be computed yet, `sign(1em)`; a sum that is subtracted stays a sum, `calc(1px - (2em - 3px))`; the serialization of an infinite length has no closing parenthesis; and `-0` is a positive zero.
- **Here** ([functions-that-nothing-simplifies](docs/spec-issues/functions-that-nothing-simplifies.md), [sums-that-are-subtracted](docs/spec-issues/sums-that-are-subtracted.md), [no-parenthesis-behind-infinity](docs/spec-issues/no-parenthesis-behind-infinity.md), [minus-zero-in-a-calculation](docs/spec-issues/minus-zero-in-a-calculation.md)): such a function stays with its simplified children, each value of the sum is negated, `calc(-2em + 4px)`, the parenthesis is closed, and `-0` is negative. Three are in `spec-data/css-values-4/20240312/corrections.txt`, the last one in `TheNumberOfAToken` of `calculations.notation`, and all hold in every profile.
- **Why**: the three engines agree against the text, and WPT with them (`css/css-values/signed-zero.html`, `calc-infinity-nan-serialize-length.html`).
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, asked with the page of `tests/profiles/css/values` on Jan 1 2027.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `lean/Web/CssValuesTest.lean`, `asked`.

### A cycle through a fallback that nobody uses (CSS Variables 1 §2.3)

- **The reference**: a custom property refers to all that stand in its `var()`s, “including in the fallback argument”, and when that goes in a circle all of them are invalid.
- **Here** ([cycles-in-a-fallback](docs/spec-issues/cycles-in-a-fallback.md)): a fallback counts only when what stands in front of it gives nothing, in `TheFallbackToLookAt` of `spec-data/css-variables-1/20220616/variables.notation`, in every profile.
- **Why**: the three engines agree against the text, and WPT with them (`css/css-variables/variable-cycles.html`, “Cycle in unused fallback”).
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, asked with `tests/operations/variables.js` on Jan 1 2027.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: the suite `operations`, `variables/…`: a cycle in a fallback that isn't used, and the sets of six properties.

### What some shorthands set (CSS Flexbox 1 §7.1, CSS UI 4 §3.1, CSS Animations 2 §3.9, CSS Transitions 2 §2.5, Scroll-driven Animations 1, CSS Fonts 4 §2.1.1)

- **The reference**: `flex: 1` has a basis of `0`, `outline: auto` a color of `auto`, `animation` takes a timeline, a negative time is no valid duration though it is the first one, `view-timeline` leaves the inset alone, `none` stands alone for the name of a timeline, and no word of a font's name is a CSS-wide keyword.
- **Here** ([shorthands-as-engines-read-them](docs/spec-issues/shorthands-as-engines-read-them.md)): `0%`, `currentcolor`, no timeline, the delay, the inset is set, a list, and any word, in every profile.
- **Why**: the three engines agree against the texts, and WPT with them where it asks.
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, asked with the page of `tests/profiles/css/shorthands` on Jan 1 2027.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: the suite `css`, `shorthands/…`.

### How a declared value is written, and two grammars (CSSOM 1 §6.7.2; CSS Shapes 1 §3.1; SVG 2 §9.3.2)

- **The reference**: an angle and a frequency are written in their canonical unit, a time in seconds, a resolution in `dppx`, an address as the absolute one, a number in the shortest form, `.5`, and what can be left out isn't there: `counter-increment: a`. A path's string stays as it was written. `shape()` has no comma behind its first position, and the value of `d` is a string.
- **Here** ([values-that-browsers-write-otherwise](docs/spec-issues/values-that-browsers-write-otherwise.md), [grammars-as-engines-read-them](docs/spec-issues/grammars-as-engines-read-them.md)): units and addresses as their author wrote them, `0.5`, `counter-increment: a 1`, the commands of a path anew, a comma in `shape()`, and `path()` for `d`, in every profile.
- **Why**: the three browsers agree against the text, and a program that reads `element.style.cssText` sees it.
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, asked with the page of `tests/profiles/css/declarations` on Jan 1 2027.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: the suite `css`, `declarations/…`.

### The name of a custom property is written as an identifier (CSSOM 1 §6.6, serialize a CSS declaration, step 2)

- **The reference**: the name is written as it is, so `--a;b` comes out without its backslash, and what was written is no declaration any more when it is read again.
- **Here** ([names-of-custom-properties](docs/spec-issues/names-of-custom-properties.md)): as “serialize an identifier” has it, in every profile. The correction is in `spec-data/cssom-1/20210826/corrections.txt`.
- **Why**: the three browsers do, and `css/cssom/variable-names.html` of web-platform-tests asserts it.
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, twelve names, run on Jan 2 2027.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`; the suite `idl`, `expressions/styles/…`; the suite `wpt`, `css/cssom/variable-names.html`.

### The declarations of a `style` attribute, and what a block begins (CSS Syntax 3 §5.5.5, CSSOM 1 §6.6)

- **The reference**: CSSOM parses a block of declarations with “parse a list of declarations” of CSS Syntax, which the pinned text hasn't got any more: it has “parse a block's contents” in its place, where `a { } color: red` is a nested rule and then a declaration.
- **Here**: a `style` attribute and `cssText` have declarations alone, as CSS Style Attributes §3 says with CSS 2 §4.2: a block is a part of the declaration that it stands in, so `a { } color: red; top: 1px` has `top` only.
- **Why**: the newer text leaves the older one without what it refers to, and the three browsers agree.
- **All three browsers**: as above, and `tests/idl/expressions.txt`, topic `styles`.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: the suite `idl`, `expressions/styles/…`.

### Logarithms to a base below 1, and zeros that are subtracted (CSS Values 4 §10.5.1, §10.10.1)

- **The reference**: “In log(A, B), … If A is 0⁺ or 0⁻, the result is −∞. … If A is +∞, the result is +∞”, for every base; and a negated value is “(0 - value)”, so that `-1 * 0 - 0` is 0⁺.
- **Here** ([logarithms-of-a-base-below-one](docs/spec-issues/logarithms-of-a-base-below-one.md), [the-sign-of-a-zero-that-is-subtracted](docs/spec-issues/the-sign-of-a-zero-that-is-subtracted.md)): `log(0, .5)` is +∞ and `log(infinity, .5)` is −∞; a zero that is subtracted has the other sign.
- **Why**: the three browsers agree, and for the zero §10.9.1 of the same text does, too.
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, asked on Jan 2 2027 for `z-index: log(0, .5)`, `log(infinity, .5)` and `calc(1 / (-1 * 0 - 0))`.
- **Approval**: vjeux's rule above for what every browser does against the text, Jan 1 2027.
- **Tests**: `Web.CssValues.nothing_is_wrong`.

### Four rules of CSS 2 for boxes that no browser keeps (CSS 2 §8.3.1, §9.5.2, §10.6.7, §10.7)

- **The reference**: (1) “bottom margin of a last in-flow child and bottom margin of its parent if the parent has 'auto' computed height” adjoin, and “The change of used 'height' has no effect on margin collapsing except as specifically required by rules for 'min-height' or 'max-height' in "Collapsing margins"”, which names none for this pair: the margin of the last child goes on below a parent that `min-height` or `max-height` makes higher or lower. (2) The fourth pair is “top and bottom margins of a box that […] has zero computed 'min-height', zero or 'auto' computed 'height', and no in-flow children”: with `height: 0` and a child whose margins collapse through it, the box has a child, and no other rule says that its own margins adjoin. (3) The height of a block formatting context with `height: auto` ends at “the bottom margin-edge of the bottommost block-level child box”, which isn't the last one where that has a margin below 0. (4) With `clear` the top border edge is “below the bottom outer edge of any left-floating boxes”, and a float whose outer height is below 0 has that edge above its top.
- **Here** ([rules-for-boxes-that-no-browser-keeps](docs/spec-issues/rules-for-boxes-that-no-browser-keeps.md)): (1) the margin of the last child ends at a parent whose height `min-height` or `max-height` changes; (2) the margins of such a box collapse through it, as a note of §8.3.1 has it (“all of its in-flow children's margins (if any) collapse”); (3) the last child in the flow counts; (4) such a float ends no higher than the top of its containing block for a box that clears it in the same one. In every profile.
- **Why**: the three browsers agree against the text. For (4) they agree where the float begins at that top or above it and the containing block has no border and no padding there; with one, WebKit counts from the border edge, and the two others, as the steps here, from the content edge. Where the float begins below the top, WebKit does as the text says and the two others don't (`docs/disagreements.md`).
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, asked with pages of one sentence each on Jan 2 2027: `min-height-child-margin`, `max-height-child-margin` and six more; `height-0-empty-child` and two more; `bottommost-is-not-the-last` and `bottommost-is-not-the-last-2`; `clear-block-with-a-negative-margin`, `clear-zero-height-and-a-negative-margin`.
- **Approval**: vjeux's rule above for what every browser does against the text, Jan 1 2027.
- **Tests**: the suite `pages`, `sentences/…`, by these names.

### Floats of other containing blocks, and those without a width (CSS 2 §9.5, §9.5.1)

- **The reference**: “The right outer edge of a left-floating box may not be to the right of the left outer edge of any right-floating box that is next to it. Analogous rules hold for right-floating elements.” And a box that establishes a block formatting context “must not overlap the margin box of any floats in the same block formatting context as the element itself”.
- **Here** ([rules-for-boxes-that-no-browser-keeps](docs/spec-issues/rules-for-boxes-that-no-browser-keeps.md)): a float that stands outside of the containing block of such a box doesn't count for it, so that a margin below 0 can put the one over the other; a float of the other side that stands in another containing block counts only where it reaches into the containing block of the one that is placed; and in a containing block whose width is 0 a float without a width has a place beside any other, and no other float minds it. In every profile.
- **Why**: the three browsers agree against the text.
- **All three browsers**: as above: `rule-3-right-float-further-out`, `rule-3-left-float-further-out-too-wide`, `rule-3-right-float-at-the-edge` and its neighbors; `no-width-float-beside-a-right-one`, `float-beside-a-right-one-of-no-width`; `outside-left-float-under-a-negative-margin` and eight more. Of 958 questions with one to three floats in a containing block of width 0 the browsers agree on where the floats are in 510; the nine rules alone give other places in 23 of these.
- **Approval**: vjeux's rule above, Jan 1 2027.
- **Tests**: the suite `pages`, `sentences/…`, by these names.

### Blocks inside of inline boxes (CSS 2 §8.3.1, §9.2.1.1)

- **The reference**: an inline box is “broken around the block-level box”, into “two boxes (even if either side is empty), one on each side”, so that the block is no box of the inline element. And the border edge of a block through which margins collapse is where “it would have been if the element had a non-zero bottom border”.
- **Here** ([rules-for-lines-that-no-browser-keeps](docs/spec-issues/rules-for-lines-that-no-browser-keeps.md)): the block is a box of each inline element around it too, which `getClientRects()` shows, and one that is empty and stands behind another block is below its bottom margin. In every profile.
- **Why**: the three browsers agree against the text.
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, asked on Jan 2 2027 with the pages `lines`: "which rectangle a block gives to the inline box around it", "an empty block in an inline box, and its margins".
- **Approval**: vjeux's rule above for what every browser does against the text, Jan 1 2027.
- **Tests**: the suite `pages`, `lines/…`, by these names; the suite `layout`, `normal-flow/block-in-inline-…`.

### Lines beside floats, and `clear` on `br` (CSS 2 §9.5, §9.5.2)

- **The reference**: “If a shortened line box is too small to contain any content, then the line box is shifted downward”; `clear` “Applies to: block-level elements”.
- **Here** ([rules-for-lines-that-no-browser-keeps](docs/spec-issues/rules-for-lines-that-no-browser-keeps.md)): a line of a block container with `text-wrap-mode: nowrap` stays beside the float, however little room it has there, and the line behind a `br` with `clear` is below the floats of these sides. In every profile.
- **Why**: the three browsers agree against the text.
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, asked on Jan 2 2027 with the pages `lines`: "text that does not wrap beside a float", "clear on br".
- **Approval**: vjeux's rule above for what every browser does against the text, Jan 1 2027.
- **Tests**: the suite `pages`, `lines/…`, by these names.

### What `middle`, `text-top` and `text-bottom` align (CSS Inline 3 §4.2.2)

- **The reference**: a box is aligned “by positioning its alignment baseline to match the corresponding baseline of its parent”: for `middle` the x-middle baselines, for `text-top` the text-over ones, both of the font.
- **Here** ([rules-for-lines-that-no-browser-keeps](docs/spec-issues/rules-for-lines-that-no-browser-keeps.md)): the middle, the top and the bottom of the box whose height is `line-height`, or of the margin box of an atomic inline, as CSS 2 §10.8.1 says. In every profile.
- **Why**: the three browsers agree, and they have CSS 2's rule.
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, asked on Jan 2 2027 with the pages `lines`: "vertical alignment of inline boxes".
- **Approval**: vjeux's rule above for what every browser does against the text, Jan 1 2027.
- **Tests**: the suite `pages`, `lines/vertical alignment of inline boxes`.

### Where the letter spacing stands, and `text-align-all` (CSS Text 4 §7.1, §7.3, §8.2)

- **The reference**: “Letter-spacing is applied to each typographic character unit by inserting half of the additional spacing on each side; except it is not applied at the beginning or end of a line.” And `text-align` is a shorthand of `text-align-all` and `text-align-last`.
- **Here** ([rules-for-lines-that-no-browser-keeps](docs/spec-issues/rules-for-lines-that-no-browser-keeps.md)): the whole spacing stands behind each character, also at the end of a line, and a line goes by `text-align`, the last one by `text-align-last` where that isn't `auto`. In every profile.
- **Why**: the three browsers agree against the text.
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, asked on Jan 2 2027 with the pages `lines`: "letter-spacing and word-spacing", "justified lines"; `text-align-all` is a property that none of them knows.
- **Approval**: vjeux's rule above for what every browser does against the text, Jan 1 2027.
- **Tests**: the suite `pages`, `lines/…`, by these names.

### The flex base size with `box-sizing: border-box` (CSS Flexbox 1 §9.2)

- **The reference**: “the sizing calculations that floor the content box size at zero when applying box-sizing are also ignored. (For example, an item with a specified size of zero, positive padding, and box-sizing: border-box will have an outer flex base size of zero—and hence a negative inner flex base size.)”
- **Here** ([rules-for-lines-that-no-browser-keeps](docs/spec-issues/rules-for-lines-that-no-browser-keeps.md)): the inner flex base size is never below 0. In every profile.
- **Why**: the three browsers agree against the text.
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, asked on Jan 2 2027 with the page "flexible lengths" of `flex`.
- **Approval**: vjeux's rule above for what every browser does against the text, Jan 1 2027.
- **Tests**: the suite `pages`, `flex/flexible lengths`.

### A font size that changes with `monospace` (CSS Cascading and Inheritance 5 §7.2, CSS Fonts 4 §2.5)

- **The reference**: “The inherited value of a property on an element is the computed value of the property on the element's parent element”, so that an element with `font-family: monospace` under one of 16 pixels has 16 pixels too.
- **Here** ([font-size-that-changes-with-monospace](docs/spec-issues/font-size-that-changes-with-monospace.md)): an element whose family is the generic `monospace` alone, in a parent with another one, inherits the size that the same keyword has for its own family, 13 pixels for `medium`, and a size that came of a keyword by percentages and the like times 13/16; out of it times 16/13. A size that a length gave stays. In every profile.
- **Why**: every browser does it, and a page with `<pre>` or `<code>` shows it: `getComputedStyle()` gives 13 pixels.
- **All three browsers**: asked on Jan 1 2027 for 4,656 sizes in chains of two and three elements. The rule gives all of Chromium 159.0.8154.112's answers and 4,604 of WebKit 2413's, which has no size below 9 pixels that came of a keyword and forgets the keyword where `initial` gives the size; with 12 for 13 it gives 4,341 of Firefox 162.0.2's (`docs/disagreements.md`).
- **Approval**: vjeux's rule above, Jan 1 2027.
- **Tests**: the suite `pages`, `things/…`: monospace.

### The attribute `hidden` is a presentational hint (HTML §15.3.1, §15.2)

- **The reference**: `[hidden]:not([hidden=until-found i]):not(embed) { display: none; }`, the rule for `hidden=until-found` and the one for `embed` stand in a style sheet that is “used as part of the user-agent level style sheet defaults”, so that `display: revert` in a `style` attribute goes back to `none`.
- **Here** ([hidden-is-a-presentational-hint](docs/spec-issues/hidden-is-a-presentational-hint.md)): these three rules are presentational hints, which count as rules of an author (CSS Cascade 5 §6.5) and which `revert` takes away. In every profile.
- **Why**: the three browsers agree against the text: `<p hidden style="display: revert">` is a `block`.
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, asked on Jan 2 2027 for `p`, `b` and `hidden=until-found` with `revert`, `revert !important`, `revert-layer` and `all: revert`; a `dialog` that isn't open, a popover, `datalist` and `title` keep `none`.
- **Approval**: vjeux's rule above, Jan 1 2027.
- **Tests**: `what_is_hidden_has_no_focus` of `lean/Run/FocusTest.lean`, in the suite `idl`.

### `display` of `frameset` and `switch` (CSS Display 4, appendix B)

- **The reference**: the appendix, which says of itself that it isn't normative, has `contents` computing to `none` for `frameset`, and strips “All other SVG container elements that are also renderable elements” from the tree, one of which is `switch`.
- **Here** ([display-of-unusual-elements](docs/spec-issues/display-of-unusual-elements.md)): `display` computes to `block` for a `frameset`, whatever it is given, also `none`, and `contents` to `none` for a `switch`. In every profile.
- **Why**: the three browsers agree against the text.
- **All three browsers**: as above: `display-of-elements`, `contents-in-svg`, `contents-in-svg-2`.
- **Approval**: vjeux's rule above, Jan 1 2027.
- **Tests**: the suite `pages`, `sentences/…`, by these names; they stop until `getComputedStyle()` is there (CSSOM §7.2).

### `:scope` in a fragment, and `:lang()` (Selectors 4 §7.2, §8.5)

- **The reference**: `:scope` stands for a fragment or a shadow root on which `querySelectorAll()` is called, as the parent of what is in it; `:lang()` compares language tags in their canonical extlang form, so that `:lang(zh)` matches `cmn`; and `:lang("")` matches what has no language.
- **Here** ([scope-in-a-fragment](docs/spec-issues/scope-in-a-fragment.md), [language-ranges-without-a-canonical-form](docs/spec-issues/language-ranges-without-a-canonical-form.md), [language-range-of-nothing](docs/spec-issues/language-range-of-nothing.md)): `:scope` matches nothing there, tags are compared as they are written, and the empty range matches nothing. The corrections are in `spec-data/selectors-4/20260122/corrections.txt`, and hold in every profile. One more correction there returns the list that 17.3 makes ([list-of-what-matches-in-a-tree](docs/spec-issues/list-of-what-matches-in-a-tree.md)).
- **Why**: no engine does what the text says. For `:scope` WPT asserts what they do (`css/selectors/scope-selector.html`), and for `:lang()` it is silent.
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, asked with `tests/operations/selectors.js` on Jan 1 2027.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: the suite `operations`, `selectors/…`: a fragment, a shadow tree, tags of one language, languages.

### What Filter Effects asks for and no browser does (Filter Effects 1 §9.2, §9.5, §9.9, §9.10, §9.17, §9.21, §11.4, §14.3, appendix A)

- **The reference**: `BackgroundImage` and `BackgroundAlpha` are what is behind the element; `no-composite` turns off alpha compositing in `feBlend`; one radius of 0 or less disables `feMorphology`; a spot light has any exponent; a script gets the sum of the kernel for a `divisor` that is not there, and the attribute `in` for the `type` of a transfer function; `feImage` shows a `symbol`, as a `use` does; the formula of `feConvolveMatrix` multiplies `bias` by the opacity; the code of `feTurbulence` leaves out random vectors longer than 1; and of two accumulated filters only the second one is left.
- **Here** ([filter-background-image](docs/spec-issues/filter-background-image.md), [feblend-no-composite](docs/spec-issues/feblend-no-composite.md), [femorphology-one-radius](docs/spec-issues/femorphology-one-radius.md), [fespotlight-exponent](docs/spec-issues/fespotlight-exponent.md), [feconvolvematrix-divisor](docs/spec-issues/feconvolvematrix-divisor.md), [filter-type-of-a-transfer-function](docs/spec-issues/filter-type-of-a-transfer-function.md), [feimage-of-an-element](docs/spec-issues/feimage-of-an-element.md), [feconvolvematrix-bias](docs/spec-issues/feconvolvematrix-bias.md), [feturbulence-random-vectors](docs/spec-issues/feturbulence-random-vectors.md), [accumulation-of-filters](docs/spec-issues/accumulation-of-filters.md)): the two names are names that aren’t there, `no-composite` does nothing, a radius of 0 or less is 0 beside a greater one, such an exponent is 1, the script gets 1 and `type`, `feImage` shows no `symbol`, `bias` is added as the sentence below the formula says, the noise is that of SVG 1.1's code, and each function of one filter is added to that of the other. All of it is in the steps under `spec-data/filter-effects/20181218/`, and holds in every profile.
- **Why**: the three engines agree against the text.
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, asked with the pages of `tests/profiles/svg/filters`, `filters-2` and `newer-texts` on Dec 30 and 31 2026.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: the suite `operations` (`tests/operations/filters.js`, `effects.js`); the lists that are accumulated in the cases of `lean-web-operations`' own steps there.

### An animated color goes through the sRGB space (SVG Animations 2, `animate`; SVG 2 §13.9)

- **The reference**: `color-interpolation` says in which space the colors between two values of an animation are.
- **Here** ([color-interpolation-of-animations](docs/spec-issues/color-interpolation-of-animations.md)): in sRGB, whatever the property says. It is in the steps of `spec-data/svg-animations/2026-12-14/animations.notation`, and holds in every profile.
- **Why**: the three engines agree against the text.
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, asked with the page of `tests/profiles/svg/animations` on Dec 31 2026.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `tests/profiles/svg/animations`; `suite operations/animation`, fill from="red" to="blue" with `color-interpolation="linearRGB"`.

### What SMIL Animation says of events, methods and frozen values, and no browser does (SMIL Animation 3.3.6, 3.6.4, 3.6.7, 6.2)

- **The reference**: a to-animation that is frozen keeps its value while the layers below it go on; a click that `begin` and `end` name ends an animation that plays and can't restart, and begins nothing; an `endElement()` before the begin leaves no interval; an access key begins an animation.
- **Here** ([a-to-animation-that-is-frozen](docs/spec-issues/a-to-animation-that-is-frozen.md), [an-event-that-begins-and-ends](docs/spec-issues/an-event-that-begins-and-ends.md), [an-end-before-the-begin](docs/spec-issues/an-end-before-the-begin.md), [access-keys-of-animations](docs/spec-issues/access-keys-of-animations.md)): a frozen to-animation goes on with what is below it; the click begins the next interval, too; an end that a method gives counts only while the element is active; no key begins anything. It is in the steps of `spec-data/smil-animation/20010904/`, and holds in every profile.
- **Why**: the three engines agree against the text. Web-platform-tests asserts the third (`svg/animations/scripted/end-element-on-inactive-element.svg`) and the fourth (`svg/animations/begin-end-accesskey-keypress.tentative.html`).
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 (Playwright's build 2413), asked with `tests/operations/animation.js` on Jan 1 2027; the access keys by web-platform-tests.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite operations/animation`.

### Two places where web-platform-tests says something else than SMIL Animation (SMIL Animation 3.6.5; SVG Animations 2, `animateMotion`)

- **The reference**: a begin that a method gave stays when the document is seeked to a time in front of it; a moveto inside the path of a discrete motion is no value of it.
- **Here** ([times-that-a-seek-clears](docs/spec-issues/times-that-a-seek-clears.md), [moveto-in-a-discrete-motion](docs/spec-issues/moveto-in-a-discrete-motion.md)): the times of methods go, as SMIL 3.0 says, and a moveto counts when `calcMode` is `discrete`. It holds in every profile; what each browser does stands in [docs/disagreements.md](docs/disagreements.md).
- **Why**: web-platform-tests asserts both: `svg/animations/seek-to-zero-clears-stale-instance-times.html`, `backwards-seek-resets-dynamic-begin-times.html` and `animateMotion-calcMode-discrete-path-curves.html`.
- **Browsers**: WebKit 27.2 (Playwright's build 2413) does the first and Chromium 159.0.8154.112 the second, and Firefox 162.0.2 neither (Jan 1 2027).
- **Approval**: vjeux's rule above, Dec 28 2026, as the decisions inbox applied it to the web the same day: the standards profile does what web-platform-tests asserts.
- **Tests**: `suite operations/animation`.

### `animVal` shows the animation, `rotate` and `orient` are added to, and `none` is no path to animate (SVG 2 §4.6, §9.3.2, §11.2.1, §13.7.1)

- **The reference**: `animVal` is the same as `baseVal`; `rotate` of a text and `orient` of a marker are "animatable but only for non-additive animations"; `none` is a value of `d`, from which an animation goes on at the half of its time.
- **Here** ([animval-shows-the-animation](docs/spec-issues/animval-shows-the-animation.md), [rotate-and-orient-are-added-to](docs/spec-issues/rotate-and-orient-are-added-to.md), [none-for-an-animated-path](docs/spec-issues/none-for-an-animated-path.md)): `animVal` has the value with its animations; both attributes are added to, as all numbers are; an animation of `d` with `none` among its values does nothing. The first is in `spec-data/svg2/20261006/corrections.txt` and `reflecting.notation`, the others in the steps of `spec-data/svg-animations/2026-12-14/`, and all hold in every profile.
- **Why**: the three engines agree against the text. Web-platform-tests asserts the first (`svg/animations/animVal-basics.html` and the other files there that read `animVal`).
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 (Playwright's build 2413), asked with `tests/operations/attributes.js` on Jan 1 2027.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite operations/attributes`.

### The content of a gradient is its `stop` elements (SVG 2 §14.1.1)

- **The reference**: a gradient takes the content of its template when it has no child elements other than descriptive ones, so one with an animation in it has no stops.
- **Here** ([content-of-a-gradient](docs/spec-issues/content-of-a-gradient.md)): it takes them when it has no `stop`, in every profile. The step is in `spec-data/svg2/20261006/painting.notation`.
- **Why**: the three engines agree against the text, and SVG 1.1 said the same as they do.
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 (Playwright's build 2413), asked with `tests/operations/paints.js` on Jan 1 2027. Web-platform-tests doesn't ask it.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite operations/paints`.

### Transforms of SVG's elements (CSS Transforms 1 §6, §7.2, §7.5, §8.1; CSS Transforms 2 §4.1.4, §11, §17; SVG 2 §5.5.2, §14.1.1)

- **The reference**: something has to stand between two transforms in an attribute, the production for `skewX` has the name `skewY`, and a form feed is no white space there; the reference box of a `clipPath` is defined by `clipPathUnits`; a list with a three-dimensional function is ignored on it; `non-scaling-stroke` does nothing in a 3D rendering context; `perspective`, `perspective-origin`, `transform-style` and `backface-visibility` are presentation attributes; `transform-origin` is animatable by `set` and `animate`; `animVal` represents the computed style of `transform`.
- **Here** ([svg-transform-grammar](docs/spec-issues/svg-transform-grammar.md), [transform-box-of-a-clip-path](docs/spec-issues/transform-box-of-a-clip-path.md), [three-dimensions-on-a-clip-path](docs/spec-issues/three-dimensions-on-a-clip-path.md), [vector-effect-in-three-dimensions](docs/spec-issues/vector-effect-in-three-dimensions.md), [presentation-attributes-of-css-transforms-2](docs/spec-issues/presentation-attributes-of-css-transforms-2.md), [svg-animated-transform-origin](docs/spec-issues/svg-animated-transform-origin.md), [animval-of-a-transform](docs/spec-issues/animval-of-a-transform.md)): `translate(1)scale(2)` has two transforms, `skewX` its own name, and a form feed is white space; the box is that of the viewport in both units; the function counts on a `clipPath`; the stroke doesn't scale in any context; of the attributes only `transform-origin` is one; it isn't animated; and `animVal` has the attribute with its animations. The first is in `spec-data/css-transforms/20190214/corrections.txt`, the others in the steps there, in `spec-data/css-transforms-2/20211109/`, `spec-data/svg2/20261006/` and `spec-data/svg-animations/2026-12-14/`. All hold in every profile.
- **Also here** ([svg-box-and-matrix-of-a-use](docs/spec-issues/svg-box-and-matrix-of-a-use.md), [svg-matrix-in-three-dimensions](docs/spec-issues/svg-matrix-in-three-dimensions.md), [svg-transforms-of-templates](docs/spec-issues/svg-transforms-of-templates.md)): `getBBox()` and `getCTM()` of a `use` leave out its `x` and `y`, which by the text are part of its system; they put the matrix of each element into the plane by itself, also in a 3D rendering context; and a gradient or a pattern takes the attribute of its template where its own computed transform is `none`, whether an attribute or a style sheet says so.
- **Why**: the three engines agree against the text, or where it says nothing.
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 (Playwright's build 2413), asked with `tests/operations/transforms.js` on Jan 2 2027.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite operations/transforms`.

### Transforms in between, added and accumulated (CSS Transforms 1 §7.2, §8.1, §8.3, §13.2.3; CSS Transforms 2 §5, §13.1.3, §14, §15)

- **The reference**: the pseudo code that puts a matrix together again from its parts moves the translation through the rest of it, turns both by the rotation, and has the two indexes of a rotation the other way around than everywhere else, so what comes back is another matrix; an animation to an attribute without a transform takes the transforms away; a rotation by 0 about any axis is one about the z axis on its way to `none`; two values of `scale` are added as numbers, and of two values of `rotate` the second one counts; and `attributeName="transform"` animates a gradient and a pattern.
- **Here** ([recomposed-matrices](docs/spec-issues/recomposed-matrices.md), [empty-transforms-in-an-animation](docs/spec-issues/empty-transforms-in-an-animation.md), [rotation-to-none](docs/spec-issues/rotation-to-none.md), [addition-of-scale-and-rotate](docs/spec-issues/addition-of-scale-and-rotate.md), [svg-animated-transform-of-a-paint-server](docs/spec-issues/svg-animated-transform-of-a-paint-server.md)): a matrix comes back as it was; such an animation does nothing where its `to` or its `by` is empty; the rotation keeps its axis; two values of `scale` are multiplied, and the angles of two rotations about one axis are added; and a paint server is animated by the name of its own attribute alone. The first is in the files `corrections.txt` of both texts, the others in their steps. All hold in every profile.
- **Why**: the three engines agree against the text, or where it says nothing.
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 (Playwright's build 2413), asked with `tests/operations/combining.js` and `transforms.js` on Jan 2 2027.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite operations/combining`, `suite operations/transforms`; `matrices_come_back_from_their_parts`.

### What every browser does otherwise with the times and values of animations (SMIL Animation 3.2.3, 3.6.7; SVG Animations 2; SVG 2 §4.2)

- **The reference**: `keyTimes` is ignored when an animation has no duration, also a wrong one; `.5s` is no time; `b.c.begin` is the begin of the element `b.c`, and `wallclock.begin` a wrong date; `initial`, `auto` and the other words of a geometry property are values to go from and to.
- **Here** ([keytimes-without-a-duration](docs/spec-issues/keytimes-without-a-duration.md), [times-without-a-first-digit](docs/spec-issues/times-without-a-first-digit.md), [dots-in-the-id-of-an-animation](docs/spec-issues/dots-in-the-id-of-an-animation.md), [words-for-an-animated-size](docs/spec-issues/words-for-an-animated-size.md)): `keyTimes` counts as with a duration, and an error there leaves the animation without an effect; `.5s` is half a second; a dot of an ID needs a backslash, and only `wallclock(` begins a date; an animation from or to such a word has no effect. It is in the steps of `spec-data/smil-animation/20010904/` and `spec-data/svg-animations/2026-12-14/`, and holds in every profile.
- **Also here** ([a-motion-path-with-an-error](docs/spec-issues/a-motion-path-with-an-error.md), [an-end-in-the-past](docs/spec-issues/an-end-in-the-past.md), [an-invalid-time-in-a-list](docs/spec-issues/an-invalid-time-in-a-list.md), [any-event-begins-an-animation](docs/spec-issues/any-event-begins-an-animation.md), [important-rules-of-authors-and-animations](docs/spec-issues/important-rules-of-authors-and-animations.md)): an animation goes along a `path` up to an error in it, where the text has no effect; `endElementAt` takes a negative offset, which the text doesn't allow; the times behind one that names nobody count, where they “will not be processed normally”; any event can be named in `begin`, and not only one with an event attribute; and every `!important` rule stands above an animation, not only those of a user.
- **And** ([a-begin-that-is-over-when-it-is-resolved](docs/spec-issues/a-begin-that-is-over-when-it-is-resolved.md), [the-base-value-of-a-geometry-property](docs/spec-issues/the-base-value-of-a-geometry-property.md), [white-space-in-from-and-to](docs/spec-issues/white-space-in-from-and-to.md)): an element whose active duration ends at the very moment at which its begin is known begins and ends, where the text has “If ABS(o) >= AD then the element does not begin”; `x`, `width` and the other geometry properties are animated from their attribute, or from 0 without one, also where a style gives the value; and white space around `from`, `to` and `by` is for the rules of the attribute, so a string keeps it.
- **Why**: the three engines agree against the text.
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 (Playwright's build 2413), asked with `tests/operations/timing.js`, `animation.js`, `attributes.js` and `sandwich.js` on Jan 1 2027. Web-platform-tests doesn't ask it.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite operations/timing`, `operations/animation`, `operations/attributes`, `operations/sandwich`.

### `target` of a link that names none (SVG 2 §4.6.7, §16.2)

- **The reference**: `target.baseVal` of an `a` without the attribute is `"_self"`, the initial value of its table.
- **Here** ([the-target-of-a-link-that-names-none](docs/spec-issues/the-target-of-a-link-that-names-none.md)): it is the empty string, in every profile. The step is in `spec-data/svg2/20261006/reflecting.notation`.
- **Why**: the three engines agree against the text.
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 (Playwright's build 2413), asked with `tests/operations/sandwich.js` on Jan 1 2027. Web-platform-tests doesn't ask it.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite operations/sandwich`.

### A drawing in an `image`, its fragment identifier, `systemLanguage` and `script` (SVG 2 §5.6.5, §12.2, §12.3, §15.9, §16.3.2)

- **The reference**: the root of a drawing in an `image` is cut off only as its `overflow` says; its size in a style counts, and without a `viewBox` it is never enlarged; `picture.png#xywh=0,0,10,10` is a part of the picture. The grammar of fragment identifiers has no `zoomAndPan(…)` and no semicolon at the end, and its names are those of XML. `systemLanguage=""` has no token. A `script` has the attributes `type`, `href` and `crossorigin`.
- **Here** ([svg-picture-in-an-image](docs/spec-issues/svg-picture-in-an-image.md), [svg-part-of-a-raster-image](docs/spec-issues/svg-part-of-a-raster-image.md), [svg-fragment-identifiers](docs/spec-issues/svg-fragment-identifiers.md), [svg-lists-between-commas](docs/spec-issues/svg-lists-between-commas.md), [svg-script-attributes](docs/spec-issues/svg-script-attributes.md)): the root is always cut off, only its attributes give it a size, and without a `viewBox` it has one of that size. A raster image is shown as a whole. `zoomAndPan(…)` and one semicolon at the end are allowed in a view, and every ID is a name. `systemLanguage=""` has one empty token. `async`, `defer` and `integrity` count for a `script`. The steps are in `linking.notation`, `painting.notation` and `document.notation` under `spec-data/svg2/20261006/`, and in `spec-data/html/2026-07/script-elements.notation`, and hold in every profile.
- **Why**: the three engines agree against the text, or web-platform-tests asserts it: the tokens (`svg/struct/systemLanguage-parsing.html`), `async` and `defer` (`svg/interact/scripted/async-01.svg`, `defer-01.svg`), and the `viewBox` of a root without one (`svg/linking/reftests/svgview-unspecified-synthesized-viewbox.html`).
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 (Playwright's build 2413), asked with `embedded.js`, `views.js`, `switches.js` and `svgscripts.js` in `tests/operations/` on Jan 1 2027.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite operations/embedded`, `operations/views`, `operations/switches`, `operations/svgscripts`.

### What gives a drawing its styles, where no browser does as SVG 2 says (SVG 2 §3.11, §5.3.2, §5.4.2, §5.5, §6.6, §7.8, §9.6.2, §10.2)

- **The reference**: `width` and `height` are presentation attributes of a nested `svg`, a `symbol` and a `use`, too; `display` of `defs`, `symbol`, `marker` and eight others computes to `none` over every rule, and that of the instance of a `symbol` to `inline`; percentages of `rx` and `ry` are of the rectangle; `path-length` is a property.
- **Here** ([sizes-by-attributes-alone](docs/spec-issues/sizes-by-attributes-alone.md), [display-of-never-rendered-elements](docs/spec-issues/display-of-never-rendered-elements.md), [radii-in-percentages](docs/spec-issues/radii-in-percentages.md), [path-length-is-no-property](docs/spec-issues/path-length-is-no-property.md), [what-is-hidden-of-a-foreign-object](docs/spec-issues/what-is-hidden-of-a-foreign-object.md), [numbers-in-presentation-attributes](docs/spec-issues/numbers-in-presentation-attributes.md)): these three elements have the size of their attributes, and a rule changes nothing; `display` computes to what the style says, and what is in these elements isn't drawn all the same; the percentages are of the viewport; the attribute `pathLength` is all there is. What lies outside of a `foreignObject` is hidden, as a table says and the style sheet doesn't, and a number counts as a length inside of a function of an attribute, which the text leaves open. The radii are in `spec-data/svg2/20261006/corrections.txt`, the others in their steps. All hold in every profile.
- **Why**: the three engines agree against the text.
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 (Playwright's build 2413), asked with `tests/operations/styling.js` on Jan 2 2027.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite operations/styling`.

### An attribute of SVG with a wrong value, or with a word in capitals (SVG 2 §4.2)

- **The reference**: a presentation attribute that is wrong counts as the initial value, and overrides the style sheet of the user agent. The value of every other attribute is read by CSS's syntax, in which `gradientUnits="USERSPACEONUSE"` and `mode=" screen"` are right.
- **Here** ([invalid-presentation-attributes](docs/spec-issues/invalid-presentation-attributes.md), [words-in-attributes](docs/spec-issues/words-in-attributes.md)): a presentation attribute that is wrong is no declaration. A word of another attribute counts only as it stands in its table. The steps are `TheDeclarationOfAPresentationAttribute` and `ParseAnAttributeValue` in `spec-data/svg2/20261006/types.notation`, and both hold in every profile.
- **Why**: the three engines agree against the text.
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 (Playwright's build 2413), asked with `tests/operations/reflecting.js` on Jan 1 2027. Web-platform-tests doesn't ask it.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite operations/reflecting`.

### An interval without a duration is taken once (SMIL Animation 3.6.8)

- **The reference**: the loop that looks for the first interval goes on from the end of one that is over before the document begins. An interval whose begin is its end is found again, and the loop never ends. The text excludes this for an `end` that is equal to the begin, and not for `repeatDur="0"`.
- **Here** ([an-interval-without-a-duration](docs/spec-issues/an-interval-without-a-duration.md)): the begin of such an interval isn't taken a second time, neither for the first interval nor for the next one. It holds in every profile.
- **Why**: read as written, a document with `begin="-1s" dur="2s" repeatDur="0"` never comes to its end.
- **Browsers**: Firefox 162.0.2 goes on to the next begin. Chromium 159.0.8154.112 and WebKit 27.2 take `repeatDur="0"` as if it weren't there (Jan 1 2027).
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite operations/animation`.

### `background` leaves `background-blend-mode` as it is (Compositing and Blending 1 §3.4.3)

- **The reference**: when the shorthand `background` is used, `background-blend-mode` is reset to its initial value.
- **Here** ([background-shorthand-and-blend-mode](docs/spec-issues/background-shorthand-and-blend-mode.md)): it keeps its value. It is in the steps of `spec-data/compositing/20240321/compositing.notation`, and holds in every profile.
- **Why**: the three engines agree against the text.
- **All three browsers**: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, asked with the page of `tests/profiles/svg/blending` on Dec 31 2026.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: none runs a shorthand yet. It is in a step that waits for its caller (spec 006 FR17).

## PDF

### A glyph without resources has those of the stream that shows it (ISO 32000-2, 7.8.3)

- **The reference**: a glyph of a Type 3 font that names a resource looks for it in the dictionary of its own stream, then in that of its font, and then in that of the page.
- **Here** ([pdf-resources-of-a-glyph](docs/spec-issues/pdf-resources-of-a-glyph.md)): the third place is the stream that shows the glyph, in every profile. Where that is a form or a pattern with resources of its own, these are others than the page's.
- **Why**: both viewers agree against the text.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, shown the file of `tests/profiles/iso32000-2/glyph-without-resources.case` on Jan 1 2027, once each. WebKit's builds for Linux show no PDF.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite pdf/viewers`, `Pdf.PageTest.glyphs_have_resources`.

### A quadrilateral whose points would cross has them in rows (ISO 32000-2, tables 176 and 182)

- **The reference**: the four points of a quadrilateral go around it against the clock, and the first two are the edge below the text.
- **Here** ([pdf-order-of-quad-points](docs/spec-issues/pdf-order-of-quad-points.md)): where that is a figure that crosses itself, the points stand in two rows, and the row that lies lower on the page is the edge below the text. The profiles of the browsers make an upright rectangle of any four points, each in its own way.
- **Why**: programs write the points in rows, and both viewers show the whole rectangle for them.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, shown the file of `tests/profiles/iso32000-2/quad-points-across.case` on Jan 1 2027, once each. WebKit's builds for Linux show no PDF.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite pdf/viewers`, `Pdf.EventsTest.quadrilaterals_by_profile`.

### The blend mode of an annotation with an appearance doesn't count (ISO 32000-2, 12.5.5)

- **The reference**: such an annotation is composited with its entries `BM`, `ca` and `CA`. Table 166 says of the last two that they are not used when there is an appearance.
- **Here** ([pdf-opacity-beside-an-appearance](docs/spec-issues/pdf-opacity-beside-an-appearance.md)): none of the three counts beside an appearance.
- **Why**: both viewers agree against the text about `BM`, and about `ca` and `CA` they agree with the table.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, shown the file of `tests/profiles/iso32000-2/opacity-beside-an-appearance.case` on Jan 1 2027, once each. WebKit's builds for Linux show no PDF.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite pdf/viewers`, `Pdf.EventsTest.opacity_beside_an_appearance`.

### A link that is read-only can be clicked, and a locked field can be filled in (ISO 32000-2, table 167)

- **The reference**: an annotation with the flag `ReadOnly` that is no widget doesn't answer a click, and what an annotation with `LockedContents` says, such as the value of a field, can't be changed by a user.
- **Here** ([pdf-flags-that-lock-annotations](docs/spec-issues/pdf-flags-that-lock-annotations.md)): such a link leads on, and a user can fill in such a field. Where `Locked` is there as well, Firefox's profile has no field for a text or a choice. What the flags say of other annotations holds.
- **Why**: both viewers agree against the text.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, given the files of `tests/profiles/iso32000-2/link-that-is-read-only.case` and `tests/profiles/iso32000-2/fields-with-locked-contents.case` with clicks and keys on Jan 1 2027, once each. WebKit's builds for Linux show no PDF.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite pdf/viewers`, `Pdf.EventsTest.what_answers_a_click`, `Pdf.EventsTest.texts_are_typed`.

### A user can fill in a form that its author has closed (ISO 32000-2, 12.8.2.2.1 and table 263)

- **The reference**: where the permissions of a document lead to the signature of its author, whoever shows it has to keep a user from the changes that this signature forbids.
- **Here** ([pdf-permissions-of-the-author](docs/spec-issues/pdf-permissions-of-the-author.md)): a user can fill in such a form. The signature doesn't hold any more then, as the text says, and `Pdf.File.permitsChange` says what the author allows.
- **Why**: both viewers agree against the text.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, given the file of `tests/profiles/iso32000-2/form-that-its-author-has-closed.case` and a click at its check box on Jan 2 2027, once each. WebKit's builds for Linux show no PDF.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite pdf/viewers`, `Pdf.SignedTest.permissions_are_those_of_all`.

### A usage that is `OFF` hides a group, and sizes and languages don't count (ISO 32000-2, 8.11.4.4)

- **The reference**: what the `Usage` of a group says for an occasion, a size, a language or a person counts only where a dictionary in `AS` of the configuration asks for it, and then all of these count. A group without one of the configuration's intents has no effect.
- **Here** ([pdf-optional-content-in-viewers](docs/spec-issues/pdf-optional-content-in-viewers.md)): where both viewers show the same, every profile shows that. So a group whose `ViewState` is `OFF` is hidden without any `AS`, a size, a language and a person say nothing, and `Not` of a group that is on hides also where its intent is another one. Each viewer's own way is in its profile. Whoever says who looks at the document and how gets what the text says.
- **Why**: both viewers agree against the text.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, shown the files of `tests/profiles/iso32000-2/layers-by-their-usage.case` and `tests/profiles/iso32000-2/layers-by-their-intents.case` on Jan 1 2027, once each. WebKit's builds for Linux show no PDF.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite pdf/viewers`, `Pdf.LayersTest.viewers_have_ways_of_their_own`.

### A `MaxLen` of 0 is no limit (ISO 32000-2, table 232)

- **The reference**: `MaxLen` is how many characters the text of a field has at most, a number from 0 on.
- **Here** ([pdf-no-characters-at-most](docs/spec-issues/pdf-no-characters-at-most.md)): a field with 0 takes any number of them.
- **Why**: both viewers agree against the text.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, given the file of `tests/profiles/iso32000-2/no-characters-at-most.case` with keys on Jan 1 2027, once each. WebKit's builds for Linux show no PDF.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite pdf/viewers`, `Pdf.EventsTest.texts_are_typed`.

### On a screen the tint transformation of a space of inks counts, also for `All`, for `NChannel` and for `None` among others (ISO 32000-2, 8.6.6.4 and 8.6.6.5)

- **The reference**: a tint of the ink `All` takes as much of all light away, a `DeviceN` space with no ink but `None` paints nothing, and each ink of an `NChannel` space that the device doesn't have is painted by the space that the document has for it.
- **Here** ([pdf-inks-none-and-all](docs/spec-issues/pdf-inks-none-and-all.md)): on a screen the color of all three is that of their tint transformation. A device that prints goes by the text. What a `Separation` of `None` paints is each viewer's own.
- **Why**: both viewers agree against the text.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, shown the file of `tests/profiles/iso32000-2/inks-of-a-screen.case` on Jan 1 2027, once each. WebKit's builds for Linux show no PDF.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite pdf/viewers`, `Pdf.PaintTest.all_and_none_need_no_function`, `Pdf.InksTest.inks_are_taken_one_by_one`.

### On a screen the rendering intent of a page doesn't count (ISO 32000-2, 8.6.5.8)

- **The reference**: `ri`, `RI` and the `Intent` of an image say which way of an ICC profile a color goes, and with `AbsoluteColorimetric` the white of a page keeps its tint.
- **Here** ([pdf-rendering-intents-in-viewers](docs/spec-issues/pdf-rendering-intents-in-viewers.md)): on a screen each color goes the way for the perceptual intent, and white is white. A device that prints goes by the text.
- **Why**: both viewers agree against the text.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, shown the file of `tests/profiles/iso32000-2/rendering-intents.case` on Jan 1 2027, once each. WebKit's builds for Linux show no PDF.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite pdf/viewers`, `Pdf.PaintTest.intents_choose_the_way_of_a_profile`.

### On a screen colors are mixed in red, green and blue, and a page is no knockout group (ISO 32000-2, 11.6.6)

- **The reference**: the colors of a group, of a page and of a soft mask are mixed in the space that its `CS` names, and `K` makes a page a knockout group.
- **Here** ([pdf-blending-space-of-a-group](docs/spec-issues/pdf-blending-space-of-a-group.md)): on a screen they are mixed in the space of the screen, and the `K` of a page doesn't count. What a space with one component does is each viewer's own. A device that prints goes by the text.
- **Why**: both viewers agree against the text.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, shown the file of `tests/profiles/iso32000-2/blending-space-of-a-group.case` on Jan 1 2027, once each. WebKit's builds for Linux show no PDF.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite pdf/viewers`.

### On a screen the background of a shading is cut to its box (ISO 32000-2, table 77)

- **The reference**: the background of a shading pattern fills all of the area that the shading leaves out, also outside of its `BBox`.
- **Here** ([pdf-background-of-a-shading](docs/spec-issues/pdf-background-of-a-shading.md)): on a screen nothing is painted outside of the box. Where there is none each viewer's own way is in its profile. A device that prints goes by the text.
- **Why**: both viewers agree against the text.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, shown the file of `tests/profiles/iso32000-2/background-outside-of-a-box.case` on Jan 1 2027, once each. WebKit's builds for Linux show no PDF.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite pdf/viewers`.

### On a screen a small cell of a pattern begins with nothing (ISO 32000-2, 11.6.7)

- **The reference**: the cell of a tiling pattern is a group that isn't isolated, so that what multiplies its color in it meets the page below the pattern.
- **Here** ([pdf-cell-on-what-is-below](docs/spec-issues/pdf-cell-on-what-is-below.md)): on a screen a cell that is no wider and no higher than what it is painted on is isolated. A larger one is so only in Firefox's profile. A device that prints goes by the text.
- **Why**: both viewers agree against the text.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, shown the file of `tests/profiles/iso32000-2/cell-on-what-is-below.case` on Jan 1 2027, once each. WebKit's builds for Linux show no PDF.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite pdf/viewers`, `Pdf.PaintTest.cells_meet_what_is_below`.

### On a screen the default color spaces count only for a space by its name (ISO 32000-2, 8.6.5.6)

- **The reference**: `DefaultGray`, `DefaultRGB` and `DefaultCMYK` stand in for the spaces of the device wherever these are used.
- **Here** ([pdf-default-spaces-in-viewers](docs/spec-issues/pdf-default-spaces-in-viewers.md)): on a screen they don't for `g`, `rg`, `k` and their like, for a shading, and below another space. Where `cs`, `CS` or an image has the name of the space they do, but not in Firefox's profile. A device that prints goes by the text.
- **Why**: both viewers agree against the text.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, shown the file of `tests/profiles/iso32000-2/default-spaces.case` on Jan 1 2027, once each. WebKit's builds for Linux show no PDF.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite pdf/viewers`, `Pdf.PageTest.default_spaces_stand_in`.

### On a screen glyphs that overlap are painted on each other (ISO 32000-2, 9.3.8)

- **The reference**: a text object is a knockout group, in which a later glyph takes the place of an earlier one, unless `TK` is *false*.
- **Here** ([pdf-glyphs-that-overlap](docs/spec-issues/pdf-glyphs-that-overlap.md)): on a screen each glyph is painted by itself, whatever `TK` says. A device that prints goes by the text.
- **Why**: both viewers agree against the text.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, shown the file of `tests/profiles/iso32000-2/glyphs-that-overlap.case` on Jan 1 2027, once each. WebKit's builds for Linux show no PDF.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite pdf/viewers`.

### On a screen a subpath of one place leaves nothing of a clip (ISO 32000-2, 8.5.3.3.1 and 8.5.4)

- **The reference**: a subpath whose points are all at one place encloses the pixel under it, for `f` and for a clip.
- **Here** ([pdf-subpath-of-one-place](docs/spec-issues/pdf-subpath-of-one-place.md)): on a screen it has nothing in a clip, and nothing where it is only closed. A segment without a length has its pixel, but not in Firefox's profile. A device that prints goes by the text.
- **Why**: both viewers agree against the text.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, shown the file of `tests/profiles/iso32000-2/place-that-clips.case` on Jan 1 2027, once each. WebKit's builds for Linux show no PDF.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite pdf/viewers`, `Pdf.PaintTest.clips_have_what_fills_have`.

### Operators that are wrong do what both viewers do (ISO 32000-2, 7.8.2, 8.2 and 9.4)

- **The reference**: each operator has operands of a certain number and kind, stands where the text allows it, and is nested in its pairs. What a reader does with others isn't said.
- **Here** ([pdf-wrong-operators](docs/spec-issues/pdf-wrong-operators.md)): the last operands count, text is shown outside of text objects, too, and an end without its beginning does nothing. Where the viewers differ, `standard` refuses the page.
- **Why**: both viewers agree where the text says nothing (spec 070 DEC-12).
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, shown the pages of the examples of 9.2 to 9.4 on Jan 1 and 2 2027, once each. WebKit's builds for Linux show no PDF.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite pdf/examples`, `Pdf.OperatorTest.wrong_operators_as_both`.

### On a screen text in a Type 3 font is shown in mode 7 (ISO 32000-2, 9.3.6)

- **The reference**: in mode 7 text is only for the clip, and glyphs of a Type 3 font have nothing for that.
- **Here** ([pdf-type-3-in-mode-7](docs/spec-issues/pdf-type-3-in-mode-7.md)): a screen shows them as in mode 0. A device that prints goes by the text.
- **Why**: both viewers agree against the text.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, shown the pages of the examples `iso32000-2/9.2.3/7/3` and `iso32000-2/9.3.6/18/2` on Jan 2 2027, once each. WebKit's builds for Linux show no PDF.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite pdf/examples`.

### The end of a line in a literal string stays as it is written (ISO 32000-2, 7.3.4.2)

- **The reference**: it is one LINE FEED, whether it is written as CARRIAGE RETURN, as LINE FEED or as both.
- **Here** ([pdf-line-ends-in-strings](docs/spec-issues/pdf-line-ends-in-strings.md)): the string has the bytes that are there, in every profile.
- **Why**: both viewers agree against the text.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, shown the page of the example `iso32000-2/9.4.3/11/1` and two others on Jan 2 2027, once each. WebKit's builds for Linux show no PDF.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite pdf/examples`.

### On a screen a character of a composite font without a glyph shows nothing (ISO 32000-2, 9.7.6.2 and 9.7.6.3)

- **The reference**: the CMap can have another character for such a code, and else glyph 0 is shown.
- **Here** ([pdf-characters-without-a-glyph](docs/spec-issues/pdf-characters-without-a-glyph.md)): a screen shows nothing for it, and only moves on. A device that prints goes by the text.
- **Why**: both viewers agree against the text.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, shown the page of the example `iso32000-2/9.2.2/28/3` and 14 others on Jan 2 2027, once each. WebKit's builds for Linux show no PDF.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite pdf/examples`.

### On a screen a Type 1 font that isn't symbolic has `StandardEncoding` (ISO 32000-2, 9.6.5.1, 9.6.5.2 and table 112)

- **The reference**: without an `Encoding` in its dictionary it has the encoding of its program.
- **Here** ([pdf-fonts-against-the-text](docs/spec-issues/pdf-fonts-against-the-text.md)): on a screen it has `StandardEncoding`, also for the codes that `Differences` don't name. A device that prints goes by the text.
- **Why**: both viewers agree against the text.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, shown the pages of the examples of these sections on Jan 2 2027, once each. WebKit's builds for Linux show no PDF.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite pdf/examples`.

### On a screen codes of a Type 3 font have names by `StandardEncoding` (ISO 32000-2, 9.6.4 and 9.6.5.3)

- **The reference**: only the font's `Encoding` gives names to its codes.
- **Here** ([pdf-fonts-against-the-text](docs/spec-issues/pdf-fonts-against-the-text.md)): on a screen a code that `Differences` don't name has the name of `StandardEncoding`, and an encoding with a name counts, too. A device that prints goes by the text.
- **Why**: both viewers agree against the text.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, shown the pages of the examples of these sections on Jan 2 2027, once each. WebKit's builds for Linux show no PDF.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite pdf/examples`.

### On a screen `Widths` counts as far as it goes (ISO 32000-2, tables 109 and 110)

- **The reference**: it has an element for each code from `FirstChar` to `LastChar`, and no others.
- **Here** ([pdf-fonts-against-the-text](docs/spec-issues/pdf-fonts-against-the-text.md)): on a screen a list that is shorter is no error, and in a Type 3 font one that is longer counts to its end. A device that prints goes by the text.
- **Why**: both viewers agree against the text.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, shown the pages of the examples `iso32000-2/table_109/8/3` and `iso32000-2/table_110/13/2` on Jan 2 2027, once each. WebKit's builds for Linux show no PDF.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite pdf/examples`.

### On a screen a font is shown with the program that it has (ISO 32000-2, 9.5, 9.8.1, 9.9.1 and table 124)

- **The reference**: its dictionary says what kind of font it is, and its program stands under the key for that format, with all of its tables, and alone.
- **Here** ([pdf-fonts-against-the-text](docs/spec-issues/pdf-fonts-against-the-text.md)): on a screen the program is what its first bytes say, under whatever key and `Subtype` it stands, and of several the first one counts. A font whose `Subtype` nobody knows, or without `BaseFont`, is shown with it. A device that prints refuses these files.
- **Why**: both viewers agree against the text.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, shown the pages of the examples of these sections on Jan 2 2027, once each. WebKit's builds for Linux show no PDF.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite pdf/examples`.

### The glyphs of a CFF program are as large as its matrix says (ISO 32000-2, 9.2.4)

- **The reference**: 1000 units of glyph space are one unit of text space in every font but those of Type 3.
- **Here** ([pdf-fonts-against-the-text](docs/spec-issues/pdf-fonts-against-the-text.md)): the program's own matrix counts, in every profile, so that an em of 2000 units is one em.
- **Why**: both viewers agree against the text.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, shown the page of the example `iso32000-2/9.2.4/16/1` on Jan 2 2027, once each. WebKit's builds for Linux show no PDF.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite pdf/examples`.

### A glyph of a Type 3 font without `d0` and `d1` is shown (ISO 32000-2, 9.6.4 and table 111)

- **The reference**: its stream begins with one of them, and they stand nowhere else.
- **Here** ([pdf-glyphs-without-their-operator](docs/spec-issues/pdf-glyphs-without-their-operator.md)): a stream without them, or with something in front of them, is painted as it stands, and on a page both do nothing.
- **Why**: both viewers agree where the text says nothing (spec 070 DEC-12).
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, shown the pages of the examples of 9.6.4 and table 111 on Jan 2 2027, once each. WebKit's builds for Linux show no PDF.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite pdf/examples`.

### On a screen an image in a glyph without a color of its own is shown (ISO 32000-2, 8.6.8)

- **The reference**: a glyph behind `d1` is only a shape, and an image in it says nothing unless it is a mask.
- **Here** ([pdf-images-in-glyphs](docs/spec-issues/pdf-images-in-glyphs.md)): a screen shows it in its own colors. A device that prints goes by the text.
- **Why**: both viewers agree against the text, but for a gray image that is all of a glyph.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, shown nine pages with such a glyph on Jan 2 2027, once each. WebKit's builds for Linux show no PDF.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite pdf/examples`.

### On a screen what a glyph paints in its own color is opaque (ISO 32000-2, 9.6.4 and 11.6.4.4)

- **The reference**: the stream of a glyph begins with the opacity of the text.
- **Here** ([pdf-opacity-around-glyphs](docs/spec-issues/pdf-opacity-around-glyphs.md)): on a screen it begins opaque behind `d0`, but for what has the color of the text, where each profile has its own way. A device that prints goes by the text.
- **Why**: both viewers agree against the text.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, shown twelve pages with an opacity or a blend mode around a glyph or in it on Jan 2 2027, once each. WebKit's builds for Linux show no PDF.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite pdf/examples`.

### A group with a profile for four inks has the ink `Cyan` (ISO 32000-2, 11.7.2 and 11.7.3)

- **The reference**: by 11.7.2 `Cyan` and the three others are components of a group whose space is an ICC profile for CMYK. By 11.7.3 a group whose space is `ICCBased` has no component `Cyan` that could be painted.
- **Here** ([pdf-inks-of-a-group-with-a-profile](docs/spec-issues/pdf-inks-of-a-group-with-a-profile.md)): they are its components, on every device but a screen, where both viewers mix colors in red, green and blue.
- **Why**: with the other reading the sentence of 11.7.2 says nothing.
- **Who does so**: nobody was asked. On a screen both viewers take the tint transformation of such an ink.
- **Approval**: the rule above for a text that contradicts itself, which the decisions inbox gave on Dec 31 2026. Three other statements hold with 11.7.2: a profile that stands for `DeviceCMYK` has all that this means, with the names of the inks (8.6.5.7), 11.7.3 itself leaves out groups that are converted to `DeviceCMYK`, and what it says of other profiles holds for those with one and three components.
- **Tests**: `Pdf.PaintTest.profiles_for_four_inks_keep_their_meaning`.

### Only an annotation with the flag `Print` is printed, also without an appearance (ISO 32000-2, table 167)

- **The reference**: the flag `Print` is ignored for an annotation that has no appearance, so that one without the flag is printed.
- **Here** ([pdf-print-without-an-appearance](docs/spec-issues/pdf-print-without-an-appearance.md)): it isn't printed.
- **Why**: both viewers agree against the text.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, which printed the file of `tests/profiles/iso32000-2/printed-without-an-appearance.case` to a PDF on Jan 1 2027, once each. WebKit's builds for Linux show no PDF.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite pdf/viewers`, `Pdf.Clause12Test.flags_say_who_is_shown`.

### Helvetica stands in for the font of a field that nobody has (ISO 32000-2, 12.7.4.3)

- **The reference**: a field has a string `DA` with the operator `Tf`, whose font is a resource of the form.
- **Here** ([pdf-font-of-a-field](docs/spec-issues/pdf-font-of-a-field.md)): where the resource, the operator or the string is missing the text is set in Helvetica, and the page is shown.
- **Why**: both viewers agree against the text.
- **Browsers**: Chromium 159.0.8154.112 and Firefox 162.0.2, shown the file of `tests/profiles/iso32000-2/font-of-a-field-that-is-not-there.case` and seven others on Jan 1 2027, once each. WebKit's builds for Linux show no PDF.
- **Approval**: vjeux's rule above, Dec 28 2026; the decisions inbox applied it to the web the same day.
- **Tests**: `suite pdf/viewers`, `Pdf.Clause12Test.fonts_that_are_missing_stand_there`.

### The second light of a `CalRGB` space has the other sign (ISO 32000-2, 8.6.5.3)

- **The reference**: a formula for each of the three lights of such a space, by their chromaticities and those of its white. The one for the second light gives it with the wrong sign.
- **Here** ([pdf-second-light](docs/spec-issues/pdf-second-light.md)): the same formula with the other sign.
- **Why**: the example of the same clause has 0.6720 for that light, where the formula gives -0.6720, and only with the other sign do the three lights together give the white.
- **Who does so**: nobody was asked. A file has the numbers that come out, so no viewer calculates them.
- **Approval**: the rule above for a text that contradicts itself, which the decisions inbox gave for this entry on Dec 31 2026. Two statements of 8.6.5.3 hold only with the other sign: its example, 0.6720 where the formula gives -0.6720, and the white, which the three lights make together (0.9505, 1.0000, 1.0891; the example has 1.0890) and with the sign of the formula do not (0.3179, -0.3441, 0.8067).
- **Tests**: `Pdf.PageTest.lights_together_are_white`, with the example of the clause and the lights of sRGB.

## WGSL

The reference is the W3C Candidate Recommendation Draft of Nov 28 2026. A correction of its grammar is in `subprojects/shaders/spec-data/wgsl/20261128/corrections.txt`, with the name in brackets: the reader reads the page as it is, and the generated grammar has these changes, for every profile. The other entries are by profile (`Shaders.Wgsl.Profile`): `standard` does what the text says, and that of a browser what the browser does. Chromium 159.0.8154.112 and Firefox 162.0.2 were run. WebKit's build for Linux has no WebGPU, so its profile is by its source at 89ba57fa, until somebody runs a build that has it.

### A built-in value can have a depth mode (§12.4, `builtin_attr`)

- **The reference**: no rule of the grammar has a second parameter for the attribute `builtin`, so `@builtin(frag_depth, greater)` is a syntax error.
- **Here** ([wgsl-depth-mode](docs/spec-issues/wgsl-depth-mode.md)): the attribute has an optional second parameter, with every profile. Whether a depth mode is there is a matter of the language extension `fragment_depth`, which Firefox does not have.
- **Why**: §13.3.1.1.2 describes the parameter and shows it in an example, and the conformance suite of WebGPU expects it (`parse_frag_depth` in `shader_io/builtins.spec.ts`, gpuweb/cts at commit 0042084b).
- **Who does so**: Chromium, run; WebKit, by its source (`Parser.cpp`, lines 741 to 756). Firefox does not have the extension and refuses it, as §13.3.1.1.2 allows.
- **Approval**: the rule for the web at the top of this page: "the standards profile does what WPT asserts, and follows the text where WPT is silent", and each browser profile does what its browser does. Coordinator's decision that the conformance suite of WebGPU is what counts here, Dec 30 2026.
- **Tests**: `Shaders.Test.Wgsl.Corrections.built_in_values_have_depth_modes`; `wgsl_corrections_have_a_page_and_an_entry`.

### `a--2` has two minus signs, by profile (§3.1)

- **The reference**: a token is the longest one that is valid in the state of the parser, and the parser is LALR(1). In such a parser the state behind a name is the same for every place where a name can be, so `--` is valid there because of the statement `a--;`, and `a--2` has it and is no expression. Behind a literal it is not valid, and `1--2` has two minus signs.
- **Here** ([wgsl-two-minus-signs](docs/spec-issues/wgsl-two-minus-signs.md)): a token counts as valid when the parser goes on with it for what it has read, so both have two minus signs. With the profile `firefox` `--` is always one token, and both are refused.
- **Why**: the conformance suite of WebGPU has `kThree--kSeven` with the result 10 (`sub_neg` in `shader/execution/expression/precedence.spec.ts`, gpuweb/cts at commit 0042084b), and so do two browsers.
- **Who does so**: Chromium, run; WebKit, by its source (`Parser.cpp`, lines 149 to 173 and 195). Firefox refuses both, run.
- **Approval**: the rule for the web at the top of this page: "the standards profile does what WPT asserts, and follows the text where WPT is silent", and each browser profile does what its browser does. Coordinator's decision that the conformance suite of WebGPU is what counts here, Dec 30 2026.
- **Tests**: `Shaders.Test.Wgsl.Parse.profiles_do_as_browsers`, `Shaders.Test.Wgsl.Parse.errors_have_places`.

### The character behind the `=` of an assignment can begin a template list, by profile (§3.9)

- **The reference**: at an equals sign the algorithm that finds template lists advances twice, past the sign and past what stands behind it. So in `let x=1u<c>>1u;` it takes `u` for a name and `<c>` for its list, and the module is none.
- **Here** ([wgsl-assignment-in-template-lists](docs/spec-issues/wgsl-assignment-in-template-lists.md)): with the profiles `chromium`, `firefox` and `webkit` it advances once. `standard` follows the text.
- **Why**: the browsers do so. The note in that step means the equals sign by "this code point", so it is a slip of the text.
- **Who does so**: Chromium and Firefox, run; WebKit, by its source (`Parser.cpp`, lines 494 to 583).
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". The decisions inbox applied it to the browsers' profiles the same day (at the top of this page). Coordinator's decision that it covers this case for the profiles of the browsers, Dec 30 2026.
- **Tests**: `Shaders.Test.Wgsl.Parse.assignments_have_template_lists`, `Shaders.Test.Wgsl.Parse.profiles_do_as_browsers`.

### A `;` can stand behind a `break if`, by profile (§9.4.9)

- **The reference**: a `break if` with its `;` can be the last thing in a continuing block, and no rule of the grammar has anything behind it.
- **Here**: with the profile `chromium` any number of semicolons may follow. The other profiles refuse them.
- **Why**: Chromium does so.
- **Who does so**: only Chromium, run. Firefox refuses them, run; WebKit too, by its source (`Parser.cpp`, lines 1508 to 1528). The conformance suite has no such module.
- **Approval**: the rule for the web at the top of this page: each browser profile does what its browser does.
- **Tests**: `Shaders.Test.Wgsl.Parse.profiles_do_as_browsers`.

### A comment without an end is an error, by profile (§3.3)

- **The reference**: with no other `*/` behind it `/*/*/` is a whole comment, for the `/` in it can be a text; and what begins like a comment and has no end is none.
- **Here** ([wgsl-nested-comments](docs/spec-issues/wgsl-nested-comments.md)): with the profiles `chromium`, `firefox` and `webkit` every `/*` begins a comment, in another one too, and one without an end is an error. `standard` follows the text.
- **Why**: the browsers do so.
- **Who does so**: Chromium and Firefox, run; WebKit, by its source (`Lexer.cpp`, lines 583 to 611).
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". The decisions inbox applied it to the browsers' profiles the same day (at the top of this page). Coordinator's decision that it covers this case for the profiles of the browsers, Dec 30 2026.
- **Tests**: `Shaders.Test.Wgsl.Parse.comments_have_ends`, `Shaders.Test.Wgsl.Parse.profiles_do_as_browsers`.

### The greatest `f32` can be written as JavaScript writes it (§3.5.2, §15.7.6)

- **The reference**: `3.4028234663852886e+38f` is an error, for the number is more than the greatest `f32`, by 1.9 × 10²⁰.
- **Here** ([wgsl-greatest-literal](docs/spec-issues/wgsl-greatest-literal.md)): it is the greatest `f32`, with every profile, and so is each literal whose nearest binary64 number is that one. The same goes for the greatest number of abstract floats and of `f16`. Any other one that is greater is an error.
- **Why**: the conformance suite of WebGPU writes the greatest `f32` so, and expects 6,895 modules with it to be valid.
- **Who does so**: Chromium and Firefox, run on Dec 30 and 31 2026 on SwiftShader, for `f32` and for abstract floats: `1.7976931348623158e308` is taken. Neither has `f16` there; what Chromium says without it fits the same rule. Firefox also takes numbers up to 3.40282356e38, which are an error here with every profile.
- **Approval**: the rule for the web at the top of this page: "the standards profile does what WPT asserts, and follows the text where WPT is silent". Coordinator's decision that the conformance suite of WebGPU is what counts here, Dec 30 2026.
- **Tests**: `Shaders.Test.Wgsl.Check.suites_are_told_from_the_text`; the suite `shaders/profiles`, `greatest-literal`.

### `mix` and `acosh` can be as accurate as another formula (§15.7.4.1)

- **The reference**: a result of `mix(x, y, z)` is as accurate as `x * (1.0 - z) + y * z`, and one of `acosh(x)` as `log(x + sqrt(x * x - 1.0))`.
- **Here** ([wgsl-other-formulas](docs/spec-issues/wgsl-other-formulas.md)): the results of `x + (y - x) * z` and of `log(x + sqrt((x + 1.0) * (x - 1.0)))` are allowed too, with every profile. For `mix(1.0, 0x1p-30, 1.0)` that is 0, where the text allows only 2⁻³⁰.
- **Why**: the conformance suite of WebGPU takes them (`mixIntervals` and `acoshIntervals` in `src/webgpu/util/floating_point.ts`, gpuweb/cts at commit 0042084b).
- **Who does so**: Chromium and Firefox for `mix`, run on SwiftShader.
- **Approval**: the rule for the web at the top of this page: "the standards profile does what WPT asserts, and follows the text where WPT is silent". Coordinator's decision that the conformance suite of WebGPU is what counts here, Dec 30 2026.
- **Tests**: `Shaders.Test.Wgsl.Numeric.browsers_are_inside`.

### A name of a `for` loop's header can be declared again in its body (§5, §9.4.4)

- **The reference**: the scope of a declaration in the header ends at the end of the loop's body, and so does that of one in the body. Two declarations with one name and one end of their scopes are an error.
- **Here** ([wgsl-names-in-a-for-loop](docs/spec-issues/wgsl-names-in-a-for-loop.md)): the body has a scope of its own, with every profile, so `for (var i = 0; i < 2; i++) { let i = 5; }` is a module.
- **Why**: the conformance suite of WebGPU has such a loop and checks what it gives (`for_loop` in `shader/execution/shadow.spec.ts`, gpuweb/cts at commit 0042084b). The desugaring in §9.4.4 has the two scopes, too.
- **Who does so**: Chromium and Firefox, run on Dec 31 2026.
- **Approval**: the rule for the web at the top of this page: "the standards profile does what WPT asserts, and follows the text where WPT is silent". Coordinator's decision that the conformance suite of WebGPU is what counts here, Dec 30 2026.
- **Tests**: `Shaders.Test.Wgsl.Check.names_are_declared_once_in_a_scope`; `shader/execution/shadow` of the suite `shaders/cts`.

### A subnormal number can be false (§17.1.2.2)

- **The reference**: `bool(e)` is false for a zero, and true for every other number. Only the operations that §15.7.4 and three other sections list may take a subnormal number for 0.
- **Here** ([wgsl-subnormal-numbers-as-truth-values](docs/spec-issues/wgsl-subnormal-numbers-as-truth-values.md)): such a number is true, and false is allowed too where the shader runs, with every profile. In a const-expression it is only true.
- **Why**: the conformance suite of WebGPU takes both answers (`bool_conversion.cache.ts` in `shader/execution/expression/unary`, gpuweb/cts at commit 0042084b).
- **Who does so**: Chromium and Firefox give false for 10⁻⁴⁰ from a buffer, and true for the same number as a constant, run on SwiftShader on Dec 31 2026.
- **Approval**: the rule for the web at the top of this page: "the standards profile does what WPT asserts, and follows the text where WPT is silent". Coordinator's decision that the conformance suite of WebGPU is what counts here, Dec 30 2026.
- **Tests**: `Shaders.Test.Wgsl.Numeric.subnormal_numbers_can_be_false`.

### What the name of a rule for diagnostics can be, by profile (§3.7, §3.8)

- **The reference**: such a name is no identifier, so it may start with two underscores; and it may not be a keyword or a reserved word.
- **Here** ([wgsl-names-of-diagnostics](docs/spec-issues/wgsl-names-of-diagnostics.md)): with the profiles `chromium`, `firefox` and `webkit` no name starts with two underscores, and with `firefox` a rule can have a keyword or a reserved word for its name. `standard` follows the text.
- **Why**: the browsers do so.
- **Who does so**: Chromium and Firefox, run; WebKit, by its source (`Lexer.cpp`, lines 537 and 541).
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". The decisions inbox applied it to the browsers' profiles the same day (at the top of this page). Coordinator's decision that it covers this case for the profiles of the browsers, Dec 30 2026.
- **Tests**: `Shaders.Test.Wgsl.Parse.profiles_do_as_browsers`.

## GLSL ES 3.00

The reference is the Khronos Group's text of GLSL ES 3.00, document revision 6 of Jan 29 2016. Each entry holds for every shader, in every profile.

- **Why**: all three browsers do so. Chromium 159.0.8154.112 was run on SwiftShader, and WebKit 27.2 and Firefox 162.0.2 on Mesa's llvmpipe, on Jan 2 2027, with a page that compiles, links and runs shaders with WebGL 2, for 3,119 examples and some 1,600 more shaders. All three read shaders with ANGLE's translator. What WebGL's own text asks of them besides is no difference from this one.
- **Approval** of each: vjeux, Jan 1 2027: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong. Write down the spec."
- **Tests**: each entry has a case, which says what the text asks for. The rows with these names in [docs/disagreements.md](docs/disagreements.md#glsl-es-300) have the examples in `subprojects/shaders/spec-data/khronos-gles/2026-10-06/examples.txt` that go the other way, with the text's answer.

### A line feed with a carriage return behind it is two newlines (GLSL ES 3.00 §3.1, phase 4; §3.2)

- **The reference**: both characters, in either order, are one newline.
- **Here**: only a carriage return with a line feed behind it is one. So `__LINE__` behind two of the other kind is greater by 2 than the text has it.
- **Tests**: `tests/profiles/khronos-gles/line-feed-before-a-carriage-return.case`.

### A token that has the end of a line in it or beside it is on the line behind that (GLSL ES 3.00 §3.1, phase 8)

- **The reference**: a token has the line of its first character, also where a backslash and a newline are taken out of its middle.
- **Here**: it has the line of its last character, and where the backslash stands right behind that, the next one. The tokens of a macro with arguments have the line on which these end.
- **Tests**: `tests/profiles/khronos-gles/token-over-two-lines.case`.

### A second line in a row that has only a backslash ends the text (GLSL ES 3.00 §3.1, phase 6; §3.3)

- **The reference**: each backslash in front of a newline goes with it, however many there are.
- **Here**: behind one that was taken out, another one that follows at once ends the whole text: `}\` and a line with `\` is the end of a shader, whatever stands below.
- **Tests**: `tests/profiles/khronos-gles/second-joined-line.case`.

### Comments can stand in the line of `#version`, and its end is not joined to the next line (GLSL ES 3.00 §3.4)

- **The reference**: only white space stands in that line beside the directive, for it is read before comments and before lines are joined. So the line behind it can begin with a backslash and a newline.
- **Here**: a comment can stand in front of the directive, in it and behind it, as long as the line is the first one. Where the line behind it has only a backslash, the directive ends on the second line and is refused.
- **Tests**: `tests/profiles/khronos-gles/comment-beside-the-version.case`, `tests/profiles/khronos-gles/joined-line-behind-the-version.case`.

### The number of `#version` can be written as any integer can (GLSL ES 3.00 §3.4)

- **The reference**: it is a decimal number, as `__VERSION__` is.
- **Here**: `#version 0x12c es`, `#version 0454 es` and `#version 300u es` are right too, and `#version 0300 es` isn't.
- **Tests**: `tests/profiles/khronos-gles/version-in-hexadecimal.case`.

### `#pragma optimize` and `#pragma debug` have `on` or `off` (GLSL ES 3.00 §3.5)

- **The reference**: a pragma that an implementation doesn't know is passed over.
- **Here**: another word between the parentheses of these two is an error, and so is nothing behind them. All other forms are passed over, `#pragma optimize(1)` and `#pragma optimize on` among them.
- **Tests**: `tests/profiles/khronos-gles/pragma-with-another-word.case`.

### A name with two underscores in a row is an error, but for macros (GLSL ES 3.00 §3.8)

- **The reference**: such names are reserved, and using one is no error by itself.
- **Here**: a variable, a function, a parameter, a structure, a field or a block with such a name is an error. Macros can have them, as the text says of them too.
- **Tests**: `tests/profiles/khronos-gles/name-with-two-underscores.case`.

### Nothing that a shader declares begins with `gl_` (GLSL ES 3.00 §3.9, §7.4)

- **The reference**: no variable and no function has such a name; structures, fields and blocks are not named. `gl_DepthRangeParameters` is the type of `gl_DepthRange`, declared as any other structure.
- **Here**: no structure, no field and no block has such a name either, and nobody can name the type of `gl_DepthRange`.
- **Tests**: `tests/profiles/khronos-gles/names-that-begin-with-gl.case`.

### `void;` is a declaration (GLSL ES 3.00 §4.1.1)

- **The reference**: `void` stands in no declaration but that of a function and an empty list of parameters.
- **Here**: a declaration without a name can have it, with a qualifier of storage and as an array too.
- **Tests**: `tests/profiles/khronos-gles/void-without-a-name.case`.

### The sequence operator whose first operand does nothing is its second operand (GLSL ES 3.00 §4.1.7, §4.3, §5.8)

- **The reference**: a sampler is no operand of an operator; the result of the sequence operator is no constant expression, so it can't be the initializer of a global variable; and only a variable or a part of one can be written to.
- **Here**: where the first operand changes nothing, `(a, b)` is `b`: `s, 1` can have a sampler in it, `(a, b) = 1` writes to `b`, and `int a = (1, 2);` can stand outside of functions. It is no constant expression all the same: no size of an array and no initializer of a constant.
- **Tests**: `tests/profiles/khronos-gles/sequence-that-is-its-last-operand.case`.

### A parameter that is copied back can have a sampler in it (GLSL ES 3.00 §4.1.7, §4.1.8)

- **The reference**: no sampler is an `out` or `inout` parameter, and what goes for a type goes for structures with it too.
- **Here**: only a sampler and an array of some are refused. Nobody can use such a parameter: nothing in a structure with a sampler can be written to, so no call has an argument for it.
- **Tests**: `tests/profiles/khronos-gles/sampler-in-an-out-parameter.case`.

### The functions of the language are in a scope around the outermost one (GLSL ES 3.00 §4.2.4, issue 12.13)

- **The reference**: they are in the same scope as what a shader declares outside of its functions, so that `int sin;` there is an error.
- **Here**: a variable, a structure or a block can have the name of such a function there, and hides it. Another function can't.
- **Tests**: `tests/profiles/khronos-gles/variable-with-the-name-of-a-function.case`.

### A derivative is no constant expression (GLSL ES 3.00 §4.3.3)

- **The reference**: in an initializer `dFdx`, `dFdy` and `fwidth` of constant expressions are 0, so that `const float a = dFdx(1.0);` is a constant.
- **Here**: a call of them is never a constant expression. Its value is 0 where the argument is constant.
- **Tests**: `tests/profiles/khronos-gles/derivative-in-a-constant.case`.

### Attributes count where no statement mentions them, and their locations are checked at once (GLSL ES 3.00 §4.3.4)

- **The reference**: an input of a vertex shader that no statement reads doesn't count against the number of locations. What exceeds that number is an error of linking.
- **Here**: a shader with more inputs than there are locations isn't linked, whether they are read or not; a location that is too great is an error of the shader itself.
- **Tests**: `tests/profiles/khronos-gles/attributes-that-nobody-reads.case`.

### The layout of an attribute can have several locations, and that of a block's member one (GLSL ES 3.00 §4.3.8.1, §4.3.8.3)

- **The reference**: the layout of an input has one argument, and that of a member only the order of its matrices.
- **Here**: of several locations the last one counts, and one at a member does nothing. An output of a fragment shader has one location, as the text says.
- **Tests**: `tests/profiles/khronos-gles/several-locations.case`.

### `centroid` can be at one of two linked variables (GLSL ES 3.00 §4.3.9)

- **The reference**: the qualifiers of interpolation and of storage are the same for an output of the vertex shader and for the input with its name.
- **Here**: only whether both are `flat` counts.
- **Tests**: `tests/profiles/khronos-gles/centroid-at-one-of-two.case`.

### An expression without a precision needs no default one (GLSL ES 3.00 §4.5.3, error S0033)

- **The reference**: where nothing in an expression says its precision, the default precision has to be there in a fragment shader: `if (1.0 < 2.0);` is an error without it.
- **Here**: such an expression is worked out with `highp`. A declaration without a precision needs the default one, as the text says.
- **Tests**: `tests/profiles/khronos-gles/condition-without-a-precision.case`.

### `invariant` has one name, which can have been used before (GLSL ES 3.00 §4.6.1)

- **The reference**: several names can stand behind it, with commas, and it has to come before any use of them.
- **Here**: a second name is an error, and a use in front of it is none.
- **Tests**: `tests/profiles/khronos-gles/invariant-with-two-names.case`.

### With a constant condition `?:` is one of its operands (GLSL ES 3.00 §5.8)

- **The reference**: nobody can write to `(c ? a : b)`.
- **Here**: where `c` is a constant expression it is `a` or `b`, and then one can write to it if one can write to that.
- **Tests**: `tests/profiles/khronos-gles/write-to-a-choice.case`.

### A variable that is an operand or an argument is read when all of them have been worked out (GLSL ES 3.00 §5.9, §6.1.1)

- **The reference**: the arguments of a function are evaluated from left to right, and the value of each is copied to its parameter. In which order the operands of other operators are evaluated, the text doesn't say.
- **Here**: what the operands do is done from left to right, but those that are variables, or parts of some, are read behind all of it. So `f(a, a += 2)` passes the new value twice, and `a + (a += 2)` is 8 for an `a` of 2. What is an operator or a call itself is worked out in its turn: `f(a + 0, a += 2)` passes two values. So does Chromium; on llvmpipe the operand of such an operator is read late, too.
- **Tests**: `tests/profiles/khronos-gles/operands-that-are-read-late.case`.

### Precisions don't make two declarations of a function differ (GLSL ES 3.00 §6.1)

- **The reference**: a second declaration with the same types of parameters has all qualifiers of the first one.
- **Here**: it has the same `const`, `in`, `out` and `inout`; its precisions can be others, and those of the definition count.
- **Tests**: `tests/profiles/khronos-gles/precisions-of-a-second-declaration.case`.

### A function that is called has a body (GLSL ES 3.00 §6.1)

- **The reference**: a function is declared or defined in front of a call. Nothing says that one that is only declared can't be called.
- **Here**: a shader that calls a function without a body is refused, whether the call is ever reached or not.
- **Tests**: `tests/profiles/khronos-gles/call-of-a-function-without-a-body.case`.

### Six functions of the language can be declared again (GLSL ES 3.00 §6.1, issue 12.12)

- **The reference**: no function of a shader has the name of one of the language, whatever its parameters are.
- **Here**: `mix`, `texture`, `textureSize`, `textureLod`, `textureGrad` and `texelFetch` can be declared as any other name can, also with the parameters that the language's own has; a call then gets the shader's function. All other names of functions are refused.
- **Tests**: `tests/profiles/khronos-gles/overload-of-a-texture-function.case`.

### One `return` with a value is enough for a function (GLSL ES 3.00 §10.3, error S0040; issue 12.34)

- **The reference**: it says both. Chapter 10 has an error for a function in which not every way returns a value (S0040), and issue 12.34 is resolved so that there is no error, and the value is undefined.
- **Here**: a function that returns something has a `return` with a value somewhere, and a way that ends without one is no error. What the call gives then is any value of the type.
- **Tests**: `tests/profiles/khronos-gles/way-without-a-value.case`.

### No structure is declared in a constructor, and a block can have a precision (GLSL ES 3.00 §9)

- **The reference**: by the grammar a constructor can have a whole structure for its type, and between `uniform` and the name of a block stands nothing.
- **Here**: a structure there is an error. A precision in front of the name of a block does nothing.
- **Tests**: `tests/profiles/khronos-gles/structure-in-a-constructor.case`.

## Node

Where the pinned Node does something else than a standard that the semantics goes by (spec 021 DEC-12): the semantics does what the standard says, in Node too, and each entry here says what Node does instead. **Approval** for all of them: vjeux, Dec 31 2026, 10:02 Paris: "I specifically asked you to implement things by the spec. We should be using the spec and write down the differences with node's implementation". What a standard leaves open, and what Node does there, is in [open-points.md](docs/open-points.md).

Those about the network were seen with Node 26.15.1 (llhttp 9.5.0, nghttp2 1.71.0, OpenSSL 3.5.10) on Dec 31 2026, by running it beside `Net` on connections that a search makes (`cargo xtask differential net/http1`, `net/messages`, `net/http2`, `net/openssl`). Each has a case with what both give, and `cargo xtask conformance net/profiles` asks Node itself each time. Where an entry says that Node's own client or its own server does it, that is Node's JavaScript, which runs here as it is (spec 021 DEC-6): a program in Node sees it here too, and only `Net` does not do it.

### A later minor version of HTTP/1 is read like the last one that one knows (RFC 9110 §6.2)

- **The standard**: “A recipient that receives a message with a major version number that it implements and a minor version number higher than what it implements SHOULD process the message as if it were in the highest minor version within that major version to which the recipient is conformant.”
- **Node** refuses `HTTP/1.2` with the error `HPE_INVALID_VERSION`, in a response and in a request. It takes 0.9, 1.0, 1.1 and 2.0.
- **Tests**: `tests/profiles/rfc9112/a-later-minor-version.case`, `tests/profiles/rfc9112/a-later-minor-version-of-a-request.case`.

### A folded line is one line (RFC 9112 §5.2)

- **The standard**: “A user agent that receives an obs-fold in a response message that is not within a "message/http" container MUST replace each received obs-fold with one or more SP octets prior to interpreting the field value.”
- **Node** refuses the response with the error `HPE_INVALID_HEADER_TOKEN`.
- **Tests**: `tests/profiles/rfc9112/a-folded-line.case`.

### White space can stand in the extension of a chunk (RFC 9110 §5.6.3)

- **The standard**: “A recipient MUST parse for such bad whitespace and remove it before interpreting the protocol element.” The grammar of an extension has it before and behind each `;` and `=` (RFC 9112 §7.1.1).
- **Node** ends the response there, with the error `HPE_INVALID_CHUNK_SIZE` for white space before the first `;`, and with `HPE_STRICT` behind it or beside a `=`.
- **Tests**: `tests/profiles/rfc9112/white-space-in-a-chunk-extension.case`.

### Empty items of `Transfer-Encoding` count for nothing (RFC 9110 §5.6.1.2)

- **The standard**: “A recipient MUST parse and ignore a reasonable number of empty list elements”, and a list can have no other ones. The content of a response goes to the end of the connection then, for `chunked` is not its last coding (RFC 9112 §6.3), and a request is refused.
- **Node** refuses a response, too, with the error `HPE_INVALID_TRANSFER_ENCODING`, when its `Transfer-Encoding` has nothing in it. It takes `chunked,` for a list that ends with another coding than `chunked`, so it reads a response to the end of the connection and gives the chunks as they came, and refuses a request with that error.
- **Tests**: `tests/profiles/rfc9112/a-coding-of-nothing.case`, `tests/profiles/rfc9112/an-empty-coding-at-the-end.case`, `tests/profiles/rfc9112/an-empty-coding-at-the-end-of-a-request.case`.

### Parameters of `chunked` are an error (RFC 9112 §7.1)

- **The standard**: “The chunked coding does not define any parameters. Their presence SHOULD be treated as an error.”
- **Node** takes `chunked;a=b` for a coding that it does not know, reads to the end of the connection, and gives the chunks as they came.
- **Tests**: `tests/profiles/rfc9112/parameters-of-chunked.case`.

### Chunks in a message of HTTP/1.0 are a faulty framing (RFC 9112 §6.1)

- **The standard**: “A server or client that receives an HTTP/1.0 message containing a Transfer-Encoding header field MUST treat the message as if the framing is faulty, even if a Content-Length is present, and close the connection after processing the message.” So the content of a response goes to the end of the connection, and a request is refused.
- **Node** reads the chunks and gives what is in them.
- **Tests**: `tests/profiles/rfc9112/chunks-in-http-1-0.case`, `tests/profiles/rfc9112/chunks-in-a-request-of-http-1-0.case`.

### `close` ends a connection of HTTP/1.0 too (RFC 9112 §9.3)

- **The standard**: “If the "close" connection option is present (Section 9.6), the connection will not persist after the current response”, whatever the version is, and before anything else is looked at.
- **Node**: in HTTP/1.0 and 0.9 `keep-alive` counts and `close` beside it does not, so the connection has the next request.
- **Tests**: `tests/profiles/rfc9112/close-beside-keep-alive.case`.

### `Proxy-Connection` keeps no connection (RFC 9112 §9.3)

- **The standard**: whether a connection persists is “based on the protocol version and Connection header field”, and one of HTTP/1.0 without `keep-alive` there “will close after the current response”. No text says what `Proxy-Connection` does (§C.2.2).
- **Node** takes `Proxy-Connection: keep-alive` for `Connection: keep-alive`, so the connection has the next request.
- **Tests**: `tests/profiles/rfc9112/keep-alive-in-proxy-connection.case`.

### The final response comes behind an interim one with `close` (RFC 9110 §15.2)

- **The standard**: “A client MUST be able to parse one or more 1xx responses received prior to a final response, even if the client does not expect one.”
- **Node** reads nothing behind an interim response that has `Connection: close`, and ends with the error `HPE_CLOSED_CONNECTION` when the final one comes.
- **Tests**: `tests/profiles/rfc9112/close-in-an-interim-response.case`.

### Behind `close` a client sends no other request (RFC 9112 §9.6)

- **The standard**: “A client that sends a "close" connection option MUST NOT send further requests on that connection (after the one containing the "close") and MUST close the connection after reading the final response message corresponding to this request.”
- **Node's own client**, with an agent that keeps connections, sends the next request on it where the response does not say `close`.
- **Tests**: `tests/profiles/rfc9112/another-request-behind-close.case`.

### What comes behind a whole response ends the connection (RFC 9112 §9.2)

- **The standard**: “If a client receives data on a connection that doesn't have outstanding requests, the client MUST NOT consider that data to be a valid response; the client SHOULD close the connection, since message delimitation is now ambiguous”.
- **Node's own client** throws the beginning of another response away when it comes together with the end of the one before, and keeps the connection for the next request.
- **Tests**: `tests/profiles/rfc9112/the-beginning-of-another-response.case`.

### Only a successful response to `CONNECT` makes a tunnel (RFC 9110 §9.3.6)

- **The standard**: “Any response other than a successful response indicates that the tunnel has not yet been formed.” Such a response has content like any other.
- **Node's own client** gives the connection away with the event `connect` behind every response, also a 407 or an interim one, and with it all that comes, as if it were the tunnel's.
- **Tests**: `tests/profiles/rfc9112/a-refused-tunnel.case`.

### No chunks go to a server of HTTP/1.0 (RFC 9112 §6.1)

- **The standard**: “A client MUST NOT send a request containing Transfer-Encoding unless it knows the server will handle HTTP/1.1 requests (or later minor revisions); such knowledge might be in the form of specific user configuration or by remembering the version of a prior received response.”
- **Node's own client** does not remember the version, and sends chunks to a server that has answered with HTTP/1.0 on the same connection.
- **Tests**: `tests/profiles/rfc9112/chunks-for-a-server-of-http-1-0.case`.

### The target of a request has the form of the grammar (RFC 9112 §3.2)

- **The standard**: “Recipients of an invalid request-line SHOULD respond with either a 400 (Bad Request) error or a 301 (Moved Permanently) redirect with the request-target properly encoded.” A few characters more than the grammar has are taken here too, those of the URL Standard that browsers send ([Network protocols](#network-protocols)).
- **Node** takes any visible character of ASCII behind a `/` or a `*`, and with `CONNECT` also what is no host with a port. Its own client sends `|` in a path as it is, which its server takes and that of `Net` refuses.
- **Tests**: `tests/profiles/rfc9112/a-wrong-target.case`, `tests/profiles/rfc9112/a-bar-in-a-path.case`.

### Only `OPTIONS` can be for a whole server (RFC 9112 §3.2.4)

- **The standard**: “The "asterisk-form" of request-target is only used for a server-wide OPTIONS request (Section 9.3.7 of [HTTP]).”
- **Node** takes `*` with every method.
- **Tests**: `tests/profiles/rfc9112/an-asterisk-of-another-method.case`.

### An address of the web has a host (RFC 9110 §4.2.1)

- **The standard**: “A recipient that processes such a URI reference MUST reject it as invalid”, one with `http` or `https` and an empty host. And what stands behind `CONNECT` is the host and the port that the tunnel leads to (RFC 9112 §3.2.3).
- **Node** takes `http:///a` and `http://:80/a`, and `CONNECT :80`.
- **Tests**: `tests/profiles/rfc9112/an-address-without-a-host.case`, `tests/profiles/rfc9112/an-address-with-a-port-alone.case`, `tests/profiles/rfc9112/a-tunnel-without-a-host.case`.

### An address in a request can have any scheme (RFC 9112 §3.2.2)

- **The standard**: “A server MUST accept the absolute-form in requests even though most HTTP/1.1 clients will only send the absolute-form to a proxy.”
- **Node** takes it when its scheme has letters only and `//` stands behind it, and refuses any other one with the error `HPE_INVALID_URL`.
- **Tests**: `tests/profiles/rfc9112/an-address-with-a-minus-in-its-scheme.case`.

### A request has a version (RFC 9112 §3)

- **The standard**: “A request-line begins with a method token, followed by a single space (SP), the request-target, and another single space (SP), and ends with the protocol version.”
- **Node** takes a first line that ends behind the target for one of HTTP/0.9, also with fields behind it.
- **Tests**: `tests/profiles/rfc9112/a-request-without-a-version.case`.

### `Host` is there once, and is a host (RFC 9112 §3.2)

- **The standard**: “A server MUST respond with a 400 (Bad Request) status code to any HTTP/1.1 request message that lacks a Host header field and to any request message that contains more than one Host header field line or a Host header field with an invalid field value.”
- **Node** only refuses a request of HTTP/1.1 without one, in its own JavaScript. Of several it gives a program the first one, and it gives any value.
- **Tests**: `tests/profiles/rfc9112/two-hosts.case`, `tests/profiles/rfc9112/a-host-that-is-none.case`.

### A server refuses a transfer coding that it does not know (RFC 9112 §6.1)

- **The standard**: “A server that receives a request message with a transfer coding it does not understand SHOULD respond with 501 (Not Implemented).”
- **Node** takes any name before `chunked`, and gives the content as if there were only chunks.
- **Tests**: `tests/profiles/rfc9112/a-coding-that-nobody-knows.case`.

### Nobody is told of a request whose end is not known (RFC 9112 §6.3)

- **The standard**: “If a Transfer-Encoding header field is present in a request and the chunked transfer coding is not the final encoding, the message body length cannot be determined reliably; the server MUST respond with the 400 (Bad Request) status code and then close the connection.”
- **Node** gives a request without `chunked` to the program first, and fails behind its fields. A program that answers at once answers with what it likes, and then Node closes the connection.
- **Tests**: `tests/profiles/rfc9112/a-request-that-does-not-end-in-chunks.case`.

### A server says nothing to what comes behind the last request (RFC 9112 §9.6)

- **The standard**: “The server MUST NOT process any further requests received on that connection.” The last one is that with `Connection: close`.
- **Node** takes what comes behind it for an error. When the last response has not gone out by then, the client gets a 400 and never the response. When it has, Node closes the connection and says nothing more.
- **Tests**: `tests/profiles/rfc9112/a-request-behind-close.case`.

### `Connection` in trailers says nothing (RFC 9110 §6.5.1)

- **The standard**: “A recipient MUST NOT merge a trailer field into a header section unless the recipient understands the corresponding header field definition and that definition explicitly permits and defines how trailer field values can be safely merged.” What RFC 9110 §7.6.1 and RFC 9112 §9.6 say of `Connection` does not permit it.
- **Node** goes by `Connection: close` in the trailers of a request as if it stood in its head: the next request on that connection gets a 400, and the program is not told of it. `Proxy-Connection: close` does the same there.
- **Tests**: `tests/profiles/rfc9112/close-in-the-trailers.case`.

### `Upgrade` counts for nothing in HTTP/1.0 (RFC 9110 §7.8)

- **The standard**: “A server that receives an Upgrade header field in an HTTP/1.0 request MUST ignore that Upgrade field.”
- **Node** gives such a request to whoever listens for `upgrade`, as one of HTTP/1.1.
- **Tests**: `tests/profiles/rfc9112/an-upgrade-of-http-1-0.case`.

### A server that ignores `Upgrade` goes on with the next request (RFC 9110 §7.8)

- **The standard**: “A server MAY ignore a received Upgrade header field if it wishes to continue using the current protocol on that connection.”
- **Node** goes on, but what came together with such a request is gone: the next request in it gets no response.
- **Tests**: `tests/profiles/rfc9112/a-request-behind-an-upgrade.case`.

### A method that a server does not have gets a 501 (RFC 9110 §9.1)

- **The standard**: “An origin server that receives a request method that is unrecognized or not implemented SHOULD respond with the 501 (Not Implemented) status code.”
- **Node's own server** answers 400 to a method that is not in `http.METHODS`.
- **Tests**: `tests/profiles/rfc9112/a-method-that-nobody-has.case`.

### A target that is too long gets a 414 (RFC 9112 §3)

- **The standard**: “A server that receives a request-target longer than any URI it wishes to parse MUST respond with a 414 (URI Too Long) status code (see Section 15.5.15 of [HTTP]).”
- **Node's own server** answers 431 to a head of more than 16 KiB, whatever makes it so long.
- **Tests**: `tests/profiles/rfc9112/a-target-of-70-kib.case`.

### `PRIORITY` on stream 0 is an error (RFC 9113 §6.3)

- **The standard**: “If a PRIORITY frame is received with a stream identifier of 0x00, the recipient MUST respond with a connection error (Section 5.4.1) of type PROTOCOL_ERROR.”
- **Node** passes over it.
- **Tests**: `tests/profiles/rfc9113/priority-of-the-connection.case`.

### A client gets no `PRIORITY_UPDATE` (RFC 9218 §7.1)

- **The standard**: “If a client receives a PRIORITY_UPDATE frame, it MUST respond with a connection error of type PROTOCOL_ERROR.”
- **Node** takes it for a frame of a type that it does not know, and passes over it.
- **Tests**: `tests/profiles/rfc9113/priority-update-for-a-client.case`.

### Data before the final head make a response malformed, also without a byte (RFC 9113 §8.1.1)

- **The standard**: “A malformed request or response is one that is an otherwise valid sequence of HTTP/2 frames but is invalid due to the presence of extraneous frames”, and “Clients MUST NOT accept a malformed response.”
- **Node** passes over a `DATA` frame without a byte that comes behind an interim response, and takes the final one.
- **Tests**: `tests/profiles/rfc9113/an-empty-data-frame-behind-an-interim-response.case`.

### A `RST_STREAM` does not make a response whole (RFC 9113 §8.1)

- **The standard**: “An HTTP response is complete after the server sends -- or the client receives -- a frame with the END_STREAM flag set”. A `RST_STREAM` with NO_ERROR behind that says that the rest of the request is not needed.
- **Node** takes one with NO_ERROR for the end of a response that is not whole, and says nothing of an error.
- **Tests**: `tests/profiles/rfc9113/a-reset-without-an-error.case`.

### A field that can not be there makes a message malformed (RFC 9113 §8.2.1)

- **The standard**: “A request or response that contains a field that violates any of these conditions MUST be treated as malformed (Section 8.1.1).” These conditions are a few that everybody has to look at. For all others, implementations “SHOULD validate field names and values according to their definitions in Sections 5.1 and 5.5 of [HTTP], respectively, and treat messages that contain prohibited characters as malformed”.
- **Node** leaves the field out and takes the rest of the message, whichever of the two forbids it: a space in a name, a name of nothing, a control character in a value. Only where the name has a capital letter in it does it refuse the message.
- **Tests**: `tests/profiles/rfc9113/a-field-with-a-space.case`.

### `te` makes a response malformed (RFC 9113 §8.2.2)

- **The standard**: “The only exception to this is the TE header field, which MAY be present in an HTTP/2 request”, so in a response it is like the other fields that concern the connection.
- **Node** takes a response with `te: trailers` and gives the field.
- **Tests**: `tests/profiles/rfc9113/te-in-a-response.case`.

### A pushed request is safe and has no content (RFC 9113 §8.4.1)

- **The standard**: “If a client receives a PUSH_PROMISE that does not include a complete and valid set of header fields or the ":method" pseudo-header field identifies a method that is not safe, it MUST respond on the promised stream with a stream error (Section 5.4.2) of type PROTOCOL_ERROR.”
- **Node** takes every method, and a request whose `content-length` says that it has content.
- **Tests**: `tests/profiles/rfc9113/a-promise-of-post.case`.

### The path and the host of a pushed request have the form of their grammar (RFC 9113 §8.3)

- **The standard**: “Endpoints MUST treat a request or response that contains undefined or invalid pseudo-header fields as malformed (Section 8.1.1).”
- **Node** takes every byte in a path but control characters and a space, and in a host every byte that stands in some host.
- **Tests**: `tests/profiles/rfc9113/a-promise-with-a-wrong-path.case`.

### A client that ends a connection takes the pushes up to the last stream that it has said (RFC 9113 §6.8)

- **The standard**: “After sending a GOAWAY frame, the sender can discard frames for streams initiated by the receiver with identifiers higher than the identified last stream.” Nothing lets it discard the others.
- **Node** passes over every `PUSH_PROMISE` on one of its streams behind its own `GOAWAY`, and the server is not told. That shows in a program that says with `session.goaway(0, 100)` that it still takes the next ones.
- **Tests**: `tests/profiles/rfc9113/a-promise-up-to-our-last-stream.case`.

### A `PING` gets an answer as long as the connection is there (RFC 9113 §6.7)

- **The standard**: “Receivers of a PING frame that does not include an ACK flag MUST send a PING frame with the ACK flag set in response, with an identical frame payload.”
- **Node** reads nothing more once its session has sent or got a `GOAWAY` and has no open stream, so that a `PING` gets no answer. The connection stays open until the program closes it.
- **Tests**: `tests/profiles/rfc9113/a-ping-behind-our-goaway.case`.

### A `GOAWAY` with an error is the end of the connection (RFC 9113 §5.4.1)

- **The standard**: “After sending the GOAWAY frame for an error condition, the endpoint MUST close the TCP connection.”
- **Node** goes on with its streams when a program says `session.goaway(2)`, and its documentation says so.
- **Tests**: `tests/profiles/rfc9113/our-goaway-with-an-error.case`.

### A `GOAWAY` names no lower stream than one that a program has got (RFC 9113 §8.7)

- **The standard**: “If frames that are on a stream are passed to the application layer for any stream, then REFUSED_STREAM MUST NOT be used for that stream, and a GOAWAY frame MUST include a stream identifier that is greater than or equal to the given stream identifier.”
- **Here** a lower one that a program gives to `session.goaway` counts as the last stream that it has got.
- **Node** sends what the program gives, and the streams above it end with REFUSED_STREAM, also those with which the program has begun something.
- **Tests**: `tests/profiles/rfc9113/our-goaway-below-a-stream-that-was-taken.case`.

### An `ALTSVC` frame in a wrong place is ignored (RFC 7838 §4)

- **The standard**: “An ALTSVC frame on stream 0 with empty (length 0) "Origin" information is invalid and MUST be ignored. An ALTSVC frame on a stream other than stream 0 containing non-empty "Origin" information is invalid and MUST be ignored.”
- **Node** ends the connection with INTERNAL_ERROR for either of them.
- **Tests**: `tests/profiles/rfc7838/an-altsvc-frame-without-an-origin.case`, `tests/profiles/rfc7838/an-altsvc-frame-with-an-origin-on-a-stream.case`.

### The first four flags of an `ORIGIN` frame count, and the last four don't (RFC 8336 §2.2)

- **The standard**: “The first four flags (0x1, 0x2, 0x4, and 0x8) are reserved for backwards-incompatible changes; therefore, when any of them are set, the ORIGIN frame containing them MUST be ignored by clients conforming to this specification”, and “[t]he remaining flags are reserved for backwards-compatible changes and do not affect processing by clients conformant to this specification.”
- **Node** has it the other way round: it ignores a frame with one of the last four flags, and takes one with any of the first four.
- **Tests**: `tests/profiles/rfc8336/the-flags-of-an-origin-frame.case`.

### What is no origin in an `ORIGIN` frame is ignored (RFC 8336 §2.2)

- **The standard**: “Each ASCII-Origin field in the frame's payload MUST be parsed as an ASCII serialization of an origin ([RFC6454], Section 6.2). If parsing fails, the field MUST be ignored.”
- **Node** gives a program any bytes that are there, in its event `origin` and in `originSet`. It leaves out only an empty field.
- **Tests**: `tests/profiles/rfc8336/an-origin-that-is-none.case`.

### There is no TLS 1.0 and no TLS 1.1 (RFC 8996 §4 and §5)

- **The standard**: “TLS 1.0 MUST NOT be used.” And “TLS 1.1 MUST NOT be used.”
- **Here** nothing offers or takes them. A program that asks for one gets no connection, and is told why (`Net.Tls13.Offer.refusal?`).
- **Node** speaks both, as a client and as a server, for a program that asks for them with `minVersion` or `maxVersion` and names suites with `@SECLEVEL=0`.
- **Tests**: `tests/profiles/rfc8996/tls-1-0.case`, `tests/profiles/rfc8996/tls-1-1.case`.

### No cipher suite encrypts nothing (RFC 9325 §4.1)

- **The standard**: “Implementations MUST NOT negotiate the cipher suites with NULL encryption.”
- **Here** nothing offers or takes them, as above.
- **Node** does for a program that names one with `@SECLEVEL=0`, as a client and as a server.
- **Tests**: `tests/profiles/rfc9325/a-suite-that-encrypts-nothing.case`.

### Diffie-Hellman needs 2,048 bits (RFC 9325 §4.1)

- **The standard**: “With a key exchange based on modular exponential (MODP) Diffie-Hellman groups ("DHE" cipher suites), DH key lengths of at least 2048 bits are REQUIRED.”
- **Here** a client ends such a handshake with the alert `insufficient_security`. A program can ask for more bits (`leastField` of `Net.Tls12.Choices`).
- **Node** takes a prime of 1,024 bits for a program that names suites with `@SECLEVEL=1`. At its own level, 2, it refuses that too, with the error `ERR_SSL_DH_KEY_TOO_SMALL` and the alert `handshake_failure`.
- **Tests**: `tests/profiles/rfc9325/a-prime-of-1024-bits.case`.



### A ticket is sealed as strongly as the connection (RFC 9325 §3.4)

- **The standard**: “A strong cipher MUST be used when encrypting the ticket (at least as strong as the main TLS cipher suite).”
- **Here** tickets of TLS 1.2 are under AES-256, with every suite. RFC 5077 §4 recommends AES-128, and says that one may diverge from its format.
- **Node** seals them with AES-128, also those of a connection with a key of 256 bits.
- **Tests**: `tests/profiles/rfc9325/a-ticket-below-its-suite.case`, `Net.Test.Tls12Server.tickets_of_a_server`.

### `encrypt_then_mac` has nothing in it (RFC 7366 §2)

- **The standard**: “the "extension_data" field of this extension SHALL be empty.” Anything else is a `decode_error` (RFC 5246 §7.2.2).
- **Node**'s server takes it with a byte in it.
- **Tests**: `tests/profiles/rfc7366/bytes-in-the-extension.case`.

### No handshake goes back to a MAC in what is encrypted (RFC 7366 §3.1)

- **The standard**: “implementations MUST NOT renegotiate a downgrade from encrypt-then-MAC to MAC-then-encrypt.”
- **Here** a connection has one way for all its handshakes, and ends where the other end wants the older one again, also behind a handshake with an AEAD between them.
- **Node**'s client and its server take each handshake by itself, and go along.
- **Tests**: `tests/profiles/rfc7366/a-handshake-that-goes-back.case`.

### A server's certificates are signed as the client takes it (RFC 5246 §7.4.2)

- **The standard**: “If the client provided a "signature_algorithms" extension, then all certificates provided by the server MUST be signed by a hash/signature algorithm pair that appears in that extension.”
- **Node**'s server of TLS 1.2 does not look at that, and sends the certificate that it has. That of TLS 1.3 sends it too where it has no other one, and there the text lets it (RFC 9846 §4.5.1.2).
- **Tests**: `tests/profiles/rfc5246/a-certificate-signed-in-another-way.case`.

### A server looks at the client's schemes before it chooses a suite (RFC 5246 §7.4.3)

- **The standard**: “the server MUST check any candidate cipher suites against the "signature_algorithms" extension before selecting them”. An exchange with RSA has no signature of the server, so it needs none of these, and a ClientHello can have no extension at all: “A server MUST accept ClientHello messages both with and without the extensions field” (§7.4.1.2).
- **Node** chooses a suite first, and ends the handshake with `handshake_failure` where the client has no scheme for it: also where another suite was good, and where the suite needs no signature.
- **Tests**: `tests/profiles/rfc5246/a-suite-without-a-scheme.case`, `tests/profiles/rfc5246/a-client-without-extensions.case`.

### A client that names finite fields gets one of these (RFC 7919 §4)

- **The standard**: “A compatible TLS server that receives the Supported Groups extension with FFDHE codepoints in it and that selects an FFDHE cipher suite MUST select one of the client's offered groups.” Where the server has none of them it “MUST NOT select an FFDHE cipher suite”, and with no other suite it “MUST end the connection with a fatal TLS alert of type insufficient_security(71)”.
- **Node**'s server of TLS 1.2 has the prime that a program gives it with `dhparam`, or one of its own for `dhparam: 'auto'`, which is none of RFC 7919, whatever the client names. Without a suite the alert is `handshake_failure`.
- **Tests**: `tests/profiles/rfc7919/a-field-that-both-have.case`, `tests/profiles/rfc7919/a-field-that-the-server-does-not-have.case`, `tests/profiles/rfc7919/no-field-and-no-other-suite.case`.

### A client that has curves reads uncompressed points (RFC 8422 §5.1.2)

- **The standard**: “If the client sends the extension and the extension does not contain the uncompressed point format, and the client has used the Supported Groups extension to indicate support for any of the curves defined in this specification, then the server MUST abort the handshake and return an illegal_parameter alert.”
- **Node**'s server of TLS 1.2 does not look at that, and sends an uncompressed point.
- **Tests**: `tests/profiles/rfc8422/points-that-are-compressed-only.case`.

### A server keeps its records as short as a client asks for (RFC 8449 §4)

- **The standard**: “When the "record_size_limit" extension is negotiated, an endpoint MUST NOT generate a protected record with plaintext that is larger than the RecordSizeLimit value it receives from its peer.” Below 64 an endpoint “MUST treat receipt of a smaller value as a fatal error and generate an "illegal_parameter" alert”.
- **Node** does not know this extension, so that it counts for nothing, and its records can be longer than the client has asked for.
- **Tests**: `tests/profiles/rfc8449/a-limit-of-63-bytes.case`.

### The transport parameters of QUIC are refused over TCP (RFC 9001 §8.2)

- **The standard**: “A fatal unsupported_extension alert MUST be sent by an implementation that supports this extension if the extension is received when the transport is not QUIC.”
- **Node** has QUIC in its OpenSSL, and passes over this extension in a ClientHello over TCP.
- **Tests**: `tests/profiles/rfc9001/transport-parameters-without-quic.case`.

### An extension stands in the messages that it is for (RFC 9846 §4.3)

- **The standard**: “If an implementation receives an extension which it recognizes and which is not specified for the message in which it appears, it MUST abort the handshake with an "illegal_parameter" alert.”
- **Node** does not know `oid_filters`, which is for a CertificateRequest, so that it counts for nothing in a ClientHello.
- **Tests**: `tests/profiles/rfc9846/an-extension-in-another-message.case`.

### There is no DSA and no SHA-224 in TLS 1.2 (RFC 9846 §4.3.3)

- **The standard**: of pairs that TLS 1.2 had, “They MUST NOT be offered or negotiated by any implementation. In particular, MD5 [SLOTH], SHA-224, and DSA MUST NOT be used.” So what RFC 5246 says of DSA is done by nobody.
- **Here** no offer has such a scheme, no server asks a client for one (`Net.Tls13.Wish.isValid`), and an offer that asks for a suite with DSA is told why it is none (`oldKey` of `Net.Tls13.Refusal`).
- **Node** has both: a server with a key for DSA speaks `DHE-DSS-AES128-GCM-SHA256`, and a client whose only scheme is RSA with SHA-224 gets a signature with it.
- **Tests**: `tests/profiles/rfc9846/a-key-for-dsa.case`, `tests/profiles/rfc9846/a-signature-with-sha-224.case`, `Net.Test.TlsRules.offers_that_nobody_may_make`.

### Suites with new keys and an AEAD go first in TLS 1.2 (RFC 9846 §E.5)

- **The standard**: “Implementations negotiating the use of older versions of TLS SHOULD prefer forward secret and AEAD cipher suites, when available.”
- **Here** a server takes such a suite where both sides have one, whatever stands before it in its own list or in the client's (`prefersStrong` of `Net.Tls12.Choices.OfServer`), and an offer has them first.
- **Node** goes by its `ciphers`, or by the client's order. Its own default has `DHE-RSA-AES128-SHA256`, which is none of these, before `DHE-RSA-AES256-GCM-SHA384`, which is one.
- **Tests**: `tests/profiles/rfc9846/a-weaker-suite-first.case`, `Net.Test.Tls12Server.suites_that_are_preferred`.

### Two names of a server are no error of the syntax (RFC 9846 §6)

- **The standard**: “Peers which receive a message which is syntactically correct but semantically invalid (e.g., a DHE share of p - 1, or an invalid enum) MUST terminate the connection with an "illegal_parameter" alert.” A list of names must not have two of the same type (RFC 6066 §3), and its syntax lets it.
- **Node** sends `decode_error`.
- **Tests**: `tests/profiles/rfc9846/two-names-of-a-server.case`.

Those about the compressed formats were seen with Node 26.15.1 (zlib 1.4, Brotli 1.2.1, Zstandard 1.6.0) on Dec 31 2026. The rules `standard` of `Compression` are the RFCs with their corrections ([compression formats](#compression-formats)), and they are what a library in Node goes by. Browsers have the same decoders, so where a browser does as Node, the case has its line in [disagreements.md](docs/disagreements.md#rfc-1951-deflate), and `Compression` has rules for the browsers that do it. By these rules Node's decoders are known as well: `cargo xtask differential compression/node` finds no stream in which they do something else, and `cargo xtask conformance compression/vectors` and `compression/shared` ask Node itself about each case each time.

### A header of DEFLATE has up to 32 distance codes (RFC 1951 §3.2.7, §3.3)

- **The standard**: “HDIST, # of Distance codes - 1 (1 - 32)”, and “A compliant decompressor must accept the full range of possible values defined in the previous section”.
- **Node** refuses 31 and 32 with the error `Z_DATA_ERROR`.
- **Tests**: `rfc1951/distance-codes-31`, `rfc1951/distance-codes-32` in disagreements.md, for all browsers do the same.

### What a header of Brotli announces is there (RFC 7932 §2, §6 and §7.3)

- **The standard**: “The subsequent blocks within each block category must have different block types”, the number of block types “must equal to the largest block type plus one in that block category”, and the number of trees “must equal the number of different values in the context map”.
- **Node** takes a switch to the same block type, a block type that no block has, and a prefix code that no context uses.
- **Tests**: `rfc7932/same-block-type`, `rfc7932/unused-block-type`, `rfc7932/unused-tree` in disagreements.md, for all browsers do the same.

### A table of Zstandard has two symbols at least, and no more than are expected (RFC 8878 §4.1.1)

- **The standard**: “Note that there must be two or more symbols with nonzero probability.” And: “If the number of symbols decoded is not equal to the expected, the header should be considered corrupt.”
- **Node** takes a table with one symbol, and one with more symbols than there are weights, up to 92 when its accuracy log is 5.
- **Tests**: `rfc8878/distribution-of-1-symbol`, `rfc8878/13-symbols-of-weights` in disagreements.md, for Chromium and Firefox do the same.

### The description of a table ends within its block (RFC 8878 §4.1.1)

- **The standard** has the description in the block, and says nothing of one that goes on where the block has ended. Here that is an error, `tableEnd`.
- **Node** goes on with the last four bytes of the block again, and takes the table when it is one. The frame `28b52ffd000075000008610158010082aa8ac160c290a5` gives `61616161` there.
- **Tests**: `rfc8878/table-after-its-block` in disagreements.md, for Chromium and Firefox do the same.

### Codes of literals have up to 11 bits (RFC 8878 §4.2.1)

- **The standard**: “This specification limits the maximum code length to 11 bits.”
- **Node** takes codes of 12 bits.
- **Tests**: `rfc8878/trees-of-12-bits` in disagreements.md, for Chromium and Firefox do the same.

### Literals use up their bitstream (RFC 8878 §4.2.2)

- **The standard**: “If a bitstream is not entirely and exactly consumed, hence reaching exactly its beginning position with all bits consumed, the decoding process is considered faulty.”
- **Node** takes some that are not, where it decodes two literals at once, and, on a processor that its fast loop is for, in four streams together. The case has 129 bytes and gives 769 there, on every processor.
- **Tests**: `rfc8878/literals-left-over` in disagreements.md, for Chromium and Firefox do the same.

### An offset is no larger than the window (RFC 8878 §3.1.1.4)

- **The standard**, [corrected](docs/spec-issues/zstandard-offsets-of-the-window.md): an offset is not larger than Window_Size.
- **Node** does not look, and goes back as far as its buffer has data. The frame `28b52ffd000002200078022000794d000008610154010a000404` with a window of 1,024 bytes copies from 1,025 bytes back there.
- **Tests**: `rfc8878/offset-beyond-the-window`, `rfc8878/offset-of-almost-two-windows` in disagreements.md, for Chromium and Firefox do the same, or more.

### A frame without content has no block with a byte (RFC 8878 §3.1.1.2.4)

- **The standard**: the size of Block_Content is limited by Block_Maximum_Size, the smallest of Window_Size and 128 KB. Without content both are 0.
- **Node** takes an RLE_Block that repeats its byte no time in `zstdDecompressSync`, which gives all of the frame to the decoder at once. Its stream gives it in pieces, and refuses it with the error `ZSTD_error_corruption_detected`.
- **Tests**: `tests/profiles/rfc8878/rle-block-in-a-frame-without-content.case`.

### A dictionary of Zstandard has eight bytes at least, and a number that is not 0 (RFC 8878 §5)

- **The standard**: dictionaries of raw content “must be at least 8 bytes”, and “Dictionary_ID can be any value, except 0”.
- **Node** takes shorter ones, and one with the number 0 as one that has no number.
- **Tests**: `tests/profiles/rfc8878/dictionary-of-7-bytes.case`, `tests/profiles/rfc8878/dictionary-with-the-number-0.case`.

### A dictionary of Zstandard is in reach for a window (RFC 8878 §5)

- **The standard**: it is in reach “As long as the amount of data decoded from this frame is less than or equal to Window_Size”, and after that it “is no longer accessible”.
- **Node** looks at the beginning of each block, so all of a block that begins before that reaches it. When `zstdDecompressSync` has all of a frame that says its size, the dictionary stays in reach to its end.
- **Tests**: `tests/profiles/rfc8878/dictionary-in-the-last-block.case`, `tests/profiles/rfc8878/dictionary-after-the-window.case`.

### A copy goes on from the end of the dictionary into the window (RFC 9841 §3.2)

- **The standard**: a copy that goes over the end of the LZ77 dictionary “continues to copy […] from the regular LZ77 window starting at the beginning”.
- **Node** refuses the stream with the error `ERR__ERROR_COMPOUND_DICTIONARY`.
- **Tests**: `tests/profiles/rfc9841/copy-over-the-end-of-the-dictionary.case`.

### A file `package.json` is a JSON text as a whole (ECMA-404 §2)

- **The standard**: “A conforming processor of JSON texts should not accept any inputs that are not conforming JSON texts.”
- **Node** reads such a file with simdjson's "On-Demand" interface, which looks at a value only when somebody asks for it. So it takes a file with a fault in a value that it doesn't use itself, as in `{"other":[1,,2],"main":"a.js"}`, `{"other":01}`, `{"other":tru}` or `{"other":"\x"}`. Where the brackets don't fit,
  where a comma stands at the end, in a name, behind the whole value and for a control character or bytes that are no UTF-8 anywhere, it refuses the file, as here.
- **Here**: the file is no JSON text, and `require` and `import` give the error that Node has for that, `ERR_INVALID_PACKAGE_CONFIG`. The same holds for a configuration file and for `node --run`.
- **Seen** with Node 26.15.1 on Jan 1 2027, 25 files.
- **Tests**: `cargo xtask conformance node`, `programs/faults`; what both take and refuse alike is in `programs/packages`.

### A path that is only separators keeps them all (C++20, [fs.path.generic])

- **The reference**: several directory separators one after the other are taken for one, everywhere but in a root name, and Linux has none of these. So the root directory of `//` is written like that of `/`.
- **Here**: `Node.Cpp.Std.PathOf.root` keeps the whole text of a path that has nothing but separators, so `path("//")` has one element, `//`, and is its own parent. As soon as a name follows, they count as one: the elements of `//a` are `/` and `a`.
- **Node** 26.15.1 is built with GNU's library, which does this. Seen on Dec 31 2026 with libstdc++ of GCC 14.4.1: all texts of up to seven characters from `/`, `a` and `.`, 3,280 paths, give the same here in their elements, parent, name, normal form and extension, and 14,641 pairs of
  them in `operator/`, `compare` and `lexically_relative`.
- **Approval**: vjeux's rule of Dec 28 2026 for the literal text against what is live, applied to C++'s library.
- **Tests**: `Node.Cpp.Std.OpenTest.a_path_of_separators_keeps_them`.

### Lines of PEM can end with CR alone (RFC 7468 §2)

- **The standard**: “parsers SHOULD ignore whitespace and other non-base64 characters and MUST handle different newline conventions”, and “lines are divided with CRLF, CR, or LF”.
- **Node** refuses such a key with `ERR_OSSL_UNSUPPORTED`, for OpenSSL ends a line with LF.
- **Tests**: lines 50, 221, 222, 235, 236 and 239 of `NodeHost.Calls.PemTest`.

### Other characters than those of base 64 are passed over in PEM (RFC 7468 §2)

- **The standard**: “parsers SHOULD ignore whitespace and other non-base64 characters”.
- **Node** refuses a key with a `*` among its data with `ERR_OSSL_UNSUPPORTED`. Inside of a line OpenSSL passes over spaces, tabs and CR alone.
- **Tests**: lines 43, 61, 62, 65 to 68, 70, 72 and 190 of `NodeHost.Calls.PemTest`.

### Empty lines of PEM are whitespace (RFC 7468 §2 and §3)

- **The standard**: “Empty space can appear between the pre-encapsulation boundary and the base64”, which is any number of lines in the grammar, and whitespace elsewhere is passed over too.
- **Node** takes one empty line in front of the data and refuses a second one. Behind an empty line OpenSSL takes what came before for headers, so a key with one in the middle gives `ERR_OSSL_PEM_NOT_PROC_TYPE`; there it takes no line with more than 64 characters, and none behind a shorter one.
- **Tests**: lines 75, 77 to 80, 226, 250 and 251 of `NodeHost.Calls.PemTest`.

### A block of PEM that doesn't end is passed over when another one begins (RFC 7468 §2)

- **The standard**: “Data before the encapsulation boundaries are permitted”, and between the boundaries of a block is base 64, so that a line with a boundary in it is none of its data.
- **Node** reads on in the first block and refuses both with `ERR_OSSL_UNSUPPORTED`.
- **Tests**: lines 16, 44 and 225 of `NodeHost.Calls.PemTest`.

### A label of PEM has the characters of the grammar (RFC 7468 §2 and §3)

- **The standard**: labels are “formally case-sensitive”, “do not contain consecutive spaces or hyphen-minuses, nor do they contain spaces or hyphen-minuses at either end”, and have only printable characters of US-ASCII, the colon among them.
- **Node** takes a private key with the label `rsa PRIVATE KEY`. OpenSSL takes any characters in a label, and reads none with a colon in it.
- **Tests**: lines 91, 95, 97, 99, 101, 103, 105, 107 to 109, 228 and 229 of `NodeHost.Calls.PemTest`.

### A boundary of PEM is a line of its own (RFC 7468 §2)

- **The standard**: “Textual encoding begins with a line comprising "-----BEGIN ", a label, and "-----"”, with nothing but blanks behind it.
- **Node** takes a key whose first boundary stands behind 254 other characters on the same line, for OpenSSL reads a line in parts of 254, and one with the letter `é` behind a boundary, whose bytes it takes for spaces.
- **Tests**: lines 170, 174, 223 and 224 of `NodeHost.Calls.PemTest`.

### A time of a certificate has its seconds and is one of the calendar (RFC 5280 §4.1.2.5.1, X.680 §46 and §47)

- **The standard**: the seconds of a UTCTime and the zone of a GeneralizedTime can be left out by the notation, and months go from 01 to 12, days to the last one of the month and the seconds of a UTCTime to 59. “UTCTime values MUST be expressed in Greenwich Mean Time (Zulu) and MUST include seconds” is asked of the values in a certificate, and nothing says that who reads one has to refuse it.
- **Node** refuses a certificate with a UTCTime without seconds or a GeneralizedTime without a zone, for OpenSSL looks only whether there are 13 characters, or 15. It takes one with a month 13, a second 60 or a 29th of February in a year that has none.
- **Tests**: lines 28, 33 and 34 of `NodeHost.Calls.CertificatesTest`, and 84 of `NodeHost.Calls.CertificateEdgesTest`.

### A list in a certificate has one element at least (RFC 5280 §4.1, §4.1.2.4, §4.2.1.6, §4.2.1.12 and §4.2.2.1)

- **The standard**: `Extensions ::= SEQUENCE SIZE (1..MAX) OF Extension`, and so are the sets of a name, `GeneralNames`, `ExtKeyUsageSyntax` and `AuthorityInfoAccessSyntax`.
- **Node** takes a certificate with an empty list of extensions or an empty set in a name, and gives an empty list for such an extension.
- **Tests**: lines 13 and 44 of `NodeHost.Calls.CertificatesTest`, and 27, 49 and 57 of `NodeHost.Calls.CertificatePartsTest`.

### A value of an attribute is one of any type (RFC 5280 §4.1.2.4)

- **The standard**: `AttributeValue ::= ANY`, “in general it will be a DirectoryString”.
- **Node** refuses a certificate in whose names a value is an INTEGER, and one whose value is an OCTET STRING in pieces. OpenSSL has a list of types for it (`ASN1_PRINTABLE`).
- **Tests**: line 48 of `NodeHost.Calls.CertificatesTest`, and 380 and 396 of `NodeHost.Calls.CertificatePartsTest`.

### An extension is a value of its type and nothing else (RFC 5280 §4.2 and §4.2.1.6)

- **The standard**: “the corresponding ASN.1 DER encoded structure is the value of the octet string extnValue”, an IA5String has characters up to 127, and an ORAddress has its `built-in-standard-attributes`.
- **Node** reads alternative names with octets behind them, with an octet above 127 in the name of a host, and with an address of X.400 that has nothing in it.
- **Tests**: lines 13, 31 and 37 of `NodeHost.Calls.CertificatePartsTest`.

### Names are compared by all of their characters (RFC 5280 §7.1, RFC 4518 §2)

- **The standard**: “conforming implementations MUST perform the six-step string preparation algorithm described in [RFC4518] for each attribute of type DirectoryString”, so `É` is `é`, a letter with its accent behind it is the letter with the accent, `ﬁ` is `fi`, a soft hyphen is nothing, and a space that doesn't break a line is a space. A space with a mark behind it is none of those that count as one, and a name with U+FFFD, a private character or one that Unicode 3.2 had not matches none.
- **Node** folds letters of ASCII alone: `checkIssued` and the search for an issuer say that such a pair of certificates has nothing to do with each other, and take two names with a prohibited character for the same.
- **Tests**: lines 309, 313, 315, 321 and 323 of `NodeHost.Calls.CertificatePartsTest`, and 49, 51, 53, 55 and 57 of `NodeHost.Calls.CertificateEdgesTest`.

### A public key on a curve isn't in the hybrid form (RFC 5480 §2.2)

- **The standard**: “The public key MUST be rejected if any other value is included in the first octet” than 02, 03 and 04.
- **Node** takes a key whose point begins with 06 or 07.
- **Tests**: line 41 of `NodeHost.Calls.CertificateKeysTest`.

### The pieces of a string are of one kind (X.690 §8.6.2.3, §8.6.4 and §8.7.3.2)

- **The standard**: the segments of a string are OCTET STRINGs and those of bits are BIT STRINGs, whose bits follow each other, and an empty string of bits has no bits that are left over.
- **Node** takes pieces of any kind, and of a signature in two pieces it takes the octet that says how many bits are left over in each for bits of the signature, so that no such certificate is right. A string of bits with nothing but the number 4 in front is one without bits.
- **Tests**: lines 366, 382, 390 and 398 of `NodeHost.Calls.CertificatePartsTest`, and 98 of `NodeHost.Calls.CertificateEdgesTest`.

## Khronos Data Format Specification

The reference is the text's sources at commit abe23d00, of Dec 29 2026. A correction is in `subprojects/shaders/spec-data/khronos-data-format/2026-12-29/corrections.txt`, by its table or its piece of code and with the name of its page. It holds for every profile.

### Anchors that are printed at the wrong texel, and a name that is not there (§20.1, §20.2, §23.14.2, §23.16, §23.21)

- **The reference**: two partitions of BPTC print another texel as an anchor than the tables of the anchors have, the code of an endpoint mode of ASTC uses a variable of another mode, and other places of the text do not fit the code or the sentence beside them.
- **Here** ([khronos-data-format-slips](docs/spec-issues/khronos-data-format-slips.md)): what the other place of the same text says. The page has both for each.
- **Why**: as it is written the code has no value, and a block would be read with one bit too many.
- **Who does so**: Chromium 159.0.8154.112 and Firefox 162.0.2, run on Dec 30 2026 with 2,048 random blocks of each format, for the anchors, the signed endpoints, the 6 bits and the number of values. For the endpoint mode nobody that we know of was asked: neither browser decodes it.
- **Approval**: vjeux, Dec 28 2026, 08:49 Paris: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md".
- **Tests**: `corrections_of_formats_have_a_page_and_an_entry`; `Shaders.Test.DataFormat.planar_blocks_are_decoded`, `Shaders.Test.DataFormat.eac_blocks_are_decoded` and `Shaders.Test.DataFormat.bc7_reads_its_indices` (examples of the text); `cargo xtask gen --check` (the partitions have the anchors of the tables, and the code prints back).

## WebGPU

The reference is the W3C Candidate Recommendation Draft of Nov 16 2026. The corrections are in `spec-data/webgpu/20261116/corrections.txt`, with the name in brackets, and hold in every profile.

### A depth is not written where the stencil test fails (§23.2.7)

- **The reference**: the depth is written where the depth test passes, whatever the stencil test says.
- **Here** ([webgpu-rasterization](docs/spec-issues/webgpu-rasterization.md)): it is written where both tests pass, with every profile.
- **Why**: the conformance suite of WebGPU expects it (`sampling_while_testing` in `api/operation/memory_sync/texture/readonly_depth_stencil.spec.ts`, gpuweb/cts of Dec 30 2026).
- **Who does so**: Chromium and Firefox, run on Dec 31 2026 on SwiftShader. WebKit's build for Linux has no WebGPU.
- **Approval**: the rule for the web at the top of this page: "the standards profile does what WPT asserts, and follows the text where WPT is silent". Coordinator's decision that the conformance suite of WebGPU is what counts here, Dec 30 2026.
- **Tests**: `Shaders.Test.Render.tests_decide_what_is_written`.

### Points and lines write the stencil also where front-facing polygons are culled (§10.3, §23.2.7)

- **The reference**: a pipeline with `cullMode` *"front"* whose operations are only those of `stencilFront` does not write the stencil, whatever it draws.
- **Here** ([webgpu-rasterization](docs/spec-issues/webgpu-rasterization.md), row 7): a point or a line, which nothing culls, does the operation of `stencilFront`, with every profile.
- **Why**: both browsers do so, and the conformance suite has no such draw.
- **Who does so**: Chromium 159.0.8154.112 and Firefox 162.0.2, run on SwiftShader on Jan 2 2027 with points, lines and triangles and each `cullMode`. Safari has WebGPU, and was not run: WebKit's build for Linux has none.
- **Approval**: vjeux, Jan 1 2027: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong. Write down the spec."
- **Tests**: `Shaders.Test.Render.points_write_the_stencil`.

### What no step gives an object though others ask for it, an object that is made twice, and a usage scope that a pass has not (§4.3, §6.2.1, §8.2.1, §10.1, §10.3, §13.3, §13.7, §14, §15, §16.1, §17, §18.1.3, §19.2, §22.2)

- **The reference**: `beginRenderPass()` and `beginComputePass()` make an encoder without its device, its label and the slots that only their descriptions explain; `finish()` returns one object and invalidates another; `getBindGroupLayout()` gives a layout without a device; a `GPUDevice` has no queue; `createView()` makes a second view, which is lost; `dispatchWorkgroups()` puts what the bind groups use into a scope that a compute pass has not, and asks about an empty one; `requestDevice()` marks the adapter of the adapter as consumed; the second loop of `createBindGroup()` uses names of the first; a default layout gives the access of a storage texture to a sampled one, and forgets each first entry of a binding; a render bundle has no layout; two assertions can be broken with the name of an entry point; and `submit()` asks only bind groups whether something was destroyed.
- **Here** ([webgpu-names](docs/spec-issues/webgpu-names.md), rows 6, 7 and 14 to 44): each object has what its descriptions say when it is made, and each step uses the object that is meant. A blend factor whose feature is not enabled is a requirement that is not met.
- **Why**: read as written, every command of a pass stops a run, a buffer could be read and written in one dispatch, and an adapter would give any number of devices.
- **Who does so**: Chromium 159.0.8154.112 and Firefox 162.0.2, run on SwiftShader on Dec 30 and 31 2026, but for two things: Chromium throws a *TypeError* for the blend factor, and Firefox reports a validation error; and only Chromium refuses a submit whose pass has a query set that was destroyed. WebKit was not run.
- **Approval**: vjeux's rule above, Dec 28 2026, which the decisions inbox applied to the web the same day. Coordinator's decision for rows 6, 7 and 14 to 44, Dec 31 2026: both browsers do it, so the rule covers it. Which of the two the standards profile should do for the blend factor is open.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### Names that no step defines, and a value that is changed where it is kept (§8.2, §10.1.1, §10.2.1, §14.1, §17.1.2, §17.2.1, §19.2)

- **The reference**: five algorithms use a name that none of their steps defines: _device_ in the default pipeline layout and in `createComputePipeline()`, _copySize_ in `writeTexture()`, _depthStencilView_ in `end()`, and _dynamicOffset_ in `setBindGroup()`. `setVertexBuffer()` keeps no offset, which drawing reads. And the steps for the bound buffer ranges add a dynamic offset to the binding that the bind group keeps.
- **Here** ([webgpu-names](docs/spec-issues/webgpu-names.md), rows 1 to 5, 12 and 13): each name is what the page says it is meant to be, the offset of a vertex buffer is kept beside its size, and the offset is added to a copy of the binding.
- **Why**: read as written, the first six stop a run, and with the last one each `setBindGroup()` would move the binding further.
- **Who does so**: Chromium 159.0.8154.112 and Firefox 162.0.2, both run on SwiftShader on Dec 30 2026 with one page that asks for each of the seven. WebKit was not run.
- **Approval**: vjeux's rule above, Dec 28 2026, which the decisions inbox applied to the web the same day. Nobody has decided on these seven by themselves.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

### An image is copied by its pixels (§11.2.5)

- **The reference**: the external source dimensions of an image are its `naturalWidth` and `naturalHeight`, which its density divides: 2 × 2 for an image of 4 × 4 pixels in a `srcset` with `2x`.
- **Here** ([webgpu-names](docs/spec-issues/webgpu-names.md), row 70): they are the numbers of its pixels, in every profile.
- **Why**: “the pixel at” a place of the source has no meaning for a size that is not the number of pixels, and both browsers copy the pixels.
- **Who does so**: Chromium 159.0.8154.112 and Firefox 162.0.2, run on SwiftShader on Dec 31 2026: of that image both copy 4 × 4 texels, each pixel once, and refuse 5 × 5. WebKit's build for Linux has no WebGPU.
- **Approval**: vjeux, Jan 1 2027: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong. Write down the spec."
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`. An image that is loaded in a page is still to come (`TheNaturalWidthOf`).

### A clear color is held to the numbers of its type (§17.1.1.1, §24.2)

- **The reference**: a component of `clearValue` that can't be converted to the type of the format makes a validation error: −1 for *"rgba8uint"*, 1.5 · 10¹⁰ for *"rgba32sint"*, and 10³⁹ for every format with floats.
- **Here** ([webgpu-names](docs/spec-issues/webgpu-names.md), row 73): it is the nearest number that the type has, in every profile. An integer loses its fraction.
- **Why**: both browsers do so, and the conformance suite has no such color.
- **Who does so**: Chromium 159.0.8154.112 and Firefox 162.0.2, run on SwiftShader on Jan 2 2027 with nine colors in six formats. WebKit's build for Linux has no WebGPU.
- **Approval**: vjeux, Jan 1 2027: "I already said that we should follow what all the browsers agree on if they do and the spec is wrong. Write down the spec."
- **Tests**: `Web.Gpu.Page.clear_colors_are_held_to_their_type`; `corrections_of_the_web_standards_have_a_page_and_fit`.

### The views of a pass are got first, and a pass that never began ends without a second error (§16.1.3, §17.1.1.1, §17.1.2)

- **The reference**: `beginRenderPass()` looks at the shape of its colors before anything else. And `end()` makes an error for a pass whose encoder was locked by another one when it was asked for.
- **Here** ([webgpu-names](docs/spec-issues/webgpu-names.md), rows 35 and 72): the views of the attachments are got before that, so that a texture that is invalid makes an error of the device beside the *TypeError* for a color. And where the encoder had been used before while it was locked, or with an object that is invalid, the end of a pass that was asked for after that does nothing.
- **Why**: both browsers do so, and the conformance suite asks for neither.
- **Who does so**: Chromium 159.0.8154.112 and Firefox 162.0.2, run on SwiftShader on Jan 2 2027, 70 programs of passes, other commands and `finish()`, and 5 with a color of three or four numbers.
- **Approval**: vjeux, Jan 1 2027, the same words.
- **Tests**: `Web.Gpu.Page.passes_that_never_began_end`; `corrections_of_the_web_standards_have_a_page_and_fit`.

### Requirements that no step asks for, and what is counted, compared or thrown in the wrong place (§3.4.3, §3.6.1.2, §5.2, §8.1.1, §8.3.1, §10.1.2, §10.3.1, §10.3.7.1, §11.2.3, §13.5, §14.1, §16.1, §17.1.2, §19.2)

- **The reference**: a buffer whose request to map was taken back stays unavailable. No requirement asks whether the textures and buffers of a copy are of the same device, whether a format has the aspect that is copied, whether a binding is visible to the stage that uses it, whether two attributes have one location, or which of two open passes has locked the encoder. The slots of a stage are added to those of the stages before it. One layer of a texture with a depth can't be copied, a stencil has the bytes of its whole format, and no layout with *"depth"* fits a depth texture that has a dimension. `createRenderPipelineAsync()` lets an exception out on the device timeline, and `copyExternalImageToTexture()` asks a closed image for its size.
- **Here** ([webgpu-names](docs/spec-issues/webgpu-names.md), rows 45 to 53, 55 to 57, 60 to 62, 64 to 69 and 71): what the descriptions of the text say, or what the conformance suite asks for.
- **Why**: read as written, valid programs would be refused (45, 48, 50, 60 and 62), and wrong ones taken (46, 47, 49, 52, 53, 55 to 57, 61, 67 and 71). The suite of WebGPU has cases for most of them: `unmap,state,mappingPending`, `texture,device_mismatch`, `bind_group_layouts,device_mismatch`, `max_resources_per_stage,in_bind_group_layout`, `copy_aspects`, `depth_stencil_copy_restrictions`, `max_dynamic_buffers`, `buffer_dynamic_offsets`, `bgl_visibility_mismatch`, `pass_end_invalid_order`, `subresources,multiple_bind_groups`, `unused_bindings_in_pipeline`, `vertex_shader_input_location_in_vertex_state`, `source_canvas,state` and `texture_compression_bc_sliced_3d`.
- **Who does so**: Chromium 159.0.8154.112 and Firefox 162.0.2, run on SwiftShader on Dec 31 2026, but for a canvas without a context, and one whose control was transferred to an `OffscreenCanvas`, from which Firefox copies when it is not empty, and *"bc1-rgba-unorm"* without its feature, for which Firefox has no *TypeError*. WebKit's build for Linux has no WebGPU.
- **Approval**: the rule for the web at the top of this page: "the standards profile does what WPT asserts, and follows the text where WPT is silent". Coordinator's decision that the conformance suite of WebGPU is what counts here, Dec 30 2026.
- **Tests**: `corrections_of_the_web_standards_have_a_page_and_fit`.

## OpenType

The reference is Microsoft's OpenType 1.9.1 with its pages about fonts for single scripts. So far this has the pages about standard scripts, Thaana and Lao, whose sentences that ask something were asked of all three browsers with small fonts, one sentence at a time. Of the 86, all three do 34 as the text says and 40 otherwise, each in the same way; these 40 are in the four entries here. For 8 the browsers differ, and 4 no font can show ([docs/disagreements.md](docs/disagreements.md#opentype-laying-out-text)). Each example was written from the sentence before a program ran on it, and those of all 40 by a lane that had seen no answer.

### The features of a script are applied together (Standard scripts, Thaana, Lao: "Shaping with OTLS", "Features")

- **The reference**: “Each feature is applied, one by one, to the appropriate glyphs in the syllable”, by “as many calls to the OTL Services as there are features”, in “a fixed order”. `ccmp` “is implemented before any other features”, and by its own page is “the first feature processed”.
- **Here** ([opentype-features-of-a-script-together](docs/spec-issues/opentype-features-of-a-script-together.md)): the lookups of all features go over the text in the order of the font, whatever features they are of, in `GSUB` and in `GPOS`. “OpenType Layout Common Table Formats” allows a client that: these “are all processed in their lookup list order”.
- **Why**: a font with its lookups in another order than that of the page comes out otherwise in every browser.
- **All three browsers** do so: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, on Jan 2 2027 with `cargo xtask differential fonts/sentences`. All three shape with HarfBuzz, and the WebKit is the build for Linux. CoreText, with which Safari shapes on Apple's systems, was not asked.
- **The sentences**: `script-standard#shaping-with-otls/4-6`, `script-standard#features/2,3,9`, `script-standard#character-composition-and-decomposition/3`; `script-thaana#shape-glyphs-with-otls/4-6`, `script-thaana#features/2,3,6`; `script-lao#shape-glyphs-with-otls/4-6`, `script-lao#features/2,3,6`, `script-lao#character-composition-and-decomposition/3`; and `features_ae#tag-ccmp/6,16`. For nine of them, all six of Thaana and `script-lao#shape-glyphs-with-otls/4-6`, what nobody had seen an answer of is about `GPOS` alone. There WebKit has the marks at other heights, of which these sentences say nothing.
- **Approval**: vjeux, Jan 1 2027, 23:24 Paris, the words at the top of this page (spec 002 FR1).
- **Tests**: `features_in_the_order_of_the_font`; 21 of the slice `browsers` of `fonts/sentences`, such as `standard/composition-before-a-ligature` and `standard/standard-ligatures-before-contextual-ones`.

### A feature that a script requires can be turned off (Standard scripts, Thaana, Lao: "Features")

- **The reference**: a feature with a cross under “Required” “will be applied during the shaping process and cannot be suppressed by the application where the text is being rendered”: `dist`, `mark` and `mkmk` in standard scripts, `mark` in Thaana, `ccmp`, `mark` and `mkmk` in Lao.
- **Here** ([opentype-required-features-can-be-turned-off](docs/spec-issues/opentype-required-features-can-be-turned-off.md)): a page or a font that turns one off has it off. As long as nobody says anything of it, it is on.
- **Why**: no browser keeps it on, and CSS Fonts 4 (§7.1) has features off “when explicitly overridden by the author”.
- **All three browsers** do so: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, on Jan 2 2027 with `cargo xtask differential fonts/sentences`. All three shape with HarfBuzz, and the WebKit is the build for Linux. CoreText, with which Safari shapes on Apple's systems, was not asked.
- **The sentences**: `script-standard#features/6`, `script-thaana#features/7`, `script-lao#features/7`.
- **Approval**: vjeux, Jan 1 2027, 23:24 Paris, the words at the top of this page (spec 002 FR1).
- **Tests**: `features_in_the_order_of_the_font`; `standard/attaching-marks-cannot-be-turned-off`, `standard/distances-cannot-be-turned-off`, `thaana/attaching-marks-cannot-be-turned-off` and `lao/composition-cannot-be-turned-off` of `fonts/sentences`.

### Marks of Thaana and Lao stand on no dotted circle (Thaana, Lao: "Invalid Combining Marks")

- **The reference**: a mark that has no “valid consonant base”, a second fili on a letter of Thaana and a second mark of one class on a letter of Lao are “positioned on a dotted circle”, or on the glyph for missing characters in a font without one.
- **Here** ([opentype-circles-of-thaana-and-lao](docs/spec-issues/opentype-circles-of-thaana-and-lao.md)): every mark stays where it is, and nothing checks which marks can stand together.
- **Why**: no browser draws the circle.
- **All three browsers** do so: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, on Jan 2 2027 with `cargo xtask differential fonts/sentences`. All three shape with HarfBuzz, and the WebKit is the build for Linux. CoreText, with which Safari shapes on Apple's systems, was not asked.
- **The sentences**: `script-thaana#shaping-engine/7`, `script-thaana#analyze-characters/2`, `script-thaana#invalid-combining-marks/1,2,4,7,12`; `script-lao#shaping-engine/7`, `script-lao#analyze-characters/2`, `script-lao#invalid-combining-marks/1,2,4,9,13,14,17`. Three more only say where the circle is: `script-thaana#invalid-combining-marks/10,11` and `script-lao#invalid-combining-marks/12`.
- **Approval**: vjeux, Jan 1 2027, 23:24 Paris, the words at the top of this page (spec 002 FR1).
- **Tests**: `marks_without_a_circle`; `thaana/a-mark-alone`, `thaana/three-filis`, `lao/two-marks-of-below1` and `lao/a-mark-alone-without-a-circle-in-the-font` of `fonts/sentences`.

### Every Sara Am of Lao is taken apart (Lao: "Analyze Characters")

- **The reference**: on a letter without a mark above it, “the 'ccmp' feature will be used to decompose the AM into the NIGGAHITA and AA glyphs”. Only behind a tone mark the engine itself takes it apart. The table of classes says of AM without any condition that it “is decomposed”.
- **Here** ([opentype-sara-am-of-lao](docs/spec-issues/opentype-sara-am-of-lao.md)): every U+0EB3 is U+0ECD and U+0EB2 before the font is asked for anything, also in a font without glyphs for these, and U+0ECD goes below all marks above that stand in front of it.
- **Why**: no browser leaves it whole. A rule of a font for the whole character counts nowhere.
- **All three browsers** do so: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, on Jan 2 2027 with `cargo xtask differential fonts/sentences`. All three shape with HarfBuzz, and the WebKit is the build for Linux. CoreText, with which Safari shapes on Apple's systems, was not asked.
- **The sentences**: `script-lao#analyze-characters/5`; what this does to marks beside AM is in the entry above.
- **Approval**: vjeux, Jan 1 2027, 23:24 Paris, the words at the top of this page (spec 002 FR1).
- **Tests**: `sara_am_of_lao`; `lao/am-is-left-to-ccmp`, `lao/am-without-a-rule` and `lao/sara-am-on-a-letter-without-glyphs-for-its-parts` of `fonts/sentences`.

## Rust

The reference is the Rust Reference as the release 1.101.0 has it, beside the FLS of Dec 18 2026 (spec 073 DEC-2). Rust has one compiler, and the pinned one, `rustc` 1.101.0, was asked for every program that stands here. The pages in the brackets have all of them.

### A `$` that ends its tree is a token like others in a macro (macro.decl.transcription.syntax, macro.decl.syntax)

- **The reference**: “The character `$` cannot be matched or transcribed literally”, and the production `MacroMatch` has none by itself.
- **Here** ([rust-dollars-in-macros](docs/spec-issues/rust-dollars-in-macros.md)): a `$` in front of a closing bracket is matched and written like any other token: `macro_rules! m { ($) => {}; } m!($);` is taken. Any other one by itself is refused, as the text says.
- **Who does so**: `rustc` 1.101.0, asked on Jan 2 2027.
- **Approval**: vjeux, Jan 1 2027, 23:24 Paris, the words at the top of this page; for Rust its one compiler takes the place of the browsers (spec 002 FR1, spec 073 FR1).
- **Tests**: `rust-reference/macro.decl.transcription.syntax/5/2` of the suite `rust/examples`, which differs for this reason; `d-matcher-end`, `e-match`, `e-match-nested` and `e-write` of `rust/programs/macros`.

### Repetitions of a transcriber need not be those of the matcher, and what is repeated need not be able to follow itself (macro.decl.repetition.fragment, macro.decl.follow-set.repetition)

- **The reference**: “A metavariable must appear in exactly the same number, kind, and nesting order of repetitions in the transcriber as it did in the matcher”, so that for `$( $i:ident ),*` the transcriber `{ $( $i )+ }` is illegal. And “if the repetition can repeat multiple times (`*` or `+`), then the contents must be able to follow themselves”; of that the appendix says that it “is currently unenforced”.
- **Here** ([rust-repetitions-in-macros](docs/spec-issues/rust-repetitions-in-macros.md)): a definition is taken whatever its repetitions are, and an invocation is refused when a metavariable stands in fewer of them than in the matcher, or when they have another number of rounds. A metavariable in more of them is the same in every round, as in `($t:ty; $($x:ident),*) => { $( const $x: $t = 1; )* }`. `($(+ $a:ty)*)` is taken.
- **Who does so**: `rustc` 1.101.0, asked on Jan 2 2027. Of the 428 macros by example in the library’s own source 37 don’t keep the first sentence, such as `impl_for_tuples_up_to` of `core` and `cfg_if` of `libc`, without counting what only metavariable expressions name.
- **Approval**: vjeux, Jan 1 2027, 23:24 Paris, the words at the top of this page; for Rust its one compiler takes the place of the browsers (spec 002 FR1, spec 073 FR1).
- **Tests**: `rust-reference/macro.decl.repetition.fragment/5/3` and `rust-reference/macro.decl.follow-set.repetition/4/2` of the suite `rust/examples`, which differ for this reason.

### A `vis` with nothing in it is not matched where an invocation ends (macro.decl.meta.specifier)

- **The reference**: `vis` is “a possibly empty Visibility qualifier”, and nothing has to come behind it.
- **Here** ([rust-visibilities-with-nothing-in-them](docs/spec-issues/rust-visibilities-with-nothing-in-them.md)): `macro_rules! m { ($v:vis) => {}; } m!();` is refused, and `m!(,)` with a rule `($v:vis,)` is taken.
- **Who does so**: `rustc` 1.101.0, asked on Jan 2 2027.
- **Approval**: vjeux, Jan 1 2027, 23:24 Paris, the words at the top of this page; for Rust its one compiler takes the place of the browsers (spec 002 FR1, spec 073 FR1).
- **Tests**: `match-vis-empty-end` and `cfg-vis-empty` of `rust/programs/macros`.

### Only the first `macro_use` of a module has no list (macro.decl.scope.macro_use.syntax)

- **The reference**: “When used on modules, the `macro_use` attribute uses the MetaWord syntax.”
- **Here** ([rust-inputs-of-attributes](docs/spec-issues/rust-inputs-of-attributes.md)): behind a `#[macro_use]` a second one with a list is taken, `#[macro_use] #[macro_use(m)] mod a {}`, and in the other order it is refused.
- **Who does so**: `rustc` 1.101.0, asked on Jan 2 2027.
- **Approval**: vjeux, Jan 1 2027, 23:24 Paris, the words at the top of this page; for Rust its one compiler takes the place of the browsers (spec 002 FR1, spec 073 FR1).
- **Tests**: `rust-reference/macro.decl.scope.macro_use.duplicates/1/2` of the suite `rust/examples`, which differs for this reason; `mu-word-list` and `mu-list-word` of `rust/programs/macros`.

### A fragment is taken by specifiers of other kinds (macro.decl.transcription.fragment)

- **The reference**: what a macro has matched and passes on can be matched by “only a fragment specifier of the same type”, but for `ident`, `lifetime` and `tt`.
- **Here** ([rust-fragments-that-are-passed-on](docs/spec-issues/rust-fragments-that-are-passed-on.md)): a table of which kinds take which: an `expr` is also taken as a `stmt`, a `path` as an expression, a pattern or a type, and everything as a `tt`.
- **Who does so**: `rustc` 1.101.0, asked for all 225 pairs of kinds on Jan 2 2027.
- **Approval**: vjeux, Jan 1 2027, 23:24 Paris, the words at the top of this page; for Rust its one compiler takes the place of the browsers (spec 002 FR1, spec 073 FR1).
- **Tests**: the 225 programs `pairs-<kind>-as-<kind>` of `rust/programs/macros`.

### A matcher can have `$crate`, and a repetition of nothing with a separator (macro.decl.syntax)

- **The reference**: in the production `MacroMatch` a `$` is followed by any name “except `crate`”, and a repetition has at least one `MacroMatch` in it.
- **Here** ([rust-repetitions-in-macros](docs/spec-issues/rust-repetitions-in-macros.md)): `macro_rules! m { ($crate:ident) => {}; }` is taken and binds nothing, for `$crate`, `:` and `ident` are three tokens, and `macro_rules! m { ($(),*) => {}; } m!(,,);` is taken. `$()*` without a separator is refused, as the text says.
- **Who does so**: `rustc` 1.101.0, asked on Jan 2 2027.
- **Approval**: vjeux, Jan 1 2027, 23:24 Paris, the words at the top of this page; for Rust its one compiler takes the place of the browsers (spec 002 FR1, spec 073 FR1).
- **Tests**: `gap-crate-use`, `gap-m-empty-plus`, `gap-c-e-star-comma` and the others with `gap-m-` and `gap-c-e-` of `rust/programs/macros`.

### U+200C and U+200D can be in a name (ident.zero-width-chars)

- **The reference**: “Zero width non-joiner (ZWNJ U+200C) and zero width joiner (ZWJ U+200D) characters are not allowed in identifiers.”
- **Here** ([rust-lexical-differences](docs/spec-issues/rust-lexical-differences.md)): they are taken in names, lifetimes and raw names as what they are in Unicode since 15.1, `XID_Continue`, and so not as the first character. `a\u{200D}b` and `ab` are two names.
- **Who does so**: `rustc` 1.101.0, asked on Jan 2 2027.
- **Approval**: vjeux, Jan 1 2027, 23:24 Paris, the words at the top of this page; for Rust its one compiler takes the place of the browsers (spec 002 FR1, spec 073 FR1).
- **Tests**: the programs `gap-zwj` and `gap-zwnj` of `rust/programs/lexical`.

### A name in a format string is not normalized (ident.normalization)

- **The reference**: “Identifiers are normalized using Normalization Form C (NFC)”, and “two identifiers are equal if their NFC forms are equal”.
- **Here** ([rust-lexical-differences](docs/spec-issues/rust-lexical-differences.md)): `format!("{e\u{301}}")` finds no variable `\u{E9}`, nor one that is written like it, since that one's name is normalized.
- **Who does so**: `rustc` 1.101.0, asked on Jan 2 2027.
- **Approval**: vjeux, Jan 1 2027, 23:24 Paris, the words at the top of this page; for Rust its one compiler takes the place of the browsers (spec 002 FR1, spec 073 FR1).
- **Tests**: the programs `gap-nfc` of `rust/programs/macros`.

### `no_implicit_prelude` takes macros of the standard library away in the 2015 edition, too (names.preludes.no_implicit_prelude.edition2018)

- **The reference**: “In the 2015 edition, the `no_implicit_prelude` attribute does not affect the `macro_use` prelude, and all macros exported from the standard library are still included in the `macro_use` prelude.”
- **Here** ([rust-macros-without-a-prelude](docs/spec-issues/rust-macros-without-a-prelude.md)): only what an `extern crate` of the program has imported stays, and the 19 macros that the same section names for every edition. `thread_local!`, `vec!` and `println!` are refused.
- **Who does so**: `rustc` 1.101.0, asked on Jan 2 2027.
- **Approval**: vjeux, Jan 1 2027, 23:24 Paris, the words at the top of this page; for Rust its one compiler takes the place of the browsers (spec 002 FR1, spec 073 FR1).
- **Tests**: the programs `gap-implicit` and `gap-c-p` of `rust/programs/names`.

### No `+` comes behind a type with one bound, and a closure's result can have several (expr.as.syntax, expr.closure.syntax)

- **The reference**: the type of a cast is a `TypeNoBounds`, so that `1 as dyn T + 1` is a sum, and so is the type behind the `->` of a closure, so that `dyn A + B` is none there.
- **Here** ([rust-plus-behind-one-bound](docs/spec-issues/rust-plus-behind-one-bound.md)): the first is refused, and the second is taken.
- **Who does so**: `rustc` 1.101.0, asked on Jan 2 2027.
- **Approval**: vjeux, Jan 1 2027, 23:24 Paris, the words at the top of this page; for Rust its one compiler takes the place of the browsers (spec 002 FR1, spec 073 FR1).
- **Tests**: the programs `plus-` of `rust/programs/cfg`.

### What nothing compiles may have forms that no production has (cfg.attr.effect, items.syntax)

- **The reference**: no production has `auto trait`, `trait A = B;`, `macro m() {}`, `default fn`, a type in an external block, `try { }`, a lifetime alone behind `dyn`, or `Self` in a `SimplePath`. So no program that has one can be read.
- **Here** ([rust-what-is-not-compiled](docs/spec-issues/rust-what-is-not-compiled.md)): they are read where a `cfg` is false and where a macro drops what it has matched, and break the production that lacks them where they are compiled.
- **Who does so**: `rustc` 1.101.0, asked on Jan 2 2027.
- **Approval**: vjeux, Jan 1 2027, 23:24 Paris, the words at the top of this page; for Rust its one compiler takes the place of the browsers (spec 002 FR1, spec 073 FR1).
- **Tests**: the programs `gap-` of `rust/programs/cfg`.
