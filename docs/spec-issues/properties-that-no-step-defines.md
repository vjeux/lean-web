# Some properties of an interface prototype object stand beside the steps that make it

**Clause**: Web IDL (Review Draft of September 2026) §3.7.3 Interface prototype object, §3.7.4 Named properties objects, §3.7.8 Stringifiers, §3.7.11 Maplike, §3.7.12 Setlike, §3.13 Namespace objects.

**What the text says.** Sentences say which properties there are: “The class string of an interface prototype object is the interface's qualified name.”, “If the interface has an exposed stringifier, then there must exist a property with the following characteristics”, “If an interface _A_ is declared with a maplike declaration, then there exists a number of additional properties on _A_'s interface prototype object.” The steps that create the object have none of them. The WebAssembly JavaScript Interface has another kind: “When the namespace object for the `WebAssembly` namespace is created, the following steps must be run”, and Web IDL has no place where they would be. WebAssembly's proposal for ECMAScript modules (`document/js-api/index.bs`, Modules) says the same of an interface: “the interface object for `Module` must have as its [[Prototype]] set to %AbstractModuleSource%”, and the interface prototype object that one's prototype object.

**The problem.** The steps say how the object is made, one property after the other, and a program sees their order in `Reflect.ownKeys`. Where these come in it is said nowhere.

**What engines do.** `Object.prototype.toString.call(Text.prototype)` is `[object Text]` in the three browsers, and `Reflect.ownKeys(Headers.prototype)` has %Symbol.toStringTag% behind all the names, since symbols come last.

**What the transcription does.** The last step defines them: the class string, then the stringifier, then what a maplike or a setlike declaration brings. For a namespace object and a named properties object, the class string. A namespace object first gets what another text says of it, from an algorithm `after creating WebAssembly`, behind the interfaces that belong to it, and an interface object what another text says of it, from `after creating Module`, when it has all of its properties (`spec-data/webidl/2026-09/corrections.txt`, `properties-that-no-step-defines`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The upstream issues have not been searched yet; that comes before anything is reported (spec 002 FR8).
