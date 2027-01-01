# Web

The web platform. `Gen/` has the algorithms of the standards, generated from their transcriptions; the rest is the host of a page, which they run on. Spec [020](../../specs/020-web-platform/spec.md), and its [plan](../../specs/020-web-platform/plan.md) with the list of host operations.

## Use it from Lean

**No page runs yet.** The web's standards are being written one by one, each whole before the next. The Infra Standard, which all others are written with, Web IDL, URL, Encoding, DOM and Fetch are on this page or in [Run](../Run/README.md). Fetch asks a host for the network, and Streams, HTML and others for what they define: a program that comes to one of these stops and names it. **No `fetch()` gets through yet**: the body of every answer is a `ReadableStream`, which nobody has written, and there is no network. `Request`, `Response` and `Headers` work in a page of `http://localhost/`, as far as they need no body ([FetchTest.lean](../Run/FetchTest.lean)).

**Run an algorithm of the Infra Standard.** `gives` runs the steps that the standard has for a definition, on values that are written as the standard writes them: `.s` is a string, `.bs` a byte sequence, `.xs` a list, `.e` a value such as failure.

```lean
import Web.InfraRun

open Web.InfraTest

-- forgiving-base64 encode the bytes of "foo", and decode what has a character of another alphabet
#eval same (gives n%"ForgivingBase64Encode" [.bs [0x66, 0x6F, 0x6F]]) (.s u%"Zm9v")
-- true
#eval same (gives n%"ForgivingBase64Decode" [.s u%"Zm-_"]) (.e n%"failure")
-- true

-- strictly split "a,b,,c" on U+002C (,)
#eval same (gives n%"StrictlySplit" [.s u%"a,b,,c", .n 0x2C]) (.xs [.s u%"a", .s u%"b", .s u%"", .s u%"c"])
-- true
```

An algorithm has the name of its definition: “strictly split” is `StrictlySplit`. Its steps are in `spec-data/infra/2026-07/`, in a notation that prints the standard's own sentences back:

```
$ grep -h -A 5 'operation StrictlySplit(' spec-data/infra/2026-07/strings.notation
  operation StrictlySplit(input, delimiter)
    let position = NewPosition(input)
    let tokens = « » of "strings"
    let token = CollectASequenceOfCodePoints(NoneOf(« delimiter »), input, position)
    #append(token, tokens)
    while IsPastTheEnd(position, input) is false
```

**Prove something about it.** Lean's kernel runs the same steps:

```lean
import Web.InfraRun

open Web.InfraTest

/-- Decoding ignores ASCII whitespace. -/
example : same (gives n%"ForgivingBase64Decode" [.s u%" Zm\n9v\t"]) (.bs [0x66, 0x6F, 0x6F]) = true := by decide +kernel
```

`InfraTest.lean` and `InfraListsTest.lean` have nearly three hundred of these.

**Read an IDL fragment**, by the grammar of the Web IDL Standard, and ask which of the standard's requirements it does not satisfy:

```lean
import Web.Idl.Attributes

open Ecma Web.Idl

/-- What a fragment does not satisfy, or that it is none. -/
def broken (fragment : String) : String := match definitions (fragment.toList.map Char.toNat) with
  | .ok all => toString ((Rules.broken all).map Name.toString)
  | .error _ => "no IDL fragment"

#eval broken "[Exposed=*] interface Point { constructor(optional double x = 0); readonly attribute double x; };"
-- "[]"
#eval broken "interface Point { undefined move(DOMString? to); undefined move(long to); };"
-- "[interfacesAreExposed]"
#eval broken "interface Point"
-- "no IDL fragment"
```

`Rules.criteria` has the seventy requirements by their names. Each is a definition with the standard's sentence above it (`Idl/Rules.lean`, `Idl/Collections.lean`, `Idl/Attributes.lean`).

**Ask what the web's texts declare**, with partial interfaces and mixins put together. `Web.Gen.Latest.declared` has the IDL of every text that is written, and `Idl/Constructs.lean` sorts the members of an interface as
Web IDL's steps want them; `every_member_is_there` says that none is lost.

```lean
import Web.Gen.Latest
import Web.Idl.Constructs

open Ecma Web.Idl

/-- The operations of an interface that are not static, by the texts that are here. -/
def operations (name : Text) : List String := match interfaceNamed Web.Gen.Latest.declared.flatten name with
  | some interface => (interface.of .regularOperation).map fun one => String.ofList (one.identifier.map Char.ofNat)
  | none => []

#eval operations t%"TextEncoder"
-- ["encode", "encodeInto"]
#eval operations t%"DOMPointReadOnly"
-- ["matrixTransform", "toJSON"]
```

**Run a script with these interfaces:** [Run](../Run/README.md) makes a realm of them. `Idl/Records.lean` gives Web IDL's steps the Records that they read, and `Idl/Bindings.lean` is what the text leaves to the host.

**Bring a domain into ASCII**, as URLs do. The operation is Unicode's (UTS #46), and the [sub-project `unicode`](../../subprojects/unicode/README.md) has it with all its flags and errors; here it is on Strings as the steps of the URL Standard have them, lists of code units:

```lean
import Web.Domains

open Web

/-- The host that a page gets for a domain in a URL, or why there is none. The flags are those of the URL Standard (§3.3) without its _beStrict_. -/
def host (domain : String) : String :=
  match Domains.toAscii { checkHyphens := false, useStd3AsciiRules := false, verifyDnsLength := false } (Domains.unitsOf (domain.toList.map Char.toNat)) with
  | some d => String.ofList (d.map Char.ofNat)
  | none => "no domain"

#eval host "EXAMPLE.Com"
-- "example.com"
#eval host "bücher.example"
-- "xn--bcher-kva.example"
#eval host "xn--0.example"
-- "no domain"
```

**Not there yet:**

- A page: the elements of HTML but for their parser, the network, the bodies of responses (they are streams), and every other object of the web but those of DOM, URL, Encoding, Geometry, Fetch and what is written of HTML and SVG.
- Of the Infra Standard, what makes a JavaScript object from a JSON text, or reads one: that runs once pages do.

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `lake build Web`. `cargo xtask coverage` says how much of each web standard is written.
