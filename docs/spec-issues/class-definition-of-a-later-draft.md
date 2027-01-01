# A class definition in the words of a later draft

**Clause**: Disallow Adding New Private Fields to Non-extensible Objects, of Oct 7 2026, `sec-runtime-semantics-classdefinitionevaluation`.

**What the text says.** ClassDefinitionEvaluation has one step more, in front of the private methods of the class itself: the class is extensible there, which is an assertion. The other steps are those of a later draft than ES2026. In it a PrivateElement has the fields [[Getter]] and [[Setter]].

**The problem.** Taken as it stands, the clause would replace that of ES2026 (§15.7.14), and nothing else there knows these two fields: in ES2026 they are [[Get]] and [[Set]] (§6.2.10).

**A program.**

```js
class A { static get #a() { return 1; } static set #a(value) {} static read() { return A.#a; } }
A.read();
```

**What engines do.** All three give 1.

**What the transcription does.** The steps of ES2026 stay, with the assertion behind step 29 (`corrections.txt` of `nonextensible-private`, `class-definition-of-a-later-draft`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** This is the age of the text, and no mistake.
