# A semicolon goes in front of `/=` after `a in b`

**Clause**: ES2026 §12.10.1, rules of automatic semicolon insertion, the first rule, beside the note of §12.

**What the text says.** A semicolon is inserted in front of a token that the grammar does not allow where it stands, when a line terminator is in front of it:

> When, as the source text is parsed from left to right, a token (called the _offending token_) is encountered that is not allowed by any production of the grammar, then a semicolon is automatically inserted before the offending token if one or more of the following conditions is true: The offending token is separated from the previous token by at least one |LineTerminator|. …

The note of §12 says that this never happens in front of a slash that divides:

> where the first non-whitespace, non-comment code point after a |LineTerminator| is U+002F (SOLIDUS) and the syntactic context allows division or division-assignment, no semicolon is inserted at the |LineTerminator|.

**The problem.** After `a in b` the grammar allows `/` and not `/=`, for only what stands on the left of an assignment can be in front of `/=`. The longest token there is `/=`, so it is an offending token, and the first rule inserts a semicolon. Behind the semicolon a regular expression can stand, and the same characters are read again as one. The note says that no semicolon is inserted there. It is the same after every expression that ends with an operand and is no target of an assignment: `a + b`, `a++`, `-a`, `a || b`.

**A program.**

```js
a in b
/=/
```

By the rule it is two statements, `a in b;` and the regular expression `/=/`. By the note it is `a in b /=/`, which is no program.

**What the semantics does.** What the note says: no semicolon is inserted at a line terminator in front of `/` where the grammar allows `/` or `/=` (`Divides` in `lean/EcmaParse/Syntax/Meaning.lean`), so the program is a syntax error.

**What engines do.** All three refuse it: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run, on this program and on 29 like it, and they answer all 30 as the semantics does now.

**Known elsewhere.** Nothing found in tc39/ecma262 on Jan 1 2027. Pull request [#1062](https://github.com/tc39/ecma262/pull/1062) collected interesting cases of semicolon insertion and has none with a slash. The draft of Dec 23 2026 has the same rule and the same note. test262 has no test of it: its only file with `/=` at the start of a line has a name in front of it.
