// Custom properties and `var()` (CSS Variables 1). A case shows three custom properties and `padding-left` of three elements, one in the other, each in brackets, and `none` for an empty text.
const nested = `<div id=a t><p id=b t><i id=c t></i></p></div>`;
const ask = (name, css, properties = ["--x", "--y", "--z", "padding-left"]) => test(name, () => computed(css, nested, properties).map((all) => all.map((v) => v === "" ? "none" : `[${v}]`).join(" ")).join(" / "));

ask("a value", "#a { --x: 1px; padding-left: var(--x) }");
ask("inherited", "#a { --x: 2px } #c { padding-left: var(--x) }");
ask("with spaces", "#a { --x:   a   b  /* c */ d  ; }");
ask("empty", "#a { --x:; --y: ; --z: var(--x) }");
ask("a fallback", "#a { padding-left: var(--q, 3px); --y: var(--q, a b); --z: var(--q,) }");
ask("a fallback with a var", "#a { --x: 4px; padding-left: var(--q, var(--x)); --y: var(--q, var(--r, c)) }");
ask("a fallback with commas", "#a { --y: var(--q, a, b, c) }");
ask("a fallback that isn't used and is wrong", "#a { --x: 5px; padding-left: var(--x, !) } #b { padding-left: 6px; padding-left: var(--x, ]) }");
ask("without a fallback", "#a { padding-left: 7px } #a { padding-left: var(--q) } #b { --y: var(--q) }");
ask("an inherited property", "#a { list-style-type: square } #b { list-style-type: var(--q) }", ["list-style-type"]);
ask("a wrong value", "#a { --x: red } #a { padding-left: 8px } #a { padding-left: var(--x) }");
ask("a wide keyword", "#a { --x: inherit; --y: 1 } #b { --x: 2; --y: inherit; --z: initial } #c { --x: unset; --y: revert }");
ask("a wide keyword by a var", "#a { padding-left: 9px } #b { --x: var(--q, inherit); padding-left: var(--q, inherit) }");
ask("a wide keyword in a value", "#a { --x: a initial; --y: initial }");
ask("initial on a custom property", "#a { --x: 1 } #b { --x: initial; --y: var(--x, b) }");
ask("a cycle", "#a { --x: var(--y); --y: var(--x); --z: 1 } #b { --x: var(--z) }");
ask("a cycle of one", "#a { --x: var(--x); --y: var(--x, c) }");
ask("a cycle of one with a fallback", "#a { --x: var(--x, 1); --y: var(--x, c) }");
ask("a cycle in a fallback", "#a { --x: var(--z, var(--y)); --y: var(--x); --z: 1 }");
ask("what reads a cycle", "#a { --x: var(--y); --y: var(--x) } #a { --z: var(--x, d) }");
ask("a cycle and an inherited value", "#a { --x: 1; --y: 2 } #b { --x: var(--y); --y: var(--x) }");
ask("names with other letters", "#a { --x: 1; --X: 2 }", ["--x", "--X", "--Y"]);
ask("names with escapes", "#a { --\\78: 1 }");
ask("the name --", "#a { --: 1; --x: var(--) }", ["--", "--x"]);
ask("important", "#a { --x: 1 ! important; --x: 2; --y: 3 !important }");
ask("a bang inside", "#a { --x: 1; --x: a ! b; --y: 1; --y: (a ! b) }");
ask("semicolons and brackets", "#a { --x: (a; b); --y: [a }; --z: 1 } #b { --z: {a; b} }");
ask("a bad string", "#a { --x: 1; --x: 'a\n; --y: 2 }");
ask("a bad url", "#a { --x: 1; --x: url(a b); --y: 2 }");
ask("a wrong var", "#a { --x: 1; --x: var(); --y: 1; --y: var(x); --z: 1; --z: var(--a b) }");
ask("a wrong var in another property", "#a { padding-left: 10px; padding-left: var(x) } #b { padding-left: 11px; padding-left: var() } #c { padding-left: 12px; padding-left: var(--x y) }");
ask("a var in a function", "#a { --x: 13px; padding-left: calc(var(--x) + 1px) }");
ask("two vars", "#a { --x: 1; --y: 2; --z: var(--x) var(--y)var(--x) }");
ask("tokens that would join", "#a { --x: 1; padding-left: var(--x)px; --y: var(--x)px; --z: a var(--x)b }");
ask("numbers as they are written", "#a { --x: 1.50e1PX; --y: +.5; --z: #ABC }");
ask("strings as they are written", "#a { --x: 'a\\62'; --y: \"a\"; --z: a\\62 c }");
ask("letters as they are written", "#a { --x: INHERIT; --y: FOO Bar; --z: URL(a) }");
ask("a comment", "#a { --x: a/* */b; --y: /* */; --z: /**/1/**/ }");
ask("an unclosed one", "#a { --x: (a [b {c");
ask("an unclosed string", "#a { --x: 'a");
ask("VAR", "#a { --x: 21px; padding-left: VAR(--x); --y: Var( --x ) }");
ask("whitespace in var", "#a { --x:  a  ; --y: b var( --x  ,  c  ) d; --z: b var(--q,  c  ) d }");
ask("a var in a name", "#a { --x: y; --y: 1; --z: var(--var(--x)) }");
ask("revert-layer", "@layer a { #a { --x: 1 } } @layer b { #a { --x: revert-layer } }");
ask("many", "#a { --a: x x x x x x x x; --b: var(--a) var(--a) var(--a) var(--a); --x: var(--b) var(--b) }");
ask("a url with a var", "#a { --x: a; --y: url(var(--x)); --z: url('a') }");
ask("em", "#a { font-size: 10px; --x: 2em; padding-left: var(--x) } #b { font-size: 20px; padding-left: var(--x) }");
ask("cdo", "#a { --x: a <!-- b --> c; --y: @a b; --z: %&^ }");

// What is valid in a fallback, whether it is used or not.
for (const f of ["!", "]", ")", ";", "a;b", "a!b", "(a!b)", "{a}", "a{b}", "", ",", "a,b", "'", "url(a b)", "a]b", "!important", "<!--", "@a", "#", "var()", "var(x)", "var(--q"])
  ask(`“${f}” as a fallback`, `#a { --z: 1; padding-left: 2px; padding-left: var(--w, ${f}); --x: 0; --x: var(--z, ${f}); --y: 0; --y: var(--q, ${f}) }`);
ask("names of few letters", "#a { ---: 1; --0: 2; --a-: 3; ----: 4; --\\-: 5; --é: 6 }", ["---", "--0", "--a-", "----", "--é"]);

// Cycles: six properties that refer to each other by chance, also in fallbacks.
ask("a cycle in a fallback that isn't used", "#a { --x: var(--z, var(--y)); --y: var(--x); --z: 1 }");
ask("a cycle in a fallback that is used", "#a { --x: var(--q, var(--y)); --y: var(--x); --z: 1 }");
ask("itself in a fallback that isn't used", "#a { --x: var(--z, var(--x)); --z: 1 }");
ask("itself in a fallback that is used", "#a { --x: var(--q, var(--x)) }");
ask("a fallback beside a cycle", "#a { --x: var(--y, 1); --y: var(--x, 2); --z: var(--x, 3) }");
let seed = 20270104;
const below = (n) => {
  seed = (Math.imul(seed, 1103515245) + 12345) & 0x7fffffff;
  return (seed >> 8) % n;
};
const names = ["--a", "--b", "--c", "--d", "--e", "--f"];
const reference = (deep) => {
  const name = below(12) === 0 ? "--none" : names[below(6)];
  const kind = below(5);
  if (kind < 2) return `var(${name})`;
  if (kind < 3 || deep > 1) return `var(${name}, x)`;
  return `var(${name}, ${reference(deep + 1)})`;
};
const value = () => {
  const kind = below(7);
  if (kind === 0) return "v";
  return kind < 5 ? reference(0) : `${reference(0)} ${reference(0)}`;
};
for (let i = 0; i < 200; i++) {
  const css = names.map((name) => `${name}: ${value()}`).join("; ");
  test(css, () => computed(`#a { ${css} }`, "<div id=a t></div>", names)[0].map((v) => v || "none").join(", "));
}
