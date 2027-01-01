import Run.Interfaces

/-!
# Attributes that reflect content attributes

What scripts see of the attributes of an interface that reflect (HTML §2.3.3, §2.6): each test is a program and what it notes, which is what Chromium 159 and Firefox 162 give (Jan 1 2027), but where the test says
otherwise. The suite `idl` asks the compiled program for each test by its name (`held/<name>`), so there is no `#guard`.
-/

namespace Run.ReflectingTest

open Ecma Run.Interfaces

/-- What a program gives in a new window in which there are these functions: `of(element, attribute, content, values)` the attribute of the interface for each value of the content attribute, null for none, and
`set(element, attribute, content, values)` the content attribute after each value has been set, or the name of what is thrown. -/
def gives (R : Ready) (expression expected : String) : Bool :=
  let functions := "
    const of = (tag, prop, attr, ...values) => values.map((v) => { const e = document.createElement(tag); if (v !== null) e.setAttribute(attr, v); return JSON.stringify(e[prop]); }).join(' ');
    const set = (tag, prop, attr, ...values) => values.map((v) => { const e = document.createElement(tag); try { e[prop] = v; } catch (error) { return error.name; } return JSON.stringify(e.getAttribute(attr)); }).join(' ');"
  match Live.new R "Window" with
  | .error _ => false
  | .ok r => match r.run R functions with
    | .error _ => false
    | .ok (_, _, r) => match r.run R expression with
      | .ok (_, .str s, _) => Host.Test.textOf s == expected
      | _ => false

/-- spec 020 FR1 (HTML §2.3.3, §2.6.1): a string that is limited to only known values gives the canonical keyword of the state: without the attribute its missing value default, for an unknown value the invalid value default, for the
empty string the empty value default, and the empty string where a state has no keyword. Without that limit it gives the value as it is. -/
def strings_reflect (R : Ready) : Bool :=
  gives R "[of('th', 'scope', 'scope', null, 'zzz', 'ROW'), of('track', 'kind', 'kind', null, '', 'zzz'), of('form', 'method', 'method', null, 'x', 'POST'), of('input', 'formMethod', 'formmethod', null, 'x')].join('; ')"
    "\"\" \"\" \"row\"; \"subtitles\" \"metadata\" \"metadata\"; \"get\" \"get\" \"post\"; \"\" \"get\"" &&
  gives R "[of('link', 'as', 'as', null, 'zzz', 'IMAGE'), of('div', 'enterKeyHint', 'enterkeyhint', null, 'zzz', 'Go'), of('form', 'encoding', 'enctype', 'text/plain'), of('area', 'shape', 'shape', null, 'circ')].join('; ')"
    "\"\" \"\" \"image\"; \"\" \"\" \"go\"; \"text/plain\"; \"\" \"circ\"" &&
  gives R "[set('form', 'method', 'method', 'zzz'), set('area', 'shape', 'shape', 'zzz')].join('; ')" "\"zzz\"; \"zzz\""

/-- spec 020 FR1 (HTML §2.6.1): `DOMString?` gives null for a state without a keyword, and null takes the content attribute away. -/
def nullable_strings_reflect (R : Ready) : Bool :=
  gives R "[of('link', 'crossOrigin', 'crossorigin', null, '', 'zzz', 'use-credentials'), of('div', 'popover', 'popover', null, '', 'zzz', 'HINT')].join('; ')"
    "null \"anonymous\" \"anonymous\" \"use-credentials\"; null \"auto\" \"manual\" \"hint\"" &&
  gives R "const e = document.createElement('div'); e.popover = 'auto'; const had = e.getAttribute('popover'); e.popover = null; [had, e.hasAttribute('popover'), set('link', 'crossOrigin', 'crossorigin', undefined, 'zzz')].join('; ')"
    "auto; false; null \"zzz\""

/-- spec 020 FR1 (HTML §2.6.1): a boolean is there or not, whatever it says, and a token list is the list of its content attribute, one and the same each time. -/
def booleans_and_token_lists_reflect (R : Ready) : Bool :=
  gives R "[of('input', 'disabled', 'disabled', null, '', 'false'), set('input', 'disabled', 'disabled', true, false, 0, 'x')].join('; ')" "false true true; \"\" null null \"\"" &&
  gives R "const o = document.createElement('output'), list = o.htmlFor; list.add('x', 'y'); o.setAttribute('for', o.getAttribute('for') + ' z'); [o.getAttribute('for'), list.length, o.htmlFor === list].join('; ')" "x y z; 3; true"

/-- spec 020 FR1, FR2 (HTML §2.6.1, §2.6.2): what a number gives without the attribute, for text that is no number, and outside of its range, by `[ReflectNonNegative]`, `[ReflectPositiveWithFallback]`, `[ReflectRange]` and
`[ReflectDefault]`; and which values are refused or replaced when they are set. -/
def numbers_reflect (R : Ready) : Bool :=
  gives R "[of('textarea', 'maxLength', 'maxlength', null, '0', '-5', 'x'), of('textarea', 'cols', 'cols', null, '0', '5', '2147483648'), of('td', 'colSpan', 'colspan', null, '0', '5', '1001'), of('td', 'rowSpan', 'rowspan', null, '0', '65535')].join('; ')"
    "-1 0 -1 -1; 20 20 5 20; 1 1 5 1000; 1 0 65534" &&
  gives R "[of('input', 'size', 'size', null, '0', '5'), of('marquee', 'hspace', 'hspace', null, '4'), of('li', 'value', 'value', null, '-5', ' 7x', '2147483648'), of('canvas', 'width', 'width', null, '0', '-5', '5px')].join('; ')"
    "20 20 5; 0 4; 0 -5 7 0; 300 0 300 5" &&
  gives R "[set('textarea', 'cols', 'cols', 0, 5, 4294967295), set('textarea', 'maxLength', 'maxlength', 0, -1, 2147483648), set('input', 'size', 'size', 0, 7, 4000000000), set('td', 'colSpan', 'colspan', 0, 1001, 4294967295)].join('; ')"
    "\"20\" \"5\" \"20\"; \"0\" IndexSizeError IndexSizeError; IndexSizeError \"7\" \"20\"; \"0\" \"1001\" \"1\"" &&
  gives R "[set('li', 'value', 'value', -5, 1.5), set('canvas', 'width', 'width', 7, 2147483648, 1.9), set('marquee', 'scrollAmount', 'scrollamount', 0, 4294967295)].join('; ')" "\"-5\" \"1\"; \"7\" \"300\" \"1\"; \"0\" \"6\""

/-- spec 020 FR1 (HTML §2.3.4.3, §2.6.1): a `double` is what the rules for parsing floating-point number values make of the text, and no number beyond the largest; `[ReflectPositive]` ignores what isn't positive. -/
def doubles_reflect (R : Ready) : Bool :=
  gives R "[of('progress', 'max', 'max', null, '0', '-1', '3', '1e3', '.5', '1e999', '+2', '1e', '1.5e-2x', ' 0.1', '.', 'e1'), of('meter', 'value', 'value')].join('; ')" "1 1 1 3 1000 0.5 1 2 1 0.015 0.1 1 1; " &&
  gives R "set('progress', 'max', 'max', 0, -1, 2.5, 1e21, 1e-7)" "null null \"2.5\" \"1e+21\" \"1e-7\""

/-- spec 020 FR1, FR2 (HTML §2.6.1, §2.6.2): a `USVString` is a scalar value string when it is set, and as a URL the address in the document. Both browsers give back the lone surrogate of a content attribute, and the steps
convert it to a scalar value string (docs/disagreements.md, `webidl/surrogate-of-a-reflected-string`). -/
def scalar_value_strings_reflect (R : Ready) : Bool :=
  gives R "[of('a', 'ping', 'ping', null, 'x y'), set('a', 'ping', 'ping', 'a\\uD800b'), of('script', 'src', 'src', null), of('embed', 'src', 'src', null, 'http://a/b c', 'http://[')].join('; ')"
    "\"\" \"x y\"; \"a�b\"; \"\"; \"\" \"http://a/b%20c\" \"http://[\""

/-- spec 020 FR1 (HTML §2.6.1): an element that is set is there while it is below an ancestor of the one that refers to it, whatever its ID is, and the content attribute is empty then. Otherwise the content attribute names the first
element with that ID which implements the interface. A change of the content attribute takes the element away. -/
def elements_reflect (R : Ready) : Bool := gives R "
  const d = document.implementation.createHTMLDocument(''), b = d.createElement('button'), p = d.createElement('div'), q = d.createElement('div'), other = d.createElement('div');
  p.id = 'p'; d.body.append(b, p, q);
  const notes = [b.popoverTargetElement];
  b.setAttribute('popovertarget', 'p'); notes.push(b.popoverTargetElement === p);
  b.popoverTargetElement = q; notes.push(b.popoverTargetElement === q, b.getAttribute('popovertarget') === '');
  b.popoverTargetElement = other; notes.push(b.popoverTargetElement); d.body.append(other); notes.push(b.popoverTargetElement === other);
  b.setAttribute('popovertarget', 'p'); notes.push(b.popoverTargetElement === p);
  b.popoverTargetElement = null; notes.push(b.hasAttribute('popovertarget'), b.popoverTargetElement);
  notes.map(String).join(' ')" "null true true true null true true false null"

def all : List (String × (Ready → Bool)) := [
  ("strings_reflect", strings_reflect), ("nullable_strings_reflect", nullable_strings_reflect), ("booleans_and_token_lists_reflect", booleans_and_token_lists_reflect), ("numbers_reflect", numbers_reflect),
  ("doubles_reflect", doubles_reflect), ("scalar_value_strings_reflect", scalar_value_strings_reflect), ("elements_reflect", elements_reflect)]

end Run.ReflectingTest
