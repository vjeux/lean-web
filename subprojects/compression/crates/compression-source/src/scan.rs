//! The functions and the tables of a source file in C, C++ or Rust, each with its name and its text, by its braces alone: enough to say what stands at a line that a compiler names.

use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Language {
    /// C++ too.
    C,
    Rust,
}

impl Language {
    pub fn of(file: &str) -> Language {
        if file.ends_with(".rs") { Language::Rust } else { Language::C }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Is {
    Function,
    /// A constant or a variable with its value.
    Table,
    /// What the preprocessor of C puts for a name: something with parameters, or a value.
    MacroWithParameters,
    Macro,
}

/// A function or a table, by its lines from 1.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Item {
    /// With the names around it, `State::new`, and a number behind the second one of a name.
    pub name: String,
    pub is: Is,
    pub first: usize,
    pub last: usize,
    /// Its lines without comments.
    pub text: String,
}

/// What stands where a directive of C's preprocessor is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Directive {
    If,
    Else,
    End,
}

/// A source without comments, and once more without what is in strings and without directives: both with every byte in its place.
struct Clean {
    code: Vec<u8>,
    mask: Vec<u8>,
    directives: BTreeMap<usize, Directive>,
}

fn blank(bytes: &mut [u8], from: usize, to: usize) {
    bytes[from..to].iter_mut().filter(|b| **b != b'\n').for_each(|b| *b = b' ');
}

/// Where the string or the character that begins at `i` ends, if one does.
fn quoted(text: &[u8], i: usize, language: Language) -> Option<usize> {
    let end = |open: usize, mark: u8| {
        let mut at = open + 1;
        while at < text.len() && text[at] != mark {
            at += if text[at] == b'\\' { 2 } else { 1 };
        }
        (at + 1).min(text.len())
    };
    let is_in_a_name = i > 0 && (text[i - 1].is_ascii_alphanumeric() || text[i - 1] == b'_');
    match text[i] {
        b'"' => Some(end(i, b'"')),
        b'\'' if language == Language::C => (!is_in_a_name).then(|| end(i, b'\'')),
        // A lifetime has no second mark.
        b'\'' if text.get(i + 1) == Some(&b'\\') => Some(end(i, b'\'')),
        b'\'' => {
            let next = text[i + 1..].iter().skip(1).position(|b| *b & 0xc0 != 0x80)? + 1;
            (text.get(i + 1 + next) == Some(&b'\'')).then_some(i + next + 2)
        }
        b'r' if language == Language::Rust && !is_in_a_name => {
            let marks = text[i + 1..].iter().take_while(|b| **b == b'#').count();
            if text.get(i + 1 + marks) != Some(&b'"') {
                return None;
            }
            let close = [&b"\""[..], &vec![b'#'; marks]].concat();
            let from = i + 2 + marks;
            let at = text[from..].windows(close.len()).position(|own| own == close);
            Some(at.map_or(text.len(), |at| from + at + close.len()))
        }
        _ => None,
    }
}

fn clean(text: &str, language: Language) -> Clean {
    let bytes = text.as_bytes();
    let (mut code, mut mask) = (bytes.to_vec(), bytes.to_vec());
    let mut directives = BTreeMap::new();
    let mut i = 0;
    // Whether nothing but white space stands before this place in its line.
    let mut is_first = true;
    while i < bytes.len() {
        let rest = &bytes[i..];
        let mut to = i + 1;
        if rest.starts_with(b"//") {
            to = i + rest.iter().position(|b| *b == b'\n').unwrap_or(rest.len());
            blank(&mut code, i, to);
            blank(&mut mask, i, to);
        } else if rest.starts_with(b"/*") {
            let (mut depth, mut at) = (1, 2);
            while depth > 0 && at < rest.len() {
                if rest[at..].starts_with(b"*/") {
                    depth -= 1;
                    at += 2;
                } else if language == Language::Rust && rest[at..].starts_with(b"/*") {
                    depth += 1;
                    at += 2;
                } else {
                    at += 1;
                }
            }
            to = i + at.min(rest.len());
            blank(&mut code, i, to);
            blank(&mut mask, i, to);
        } else if language == Language::C && is_first && rest[0] == b'#' {
            // A directive, with the lines that it goes on in. A comment that begins in it can end in another line.
            let mut at = 0;
            while at < rest.len() && rest[at] != b'\n' {
                at += if rest[at] == b'\\' { 2 } else { 1 };
                if rest[at.min(rest.len())..].starts_with(b"/*") {
                    break;
                }
            }
            to = i + at.min(rest.len());
            let word = String::from_utf8_lossy(&bytes[i + 1..to]);
            let kind = match word.trim_start().split(|c: char| !c.is_ascii_alphabetic()).next() {
                Some("if" | "ifdef" | "ifndef") => Some(Directive::If),
                Some("else" | "elif") => Some(Directive::Else),
                Some("endif") => Some(Directive::End),
                _ => None,
            };
            if let Some(kind) = kind {
                directives.insert(i, kind);
            }
            blank(&mut mask, i, to);
        } else if let Some(end) = quoted(bytes, i, language) {
            to = end;
            blank(&mut mask, i, to);
        }
        is_first = match bytes[i] {
            b'\n' => true,
            b if b.is_ascii_whitespace() => is_first,
            _ => false,
        };
        i = to;
    }
    Clean { code, mask, directives }
}

/// The words of a head at the outside of all its parentheses, each with whether a group follows it, and what is in that.
struct Head<'a> {
    text: &'a str,
}

fn is_of_a_name(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// What each class of a file in C++ is made from, `class A final : public B`.
pub fn bases(text: &str) -> BTreeMap<String, Vec<String>> {
    let mut out = BTreeMap::new();
    for (_, behind) in words(text).into_iter().filter(|(word, _)| *word == "class") {
        let head = &behind[..behind.find(['{', ';', '(']).unwrap_or(0)];
        let Some((own, of)) = head.split_once(':') else { continue };
        let is_how = |word: &str| ["public", "protected", "private", "virtual"].contains(&word);
        let of = words(of).into_iter().map(|(word, _)| word).filter(|word| !is_how(word));
        if let Some((name, _)) = words(own).first() {
            out.insert(name.to_string(), of.map(str::to_string).collect());
        }
    }
    out
}

/// The words of a text that are names, but not what stands in strings, each with what stands behind it.
pub fn words(text: &str) -> Vec<(&str, &str)> {
    let (mut found, mut i) = (Vec::new(), 0);
    while let Some(c) = text[i..].chars().next() {
        if c == '"' {
            i = quoted(text.as_bytes(), i, Language::C).unwrap_or(text.len());
            // A string can end in the middle of what this takes for a character.
            while !text.is_char_boundary(i) {
                i += 1;
            }
            continue;
        }
        let to = text[i..].find(|c| !is_of_a_name(c)).map_or(text.len(), |at| i + at);
        if to > i && !c.is_ascii_digit() {
            found.push((&text[i..to], &text[to..]));
        }
        i = to.max(i + c.len_utf8());
    }
    found
}

impl<'a> Head<'a> {
    /// Whether one of its words outside of all parentheses is this one.
    fn has(&self, word: &str) -> bool {
        self.words().iter().any(|(own, _)| *own == word)
    }

    /// The words outside of parentheses, brackets and angles, each with the place behind it.
    fn words(&self) -> Vec<(&'a str, usize)> {
        let (mut found, mut depth, mut from) = (Vec::new(), 0usize, None);
        for (i, c) in self.text.char_indices().chain([(self.text.len(), ' ')]) {
            if is_of_a_name(c) || (matches!(c, ':' | '~') && self.is_a_path(i)) {
                if depth == 0 && from.is_none() {
                    from = Some(i);
                }
                continue;
            }
            if let Some(from) = from.take() {
                found.push((&self.text[from..i], i));
            }
            match c {
                '(' | '[' => depth += 1,
                ')' | ']' => depth = depth.saturating_sub(1),
                _ => {}
            }
        }
        found
    }

    /// Whether a colon is one of two, or a `~` stands before a name.
    fn is_a_path(&self, i: usize) -> bool {
        let bytes = self.text.as_bytes();
        match bytes[i] {
            b'~' => true,
            _ => bytes.get(i + 1) == Some(&b':') || i > 0 && bytes[i - 1] == b':',
        }
    }

    /// Where a `=` stands outside of parentheses.
    fn equals(&self) -> Option<usize> {
        let mut depth = 0i32;
        for (i, b) in self.text.bytes().enumerate() {
            match b {
                b'(' | b'[' => depth += 1,
                b')' | b']' => depth -= 1,
                b'=' if depth == 0 && !self.text[i..].starts_with("=>") => return Some(i),
                _ => {}
            }
        }
        None
    }

    /// What is in the group that begins at this place or behind white space, and the place behind it.
    fn group(&self, at: usize) -> Option<(&'a str, usize)> {
        let at = at + (self.text[at..].len() - self.text[at..].trim_start().len());
        self.text[at..].strip_prefix('(')?;
        let mut depth = 0;
        for (i, b) in self.text.bytes().enumerate().skip(at) {
            match b {
                b'(' => depth += 1,
                b')' => depth -= 1,
                _ => {}
            }
            if depth == 0 {
                return Some((&self.text[at + 1..i], i + 1));
            }
        }
        None
    }

    /// The name of a function of C or C++: the word before its parameters. A name can be made by a macro, `FN(Store)(…)`, and what other macros and attributes are before it has names in capitals.
    fn function_of_c(&self) -> Option<String> {
        let mut in_capitals = None;
        for (word, behind) in self.words() {
            let Some((inside, next)) = self.group(behind) else { continue };
            if word == "operator" {
                return Some("operator()".to_string());
            }
            if self.group(next).is_some() && !word.starts_with("__") {
                let is_call = word.ends_with("operator");
                return Some(if is_call { format!("{word}()") } else { inside.trim().to_string() });
            }
            let is_a_macro = word.chars().all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_');
            if word.starts_with("__") {
                continue;
            }
            if !is_a_macro {
                return Some(word.to_string());
            }
            in_capitals = Some(word.to_string());
        }
        // One function has such a name itself.
        in_capitals
    }

    /// The name of a variable, before its `[` or its `=`.
    fn variable(&self) -> Option<String> {
        let to = self.equals()?;
        let own = Head { text: &self.text[..to] };
        own.words().last().map(|(word, _)| word.trim_start_matches(':').to_string())
    }

    fn behind(&self, word: &str) -> Option<&'a str> {
        let (_, at) = self.words().into_iter().find(|(own, _)| *own == word)?;
        Some(self.text[at..].trim_start())
    }
}

/// A name without what stands in angles behind it.
fn plain(name: &str) -> String {
    let own = name.trim_start_matches(['&', '*', ' ']);
    let to = own.find(|c: char| !(is_of_a_name(c) || c == ':')).unwrap_or(own.len());
    own[..to].trim_end_matches(':').to_string()
}

/// What a head opens or says.
enum Opens {
    Item(String, Is),
    /// What stands in it has this name before its own, if there is one.
    Around(Option<String>),
    Nothing,
}

/// `is_member` says that it stands in a class or a structure.
fn opens(head: &str, language: Language, is_block: bool, is_member: bool) -> Opens {
    // An attribute of Rust says nothing here.
    let mut own = head.trim();
    while let Some(rest) = own.strip_prefix('#') {
        let Some(from) = rest.find('[') else { break };
        let mut depth = 0;
        let end = rest.bytes().enumerate().skip(from).find(|(_, b)| {
            depth += i32::from(*b == b'[') - i32::from(*b == b']');
            depth == 0
        });
        let Some((end, _)) = end else { break };
        own = rest[end + 1..].trim_start();
    }
    let head = Head { text: own };
    if language == Language::Rust {
        if head.has("fn") {
            let name = head.behind("fn").map(plain).unwrap_or_default();
            return if is_block { Opens::Item(name, Is::Function) } else { Opens::Nothing };
        }
        for word in ["const", "static"] {
            if head.has(word) && head.equals().is_some() {
                let rest = head.behind(word).unwrap_or_default();
                return Opens::Item(plain(rest.strip_prefix("mut ").unwrap_or(rest)), Is::Table);
            }
        }
        if !is_block {
            return Opens::Nothing;
        }
        if head.has("impl") {
            let rest = head.behind("impl").unwrap_or_default();
            let mut depth = 0i32;
            // What it is for stands behind its own angles, and behind `for` where it has a trait.
            let from = rest.char_indices().find(|(_, c)| {
                depth += i32::from(*c == '<') - i32::from(*c == '>');
                depth == 0
            });
            let rest = if rest.starts_with('<') { &rest[from.map_or(0, |(i, _)| i + 1)..] } else { rest };
            let of = rest.find(" for ").map_or(rest, |at| &rest[at + 5..]);
            return Opens::Around(Some(plain(of)));
        }
        for word in ["mod", "trait"] {
            if head.has(word) {
                return Opens::Around(head.behind(word).map(plain));
            }
        }
        return Opens::Nothing;
    }
    if let Some(to) = head.equals() {
        // `= default` and `= 0` stand behind the parameters of a function.
        let is_table = !own[..to].trim_end().ends_with(')');
        // What a member that is no constant has at first is for the functions of its class.
        let is_constant = !is_member || head.has("const") || head.has("constexpr");
        let name = head.variable().filter(|_| is_table && is_constant);
        return name.map_or(Opens::Nothing, |name| Opens::Item(name, Is::Table));
    }
    if !is_block {
        return Opens::Nothing;
    }
    if head.has("namespace") || head.has("extern") && !own.contains('(') {
        return Opens::Around(None);
    }
    let has = |words: &[&str]| words.iter().any(|word| head.has(word));
    if has(&["class", "struct"]) && !has(&["typedef", "enum"]) && !own.contains('(') {
        let word = if head.has("class") { "class" } else { "struct" };
        return Opens::Around(head.behind(word).map(plain));
    }
    if has(&["struct", "union", "enum", "typedef"]) && !own.contains('(') {
        return Opens::Nothing;
    }
    head.function_of_c().map_or(Opens::Nothing, |name| Opens::Item(name, Is::Function))
}

/// Where the block or the group that begins at `from` ends, behind its last mark.
fn end_of(clean: &Clean, from: usize) -> usize {
    let close = match clean.mask[from] {
        b'{' => b'}',
        b'(' => b')',
        _ => b']',
    };
    let mut depth = 0i32;
    let mut before = Vec::new();
    for (i, b) in clean.mask.iter().enumerate().skip(from) {
        match clean.directives.get(&i) {
            Some(Directive::If) => before.push(depth),
            // What stands in the other branch goes on from the same place; where the block has begun in the first one, the other begins it again.
            Some(Directive::Else) => depth = before.last().copied().unwrap_or(0),
            Some(Directive::End) => drop(before.pop()),
            None => {}
        }
        match b {
            b'{' | b'(' | b'[' => depth += 1,
            b'}' | b')' | b']' => depth -= 1,
            _ => {}
        }
        if depth <= 0 && *b == close {
            return i + 1;
        }
    }
    clean.mask.len()
}

/// The macro of Brotli's headers around the body of a function, which is nothing where a header is only to declare it.
const BODY: &str = " CODE";
const BODY_IN: &str = " CODE(";

/// The functions and tables of a file, in their order.
pub fn items(text: &str, language: Language) -> Vec<Item> {
    let clean = clean(text, language);
    let starts: Vec<usize> = [0].into_iter().chain(text.match_indices('\n').map(|(i, _)| i + 1)).collect();
    let line = |at: usize| starts.partition_point(|start| *start <= at);
    let mut out: Vec<Item> = Vec::new();
    let mut around: Vec<Option<String>> = Vec::new();
    let (mut from, mut i) = (0, 0);
    while i < clean.mask.len() {
        if matches!(clean.directives.get(&i), Some(Directive::Else)) {
            from = i;
        }
        match clean.mask[i] {
            b'(' | b'[' => {
                // The body of a function can stand in a macro that gives what it gets, `void FN(Store)(int a) CODE({ … })`.
                let is_a_body = clean.mask[from..i].ends_with(BODY.as_bytes()) && clean.mask[i + 1] == b'{';
                i = if is_a_body { i + 1 } else { end_of(&clean, i) };
                continue;
            }
            b')' => from = i + 1,
            b'}' => {
                around.pop();
                from = i + 1;
            }
            mark @ (b'{' | b';') => {
                let head = String::from_utf8_lossy(&clean.mask[from..i]).into_owned();
                let head = head.strip_suffix(BODY_IN).map_or(head.clone(), str::to_string);
                let is_member = language == Language::C && matches!(around.last(), Some(Some(_)));
                match opens(&head, language, mark == b'{', is_member) {
                    Opens::Around(name) => {
                        // Tests are compiled for nobody.
                        if head.contains("cfg(test)") {
                            i = end_of(&clean, i);
                            from = i;
                            continue;
                        }
                        around.push(name);
                    }
                    Opens::Item(name, is) => {
                        let start = from + head.len() - head.trim_start().len();
                        let mut to = if mark == b'{' { end_of(&clean, i) } else { i + 1 };
                        // The value of a table goes on up to its semicolon.
                        while is == Is::Table
                            && mark == b'{'
                            && to < clean.mask.len()
                            && clean.mask[to - 1] != b';'
                        {
                            to = if matches!(clean.mask[to], b'{' | b'(' | b'[') {
                                end_of(&clean, to)
                            } else {
                                to + 1
                            };
                        }
                        let path: Vec<&str> =
                            around.iter().flatten().map(String::as_str).chain([name.as_str()]).collect();
                        let own = String::from_utf8_lossy(&clean.code[start..to]);
                        let lines: Vec<&str> =
                            own.lines().map(str::trim_end).filter(|line| !line.trim().is_empty()).collect();
                        out.push(Item {
                            name: path.join("::"),
                            is,
                            first: line(start),
                            last: line(to - 1),
                            text: lines.join("\n"),
                        });
                        i = to;
                        from = to;
                        continue;
                    }
                    Opens::Nothing if mark == b'{' => {
                        i = end_of(&clean, i);
                        from = i;
                        continue;
                    }
                    Opens::Nothing => {}
                }
                from = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    let mut times: BTreeMap<String, usize> = BTreeMap::new();
    for item in &mut out {
        let count = times.entry(item.name.clone()).or_default();
        *count += 1;
        if *count > 1 {
            item.name = format!("{} ({count})", item.name);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn names(text: &str, language: Language) -> Vec<(String, Is, usize, usize)> {
        items(text, language).into_iter().map(|own| (own.name, own.is, own.first, own.last)).collect()
    }

    /// spec 004 FR25, spec 062 FR17: the functions and tables of C are found with their lines, whatever stands in comments, strings and directives, and where a macro makes a name.
    #[test]
    fn functions_of_c_are_found() {
        let text = "\
/* int not(void) { */
#define X(a) \\
  { a }
#ifdef ONE
local int f(int a) {
#else
local int f(int a, char *b) {
#endif
  if (a == '{') return b[0]; // }
  return 1;
}
local const config table[2] = {
  {4, f}, /* } */
  {5, f}};
static const char name[] = \"a;{\";
extern \"C\" {
__attribute__((no_sanitize(\"memory\")))
static INLINE void FN(Store)(int a) { }
}
struct s { int a; };
int g(void);
INTERNAL void FN(Push)(
    int a) CODE({
  a = f(a, b[1]);
})
int h(void) { return 1; }
static INLINE void* LOAD_PTR(const void* p) { return 0; }
";
        let own = |name: &str, is, first, last| (name.to_string(), is, first, last);
        assert_eq!(
            names(text, Language::C),
            [
                own("f", Is::Function, 5, 11),
                own("table", Is::Table, 12, 14),
                own("name", Is::Table, 15, 15),
                own("Store", Is::Function, 17, 18),
                own("Push", Is::Function, 22, 25),
                own("h", Is::Function, 26, 26),
                own("LOAD_PTR", Is::Function, 27, 27),
            ]
        );
        assert_eq!(
            items(text, Language::C)[1].text,
            "local const config table[2] = {\n  {4, f},\n  {5, f}};"
        );
    }

    /// spec 004 FR25, spec 062 FR17: the same of C++, where a function can stand in a namespace, have its class before its name, and begin its members before its body.
    #[test]
    fn functions_of_cpp_are_found() {
        let text = "\
namespace a::b {
MACRO_OF(A, B)
A::A(int x) : y(x), z{1} {}
A::~A() = default;
[[nodiscard]] int A::f(int x) const { return x; }
void A::D::operator()(int* x) { }
class Ball final : public A {
 public:
  static Ball of(int x) { return Ball(x); }
  int f() const override { return 1; }
 private:
  explicit Ball(int x)
      : y(x) {
  }
  int g();
  using C = D<int>;
  static constexpr int kSize = 1 << 4;
  bool is_ = false;
  bool was_ { false };
};
enum class E { a = 0, b };
}  // namespace a::b
";
        let found: Vec<_> = items(text, Language::C).into_iter().map(|own| own.name).collect();
        assert_eq!(
            found,
            ["A::A", "A::f", "A::D::operator()", "Ball::of", "Ball::f", "Ball::Ball", "Ball::kSize"]
        );
        assert_eq!(bases(text), [("Ball".to_string(), vec!["A".to_string()])].into());
    }

    /// spec 004 FR25, spec 062 FR17: and of Rust, with the types and modules around them, but for tests.
    #[test]
    fn functions_of_rust_are_found() {
        let text = "\
//! /* a */
const TABLE: [u8; 2] = [1, 2];
static STATE: S = S { a: 1 };
#[derive(Debug)]
pub struct S<'a> { a: &'a u8 }
impl<'a, const N: usize> S<'a> {
    /// }
    pub(crate) fn new(c: char) -> [u8; 2] { if c == '{' { r#\"}\"# } else { b\"{\" } }
    const LAST: usize = { 3 };
}
impl core::fmt::Debug for S<'_> {
    fn fmt(&self) -> u8 { 0 }
}
mod sse {
    #[target_feature(enable = \"sse2\")]
    pub unsafe fn one() {}
}
#[cfg(test)]
mod tests { fn two() {} }
fn new() {}
fn new() {}
";
        let own = |name: &str, is, first, last| (name.to_string(), is, first, last);
        assert_eq!(
            names(text, Language::Rust),
            [
                own("TABLE", Is::Table, 2, 2),
                own("STATE", Is::Table, 3, 3),
                own("S::new", Is::Function, 8, 8),
                own("S::LAST", Is::Table, 9, 9),
                own("S::fmt", Is::Function, 12, 12),
                own("sse::one", Is::Function, 15, 16),
                own("new", Is::Function, 20, 20),
                own("new (2)", Is::Function, 21, 21),
            ]
        );
    }
}
