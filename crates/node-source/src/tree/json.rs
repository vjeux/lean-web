//! Reads the tree that clang writes with `-ast-dump=json`: what a node says that the steps need, and the nodes in it. A whole file with the headers of
//! C++'s library is 550 MB, and the trees are deeper than a parser that calls itself for each level of any JSON expects, so this reads only the one shape
//! that clang writes.

use std::collections::{HashMap, HashSet};
use std::io::Read;
use std::rc::Rc;

use anyhow::{Context as _, Result, bail, ensure};

/// The number of a node in the tree.
pub type Id = u32;

/// A text of the tree, which is in memory once however many nodes have it: of four million in a file of Node 160,000 differ.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Word(Rc<str>);

impl Word {
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl Default for Word {
    fn default() -> Word {
        thread_local!(static EMPTY: Rc<str> = Rc::from(""));
        Word(EMPTY.with(Rc::clone))
    }
}

impl std::ops::Deref for Word {
    type Target = str;

    fn deref(&self) -> &str {
        &self.0
    }
}

impl std::borrow::Borrow<str> for Word {
    fn borrow(&self) -> &str {
        &self.0
    }
}

impl From<&str> for Word {
    fn from(text: &str) -> Word {
        Word(Rc::from(text))
    }
}

impl From<String> for Word {
    fn from(text: String) -> Word {
        Word(Rc::from(text))
    }
}

impl PartialEq<str> for Word {
    fn eq(&self, other: &str) -> bool {
        &*self.0 == other
    }
}

impl PartialEq<&str> for Word {
    fn eq(&self, other: &&str) -> bool {
        &*self.0 == *other
    }
}

impl std::fmt::Display for Word {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

impl std::fmt::Debug for Word {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

/// What the steps ask a node for beside its kind, its names and its type (`Node::say`, `is`, `refer`, `other_type`). Whatever else clang writes, such as what a class could do, is passed over, and who
/// asks for something that isn't here ends the program (`asked`).
const KEYS: &[&str] = &[
    "anyInit",
    "argType",
    "baseInit",
    "castKind",
    "completeDefinition",
    "computeLHSType",
    "computeResultType",
    "constexpr",
    "copyAssign.trivial",
    "copyCtor.trivial",
    "ctorType",
    "decl",
    "declId",
    "defaultCtor.trivial",
    "delegatingInit",
    "dtor.trivial",
    "elidable",
    "explicitlyDefaulted",
    "explicitlyDeleted",
    "field",
    "fixedUnderlyingType",
    "hasElse",
    "hasInit",
    "hasUserDeclaredConstructor",
    "init",
    "inline",
    "isArray",
    "isArrow",
    "isBitfield",
    "isConstexpr",
    "isEmpty",
    "isImplicit",
    "isInline",
    "isLambda",
    "isPOD",
    "isPack",
    "isPlacement",
    "isPolymorphic",
    "isPostfix",
    "moveAssign.trivial",
    "moveCtor.trivial",
    "nrvo",
    "opcode",
    "operatorDeleteDecl",
    "operatorNewDecl",
    "ownedTagDecl",
    "parentDeclContextId",
    "previousDecl",
    "pure",
    "referencedDecl",
    "referencedMemberDecl",
    "scopedEnumTag",
    "storageClass",
    "storageDuration",
    "tagUsed",
    "targetLabelDeclId",
    "value",
    "valueCategory",
    "variadic",
    "virtual",
    "zeroing",
];

/// The names of what the reader says itself of a node.
const OWN: &[&str] = &["array_filler", "base", "definition", "path", "typeAlias", "virtualBase"];

/// A key that somebody asks for is one that is kept: without this what clang says would look like something that it doesn't say.
fn asked(key: &str) {
    assert!(known(key).is_some() || OWN.contains(&key), "`{key}` of clang's tree is asked for and not kept");
}

/// The key as the list has it.
fn known(key: &str) -> Option<&'static str> {
    KEYS.binary_search(&key).ok().map(|i| KEYS[i])
}

/// A node: an expression, a statement, a declaration or a type.
#[derive(Clone, Debug, Default)]
pub struct Node {
    /// `BinaryOperator`; empty where clang writes `{}` for a part that isn't there.
    pub kind: Word,
    /// The address that clang gave it, which others name it by.
    pub at: u64,
    pub name: Word,
    pub mangled: Word,
    /// The type as it is written, and without the names that stand for others.
    pub ty: Word,
    pub desugared: Word,
    /// What else it says: `opcode`, `castKind`, `value`, with their texts.
    pub says: Vec<(&'static str, Word)>,
    /// The nodes that it names: `referencedDecl`, `referencedMemberDecl`.
    pub refers: Vec<(&'static str, u64)>,
    /// Types that stand under another name: the bases of a class, `computeLHSType`.
    pub types: Vec<(&'static str, Word)>,
    pub line: u32,
    pub file: u32,
    /// The file that clang has read: that one, or the text that the preprocessor made of all files.
    pub text: u32,
    /// Where its first and its last word begin in that file.
    pub start: u32,
    pub end: u32,
    pub inner: Vec<Id>,
}

impl Node {
    pub fn say(&self, key: &str) -> Option<&str> {
        asked(key);
        self.says.iter().find(|(k, _)| *k == key).map(|(_, v)| &**v)
    }

    pub fn is(&self, key: &str) -> bool {
        self.say(key) == Some("true")
    }

    pub fn refer(&self, key: &str) -> Option<u64> {
        asked(key);
        self.refers.iter().find(|(k, _)| *k == key).map(|(_, v)| *v)
    }

    pub fn other_type(&self, key: &str) -> Option<&str> {
        asked(key);
        self.types.iter().find(|(k, _)| *k == key).map(|(_, v)| &**v)
    }

    /// The type without names that stand for others.
    pub fn whole_type(&self) -> &str {
        if self.desugared.is_empty() { &self.ty } else { &self.desugared }
    }
}

#[derive(Default)]
pub struct Tree {
    pub nodes: Vec<Node>,
    pub files: Vec<String>,
    /// The nodes that no other has in it.
    pub roots: Vec<Id>,
    /// The node of each address.
    pub of: HashMap<u64, Id>,
    /// What another file has once more: the node that stands for it.
    pub same: HashMap<Id, Id>,
}

struct Reader<R> {
    text: Bytes<R>,
    tree: Tree,
    /// The texts that there are.
    words: HashSet<Word>,
    /// The bytes of the text that was read last.
    raw: Vec<u8>,
    file_of: HashMap<String, u32>,
    line: u32,
    file: u32,
    offset: u32,
    /// Where the range that was read last begins.
    first: u32,
    /// For a file that the preprocessor made: the file and the line that each of its lines is from.
    from: HashMap<u32, Vec<(u32, u32)>>,
    /// What is added to each address, so that those of two programs of clang differ.
    tag: u64,
}

/// Whether a variable of this type is `const`: the type itself, and not what a pointer leads to.
pub fn is_constant(text: &str) -> bool {
    let element = text.split('[').next().unwrap_or(text).trim_end();
    match element.rfind(['*', '&']) {
        Some(at) => element[at + 1..].split_whitespace().any(|w| w == "const"),
        None => element.split_whitespace().next() == Some("const"),
    }
}

/// A file of Node by its path in the source, `src/node.cc` for the `../src/node.cc` that clang read (`Clang::command`), a header that Node's build makes by its name, and a small program of ours by its
/// path in `tests/`; any other as it is.
pub fn short(file: &str) -> &str {
    let behind = |directory: &str| file.rsplit_once(directory).map(|(_, name)| name);
    let own = || behind("/crates/node-source/tests/");
    file.strip_prefix("../").or_else(|| behind(crate::clang::MADE)).or_else(own).unwrap_or(file)
}

/// The bytes of a tree as they come: clang writes one of 2 GB, and nobody has to have all of it at once.
struct Bytes<R> {
    from: R,
    part: Vec<u8>,
    /// The next byte in `part`, and how many of it are there.
    at: usize,
    end: usize,
    /// How many came before this part.
    before: u64,
}

impl<R: Read> Bytes<R> {
    fn new(from: R) -> Bytes<R> {
        Bytes { from, part: vec![0; 1 << 20], at: 0, end: 0, before: 0 }
    }

    /// The next byte, which stays the next; 0 at the end, for JSON has none.
    #[inline]
    fn peek(&mut self) -> Result<u8> {
        if self.at == self.end && !self.more()? {
            return Ok(0);
        }
        Ok(self.part[self.at])
    }

    #[cold]
    fn more(&mut self) -> Result<bool> {
        self.before += self.end as u64;
        self.at = 0;
        self.end = self.from.read(&mut self.part).context("reading the tree")?;
        Ok(self.end > 0)
    }

    /// The bytes up to the first one that `is` is true for, which comes next.
    fn until(&mut self, out: &mut Vec<u8>, is: impl Fn(u8) -> bool) -> Result<()> {
        loop {
            let rest = &self.part[self.at..self.end];
            if let Some(n) = rest.iter().position(|c| is(*c)) {
                out.extend_from_slice(&rest[..n]);
                self.at += n;
                return Ok(());
            }
            out.extend_from_slice(rest);
            self.at = self.end;
            if !self.more()? {
                return Ok(());
            }
        }
    }

    fn place(&self) -> u64 {
        self.before + self.at as u64
    }
}

impl Tree {
    /// The trees of several files as one: what a header has in it is there once.
    pub fn read_all<T: Read>(texts: impl Iterator<Item = Result<T>>) -> Result<Tree> {
        let mut tree = Tree::default();
        let mut file_of = HashMap::new();
        let mut from = HashMap::new();
        tree.files.push(String::new());
        let mut firsts = Vec::new();
        let mut words = HashSet::new();
        for (k, text) in texts.enumerate() {
            let text = text?;
            let mut r = Reader {
                text: Bytes::new(text),
                words,
                raw: Vec::new(),
                tree,
                file_of,
                line: 0,
                file: 0,
                offset: 0,
                first: 0,
                from,
                tag: (k as u64) << 48,
            };
            firsts.push(r.tree.roots.len());
            loop {
                if r.peek()? == 0 {
                    break;
                }
                let root = r.node()?;
                r.tree.roots.push(root);
            }
            (tree, file_of, from, words) = (r.tree, r.file_of, r.from, r.words);
        }
        for (i, node) in tree.nodes.iter().enumerate() {
            if node.at != 0 {
                // clang names a function that is filled in at several places, and says all of it at one.
                let known = tree.of.entry(node.at).or_insert(i as Id);
                let old = &tree.nodes[*known as usize];
                if old.inner.is_empty()
                    && old.mangled.is_empty()
                    && (!node.inner.is_empty() || !node.mangled.is_empty())
                {
                    *known = i as Id;
                }
            }
        }
        tree.name_by_file();
        if firsts.len() > 1 {
            tree.once(&firsts);
        }
        Ok(tree)
    }

    /// A function or a variable that only its own file knows gets the file into the linker's name: that of its first declaration.
    fn name_by_file(&mut self) {
        let mut left: Vec<(Id, bool)> = self.roots.iter().rev().map(|r| (*r, false)).collect();
        let mut own: HashMap<Id, u32> = HashMap::new();
        while let Some((id, is_unnamed)) = left.pop() {
            let n = &self.nodes[id as usize];
            let is_file_level = matches!(n.kind.as_str(), "FunctionDecl" | "VarDecl");
            let first = n.refer("previousDecl").and_then(|a| self.of.get(&a));
            let before = first.and_then(|p| own.get(p)).copied();
            // `const int n = 5;` is only this file's when nobody has said `extern` or `inline`.
            let is_constant = n.kind == "VarDecl"
                && first.is_none()
                && n.say("storageClass").is_none()
                && !n.is("inline")
                && is_constant(n.whole_type());
            let mut inner = is_unnamed;
            if n.kind == "NamespaceDecl" && n.name.is_empty() {
                inner = true;
            }
            if !n.mangled.is_empty() {
                let file = before.or_else(|| {
                    let is_static = n.say("storageClass") == Some("static");
                    (is_unnamed || is_file_level && is_static || is_constant).then_some(n.file)
                });
                if let Some(file) = file {
                    own.insert(id, file);
                }
            }
            // The variables of a function are nobody's but its own.
            if !(is_file_level || n.kind.ends_with("Stmt") || n.kind.ends_with("Expr"))
                || n.kind == "FunctionDecl" && is_unnamed
            {
                left.extend(n.inner.iter().rev().map(|c| (*c, inner)));
            }
        }
        for (id, file) in own {
            let name = self.files[file as usize].clone();
            let short = short(&name).to_string();
            let n = &mut self.nodes[id as usize];
            n.mangled = format!("{}@{short}", n.mangled).into();
        }
    }

    /// What stands in something that only its own file knows, or is filled in with it, is only that file's, too: a class in a `static` function, a lambda there, `apply<(lambda)>`. The linker's name
    /// has that in it: `L6helper` for what is `static`, `_GLOBAL__N_1` for a namespace without a name, and `$_0` for a lambda that no other file can have.
    pub fn name_inner_by(&mut self, file: &str) {
        let of_a_file = |n: &Node| n.mangled.contains('@').then(|| n.name.clone());
        let own: HashSet<Word> = self.nodes.iter().filter_map(of_a_file).collect();
        let has_own = |name: &str| {
            name.contains("_GLOBAL__N_1")
                || name.contains("$_")
                || name.match_indices('L').any(|(i, _)| {
                    let rest = &name[i + 1..];
                    let end = rest.find(|c: char| !c.is_ascii_digit()).unwrap_or(rest.len());
                    let long: Option<usize> = rest[..end].parse().ok();
                    long.and_then(|n| rest.get(end..end + n)).is_some_and(|word| own.contains(word))
                })
        };
        for n in &mut self.nodes {
            if !n.mangled.is_empty() && !n.mangled.contains('@') && has_own(&n.mangled) {
                n.mangled = format!("{}@{file}", n.mangled).into();
            }
        }
    }

    /// Lets the classes and enumerations that several files have from one header be those of the first file.
    fn once(&mut self, firsts: &[usize]) {
        type Key = (Word, Word, u32, u32, Vec<String>, usize);
        let mut known: HashMap<Key, Id> = HashMap::new();
        for (k, first) in firsts.iter().enumerate() {
            let last = firsts.get(k + 1).copied().unwrap_or(self.roots.len());
            let mut count: HashMap<(Word, Word, u32, u32, Vec<String>), usize> = HashMap::new();
            let mut left: Vec<Id> = self.roots[*first..last].iter().rev().copied().collect();
            let mut same: Vec<(Id, Id)> = Vec::new();
            while let Some(id) = left.pop() {
                let n = &self.nodes[id as usize];
                let is_class = matches!(
                    n.kind.as_str(),
                    "RecordDecl" | "CXXRecordDecl" | "ClassTemplateSpecializationDecl"
                ) && n.is("completeDefinition");
                if is_class || n.kind == "EnumDecl" && !n.inner.is_empty() {
                    let args: Vec<String> = n
                        .inner
                        .iter()
                        .map(|c| &self.nodes[*c as usize])
                        .filter(|c| c.kind == "TemplateArgument")
                        .map(|c| format!("{}{}", c.whole_type(), c.say("value").unwrap_or("")))
                        .collect();
                    let key = (n.kind.clone(), n.name.clone(), n.file, n.line, args);
                    let i = count.entry(key.clone()).or_insert(0);
                    *i += 1;
                    let key = (key.0, key.1, key.2, key.3, key.4, *i);
                    match known.get(&key) {
                        Some(old) if k > 0 => same.push((id, *old)),
                        _ => {
                            known.insert(key, id);
                        }
                    }
                }
                left.extend(n.inner.iter().rev());
            }
            for (new, old) in same {
                let parts = |id: Id| -> Vec<Id> {
                    self.nodes[id as usize]
                        .inner
                        .iter()
                        .copied()
                        .filter(|c| {
                            matches!(
                                self.nodes[*c as usize].kind.as_str(),
                                "FieldDecl" | "IndirectFieldDecl" | "EnumConstantDecl"
                            )
                        })
                        .collect()
                };
                let pairs: Vec<(Id, Id)> = parts(new).into_iter().zip(parts(old)).collect();
                for (a, b) in std::iter::once((new, old)).chain(pairs) {
                    let at = self.nodes[a as usize].at;
                    self.of.insert(at, b);
                    self.same.insert(a, b);
                }
            }
        }
    }

    pub fn node(&self, id: Id) -> &Node {
        &self.nodes[id as usize]
    }
}

impl<R: Read> Reader<R> {
    /// The next byte that isn't between two values.
    fn peek(&mut self) -> Result<u8> {
        loop {
            match self.text.peek()? {
                b' ' | b'\n' | b'\t' | b'\r' | b',' | b':' => self.text.at += 1,
                c => return Ok(c),
            }
        }
    }

    fn expect(&mut self, c: u8) -> Result<()> {
        ensure!(self.peek()? == c, "`{}` is missing at {} of the tree", c as char, self.text.place());
        self.text.at += 1;
        Ok(())
    }

    /// Reads a text to `raw`, and says whether it has a `\` in it.
    fn text(&mut self) -> Result<bool> {
        self.expect(b'"')?;
        self.raw.clear();
        self.text.until(&mut self.raw, |c| matches!(c, b'"' | b'\\'))?;
        let is_plain = self.text.peek()? == b'"';
        while self.text.peek()? == b'\\' {
            self.raw.push(b'\\');
            self.text.at += 1;
            self.raw.push(self.text.peek()?);
            self.text.at += 1;
            self.text.until(&mut self.raw, |c| matches!(c, b'"' | b'\\'))?;
        }
        ensure!(self.text.peek()? == b'"', "the tree ends too early");
        self.text.at += 1;
        Ok(!is_plain)
    }

    fn string(&mut self) -> Result<Word> {
        let text = if self.text()? {
            self.raw.insert(0, b'"');
            self.raw.push(b'"');
            serde_json::from_slice::<String>(&self.raw)?.into()
        } else {
            String::from_utf8_lossy(&self.raw)
        };
        Ok(word(&mut self.words, &text))
    }

    /// A value that is no object and no list.
    fn plain(&mut self) -> Result<Word> {
        if self.peek()? == b'"' {
            return self.string();
        }
        self.bare()?;
        Ok(word(&mut self.words, &String::from_utf8_lossy(&self.raw)))
    }

    /// Reads a number, `true` or `null` to `raw`.
    fn bare(&mut self) -> Result<()> {
        self.raw.clear();
        self.text.until(&mut self.raw, |c| matches!(c, b',' | b'\n' | b'}' | b']' | b' '))
    }

    fn skip(&mut self) -> Result<()> {
        match self.peek()? {
            open @ (b'{' | b'[') => {
                let close = if open == b'{' { b'}' } else { b']' };
                self.text.at += 1;
                loop {
                    let next = self.peek()?;
                    if next == close {
                        break;
                    }
                    ensure!(next != 0, "the tree ends too early");
                    if open == b'{' {
                        self.text()?;
                    }
                    self.skip()?;
                }
                self.text.at += 1;
            }
            b'"' => {
                self.text()?;
            }
            _ => self.bare()?,
        }
        Ok(())
    }

    /// The members of an object, each given to `f`, which reads its value.
    fn members(&mut self, f: &mut dyn FnMut(&mut Self, &str) -> Result<()>) -> Result<()> {
        self.expect(b'{')?;
        while self.peek()? != b'}' {
            let key = self.string()?;
            f(self, &key)?;
        }
        self.text.at += 1;
        Ok(())
    }

    /// The parts of a list, each read by `f`.
    fn list(&mut self, f: &mut dyn FnMut(&mut Self) -> Result<()>) -> Result<()> {
        self.expect(b'[')?;
        while self.peek()? != b']' {
            f(self)?;
        }
        self.text.at += 1;
        Ok(())
    }

    /// A place. clang says the file and the line only where they are others than at the place before.
    fn place(&mut self) -> Result<(u32, u32)> {
        let mut inner = None;
        self.members(&mut |r, key| {
            match key {
                "file" => {
                    let name = r.string()?;
                    let next = r.tree.files.len() as u32;
                    let at = *r.file_of.entry(name.to_string()).or_insert(next);
                    if at == next {
                        r.tree.files.push(name.to_string());
                        r.lines_from(at, &name);
                    }
                    r.file = at;
                }
                "line" => r.line = r.plain()?.parse()?,
                "offset" => r.offset = r.plain()?.parse()?,
                "expansionLoc" => inner = Some(r.place()?),
                "spellingLoc" | "begin" | "end" => {
                    let place = r.place()?;
                    if key == "begin" {
                        r.first = r.offset;
                    }
                    inner = inner.or(Some(place));
                }
                _ => r.skip()?,
            }
            Ok(())
        })?;
        let (file, line) = inner.unwrap_or((self.file, self.line));
        Ok(self.from.get(&file).and_then(|of| of.get(line as usize)).copied().unwrap_or((file, line)))
    }

    /// The lines of a text from the preprocessor say with `# 12 "x.h"` where the next ones are from.
    fn lines_from(&mut self, at: u32, name: &str) {
        if !name.ends_with(".i") {
            return;
        }
        let text = std::fs::read(name).unwrap_or_else(|why| panic!("the tree has places in {name}: {why}"));
        let mut of = vec![(at, 0)];
        let (mut file, mut line) = (at, 1);
        for l in text.split(|b| *b == b'\n') {
            of.push((file, line));
            line += 1;
            let marker = l
                .strip_prefix(b"# ")
                .and_then(|l| std::str::from_utf8(l).ok())
                .and_then(|l| l.split_once(' '));
            if let Some((n, rest)) = marker
                && let Ok(n) = n.parse::<u32>()
                && let Some(of) = rest.strip_prefix('"').and_then(|r| r.split('"').next())
            {
                let next = self.tree.files.len() as u32;
                file = *self.file_of.entry(of.to_string()).or_insert(next);
                if file == next {
                    self.tree.files.push(of.to_string());
                }
                line = n;
            }
        }
        self.from.insert(at, of);
    }

    /// The text of a type, the one without names that stand for others, and the declaration of the name that it is, from which the words of the second one are.
    fn type_of(&mut self) -> Result<(Word, Word, u64)> {
        let (mut ty, mut desugared, mut alias) = (Word::default(), Word::default(), 0);
        self.members(&mut |r, key| {
            match key {
                "qualType" => ty = r.string()?,
                "desugaredQualType" => desugared = r.string()?,
                "typeAliasDeclId" => alias = address(&r.string()?, r.tag)?,
                _ => r.skip()?,
            }
            Ok(())
        })?;
        Ok((ty, desugared, alias))
    }

    fn node(&mut self) -> Result<Id> {
        let id = self.tree.nodes.len() as Id;
        self.tree.nodes.push(Node::default());
        let mut n = Node::default();
        let mut has_place = false;
        self.members(&mut |r, key| {
            match key {
                "id" => n.at = address(&r.string()?, r.tag)?,
                "kind" => n.kind = r.string()?,
                "name" => n.name = r.string()?,
                "mangledName" => n.mangled = r.string()?,
                "type" => {
                    let alias;
                    (n.ty, n.desugared, alias) = r.type_of()?;
                    if alias != 0 {
                        n.refers.push(("typeAlias", alias));
                    }
                }
                "loc" => {
                    if r.peek()? == b'{' {
                        let before = (r.file, r.line);
                        let place = r.place()?;
                        if (r.file, r.line) != before || place != before {
                            (n.file, n.line) = place;
                        } else {
                            (n.file, n.line) = before;
                        }
                        has_place = true;
                    }
                }
                "range" => {
                    let place = r.place()?;
                    (n.start, n.end, n.text) = (r.first, r.offset, r.file);
                    if !has_place {
                        (n.file, n.line) = place;
                    }
                }
                "inner" | "array_filler" if r.peek()? == b'[' => {
                    if key == "array_filler" {
                        n.says.push(("array_filler", "true".into()));
                    }
                    r.list(&mut |r| {
                        let child = r.node()?;
                        n.inner.push(child);
                        Ok(())
                    })?;
                }
                "bases" => {
                    r.list(&mut |r| {
                        let mut base = Word::default();
                        let mut is_virtual = false;
                        r.members(&mut |r, key| {
                            match key {
                                "type" => {
                                    let (ty, desugared, _) = r.type_of()?;
                                    base = if desugared.is_empty() { ty } else { desugared };
                                }
                                "isVirtual" => is_virtual = r.plain()? == "true",
                                _ => r.skip()?,
                            }
                            Ok(())
                        })?;
                        n.types.push((if is_virtual { "virtualBase" } else { "base" }, base));
                        Ok(())
                    })?;
                }
                "path" => {
                    r.list(&mut |r| {
                        r.members(&mut |r, key| {
                            if key == "name" {
                                let name = r.string()?;
                                n.types.push(("path", name));
                                return Ok(());
                            }
                            r.skip()
                        })
                    })?;
                }
                "definitionData" => {
                    n.says.push(("definition", "true".into()));
                    r.members(&mut |r, key| {
                        if r.peek()? == b'{' {
                            let whole = key.to_string();
                            return r.members(&mut |r, key| {
                                let v = r.plain()?;
                                n.says.extend(known(&format!("{whole}.{key}")).map(|key| (key, v)));
                                Ok(())
                            });
                        }
                        let v = r.plain()?;
                        n.says.extend(known(key).map(|key| (key, v)));
                        Ok(())
                    })?;
                }
                _ if known(key).is_none() => r.skip()?,
                _ => match r.peek()? {
                    // A node that is named, or a type under another name.
                    b'{' => {
                        let key = known(key).context("a key of the list")?;
                        let mut at = 0;
                        let (mut ty, mut desugared, mut name) =
                            (Word::default(), Word::default(), Word::default());
                        r.members(&mut |r, inner| {
                            match inner {
                                "id" => at = address(&r.string()?, r.tag)?,
                                "qualType" => ty = r.string()?,
                                "desugaredQualType" => desugared = r.string()?,
                                "name" => name = r.string()?,
                                "type" => (ty, desugared, _) = r.type_of()?,
                                _ => r.skip()?,
                            }
                            Ok(())
                        })?;
                        if at != 0 {
                            n.refers.push((key, at));
                        }
                        if !name.is_empty() {
                            n.says.push((key, name));
                        }
                        let ty = if desugared.is_empty() { ty } else { desugared };
                        if !ty.is_empty() {
                            n.types.push((key, ty));
                        }
                    }
                    b'[' => r.skip()?,
                    _ => {
                        let key = known(key).context("a key of the list")?;
                        let v = r.plain()?;
                        if v.starts_with("0x") && key != "value" {
                            n.refers.push((key, address(&v, r.tag)?));
                        } else {
                            n.says.push((key, v));
                        }
                    }
                },
            }
            Ok(())
        })?;
        self.tree.nodes[id as usize] = n;
        Ok(id)
    }
}

/// The one text that says this.
fn word(all: &mut HashSet<Word>, text: &str) -> Word {
    if let Some(word) = all.get(text) {
        return word.clone();
    }
    let word = Word::from(text);
    all.insert(word.clone());
    word
}

fn address(text: &str, tag: u64) -> Result<u64> {
    let Some(digits) = text.strip_prefix("0x") else { bail!("`{text}` is no address") };
    let n = u64::from_str_radix(digits, 16)?;
    Ok(if n == 0 { 0 } else { n | tag })
}

#[cfg(test)]
mod tests {
    use super::is_constant;

    /// spec 021 FR25: a variable is constant when its own type is, and not when only what it points to is (C++20, [dcl.ptr]): `const char* p` can lead somewhere else later.
    #[test]
    fn what_a_pointer_leads_to_says_nothing_of_the_pointer() {
        for (text, wanted) in [
            ("const int", true),
            ("const char *", false),
            ("const char *const", true),
            ("char *const", true),
            ("char *", false),
            ("const char *const *", false),
            ("const char *[3]", false),
            ("const char *const[3]", true),
            ("const int[3]", true),
            ("int", false),
        ] {
            assert_eq!(is_constant(text), wanted, "{text}");
        }
    }
}
