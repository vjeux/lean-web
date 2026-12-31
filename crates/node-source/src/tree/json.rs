//! Reads the tree that clang writes with `-ast-dump=json`: what a node says that the steps need, and the nodes in it. A whole file with the headers of
//! C++'s library is 550 MB, and the trees are deeper than a parser that calls itself for each level of any JSON expects, so this reads only the one shape
//! that clang writes.

use std::collections::HashMap;

use anyhow::{Result, bail, ensure};

/// The number of a node in the tree.
pub type Id = u32;

/// A node: an expression, a statement, a declaration or a type.
#[derive(Clone, Debug, Default)]
pub struct Node {
    /// `BinaryOperator`; empty where clang writes `{}` for a part that isn't there.
    pub kind: String,
    /// The address that clang gave it, which others name it by.
    pub at: u64,
    pub name: String,
    pub mangled: String,
    /// The type as it is written, and without the names that stand for others.
    pub ty: String,
    pub desugared: String,
    /// What else it says: `opcode`, `castKind`, `value`, with their texts.
    pub says: Vec<(String, String)>,
    /// The nodes that it names: `referencedDecl`, `referencedMemberDecl`.
    pub refers: Vec<(String, u64)>,
    /// Types that stand under another name: the bases of a class, `computeLHSType`.
    pub types: Vec<(String, String)>,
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
        self.says.iter().find(|(k, _)| k == key).map(|(_, v)| v.as_str())
    }

    pub fn is(&self, key: &str) -> bool {
        self.say(key) == Some("true")
    }

    pub fn refer(&self, key: &str) -> Option<u64> {
        self.refers.iter().find(|(k, _)| k == key).map(|(_, v)| *v)
    }

    pub fn other_type(&self, key: &str) -> Option<&str> {
        self.types.iter().find(|(k, _)| k == key).map(|(_, v)| v.as_str())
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

struct Reader<'t> {
    text: &'t [u8],
    at: usize,
    tree: Tree,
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

/// A file of Node by its path in the source, wherever that is; any other by its whole path.
pub fn short(file: &str) -> &str {
    ["/deps/", "/src/"].iter().filter_map(|top| file.find(top)).min().map_or(file, |at| &file[at + 1..])
}

impl Tree {
    /// The trees of several files as one: what a header has in it is there once.
    pub fn read_all<T: AsRef<[u8]>>(texts: impl Iterator<Item = Result<T>>) -> Result<Tree> {
        let mut tree = Tree::default();
        let mut file_of = HashMap::new();
        let mut from = HashMap::new();
        tree.files.push(String::new());
        let mut firsts = Vec::new();
        for (k, text) in texts.enumerate() {
            let text = text?;
            let mut r = Reader {
                text: text.as_ref(),
                at: 0,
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
                r.space();
                if r.at >= r.text.len() {
                    break;
                }
                let root = r.node()?;
                r.tree.roots.push(root);
            }
            (tree, file_of, from) = (r.tree, r.file_of, r.from);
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
            let before =
                n.refer("previousDecl").and_then(|a| self.of.get(&a)).and_then(|p| own.get(p)).copied();
            let mut inner = is_unnamed;
            if n.kind == "NamespaceDecl" && n.name.is_empty() {
                inner = true;
            }
            if !n.mangled.is_empty() {
                let file = before.or_else(|| {
                    (is_unnamed || is_file_level && n.say("storageClass") == Some("static")).then_some(n.file)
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
            n.mangled = format!("{}@{short}", n.mangled);
        }
    }

    /// Lets the classes and enumerations that several files have from one header be those of the first file.
    fn once(&mut self, firsts: &[usize]) {
        type Key = (String, String, u32, u32, Vec<String>, usize);
        let mut known: HashMap<Key, Id> = HashMap::new();
        for (k, first) in firsts.iter().enumerate() {
            let last = firsts.get(k + 1).copied().unwrap_or(self.roots.len());
            let mut count: HashMap<(String, String, u32, u32, Vec<String>), usize> = HashMap::new();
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

impl Reader<'_> {
    fn space(&mut self) {
        while matches!(self.text.get(self.at), Some(b' ' | b'\n' | b'\t' | b'\r' | b',' | b':')) {
            self.at += 1;
        }
    }

    fn peek(&mut self) -> u8 {
        self.space();
        self.text.get(self.at).copied().unwrap_or(0)
    }

    fn expect(&mut self, c: u8) -> Result<()> {
        ensure!(self.peek() == c, "`{}` is missing at {} of the tree", c as char, self.at);
        self.at += 1;
        Ok(())
    }

    fn string(&mut self) -> Result<String> {
        self.expect(b'"')?;
        let start = self.at;
        while !matches!(self.text.get(self.at), Some(b'"') | None) {
            self.at += if self.text[self.at] == b'\\' { 2 } else { 1 };
        }
        let raw = &self.text[start..self.at];
        self.at += 1;
        if raw.contains(&b'\\') {
            return Ok(serde_json::from_slice(&self.text[start - 1..self.at])?);
        }
        Ok(String::from_utf8_lossy(raw).into_owned())
    }

    /// A value that is no object and no list.
    fn plain(&mut self) -> Result<String> {
        if self.peek() == b'"' {
            return self.string();
        }
        let start = self.at;
        while self.text.get(self.at).is_some_and(|c| !matches!(c, b',' | b'\n' | b'}' | b']' | b' ')) {
            self.at += 1;
        }
        Ok(String::from_utf8_lossy(&self.text[start..self.at]).into_owned())
    }

    fn skip(&mut self) -> Result<()> {
        match self.peek() {
            open @ (b'{' | b'[') => {
                let close = if open == b'{' { b'}' } else { b']' };
                self.at += 1;
                while self.peek() != close {
                    ensure!(self.at < self.text.len(), "the tree ends too early");
                    if open == b'{' {
                        self.string()?;
                    }
                    self.skip()?;
                }
                self.at += 1;
            }
            _ => {
                self.plain()?;
            }
        }
        Ok(())
    }

    /// The members of an object, each given to `f`, which reads its value.
    fn members(&mut self, f: &mut dyn FnMut(&mut Self, &str) -> Result<()>) -> Result<()> {
        self.expect(b'{')?;
        while self.peek() != b'}' {
            let key = self.string()?;
            f(self, &key)?;
        }
        self.at += 1;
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
                    let at = *r.file_of.entry(name.clone()).or_insert(next);
                    if at == next {
                        r.tree.files.push(name.clone());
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
    fn type_of(&mut self) -> Result<(String, String, u64)> {
        let (mut ty, mut desugared, mut alias) = (String::new(), String::new(), 0);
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
                        n.refers.push(("typeAlias".to_string(), alias));
                    }
                }
                "loc" => {
                    if r.peek() == b'{' {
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
                "inner" | "array_filler" if r.peek() == b'[' => {
                    if key == "array_filler" {
                        n.says.push(("array_filler".to_string(), "true".to_string()));
                    }
                    r.expect(b'[')?;
                    while r.peek() != b']' {
                        let child = r.node()?;
                        n.inner.push(child);
                    }
                    r.at += 1;
                }
                "bases" => {
                    r.expect(b'[')?;
                    while r.peek() != b']' {
                        let mut base = String::new();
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
                        n.types.push((if is_virtual { "virtualBase" } else { "base" }.to_string(), base));
                    }
                    r.at += 1;
                }
                "path" => {
                    r.expect(b'[')?;
                    while r.peek() != b']' {
                        r.members(&mut |r, key| {
                            if key == "name" {
                                let name = r.string()?;
                                n.types.push(("path".to_string(), name));
                                return Ok(());
                            }
                            r.skip()
                        })?;
                    }
                    r.at += 1;
                }
                "definitionData" => {
                    n.says.push(("definition".to_string(), "true".to_string()));
                    r.members(&mut |r, key| {
                        if r.peek() == b'{' {
                            let whole = key.to_string();
                            return r.members(&mut |r, key| {
                                let v = r.plain()?;
                                n.says.push((format!("{whole}.{key}"), v));
                                Ok(())
                            });
                        }
                        let v = r.plain()?;
                        n.says.push((key.to_string(), v));
                        Ok(())
                    })?;
                }
                _ => match r.peek() {
                    // A node that is named, or a type under another name.
                    b'{' => {
                        let mut at = 0;
                        let (mut ty, mut desugared, mut name) = (String::new(), String::new(), String::new());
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
                            n.refers.push((key.to_string(), at));
                        }
                        if !name.is_empty() {
                            n.says.push((key.to_string(), name));
                        }
                        let ty = if desugared.is_empty() { ty } else { desugared };
                        if !ty.is_empty() {
                            n.types.push((key.to_string(), ty));
                        }
                    }
                    b'[' => r.skip()?,
                    _ => {
                        let v = r.plain()?;
                        if v.starts_with("0x") && key != "value" {
                            n.refers.push((key.to_string(), address(&v, r.tag)?));
                        } else {
                            n.says.push((key.to_string(), v));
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

fn address(text: &str, tag: u64) -> Result<u64> {
    let Some(digits) = text.strip_prefix("0x") else { bail!("`{text}` is no address") };
    let n = u64::from_str_radix(digits, 16)?;
    Ok(if n == 0 { 0 } else { n | tag })
}
