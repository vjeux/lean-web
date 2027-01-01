//! Programs that nobody wrote, in JavaScript, for the JavaScript API of WebAssembly: they make modules, instances, memories, tables, globals, tags and exceptions with what a program can give them, and
//! call everything that these have, with operands of every kind. Each call is a line that says what came of it (`prelude.js`). A program is the same on both sides, and it has no answer of its own.

use crate::binary::{Heap, Random, Ty};
use crate::compare::api::modules::{self, Extern, Made, STRINGS};

/// The script in front of every program.
pub const PRELUDE: &str = include_str!("prelude.js");

/// What runs programs in an engine, one for each line that it reads.
pub const ENGINE: &str = include_str!("engine.js");

/// What a program has, by the names that it gives them.
#[derive(Default)]
struct Has {
    modules: Vec<(String, Made)>,
    instances: Vec<(String, usize)>,
    /// The objects of each kind, those among the exports of an instance, too.
    memories: Vec<String>,
    tables: Vec<(String, Option<Ty>)>,
    globals: Vec<(String, Option<Ty>)>,
    tags: Vec<(String, Vec<Ty>)>,
    exceptions: Vec<String>,
    /// With whether a module has them from its imports.
    funcs: Vec<(String, Vec<Ty>, bool)>,
}

struct Writer<'a> {
    random: &'a mut Random,
    has: Has,
    lines: Vec<String>,
    made: usize,
    /// What the line that is being written is about, where an engine is known for it (`known.rs`).
    remarks: Vec<&'static str>,
}

/// Values that say nothing when somebody looks at them.
const VALUES: &[&str] = &[
    "undefined",
    "null",
    "0",
    "1",
    "2",
    "-1",
    "-0",
    "1.5",
    "NaN",
    "Infinity",
    "2147483648",
    "-2147483649",
    "4294967295",
    "4294967296",
    "1073741823",
    "1073741824",
    "-1073741824",
    "-1073741825",
    "65536",
    "65537",
    "9007199254740993",
    "1e300",
    "3.4028235677973366e38",
    "0n",
    "1n",
    "-1n",
    "9223372036854775808n",
    "18446744073709551615n",
    "18446744073709551616n",
    "true",
    "false",
    "''",
    "'1'",
    "' 2 '",
    "'a string'",
    "'\\ud800'",
    "'\\u00e9\\ud83d\\ude00'",
    "Symbol.iterator",
    "{}",
    "[]",
    "[1]",
    "() => {}",
    "function () {}",
];

/// Operands that are noticed: they say that somebody asks them, and some change what the call works on.
const NOTICED: &[&str] =
    &["told('v', 1)", "told('v', 0)", "told('v', 2n)", "told('v', 'x')", "told('v', {})", "throws('v')"];

fn text(t: Ty) -> Option<&'static str> {
    Some(match t {
        Ty::I32 => "'i32'",
        Ty::I64 => "'i64'",
        Ty::F32 => "'f32'",
        Ty::F64 => "'f64'",
        Ty::V128 => "'v128'",
        Ty::Ref { null: true, heap: Heap::Extern } => "'externref'",
        Ty::Ref { null: true, heap: Heap::Func } => "'anyfunc'",
        Ty::Ref { .. } => return None,
    })
}

impl Writer<'_> {
    fn pick(&mut self, of: &[&str]) -> String {
        (*self.random.pick(of)).to_string()
    }

    /// Any operand: a value, something that is noticed, or an object that the program has.
    fn any(&mut self) -> String {
        match self.random.below(10) {
            0..=5 => self.pick(VALUES),
            6 | 7 => self.pick(NOTICED),
            _ => self.object(),
        }
    }

    /// One of the objects that the program has.
    fn object(&mut self) -> String {
        let has = &self.has;
        let all: Vec<&String> = has
            .memories
            .iter()
            .chain(&has.exceptions)
            .chain(has.modules.iter().map(|(name, _)| name))
            .chain(has.instances.iter().map(|(name, _)| name))
            .chain(has.tables.iter().map(|(name, _)| name))
            .chain(has.globals.iter().map(|(name, _)| name))
            .chain(has.tags.iter().map(|(name, _)| name))
            .chain(has.funcs.iter().map(|(name, ..)| name))
            .collect();
        if all.is_empty() { "{}".to_string() } else { (*self.random.pick(&all)).clone() }
    }

    /// An operand for a type, which is often one that the type takes.
    fn of(&mut self, t: Ty) -> String {
        if self.random.percent(15) {
            return self.any();
        }
        match t {
            Ty::I32 => {
                self.pick(&["0", "1", "-1", "2147483648", "4294967295", "1.9", "'7'", "true", "told('i', 3)"])
            }
            Ty::I64 => {
                self.pick(&["0n", "1n", "-1n", "9223372036854775808n", "'5'", "true", "told('l', 3n)"])
            }
            Ty::F32 => {
                self.pick(&["0", "-0", "1.5", "0.1", "NaN", "-Infinity", "1e39", "1e-46", "told('f', 0.1)"])
            }
            Ty::F64 => self.pick(&["0", "-0", "1.5", "0.1", "NaN", "Infinity", "5e-324", "told('d', 0.1)"]),
            Ty::V128 => self.any(),
            Ty::Ref { null, heap } => {
                if null && self.random.percent(25) {
                    return "null".to_string();
                }
                let funcs: Vec<String> = self.has.funcs.iter().map(|(name, ..)| name.clone()).collect();
                match heap {
                    Heap::Func | Heap::NoFunc if !funcs.is_empty() => self.random.pick(&funcs).clone(),
                    Heap::I31 | Heap::Eq => {
                        self.pick(&["0", "-1", "1073741823", "-1073741824", "1073741824", "-0", "1.5"])
                    }
                    Heap::Struct | Heap::Type(0) => self.pick(&["aStruct", "anArray"]),
                    Heap::Array | Heap::Type(_) => self.pick(&["anArray", "aStruct"]),
                    Heap::Any => match self.random.below(3) {
                        0 => self.pick(&["aStruct", "anArray"]),
                        _ => self.any(),
                    },
                    _ => self.any(),
                }
            }
        }
    }

    /// A function that JavaScript gives for an import, and what it does.
    fn function(&mut self, results: &[Ty]) -> String {
        let given: Vec<String> = results.iter().map(|t| self.of(*t)).collect();
        let gives = match (given.len(), self.random.below(8)) {
            (0, 1) => "1".to_string(),
            (0, _) => "undefined".to_string(),
            (_, 1) => self.any(),
            (1, _) => given[0].clone(),
            (_, 2) => format!("new Set([{}])", given.join(", ")),
            _ => format!("[{}]", given.join(", ")),
        };
        match self.random.below(8) {
            0 => format!(
                "calls('f', () => {{ throw {}; }})",
                self.pick(&["new TypeError('mine')", "1", "null", "undefined"])
            ),
            1 if !self.has.tags.is_empty() => {
                let (tag, params) = self.random.pick(&self.has.tags).clone();
                let payload: Vec<String> = params.iter().map(|t| self.of(*t)).collect();
                format!(
                    "calls('f', () => {{ throw new WebAssembly.Exception({tag}, [{}]); }})",
                    payload.join(", ")
                )
            }
            _ => format!("calls('f', () => ({gives}))"),
        }
    }

    /// A value for an import, which is often one that links.
    fn import(&mut self, of: &Extern) -> String {
        if self.random.percent(6) {
            return self.any();
        }
        match of {
            Extern::Func(_, results) => {
                if !self.has.funcs.is_empty() && self.random.percent(15) {
                    let (name, _, is_imported) = self.random.pick(&self.has.funcs).clone();
                    if is_imported {
                        self.remarks.push("a function of the host again");
                    }
                    return name;
                }
                self.function(results)
            }
            Extern::Global(t, is_mutable) => {
                let same: Vec<String> = self
                    .has
                    .globals
                    .iter()
                    .filter(|(_, own)| *own == Some(*t))
                    .map(|(name, _)| name.clone())
                    .collect();
                if !same.is_empty() && self.random.percent(40) {
                    return self.random.pick(&same).clone();
                }
                match text(*t) {
                    Some(name) if *is_mutable || self.random.percent(30) => {
                        let value = self.of(*t);
                        format!(
                            "new WebAssembly.Global({{ value: {name}, mutable: {is_mutable} }}, given({value}))"
                        )
                    }
                    _ => self.of(*t),
                }
            }
            Extern::Memory(size) => {
                if !self.has.memories.is_empty() && self.random.percent(40) {
                    return self.random.pick(&self.has.memories).clone();
                }
                let more = self.random.below(5) / 4;
                format!(
                    "new WebAssembly.Memory({})",
                    descriptor("", size.is_64, size.min + more as u64, size.max)
                )
            }
            Extern::Table(size, t) => {
                if !self.has.tables.is_empty() && self.random.percent(40) {
                    return self.random.pick(&self.has.tables).0.clone();
                }
                let element = format!("element: {}, ", text(*t).unwrap_or("'externref'"));
                format!("new WebAssembly.Table({})", descriptor(&element, size.is_64, size.min, size.max))
            }
            Extern::Tag(params) => {
                if !self.has.tags.is_empty() && self.random.percent(30) {
                    return self.random.pick(&self.has.tags).0.clone();
                }
                let names: Vec<&str> = params.iter().map(|t| text(*t).unwrap_or("'externref'")).collect();
                format!("new WebAssembly.Tag({{ parameters: [{}] }})", names.join(", "))
            }
        }
    }

    /// The object that an instance gets its imports from.
    fn imports(&mut self, made: &Made) -> String {
        if self.random.percent(4) {
            return self.any();
        }
        let mut modules: Vec<(String, Vec<String>)> = vec![];
        for (module, name, of) in &made.imports {
            if self.random.percent(3) {
                continue;
            }
            let value = self.import(of);
            let field = format!("{}: {value}", quoted(name));
            match modules.iter_mut().find(|(own, _)| own == module) {
                Some((_, fields)) => fields.push(field),
                None => modules.push((module.clone(), vec![field])),
            }
        }
        let fields: Vec<String> = modules
            .iter()
            .map(|(module, fields)| format!("{}: {{ {} }}", quoted(module), fields.join(", ")))
            .collect();
        format!("{{ {} }}", fields.join(", "))
    }

    /// Options of the compiler.
    fn options(&mut self, made: &Made) -> String {
        let good = format!("{{ builtins: ['js-string'], importedStringConstants: \"{STRINGS}\" }}");
        match (made.has_strings, self.random.below(12)) {
            (true, 0..=9) => good,
            (false, 0..=8) => String::new(),
            (_, 9) => {
                self.pick(&["{}", "undefined", "{ builtins: [] }", "{ builtins: ['js-string', 'other'] }"])
            }
            (_, 10) => "noticed('o', { builtins: [], importedStringConstants: 'x' })".to_string(),
            _ => good,
        }
    }

    fn name(&mut self, letter: &str) -> String {
        self.made += 1;
        format!("{letter}{}", self.made)
    }

    /// A line whose value gets a name, whatever it is: a program goes on with *undefined* after an error.
    fn keep(&mut self, name: &str, expression: &str) {
        let remarks = self.remarked();
        self.lines.push(format!("var {name} = say(() => {expression});{remarks}"));
    }

    fn remarked(&mut self) -> String {
        let remarks = std::mem::take(&mut self.remarks);
        if remarks.is_empty() { String::new() } else { format!(" // {}", remarks.join(", ")) }
    }

    fn say(&mut self, expression: &str) {
        let remarks = self.remarked();
        self.lines.push(format!("say(() => {expression});{remarks}"));
    }

    /// What a program does with its bytes: a buffer or a view of one.
    fn source(&mut self, made: &Made) -> String {
        let digits: String = made.bytes.iter().map(|byte| format!("{byte:02x}")).collect();
        let whole = format!("bytes('{digits}')");
        match self.random.below(12) {
            0 => format!("{whole}.buffer"),
            1 => format!("inside({whole})"),
            2 => format!("following({whole})"),
            3 if self.random.percent(30) => self.any(),
            _ => whole,
        }
    }

    fn module(&mut self) {
        let made = modules::module(self.random);
        let name = self.name("m");
        let (source, options) = (self.source(&made), self.options(&made));
        let with = if options.is_empty() { source.clone() } else { format!("{source}, {options}") };
        if self.random.percent(15) {
            self.say(&format!("WebAssembly.validate({with})"));
        }
        self.lines.push(format!("// {name}: {}", made.says()));
        self.keep(&name, &format!("new WebAssembly.Module({with})"));
        if self.random.percent(25) {
            let what = self.pick(&["exports", "imports"]);
            self.say(&format!("WebAssembly.Module.{what}({name})"));
        }
        if !made.sections.is_empty() && self.random.percent(50) {
            let section = self.pick(&["'one'", "''", "'\\u00e9'", "'two'", "undefined"]);
            self.say(&format!(
                "WebAssembly.Module.customSections({name}, {section}).map((one) => [...new Uint8Array(one)])"
            ));
        }
        self.has.modules.push((name.clone(), made.clone()));
        let at = self.has.modules.len() - 1;
        for _ in 0..1 + self.random.below(5) / 4 {
            self.instance(at);
        }
    }

    fn instance(&mut self, at: usize) {
        let (module, made) = self.has.modules[at].clone();
        let name = self.name("i");
        let imports = self.imports(&made);
        if !imports.starts_with('{')
            && made.imports.iter().all(|(module, ..)| ["wasm:js-string", STRINGS].contains(&module.as_str()))
        {
            self.remarks.push("only strings are imported");
        }
        if made.imports.len() > 1 {
            self.remarks.push("several imports");
        }
        self.keep(&name, &format!("new WebAssembly.Instance({module}, {imports})"));
        self.has.instances.push((name.clone(), at));
        let imported = made.imports.iter().filter(|(.., of)| matches!(of, Extern::Func(..))).count();
        for (export, of) in &made.exports {
            let path = format!("{name}?.exports.{export}");
            match of {
                Extern::Func(params, _) => {
                    let is_imported = export[1..].parse().is_ok_and(|i: usize| i < imported);
                    self.has.funcs.push((path, params.clone(), is_imported));
                }
                Extern::Global(t, _) => self.has.globals.push((path, Some(*t))),
                Extern::Memory(_) => self.has.memories.push(path),
                Extern::Table(_, t) => self.has.tables.push((path, Some(*t))),
                Extern::Tag(params) => self.has.tags.push((path, params.clone())),
            }
        }
        if self.random.percent(20) {
            self.say(&format!("{name}.exports"));
        }
    }

    /// A descriptor with what a program can give for each field.
    fn descriptor(&mut self, element: &str) -> String {
        let is_64 = self.random.percent(15);
        let number = |random: &mut Random| {
            let n = *random.pick(&["0", "1", "2", "3", "5"]);
            match (random.below(8), is_64) {
                (0, _) => (*random.pick(VALUES)).to_string(),
                (1, _) => format!("told('n', {n}{})", if is_64 { "n" } else { "" }),
                (_, true) => format!("{n}n"),
                _ => n.to_string(),
            }
        };
        let mut fields = vec![];
        if !element.is_empty() {
            fields.push(format!("element: {element}"));
        }
        if !self.random.percent(5) {
            fields.push(format!("initial: {}", number(self.random)));
        }
        if self.random.percent(50) {
            fields.push(format!("maximum: {}", number(self.random)));
        }
        if is_64 || self.random.percent(10) {
            fields.push(format!("address: {}", if is_64 { "'i64'" } else { "'i32'" }));
        }
        let all = format!("{{ {} }}", fields.join(", "));
        if self.random.percent(20) { format!("noticed('d', {all})") } else { all }
    }

    /// An object that a constructor makes.
    fn construct(&mut self) {
        match self.random.below(10) {
            0 | 1 => {
                let name = self.name("y");
                // Each byte of a memory is there from the start here, so none has thousands of pages.
                let descriptor = self.descriptor("").replace("initial: 65536", "initial: 6");
                self.keep(&name, &format!("new WebAssembly.Memory({descriptor})"));
                self.has.memories.push(name);
            }
            2..=4 => {
                let name = self.name("t");
                let element = self.pick(&[
                    "'anyfunc'",
                    "'externref'",
                    "'externref'",
                    "'i32'",
                    "told('e', 'externref')",
                ]);
                let descriptor = self.descriptor(&element);
                let value = match self.random.below(4) {
                    0 => format!(", given({})", self.any()),
                    1 => ", null".to_string(),
                    _ => String::new(),
                };
                let heap = if element == "'anyfunc'" { Heap::Func } else { Heap::Extern };
                self.keep(&name, &format!("new WebAssembly.Table({descriptor}{value})"));
                self.has.tables.push((name, Some(Ty::Ref { null: true, heap })));
            }
            5..=7 => {
                let name = self.name("g");
                let t = *self.random.pick(&[
                    Ty::I32,
                    Ty::I64,
                    Ty::F32,
                    Ty::F64,
                    Ty::Ref { null: true, heap: Heap::Extern },
                    Ty::Ref { null: true, heap: Heap::Func },
                    Ty::V128,
                ]);
                let value = match self.random.below(5) {
                    0 => String::new(),
                    _ => format!(", given({})", self.of(t)),
                };
                let mutable = match self.random.below(6) {
                    0 => String::new(),
                    1 => format!(", mutable: {}", self.any()),
                    2 => ", mutable: false".to_string(),
                    _ => ", mutable: true".to_string(),
                };
                let value_type = text(t).unwrap_or("'i32'");
                let descriptor = format!("{{ value: {value_type}{mutable} }}");
                let descriptor =
                    if self.random.percent(15) { format!("noticed('d', {descriptor})") } else { descriptor };
                self.keep(&name, &format!("new WebAssembly.Global({descriptor}{value})"));
                self.has.globals.push((name, Some(t)));
            }
            _ => {
                let name = self.name("a");
                let count = self.random.below(3);
                let mut params: Vec<Ty> = (0..count)
                    .map(|_| {
                        *self.random.pick(&[
                            Ty::I32,
                            Ty::I64,
                            Ty::F64,
                            Ty::Ref { null: true, heap: Heap::Extern },
                        ])
                    })
                    .collect();
                let names: Vec<&str> = params.iter().filter_map(|t| text(*t)).collect();
                let list = match self.random.below(10) {
                    0 => {
                        params.clear();
                        self.any()
                    }
                    1 => {
                        // A Set has each name once.
                        let all = std::mem::take(&mut params);
                        for t in all {
                            if !params.contains(&t) {
                                params.push(t);
                            }
                        }
                        format!("new Set([{}])", names.join(", "))
                    }
                    _ => format!("[{}]", names.join(", ")),
                };
                if !list.starts_with('[') {
                    self.remarks.push("parameters in no array");
                }
                self.keep(&name, &format!("new WebAssembly.Tag({{ parameters: {list} }})"));
                self.has.tags.push((name, params));
            }
        }
    }

    /// A call of something that an object of the program has.
    fn call(&mut self) {
        match self.random.below(20) {
            0..=7 if !self.has.funcs.is_empty() => {
                let (f, params, is_imported) = self.random.pick(&self.has.funcs).clone();
                if is_imported {
                    self.remarks.push("a function of the host");
                }
                let mut operands: Vec<String> = params.iter().map(|t| self.of(*t)).collect();
                match self.random.below(12) {
                    0 => drop(operands.pop()),
                    1 => operands.push(self.any()),
                    _ => {}
                }
                let call = format!("{f}({})", operands.join(", "));
                self.say(&call);
            }
            8..=10 if !self.has.tables.is_empty() => {
                let (table, t) = self.random.pick(&self.has.tables).clone();
                let index = self.index();
                let value = match t {
                    Some(t) => self.of(t),
                    None => self.any(),
                };
                if let Some(Ty::Ref { heap: Heap::Exn | Heap::NoExn, .. }) = t {
                    self.remarks.push("a table of exceptions");
                }
                let call = match self.random.below(7) {
                    0 => format!("{table}.length"),
                    1 | 2 => format!("{table}.get({index})"),
                    3 | 4 => format!("{table}.set({index}, given({value}))"),
                    5 => format!("{table}.set({index})"),
                    _ => format!(
                        "{table}.grow({index}{})",
                        if self.random.percent(60) { format!(", given({value})") } else { String::new() }
                    ),
                };
                self.say(&call);
            }
            11..=13 if !self.has.globals.is_empty() => {
                let (global, t) = self.random.pick(&self.has.globals).clone();
                let value = match t {
                    Some(t) => self.of(t),
                    None => self.any(),
                };
                let call = match self.random.below(5) {
                    0 | 1 => format!("{global}.value"),
                    2 => format!("{global}.valueOf()"),
                    _ => format!("((one) => (one.value = {value}, one.value))({global})"),
                };
                self.say(&call);
            }
            14 | 15 if !self.has.memories.is_empty() => {
                let memory = self.random.pick(&self.has.memories).clone();
                let index = self.index();
                let call = match self.random.below(8) {
                    0 | 1 => format!("{memory}.grow({index})"),
                    2 => format!("({memory}.buffer === {memory}.buffer)"),
                    3 => format!("new Uint8Array({memory}.buffer).slice(0, 9)"),
                    4 => format!("(new Uint8Array({memory}.buffer)[3] = 7)"),
                    5 => format!("{memory}.toResizableBuffer().maxByteLength"),
                    6 => format!("{memory}.toFixedLengthBuffer().resizable"),
                    _ => format!("{memory}.buffer.resize({})", self.pick(&["65536", "131072", "0", "1"])),
                };
                self.say(&call);
            }
            16..=18 if !self.has.tags.is_empty() => {
                let (tag, params) = self.random.pick(&self.has.tags).clone();
                if self.has.exceptions.is_empty() || self.random.percent(50) {
                    let name = self.name("x");
                    let given =
                        |t: &Ty, value: String| if *t == Ty::I64 { format!("given({value})") } else { value };
                    let mut payload: Vec<String> = params.iter().map(|t| given(t, self.of(*t))).collect();
                    if self.random.percent(10) {
                        payload.push(self.any());
                        self.remarks.push("a long payload");
                    }
                    let options =
                        self.pick(&["", "", "", ", {}", ", { traceStack: true }", ", undefined", ", 1"]);
                    self.keep(
                        &name,
                        &format!("new WebAssembly.Exception({tag}, [{}]{options})", payload.join(", ")),
                    );
                    self.has.exceptions.push(name);
                } else {
                    let exception = self.random.pick(&self.has.exceptions).clone();
                    let call = match self.random.percent(30) {
                        true => format!("{exception}.is({tag})"),
                        false => format!(
                            "{exception}.getArg({tag}, {})",
                            self.pick(&["0", "1", "2", "'0'", "told('i', 0)"])
                        ),
                    };
                    self.say(&call);
                }
            }
            19 => {
                let object = self.object();
                let other = self.object();
                let method = self.pick(&[
                    "WebAssembly.Table.prototype.get",
                    "WebAssembly.Memory.prototype.grow",
                    "WebAssembly.Global.prototype.valueOf",
                    "WebAssembly.Exception.prototype.is",
                ]);
                self.say(&format!("{method}.call({object}, {other})"));
            }
            _ => {
                let object = self.object();
                let call = match self.random.below(4) {
                    0 => format!("{object}[Symbol.toStringTag]"),
                    1 => format!("Object.isFrozen({object})"),
                    _ => object,
                };
                self.say(&call);
            }
        }
    }

    /// A place in a table, or by how much something grows.
    fn index(&mut self) -> String {
        match self.random.below(12) {
            0 => self.any(),
            1 => self.pick(&["0n", "1n"]),
            2 => "told('x', 1)".to_string(),
            _ => self.pick(&["0", "0", "1", "1", "2", "3", "5"]),
        }
    }
}

/// A string literal that says it in ASCII: the shells differ in how they read a line.
fn quoted(text: &str) -> String {
    let unit = |unit: u16| match char::from_u32(u32::from(unit)) {
        Some(c @ ('"' | '\\')) => format!("\\{c}"),
        Some(c) if c == ' ' || c.is_ascii_graphic() => c.to_string(),
        _ => format!("\\u{unit:04x}"),
    };
    format!("\"{}\"", text.encode_utf16().map(unit).collect::<String>())
}

/// The descriptor of a memory or a table of this size, with what stands in front of it.
fn descriptor(before: &str, is_64: bool, min: u64, max: Option<u64>) -> String {
    let (n, address) = if is_64 { ("n", ", address: 'i64'") } else { ("", "") };
    let max = max.map(|max| format!(", maximum: {max}{n}")).unwrap_or_default();
    format!("{{ {before}initial: {min}{n}{max}{address} }}")
}

/// A program, in lines.
pub fn program(random: &mut Random) -> Vec<String> {
    let mut writer = Writer { random, has: Has::default(), lines: vec![], made: 0, remarks: vec![] };
    for _ in 0..writer.random.below(3) {
        writer.construct();
    }
    writer.module();
    for _ in 0..3 + writer.random.below(14) {
        match writer.random.below(16) {
            0 => writer.module(),
            1 | 2 => writer.construct(),
            _ => writer.call(),
        }
    }
    writer.lines
}
