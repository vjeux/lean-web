//! What OpenSSL calls things, from its own files (spec 021 FR25, DEC-15): its objects, the texts of its errors, the algorithms that it gives itself when it begins, those of its provider with what each says of itself and the
//! parameters that it takes, its kinds of keys, its curves, and the results of a verification. They stand there as tables of C, or in functions that give nothing but a table, and the preprocessor and the parser that read Node's
//! own C++ read them. The pinned release says the same when an addon asks it, which is the comparison (`the_release_says_this_of_openssl`).

use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};
use std::rc::Rc;

use anyhow::{Context as _, Result, bail, ensure};
use processors::in_parallel;

use crate::ast::{Expr, ExprKind, Function, Init, Name, Stmt, StmtKind, Variable};
use crate::parse::Parser;
use crate::preprocess::{Files, Preprocessor};
use crate::source::{Source, statements};
use crate::types::Cx;

/// The name of the input in `external.toml`.
pub const INPUT: &str = "openssl";

/// Where the library is: its files, and those that its build makes for a machine, which Node's source has.
pub struct Places<'a> {
    pub openssl: &'a Path,
    pub node: &'a Path,
}

/// An object (`OBJ_nid2obj(3)`): its number, its two names, and its identifier, which not every one has.
#[derive(Debug, PartialEq, Eq)]
pub struct Object {
    pub nid: u64,
    pub short: String,
    pub long: String,
    pub arcs: Vec<u64>,
}

/// A parameter that somebody takes (`OSSL_PARAM(3)`): its name, the number of its type, and how many bytes it has.
pub type Parameter = (String, u64, u64);

/// What the library does for a name when it begins (`crypto/evp/c_allc.c`, `crypto/evp/c_alld.c`): it adds a method that is older than providers, or another name for one.
#[derive(Debug, PartialEq, Eq)]
pub enum Added {
    /// The numbers that the method says of itself, in the order of `OF_DIGEST` or `OF_CIPHER`.
    Method(Vec<u64>),
    Alias(String, String),
}

/// An algorithm of the provider: its names, its properties, what it says of itself, and the parameters that it takes.
#[derive(Debug, PartialEq, Eq)]
pub struct Provided {
    pub names: Vec<String>,
    pub properties: String,
    /// For a digest the size of a block, its own size and its flags; for a cipher its mode, its flags, the bits of a key, a block and a vector, and whether a call of its own takes a whole text.
    pub says: Vec<u64>,
    /// What somebody can set, in a context or in a key.
    pub takes: Vec<Parameter>,
    /// What can be set when a key is made.
    pub takes_for_new: Vec<Parameter>,
    /// What its errors say of it behind its name; most have nothing.
    pub description: String,
}

/// A kind of key that is older than providers (`struct evp_pkey_asn1_method_st`): its number, the one that it stands for, its flags, and its name in PEM.
#[derive(Debug, PartialEq, Eq)]
pub struct KeyMethod {
    pub nid: u64,
    pub base: u64,
    pub flags: u64,
    pub name: Option<String>,
}

/// A curve: its number, the name that a key says, what is said of it, and NIST's name.
#[derive(Debug, PartialEq, Eq)]
pub struct Curve {
    pub nid: u64,
    pub name: String,
    pub comment: String,
    pub nist: Option<String>,
}

/// A group for Diffie–Hellman with a name: its number in the library, how many bits a private key has when nobody says it, and the numbers in hexadecimal.
#[derive(Debug, PartialEq, Eq)]
pub struct Group {
    pub name: String,
    pub number: u64,
    pub key_length: u64,
    pub p: String,
    pub q: String,
    pub g: String,
}

pub struct Tables {
    pub objects: Vec<Object>,
    /// The objects whose identifier has one number, or none: it has no octets, and they stand in the library's table of identifiers all the same.
    pub bare: Vec<u64>,
    /// The parts of the library that an error can be of.
    pub parts: Vec<(u64, String)>,
    /// A part, a reason there and its text; the part 0 has those that every part has.
    pub reasons: Vec<(u64, u64, String)>,
    pub verifications: Vec<(u64, String)>,
    /// An algorithm for signatures, its digest or 0, and the algorithm of its keys.
    pub signatures: Vec<[u64; 3]>,
    pub digests: Vec<Added>,
    pub null_digest: Vec<u64>,
    pub ciphers: Vec<Added>,
    pub null_cipher: Vec<u64>,
    pub key_methods: Vec<KeyMethod>,
    /// The algorithms of each kind, in the provider's order.
    pub provided: BTreeMap<&'static str, Vec<Provided>>,
    pub curves: Vec<Curve>,
    pub groups: Vec<Group>,
}

/// What the pinned Node is built with for Linux on x86-64 (`openssl_defines_linux-x86_64` in `deps/openssl/config/archs/linux-x86_64/asm/openssl.gypi`), and what its compiler says.
const DEFINES: &[&str] = &[
    "__x86_64__ 1",
    "__x86_64 1",
    "__linux__ 1",
    "__LP64__ 1",
    "__GNUC__ 4",
    "__GNUC_MINOR__ 2",
    "__STDC_VERSION__ 201112L",
    "NDEBUG 1",
    "L_ENDIAN 1",
    "OPENSSL_BUILDING_OPENSSL 1",
    "AES_ASM 1",
    "BSAES_ASM 1",
    "CMLL_ASM 1",
    "GHASH_ASM 1",
    "KECCAK1600_ASM 1",
    "MD5_ASM 1",
    "OPENSSL_CPUID_OBJ 1",
    "OPENSSL_IA32_SSE2 1",
    "POLY1305_ASM 1",
    "RC4_ASM 1",
    "SHA1_ASM 1",
    "SHA256_ASM 1",
    "SHA512_ASM 1",
    "VPAES_ASM 1",
    "WHIRLPOOL_ASM 1",
    "NULL nullptr",
    "INT_MAX 2147483647",
    "SIZE_MAX 18446744073709551615UL",
    "__attribute__(x)",
    "offsetof(t, f) __builtin_offsetof(t, f)",
];

/// The words of C++ that are names in C: the parser reads C++.
const NAMES_IN_C: [&str; 9] =
    ["class", "delete", "final", "namespace", "new", "operator", "private", "template", "this"];

/// Where headers are: in the library, and in Node's source those that its build makes.
const HEADERS: [&str; 5] = [
    "",
    "providers/common/include",
    "providers/implementations/include",
    "providers/fips/include",
    "crypto/evp",
];
const MADE: [&str; 4] = [
    "deps/openssl/config/archs/linux-x86_64/asm/include",
    "deps/openssl/config/archs/linux-x86_64/asm/providers/common/include",
    "deps/openssl/openssl/include",
    "deps/openssl/openssl",
];

/// The kinds of algorithms: the name here, the table in `providers/defltprov.c`, and the functions of an algorithm that say which parameters it takes.
const KINDS: &[(&str, &str, &str, Option<&str>)] = &[
    ("digest", "deflt_digests", "OSSL_FUNC_DIGEST_SETTABLE_CTX_PARAMS", None),
    ("cipher", "deflt_ciphers", "OSSL_FUNC_CIPHER_SETTABLE_CTX_PARAMS", None),
    ("mac", "deflt_macs", "OSSL_FUNC_MAC_SETTABLE_CTX_PARAMS", None),
    ("kdf", "deflt_kdfs", "OSSL_FUNC_KDF_SETTABLE_CTX_PARAMS", None),
    ("random", "deflt_rands", "OSSL_FUNC_RAND_SETTABLE_CTX_PARAMS", None),
    (
        "key",
        "deflt_keymgmt",
        "OSSL_FUNC_KEYMGMT_SETTABLE_PARAMS",
        Some("OSSL_FUNC_KEYMGMT_GEN_SETTABLE_PARAMS"),
    ),
    ("exchange", "deflt_keyexch", "OSSL_FUNC_KEYEXCH_SETTABLE_CTX_PARAMS", None),
    ("signature", "deflt_signature", "OSSL_FUNC_SIGNATURE_SETTABLE_CTX_PARAMS", None),
    ("encryption", "deflt_asym_cipher", "OSSL_FUNC_ASYM_CIPHER_SETTABLE_CTX_PARAMS", None),
    ("encapsulation", "deflt_asym_kem", "OSSL_FUNC_KEM_SETTABLE_CTX_PARAMS", None),
    ("decoder", "deflt_decoder", "OSSL_FUNC_DECODER_SETTABLE_CTX_PARAMS", None),
    ("encoder", "deflt_encoder", "OSSL_FUNC_ENCODER_SETTABLE_CTX_PARAMS", None),
    ("store", "deflt_store", "OSSL_FUNC_STORE_SETTABLE_CTX_PARAMS", None),
];

/// The numbers that other functions of an algorithm have in its table.
const FUNCTIONS: [&str; 3] =
    ["OSSL_FUNC_DIGEST_GET_PARAMS", "OSSL_FUNC_CIPHER_GET_PARAMS", "OSSL_FUNC_CIPHER_CIPHER"];

/// The fields of `struct evp_md_st` and `struct evp_cipher_st` that say something of the method (`include/crypto/evp.h`).
pub const OF_DIGEST: [&str; 5] = ["type", "pkey_type", "md_size", "flags", "block_size"];
pub const OF_CIPHER: [&str; 5] = ["nid", "block_size", "key_len", "iv_len", "flags"];

/// A file with all that it includes.
struct Unit {
    file: String,
    source: Source,
    /// The values of some macros.
    constants: BTreeMap<String, i128>,
}

/// The value of a name in a function whose parameters are all null.
#[derive(Clone)]
enum Value {
    Null,
    Number(i128),
    List(Rc<Vec<Expr>>),
}

fn elements(init: &Init) -> Option<Vec<Expr>> {
    match init {
        Init::Value(Expr { kind: ExprKind::List(all), .. })
        | Init::List(Expr { kind: ExprKind::List(all), .. }) => {
            Some(all.iter().map(|(_, own)| own.clone()).collect())
        }
        _ => None,
    }
}

/// An expression without what only says another type for it, or where it is.
fn bare(e: &Expr) -> &Expr {
    match &e.kind {
        ExprKind::Cast(_, _, own) | ExprKind::Unary("&", own) => bare(own),
        _ => e,
    }
}

/// The name that an expression is: of a function, or of a variable that it leads to.
fn name_in(e: &Expr) -> Option<&str> {
    match &bare(e).kind {
        ExprKind::Name(name) => Some(Name::last(name)),
        _ => None,
    }
}

fn is_null(e: &Expr) -> bool {
    matches!(bare(e).kind, ExprKind::Null | ExprKind::Int(0, _))
}

fn list_in(e: &Expr) -> Result<Vec<&Expr>> {
    match &e.kind {
        ExprKind::List(all) => Ok(all.iter().map(|(_, own)| own).collect()),
        _ => bail!("no list: {e}"),
    }
}

/// The calls in an expression, from the left to the right, each with its callee's name and its arguments.
fn calls_in<'e>(e: &'e Expr, out: &mut Vec<(&'e str, &'e [Expr])>) {
    match &e.kind {
        ExprKind::Call(callee, args) => out.extend(name_in(callee).map(|name| (name, &args[..]))),
        ExprKind::Cast(_, _, own) | ExprKind::Unary(_, own) => calls_in(own, out),
        ExprKind::Binary(_, a, b) => [a, b].into_iter().for_each(|own| calls_in(own, out)),
        _ => {}
    }
}

fn whole(n: i128) -> Result<u64> {
    u64::try_from(n).with_context(|| format!("{n} is no number of a table"))
}

impl Unit {
    /// Reads a file of the library, by its path there. `constants` are macros whose values are asked for.
    fn read(places: &Places, file: &str, constants: &[&str]) -> Result<Unit> {
        // The preprocessor knows its files by their paths from one directory.
        let from_root = |path: PathBuf| -> Result<String> {
            let path = path.to_str().context("a path is no UTF-8")?;
            Ok(path.trim_start_matches('/').to_string())
        };
        let (openssl, node) = (places.openssl.canonicalize()?, places.node.canonicalize()?);
        let own = HEADERS.iter().map(|place| openssl.join(place));
        let includes: Vec<String> =
            own.chain(MADE.iter().map(|place| node.join(place))).map(from_root).collect::<Result<_>>()?;
        let includes: Vec<&str> = includes.iter().map(String::as_str).collect();
        let mut files = Files::default();
        let mut p = Preprocessor::new(Path::new("/"), &includes, &[], &mut files);
        DEFINES.iter().for_each(|line| p.define(line));
        NAMES_IN_C.iter().for_each(|word| p.define(&format!("{word} {word}_")));
        let tokens = p.read(&from_root(openssl.join(file))?).with_context(|| format!("reading {file}"))?;
        let asked: Vec<_> = constants.iter().map(|name| (*name, Rc::new(p.line(name)))).collect();
        let mut source = Source::default();
        source.add(tokens);
        let mut own = Unit { file: file.to_string(), source, constants: BTreeMap::new() };
        for (name, tokens) in asked {
            let e = Parser::new(&tokens, 0, tokens.len(), &own.source.types).expr()?;
            own.constants.insert(name.to_string(), own.number(&e).with_context(|| name.to_string())?);
        }
        Ok(own)
    }

    fn number(&self, e: &Expr) -> Result<i128> {
        self.source
            .number(e, &Cx { file: e.place.file, ..Cx::default() })
            .with_context(|| format!("{}: no number: {e}", self.file))
    }

    fn whole(&self, e: &Expr) -> Result<u64> {
        whole(self.number(e)?)
    }

    fn text(&self, e: &Expr) -> Result<String> {
        match &bare(e).kind {
            ExprKind::Str(bytes) => {
                String::from_utf8(bytes.to_vec()).with_context(|| format!("{}: {e} is no UTF-8", self.file))
            }
            _ => bail!("{}: no text: {e}", self.file),
        }
    }

    fn function(&self, name: &str) -> Option<&Rc<Function>> {
        self.source.functions.get(name)?.iter().find(|f| f.body.is_some())
    }

    /// The elements of a variable with this name, when it is a list.
    fn list_if(&self, name: &str) -> Option<Vec<Expr>> {
        self.source.variables.get(name)?.iter().find_map(|v| elements(&v.init))
    }

    fn list(&self, name: &str) -> Result<Vec<Expr>> {
        self.list_if(name).with_context(|| format!("{}: no list `{name}`", self.file))
    }

    fn body(&self, name: &str) -> Result<(Rc<Function>, Vec<Stmt>)> {
        let of = self.function(name).with_context(|| format!("{}: no function `{name}`", self.file))?;
        let body = of.body.as_ref().context("a body")?;
        let all = statements(body, &self.source.types);
        Ok((of.clone(), all.with_context(|| format!("{}: `{name}`", self.file))?))
    }

    /// The value of an expression in a function, as far as tables need it.
    fn value(&self, e: &Expr, known: &HashMap<Rc<str>, Value>) -> Result<Value> {
        let truth = |v: Value| !matches!(v, Value::Null | Value::Number(0));
        let yes = |b: bool| Ok(Value::Number(i128::from(b)));
        match &e.kind {
            ExprKind::Null => Ok(Value::Null),
            ExprKind::Cast(_, _, own) => self.value(own, known),
            ExprKind::Name(name) => match (known.get(name.last()), self.list_if(name.last())) {
                (Some(value), _) => Ok(value.clone()),
                (None, Some(all)) => Ok(Value::List(Rc::new(all))),
                (None, None) => Ok(Value::Number(self.number(e)?)),
            },
            ExprKind::Unary("!", own) => yes(!truth(self.value(own, known)?)),
            ExprKind::Binary("&&", a, b) => yes(truth(self.value(a, known)?) && truth(self.value(b, known)?)),
            ExprKind::Binary("||", a, b) => yes(truth(self.value(a, known)?) || truth(self.value(b, known)?)),
            // Whether something is null is all that is asked of a list.
            ExprKind::Binary(op @ ("==" | "!="), a, b) if is_null(b) => {
                yes(truth(self.value(a, known)?) == (*op == "!="))
            }
            _ => Ok(Value::Number(self.number(e)?)),
        }
    }

    /// What a function gives whose parameters are all null. It has no loop, and what it tells others is nothing for a table.
    fn run(&self, all: &[Stmt], known: &mut HashMap<Rc<str>, Value>) -> Result<Option<Value>> {
        for stmt in all {
            match &stmt.kind {
                StmtKind::Nothing | StmtKind::Expr(_) => {}
                StmtKind::Decl(locals) => {
                    for local in locals {
                        let value = match (elements(&local.init), &local.init) {
                            (Some(all), _) => Value::List(Rc::new(all)),
                            (None, Init::Value(e)) => self.value(e, known)?,
                            _ => Value::Null,
                        };
                        known.insert(local.name.clone(), value);
                    }
                }
                StmtKind::If { cond, yes, no, .. } => {
                    let holds = !matches!(self.value(cond, known)?, Value::Null | Value::Number(0));
                    let own = if holds { Some(yes) } else { no.as_ref() };
                    if let Some(own) = own
                        && let Some(found) = self.run(std::slice::from_ref(own), known)?
                    {
                        return Ok(Some(found));
                    }
                }
                StmtKind::Block(own) => {
                    if let Some(found) = self.run(own, known)? {
                        return Ok(Some(found));
                    }
                }
                StmtKind::Return(Some(e)) => return Ok(Some(self.value(e, known)?)),
                _ => bail!("{}: a table does not come this way", self.file),
            }
        }
        Ok(None)
    }

    /// An array of parameters, up to the one without a name.
    fn parameters(&self, all: &[Expr]) -> Result<Vec<Parameter>> {
        let mut out = Vec::new();
        for own in all {
            let cells = list_in(own)?;
            let [name, kind, _, size, ..] = cells[..] else { bail!("{}: no parameter: {own}", self.file) };
            if is_null(name) {
                return Ok(out);
            }
            out.push((self.text(name)?, self.whole(kind)?, self.whole(size)?));
        }
        bail!("{}: an array of parameters has no end", self.file)
    }

    /// The arguments of the call of one of `callees` that the function `name` returns.
    fn returned_call(&self, name: &str, callees: &[&str]) -> Result<Vec<Expr>> {
        for stmt in self.body(name)?.1 {
            if let StmtKind::Return(Some(Expr { kind: ExprKind::Call(callee, args), .. })) = stmt.kind
                && name_in(&callee).is_some_and(|name| callees.contains(&name))
            {
                return Ok(args);
            }
        }
        bail!("{}: `{name}` does not return a call of {}", self.file, callees.join(" or "))
    }
}

/// The parameters that somebody takes: these, or those of an algorithm of another kind by its name, over which it stands.
#[derive(Clone)]
enum Takes {
    These(Vec<Parameter>),
    Those(&'static str, String),
}

/// The functions that ask an algorithm of another kind for its parameters, and that kind.
const ASKS: [(&str, &str); 2] = [("kdf_settable_ctx_params", "kdf"), ("mac_settable_ctx_params", "mac")];

/// Where the numbers are that an algorithm says of itself: the arguments of one of these, without the first.
const SAYS: [&str; 3] =
    ["ossl_digest_default_get_params", "ossl_cipher_generic_get_params", "ossl_tdes_get_params"];

/// What a file says of the algorithms that it has, for whoever asks by the names of its functions.
#[derive(Default)]
struct Said {
    /// The tables of functions: each has the names of its functions by their numbers.
    tables: BTreeMap<String, Vec<(i128, String)>>,
    /// What a function gives that says which parameters somebody takes.
    takes: BTreeMap<String, Result<Takes, String>>,
    /// The numbers that a function says of its algorithm.
    says: BTreeMap<String, Result<Vec<u64>, String>>,
}

fn said(unit: &Unit) -> Result<Said> {
    let mut out = Said::default();
    for (name, all) in &unit.source.variables {
        let is_table = |v: &&Rc<Variable>| v.ty.to_string().contains("OSSL_DISPATCH");
        let Some(own) = all.iter().filter(is_table).find_map(|v| elements(&v.init)) else { continue };
        let mut functions = Vec::new();
        for row in &own {
            if let [number, function] = list_in(row)?[..]
                && let Some(function) = name_in(function)
            {
                functions.push((unit.number(number)?, function.to_string()));
            }
        }
        out.tables.insert(name.clone(), functions);
    }
    for (name, _) in unit.source.functions.iter().filter(|(name, _)| unit.function(name).is_some()) {
        if name.contains("settable") {
            let given = || -> Result<Takes> {
                let (of, body) = unit.body(name)?;
                for (function, kind) in ASKS {
                    if name != function
                        && let Ok(args) = unit.returned_call(name, &[function])
                    {
                        return Ok(Takes::Those(kind, unit.text(args.last().context("a name")?)?));
                    }
                }
                let mut known: HashMap<Rc<str>, Value> =
                    of.params.iter().filter_map(|p| Some((p.name.clone()?, Value::Null))).collect();
                match unit.run(&body, &mut known)? {
                    Some(Value::List(all)) => Ok(Takes::These(unit.parameters(&all)?)),
                    Some(Value::Null) => Ok(Takes::These(vec![])),
                    _ => bail!("{}: `{name}` gives no array", unit.file),
                }
            };
            out.takes.insert(name.clone(), given().map_err(|why| format!("{why:#}")));
        }
        if name.ends_with("get_params") {
            let given = || -> Result<Vec<u64>> {
                let args = unit.returned_call(name, &SAYS)?;
                args[1..].iter().map(|e| unit.whole(e)).collect()
            };
            out.says.insert(name.clone(), given().map_err(|why| format!("{why:#}")));
        }
    }
    Ok(out)
}

/// An algorithm in a list of the provider: its names, its properties, and the name of its table of functions.
struct Listed {
    names: String,
    properties: String,
    functions: String,
    description: String,
}

fn listed(unit: &Unit, table: &str) -> Result<Vec<Listed>> {
    let mut out = Vec::new();
    for row in unit.list(table)? {
        let mut cells = list_in(&row)?;
        // A cipher stands there with a function that says whether the machine has it.
        if let ExprKind::List(_) = cells[0].kind {
            cells = list_in(cells[0])?;
        }
        if is_null(cells[0]) {
            return Ok(out);
        }
        out.push(Listed {
            names: unit.text(cells[0])?,
            properties: unit.text(cells[1])?,
            functions: name_in(cells[2])
                .with_context(|| format!("no table of functions: {row}"))?
                .to_string(),
            description: match cells.get(3) {
                Some(cell) if !is_null(cell) => unit.text(cell)?,
                _ => String::new(),
            },
        });
    }
    bail!("{}: `{table}` has no end", unit.file)
}

/// What the files of the provider say of an algorithm in its lists. `those` gives the parameters of an algorithm of another kind.
fn algorithm(
    provider: &Unit,
    all: &[Said],
    own: Listed,
    (takes, takes_for_new): (&str, Option<&str>),
    those: &impl Fn(&str, &str) -> Result<Vec<Parameter>>,
) -> Result<Provided> {
    let at = all.iter().find(|said| said.tables.contains_key(&own.functions));
    let at = at.with_context(|| format!("no file of the provider has `{}`", own.functions))?;
    let table = &at.tables[&own.functions];
    let function = |name: &str| {
        let number = provider.constants[name];
        table.iter().find(|(n, _)| *n == number).map(|(_, function)| function)
    };
    // A function of the same file, or else of another one.
    fn of<'s, T>(
        at: &'s Said,
        all: &'s [Said],
        name: &str,
        which: impl Fn(&'s Said) -> &'s BTreeMap<String, Result<T, String>>,
    ) -> Result<&'s T> {
        match which(at).get(name).or_else(|| all.iter().find_map(|said| which(said).get(name))) {
            Some(Ok(given)) => Ok(given),
            Some(Err(why)) => bail!("{why}"),
            None => bail!("no file of the provider has the function `{name}`"),
        }
    }
    let taken = |name: Option<&str>| match name.and_then(function) {
        Some(function) => match of(at, all, function, |said| &said.takes)? {
            Takes::These(all) => Ok(all.clone()),
            Takes::Those(kind, name) => those(kind, name),
        },
        None => Ok(vec![]),
    };
    let mut says = Vec::new();
    for name in &FUNCTIONS[..2] {
        let is_of = takes.starts_with(name.trim_end_matches("_GET_PARAMS"));
        if let Some(function) = function(name).filter(|_| is_of) {
            says.clone_from(of(at, all, function, |said| &said.says)?);
            if name.contains("CIPHER") {
                let whole = provider.constants[FUNCTIONS[2]];
                says.push(u64::from(table.iter().any(|(n, _)| *n == whole)));
            }
        }
    }
    Ok(Provided {
        names: own.names.split(':').map(str::to_string).collect(),
        properties: own.properties,
        says,
        takes: taken(Some(takes))?,
        takes_for_new: taken(takes_for_new)?,
        description: own.description,
    })
}

/// What the methods say of themselves that are older than providers, by the functions that give them (`EVP_aes_128_cbc`). Where the processor decides between two, they say the same.
fn methods(
    unit: &Unit,
    structure: &str,
    fields: &[&str],
) -> Result<BTreeMap<String, Result<Vec<u64>, String>>> {
    // Some files have methods for another machine alone, and then nothing.
    let Some(class) = unit.source.classes.get(structure).and_then(|all| all.first()) else {
        return Ok(BTreeMap::new());
    };
    let place =
        |field: &&str| class.fields.iter().position(|own| own.name.rsplit("::").next() == Some(field));
    let places: Option<Vec<usize>> = fields.iter().map(place).collect();
    let places = places.with_context(|| format!("`{structure}` has other fields"))?;
    let mut out = BTreeMap::new();
    for name in unit.source.functions.keys().filter(|name| name.starts_with("EVP_")) {
        let Some(of) = unit.function(name) else { continue };
        if of.params.iter().any(|p| p.name.is_some()) {
            continue;
        }
        let Ok((_, body)) = unit.body(name) else { continue };
        let Some((Stmt { kind: StmtKind::Return(Some(e)), .. }, before)) = body.split_last() else {
            continue;
        };
        // Some stand in the function itself.
        let own = before.iter().filter_map(|stmt| match &stmt.kind {
            StmtKind::Decl(locals) => Some(locals),
            _ => None,
        });
        let own: HashMap<&str, Vec<Expr>> =
            own.flatten().filter_map(|local| Some((&*local.name, elements(&local.init)?))).collect();
        let one = |e: &Expr| -> Result<Option<Vec<u64>>> {
            let Some(name) = name_in(e) else { return Ok(None) };
            let all = own.get(name).map_or_else(|| unit.list(name), |all| Ok(all.clone()))?;
            places
                .iter()
                .map(|i| all.get(*i).map_or(Ok(0), |own| unit.whole(own)))
                .collect::<Result<_>>()
                .map(Some)
        };
        let found = || -> Result<Vec<u64>> {
            let found = match &bare(e).kind {
                ExprKind::Conditional(_, yes, no) => {
                    let (yes, no) = (one(yes)?, one(no)?);
                    ensure!(no.is_none() || no == yes, "{}: `{name}` gives two that differ", unit.file);
                    yes
                }
                _ => one(e)?,
            };
            found.with_context(|| format!("{}: `{name}` gives no method", unit.file))
        };
        // The release is built without some of them: who asks for one by its name hears what is missing.
        out.insert(name.clone(), found().map_err(|why| format!("{why:#}")));
    }
    Ok(out)
}

/// What the library adds when it begins, in a function that does nothing else.
fn added(unit: &Unit, function: &str, method: &impl Fn(&str) -> Result<Vec<u64>>) -> Result<Vec<Added>> {
    let mut out = Vec::new();
    for stmt in unit.body(function)?.1 {
        let mut calls = Vec::new();
        if let StmtKind::Expr(e) = &stmt.kind {
            calls_in(e, &mut calls);
        }
        out.push(match calls[..] {
            [("EVP_add_cipher" | "EVP_add_digest", [Expr { kind: ExprKind::Call(of, _), .. }])] => {
                Added::Method(method(name_in(of).context("the function of a method")?)?)
            }
            [("OBJ_NAME_add", [name, _, to])] => Added::Alias(unit.text(name)?, unit.text(to)?),
            _ => bail!("{}: `{function}` does something else than to add", unit.file),
        });
    }
    Ok(out)
}

/// The objects, by the rules of `crypto/objects/objects.pl` and `crypto/objects/obj_dat.pl`: a line of `objects.txt` has an identifier, whose first word can be the name of another object, a short name and a long one, and
/// `obj_mac.num` has the number of the object under its name in C.
fn objects(openssl: &Path) -> Result<(Vec<Object>, Vec<u64>)> {
    let read = |file: &str| -> Result<String> {
        let path = openssl.join("crypto/objects").join(file);
        std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))
    };
    let (text, numbers) = (read("objects.txt")?, read("obj_mac.num")?);
    let mut nids: HashMap<&str, u64> = HashMap::new();
    for line in numbers.lines() {
        let line = line.split('#').next().unwrap_or_default();
        if let [name, number] = line.split_whitespace().collect::<Vec<_>>()[..] {
            nids.insert(name, number.parse().with_context(|| format!("obj_mac.num: {line}"))?);
        }
    }
    let in_c = |name: &str| name.replace(['-', '.'], "_");
    let mut arcs: HashMap<String, Vec<u64>> = HashMap::new();
    let identifier = |arcs: &HashMap<String, Vec<u64>>, words: &str| -> Result<Vec<u64>> {
        let mut out = Vec::new();
        for (i, word) in words.split_whitespace().enumerate() {
            match word.parse() {
                Ok(n) => out.push(n),
                Err(_) => {
                    ensure!(i == 0, "`{word}` stands behind a number");
                    out.extend(arcs.get(&in_c(word)).with_context(|| format!("nothing is called `{word}`"))?);
                }
            }
        }
        Ok(out)
    };
    // What is a single word gets no bytes: `obj_dat.pl` looks for a comma.
    let is_whole = |words: &str| words.split_whitespace().count() > 1;
    let mut out = vec![Object { nid: 0, short: "UNDEF".into(), long: "undefined".into(), arcs: vec![] }];
    let mut bare = vec![0];
    let (mut module, mut given) = (String::new(), None);
    for line in text.lines() {
        let at = || format!("objects.txt: {line}");
        if let Some(name) = line.strip_prefix("!module ") {
            module = format!("{}_", in_c(name.trim()));
        } else if line == "!global" {
            module.clear();
        } else if let Some(name) = line.strip_prefix("!Cname ") {
            given = Some(name.trim().to_string());
        } else if let Some(rest) = line.strip_prefix("!Alias ") {
            let (name, of) = rest.trim().split_once(char::is_whitespace).with_context(at)?;
            let name = in_c(&format!("{module}{name}"));
            let (is_whole, of) = (is_whole(of), identifier(&arcs, of).with_context(at)?);
            // An alias that has a number is an object too, and the program says `NULL` for each name that it lacks, as a text.
            if let Some(nid) = nids.get(&*name) {
                let arcs = if is_whole { of.clone() } else { vec![] };
                if !is_whole {
                    bare.push(*nid);
                }
                out.push(Object { nid: *nid, short: "NULL".into(), long: "NULL".into(), arcs });
            }
            arcs.insert(name, of);
            given = None;
        }
        let line = line.split(['!', '#']).next().unwrap_or_default();
        if line.trim().is_empty() {
            continue;
        }
        let cells: Vec<&str> = line.split(':').map(str::trim).collect();
        let cell = |i: usize| cells.get(i).copied().unwrap_or_default();
        let (own, short, long) = (identifier(&arcs, cell(0)).with_context(at)?, cell(1), cell(2));
        let mut first = long.chars();
        let is_word = first.next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
            && first.all(|c| c.is_ascii_alphanumeric() || "_.-".contains(c));
        let name = match given.take() {
            Some(name) => name,
            None if is_word => long.to_string(),
            None if !short.is_empty() => short.to_string(),
            None => long.replace(' ', "_"),
        };
        let name = in_c(&format!("{module}{name}"));
        let nid = *nids.get(&*name).with_context(|| format!("{}: no number for `{name}`", at()))?;
        arcs.insert(name, own.clone());
        if !own.is_empty() && !is_whole(cell(0)) {
            bare.push(nid);
        }
        // One without a name of a kind has the other one for both.
        out.push(Object {
            nid,
            short: if short.is_empty() { long } else { short }.to_string(),
            long: if long.is_empty() { short } else { long }.to_string(),
            arcs: if is_whole(cell(0)) { own } else { vec![] },
        });
    }
    out.sort_by_key(|own| own.nid);
    bare.sort_unstable();
    Ok((out, bare))
}

/// The names of the files of a directory and of those below it that end like this, by their paths from `root`.
fn files_in(root: &Path, directory: &str, ends: &str) -> Result<Vec<String>> {
    let mut out = Vec::new();
    let mut open = vec![directory.to_string()];
    while let Some(own) = open.pop() {
        let path = root.join(&own);
        for entry in std::fs::read_dir(&path).with_context(|| format!("reading {}", path.display()))? {
            let entry = entry?;
            let name = format!("{own}/{}", entry.file_name().to_string_lossy());
            if entry.file_type()?.is_dir() {
                open.push(name);
            } else if name.ends_with(ends) {
                out.push(name);
            }
        }
    }
    out.sort();
    Ok(out)
}

/// What an error says of a part and a reason: `ERR_PACK(lib, func, reason)` of `include/openssl/err.h`.
fn unpacked(n: u64) -> (u64, u64) {
    (n >> 23 & 0xFF, n & 0x7F_FFFF)
}

/// The errors' parts, and the reasons whose texts are there from the beginning: those of all parts, and the tables that `ossl_err_load_crypto_strings` names (`crypto/err/err_all.c`).
#[expect(clippy::type_complexity, reason = "two lists for one caller")]
fn errors(places: &Places) -> Result<(Vec<(u64, String)>, Vec<(u64, u64, String)>)> {
    let texts = |unit: &Unit, table: &str| -> Result<Vec<(u64, u64, String)>> {
        let mut out = Vec::new();
        for row in unit.list(table)? {
            let [number, text] = list_in(&row)?[..] else { bail!("{}: `{table}`: {row}", unit.file) };
            if !is_null(text) {
                let (part, reason) = unpacked(unit.whole(number)?);
                out.push((part, reason, unit.text(text)?));
            }
        }
        Ok(out)
    };
    let of = Unit::read(places, "crypto/err/err.c", &[])?;
    let parts = texts(&of, "ERR_str_libraries")?.into_iter().map(|(part, _, text)| (part, text)).collect();
    let mut reasons = texts(&of, "ERR_str_reasons")?;
    let all = Unit::read(places, "crypto/err/err_all.c", &[])?;
    let mut calls = Vec::new();
    let (_, body) = all.body("ossl_err_load_crypto_strings")?;
    for stmt in &body {
        if let StmtKind::If { cond, .. } = &stmt.kind {
            calls_in(cond, &mut calls);
        }
    }
    let mut files = files_in(places.openssl, "crypto", "err.c")?;
    files.retain(|file| !file.starts_with("crypto/err/"));
    files.extend(files_in(places.openssl, "providers/common", "err.c")?);
    // A file has one table, and the function that loads it.
    let found = in_parallel(&files, |file| -> Result<Option<(String, Vec<(u64, u64, String)>)>> {
        let unit = Unit::read(places, file, &[])?;
        let is_loader = |name: &&String| name.starts_with("ossl_err_load_") && unit.function(name).is_some();
        let Some(loader) = unit.source.functions.keys().find(is_loader) else { return Ok(None) };
        for stmt in unit.body(loader)?.1 {
            if let StmtKind::If { yes, .. } = &stmt.kind
                && let StmtKind::Expr(Expr { kind: ExprKind::Call(callee, args), .. }) = &yes.kind
                && name_in(callee) == Some("ERR_load_strings_const")
            {
                let table = name_in(&args[0]).context("a table")?;
                return Ok(Some((loader.clone(), texts(&unit, table)?)));
            }
        }
        bail!("{file}: `{loader}` loads nothing")
    });
    let found: BTreeMap<String, _> =
        found.into_iter().filter_map(Result::transpose).collect::<Result<_>>()?;
    for (loader, _) in calls {
        if loader != "ossl_err_load_ERR_strings" {
            let all = found.get(loader).with_context(|| format!("no file has `{loader}`"))?;
            // A table can say the same twice, and the last one stands.
            let is_last = |(i, (part, n, _)): &(usize, &(u64, u64, String))| {
                !all[i + 1..].iter().any(|own| (own.0, own.1) == (*part, *n))
            };
            reasons.extend(all.iter().enumerate().filter(is_last).map(|(_, own)| own.clone()));
        }
    }
    Ok((parts, reasons))
}

/// What an algorithm for signatures is made of: each line of `crypto/objects/obj_xref.txt` has the names in C of three objects, the second of which can be `undef`. They are sorted by the first one's number, as in the table that
/// `crypto/objects/objxref.pl` makes.
fn signatures(openssl: &Path) -> Result<Vec<[u64; 3]>> {
    let read = |file: &str| -> Result<String> {
        let path = openssl.join("crypto/objects").join(file);
        std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))
    };
    signatures_of(&read("obj_xref.txt")?, &read("obj_mac.num")?)
}

fn signatures_of(text: &str, numbers: &str) -> Result<Vec<[u64; 3]>> {
    let lines = |text: &str| -> Vec<Vec<String>> {
        let bare = text.lines().map(|line| line.split('#').next().unwrap_or_default());
        bare.map(|line| line.split_whitespace().map(String::from).collect())
            .filter(|own: &Vec<_>| !own.is_empty())
            .collect()
    };
    let mut nids: HashMap<String, u64> = HashMap::from([("undef".into(), 0)]);
    for line in lines(numbers) {
        let [name, number] = &line[..] else { bail!("obj_mac.num: {}", line.join(" ")) };
        nids.insert(name.clone(), number.parse()?);
    }
    let mut out = Vec::new();
    for line in lines(text) {
        let [one, digest, key] = &line[..] else { bail!("obj_xref.txt: {}", line.join(" ")) };
        let number = |name: &String| {
            nids.get(name).copied().with_context(|| format!("obj_xref.txt: no number for `{name}`"))
        };
        out.push([number(one)?, number(digest)?, number(key)?]);
    }
    out.sort_unstable();
    Ok(out)
}

/// What `X509_verify_cert_error_string` says of each result of a verification.
fn verifications(places: &Places) -> Result<Vec<(u64, String)>> {
    let of = Unit::read(places, "crypto/x509/x509_txt.c", &[])?;
    let (_, body) = of.body("X509_verify_cert_error_string")?;
    let mut out = Vec::new();
    for stmt in &body {
        let StmtKind::Switch { body, .. } = &stmt.kind else { continue };
        let StmtKind::Block(all) = &body.kind else { bail!("a switch without a block") };
        let mut case = None;
        for stmt in all {
            match &stmt.kind {
                StmtKind::Case(e) => case = Some(of.whole(e)?),
                StmtKind::Return(Some(e)) => {
                    out.push((case.take().context("a text without a case")?, of.text(e)?));
                }
                // What is said of every other number.
                StmtKind::Default => break,
                _ => bail!("{}: a case does something else than to give a text", of.file),
            }
        }
    }
    out.sort();
    Ok(out)
}

/// The curves, in the library's order.
fn curves(places: &Places) -> Result<Vec<Curve>> {
    let (of, names) = (
        Unit::read(places, "crypto/ec/ec_curve.c", &[])?,
        Unit::read(places, "crypto/evp/ec_support.c", &[])?,
    );
    let named = |list: &str| -> Result<HashMap<u64, String>> {
        let one = |row: &Expr| {
            let [name, nid] = list_in(row)?[..] else { bail!("no name of a curve: {row}") };
            Ok((names.whole(nid)?, names.text(name)?))
        };
        names.list(list)?.iter().map(one).collect()
    };
    let (own, nist) = (named("curve_list")?, named("nist_curves")?);
    let one = |row: &Expr| -> Result<Curve> {
        let cells = list_in(row)?;
        let [nid, .., comment] = cells[..] else { bail!("no curve: {row}") };
        let nid = of.whole(nid)?;
        let name = own.get(&nid).with_context(|| format!("a curve without a name: {row}"))?.clone();
        Ok(Curve { nid, name, comment: of.text(comment)?, nist: nist.get(&nid).cloned() })
    };
    of.list("curve_list")?.iter().map(one).collect()
}

/// The groups for Diffie–Hellman, in the library's order. Each number is a list of its words of 64 bits, the least one first.
fn groups(places: &Places) -> Result<Vec<Group>> {
    let (of, numbers) =
        (Unit::read(places, "crypto/ffc/ffc_dh.c", &[])?, Unit::read(places, "crypto/bn/bn_dh.c", &[])?);
    let number = |cell: &Expr| -> Result<String> {
        let name = name_in(cell).with_context(|| format!("no number with a name: {cell}"))?;
        let name = name.strip_prefix("ossl_bignum_").unwrap_or(name);
        if name == "const_2" {
            return Ok("2".into());
        }
        let words = numbers.list(name)?;
        let words: Vec<u64> = words.iter().map(|word| numbers.whole(word)).collect::<Result<_>>()?;
        let digits: String = words.iter().rev().map(|word| format!("{word:016x}")).collect();
        Ok(digits.trim_start_matches('0').to_string())
    };
    let one = |row: &Expr| -> Result<Group> {
        let [name, uid, _, key_length, p, q, g] = list_in(row)?[..] else { bail!("no group: {row}") };
        let (name, uid, key_length) = (of.text(name)?, of.whole(uid)?, of.whole(key_length)?);
        Ok(Group { name, number: uid, key_length, p: number(p)?, q: number(q)?, g: number(g)? })
    };
    of.list("dh_named_groups")?.iter().map(one).collect()
}

/// The kinds of keys that are older than providers, in the order of `crypto/asn1/standard_methods.h`.
fn key_methods(places: &Places) -> Result<Vec<KeyMethod>> {
    let files = ["rsa/rsa_ameth.c", "dh/dh_ameth.c", "dsa/dsa_ameth.c", "ec/ec_ameth.c", "ec/ecx_meth.c"];
    let units: Vec<Unit> =
        files.iter().map(|file| Unit::read(places, &format!("crypto/{file}"), &[])).collect::<Result<_>>()?;
    let list = Unit::read(places, "crypto/asn1/ameth_lib.c", &[])?;
    let one = |row: &Expr| -> Result<KeyMethod> {
        let (name, place) = match &bare(row).kind {
            ExprKind::Index(own, i) => (name_in(own), usize::try_from(list.whole(i)?)?),
            _ => (name_in(row), 0),
        };
        let name = name.with_context(|| format!("no method: {row}"))?;
        let found = units.iter().find_map(|unit| Some((unit, unit.list_if(name)?)));
        let (of, all) = found.with_context(|| format!("no file has `{name}`"))?;
        // One of several stands in a list of its own.
        let cells: Vec<&Expr> = match &all[0].kind {
            ExprKind::List(_) => list_in(&all[place])?,
            _ => all.iter().collect(),
        };
        let [nid, base, flags, ref rest @ ..] = cells[..] else { bail!("{}: no method `{name}`", of.file) };
        Ok(KeyMethod {
            nid: of.whole(nid)?,
            base: of.whole(base)?,
            flags: of.whole(flags)?,
            name: rest.first().filter(|own| !is_null(own)).map(|own| of.text(own)).transpose()?,
        })
    };
    list.list("standard_methods")?.iter().map(one).collect()
}

impl Tables {
    pub fn read(places: &Places) -> Result<Tables> {
        // The provider's lists, and what its files say.
        let asked: Vec<&str> =
            KINDS.iter().flat_map(|k| [Some(k.2), k.3]).flatten().chain(FUNCTIONS).collect();
        let provider = Unit::read(places, "providers/defltprov.c", &asked)?;
        let mut files = files_in(places.openssl, "providers/implementations", ".c")?;
        // Where the bytes of a seed come from on each system: no algorithm stands there.
        files.retain(|file| !file.contains("/seeding/"));
        let all = in_parallel(&files, |file| said(&Unit::read(places, file, &[])?));
        let all: Vec<Said> = all.into_iter().collect::<Result<_>>()?;
        let mut provided: BTreeMap<&str, Vec<Provided>> = BTreeMap::new();
        for (kind, table, takes, takes_for_new) in KINDS {
            let those = |kind: &str, name: &str| {
                let is_it = |own: &&Provided| own.names.iter().any(|n| n == name);
                let of = provided.get(kind).and_then(|all| all.iter().find(is_it));
                Ok(of.with_context(|| format!("no {kind} `{name}`"))?.takes.clone())
            };
            let all = listed(&provider, table)?
                .into_iter()
                .map(|own| algorithm(&provider, &all, own, (takes, *takes_for_new), &those))
                .collect::<Result<Vec<_>>>()?;
            provided.insert(*kind, all);
        }

        // The methods that are older.
        let mut files = files_in(places.openssl, "crypto/evp", ".c")?;
        files.retain(|file| ["/e_", "/legacy_", "/m_null"].iter().any(|own| file.contains(own)));
        files.push("crypto/sm3/legacy_sm3.c".to_string());
        let found = in_parallel(&files, |file| {
            let of = Unit::read(places, file, &[])?;
            if file.contains("/e_") {
                methods(&of, "evp_cipher_st", &OF_CIPHER)
            } else {
                methods(&of, "evp_md_st", &OF_DIGEST)
            }
        });
        let mut older: BTreeMap<String, Result<Vec<u64>, String>> = BTreeMap::new();
        for own in found {
            older.extend(own?);
        }
        let method = |name: &str| -> Result<Vec<u64>> {
            match older.get(name) {
                Some(Ok(found)) => Ok(found.clone()),
                Some(Err(why)) => bail!("{why}"),
                None => bail!("no method `{name}` in crypto/evp"),
            }
        };
        let all_added =
            |file: &str, function: &str| added(&Unit::read(places, file, &[])?, function, &method);
        let (parts, reasons) = errors(places)?;
        let (objects, bare) = objects(places.openssl)?;
        Ok(Tables {
            objects,
            bare,
            parts,
            reasons,
            verifications: verifications(places)?,
            signatures: signatures(places.openssl)?,
            digests: all_added("crypto/evp/c_alld.c", "openssl_add_all_digests_int")?,
            null_digest: method("EVP_md_null")?,
            ciphers: all_added("crypto/evp/c_allc.c", "openssl_add_all_ciphers_int")?,
            null_cipher: method("EVP_enc_null")?,
            key_methods: key_methods(places)?,
            provided,
            curves: curves(places)?,
            groups: groups(places)?,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::signatures_of;

    /// spec 021 FR25: an algorithm for signatures has the numbers of its digest and of its keys' algorithm, and 0 for a digest that is `undef`; they stand in the order of their numbers, and a name without a number is an error.
    #[test]
    fn signatures_are_read_by_their_names() {
        let numbers = "rsa\t6\nmd5\t4 # a remark\nmd5WithRSA\t8\nED25519\t1087\n";
        let text = "# by hand\n\nED25519\t\t    undef\tED25519\nmd5WithRSA\tmd5\trsa\n";
        assert_eq!(signatures_of(text, numbers).unwrap(), [[8, 4, 6], [1087, 0, 1087]]);
        assert!(
            signatures_of("sha1WithRSA\tmd5\trsa\n", numbers)
                .unwrap_err()
                .to_string()
                .contains("no number for `sha1WithRSA`")
        );
        assert!(signatures_of("md5WithRSA\tmd5\n", numbers).is_err());
    }
}
