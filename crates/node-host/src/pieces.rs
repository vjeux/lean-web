//! Between C++ and V8's algorithms: for each function of V8's API that Node's C++ calls, a function of Lean that gives the algorithm what C++ gives, and C++ what the algorithm gives. The declaration in C++ says what
//! each of them is.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use anyhow::{Context, Result, ensure};

use crate::operations::Algorithm;

/// A function that the program calls and that stands elsewhere, as `node-program` lists it (`lean/NodeProgram/Gen/outside.txt`).
#[derive(Clone, Debug)]
pub struct Asked {
    /// Its name in Lean, in the structure of its owner.
    pub name: String,
    /// Its name in C++.
    pub of: String,
    /// The class of its object, when it has one.
    pub class: String,
    /// What it gives, and the types of its parameters.
    pub gives: String,
    pub takes: Vec<String>,
    /// The types of its parameters in Lean.
    pub types: Vec<String>,
    pub ret: String,
}

/// The functions of an owner in the list.
pub fn asked(list: &str, owner: &str) -> Result<Vec<Asked>> {
    let mut out = Vec::new();
    for line in list.lines().filter(|line| !line.starts_with('#')) {
        let cells: Vec<&str> = line.split('\t').collect();
        let [of_owner, name, of, declared, types, ret] = cells[..] else {
            anyhow::bail!("not a line: {line}")
        };
        if of_owner != owner {
            continue;
        }
        let (class, declared) = match declared.split_once(":: ") {
            Some((class, rest)) if !class.contains(' ') || class.contains('<') => (class.trim(), rest),
            _ => ("", declared),
        };
        let (gives, takes) = parts(declared.trim()).with_context(|| of.to_string())?;
        out.push(Asked {
            name: name.to_string(),
            of: of.to_string(),
            class: class.to_string(),
            gives,
            takes,
            types: types.split_whitespace().map(str::to_string).collect(),
            ret: ret.to_string(),
        });
    }
    Ok(out)
}

/// `Local<Value> (Isolate *, int) const`: what it gives, and its parameters.
fn parts(declared: &str) -> Result<(String, Vec<String>)> {
    let declared = declared.replace(" __attribute__((preserve_most))", "");
    let (mut depth, mut angle, mut open, mut group) = (0, 0, 0, None);
    for (i, c) in declared.char_indices() {
        match c {
            '<' => angle += 1,
            '>' => angle -= 1,
            '(' if angle == 0 => {
                if depth == 0 {
                    open = i;
                }
                depth += 1;
            }
            ')' if angle == 0 => {
                depth -= 1;
                if depth == 0 {
                    group = Some((open, i));
                }
            }
            _ => {}
        }
    }
    let (open, close) = group.with_context(|| format!("no parameters in `{declared}`"))?;
    Ok((declared[..open].trim().to_string(), split(&declared[open + 1..close])))
}

fn split(text: &str) -> Vec<String> {
    let (mut out, mut depth, mut one) = (Vec::new(), 0, String::new());
    for c in text.chars() {
        match c {
            '<' | '(' | '[' => depth += 1,
            '>' | ')' | ']' => depth -= 1,
            ',' if depth == 0 => {
                out.push(std::mem::take(&mut one).trim().to_string());
                continue;
            }
            _ => {}
        }
        one.push(c);
    }
    if !one.trim().is_empty() {
        out.push(one.trim().to_string());
    }
    out
}

/// The classes of V8 of which C++ has an object by a pointer, and which is a value of the algorithms.
const OBJECTS: &[&str] = &[
    "AllocationProfile",
    "Allocator",
    "CachedData",
    "CppHeap",
    "CpuProfile",
    "CpuProfiler",
    "HeapProfiler",
    "HeapSnapshot",
    "MicrotaskQueue",
    "Source",
];

/// The structures that C++ fills itself, each with the word in Lean that reads one into a Record.
const READ: &[(&str, &str)] = &[
    ("Source", "sourceAt"),
    ("ScriptCompiler::Source", "sourceAt"),
    ("ScriptOrigin", "originAt"),
    ("NamedPropertyHandlerConfiguration", "handlersAt"),
    ("IndexedPropertyHandlerConfiguration", "handlersAt"),
];

/// The classes of V8 whose objects stand in memory of C++, and whose first word is the number of a Record.
const IN_PLACE: &[&str] = &[
    "HeapCodeStatistics",
    "HeapSpaceStatistics",
    "HeapStatistics",
    "PropertyDescriptor",
    "TryCatch",
    "ValueDeserializer",
    "ValueSerializer",
    "platform::tracing::TracingController",
];

/// The types of numbers.
const NUMBERS: &[&str] = &[
    "int",
    "int32_t",
    "int64_t",
    "uint8_t",
    "uint16_t",
    "uint32_t",
    "uint64_t",
    "unsigned int",
    "size_t",
    "uintptr_t",
    "char",
    "BackingStoreInitializationMode",
    "BackingStoreOnFailureMode",
    "BufferPolicy",
    "CompileOptions",
    "ConstructorBehavior",
    "CppHeapPointerTag",
    "EmbedderDataTypeTag",
    "ExternalPointerTypeTag",
    "GCType",
    "IndexFilter",
    "Int64Representation",
    "IntegrityLevel",
    "KeyCollectionMode",
    "KeyConversionMode",
    "MicrotasksPolicy",
    "NewStringType",
    "NoCacheReason",
    "OnFailure",
    "PropertyAttribute",
    "PropertyFilter",
    "SideEffectType",
    "StackTraceOptions",
    "StackTrace::StackTraceOptions",
    "TimeZoneDetection",
    "WeakCallbackType",
    "WasmMemoryType",
    "ModuleImportPhase",
    "PromiseState",
    "Status",
    "MeasureMemoryExecution",
    "MeasureMemoryMode",
    "SamplingFlags",
    "CpuProfilingMode",
    "CpuProfilingNamingMode",
    "CpuProfilingLoggingMode",
    "CpuProfileSource",
    "ProfilerId",
    "SerializationFormat",
];

/// The types of functions that C++ gives V8 to call, each with the algorithm that calls one.
const CALLBACKS: &[(&str, &str)] = &[
    ("AbortOnUncaughtExceptionCallback", "cpp::aborts"),
    ("AccessorNameGetterCallback", "cpp::nativeGetter"),
    ("AccessorNameSetterCallback", "cpp::nativeSetter"),
    ("AllowWasmCodeGenerationCallback", "cpp::allows"),
    ("BuildEmbedderGraphCallback", "cpp::graph"),
    ("DeserializeContextDataCallback", "cpp::unknown"),
    ("DeserializeInternalFieldsCallback", "cpp::unknown"),
    ("DeserializeAPIWrapperCallback", "cpp::unknown"),
    ("FatalErrorCallback", "cpp::fatal"),
    ("FunctionCallback", "cpp::function"),
    ("GCCallbackWithData", "cpp::collected"),
    ("HostCreateShadowRealmContextCallback", "cpp::shadowRealm"),
    ("HostImportModuleDynamicallyCallback", "cpp::import"),
    ("HostImportModuleWithPhaseDynamicallyCallback", "cpp::importPhase"),
    ("HostInitializeImportMetaObjectCallback", "cpp::importMeta"),
    ("IterationCallback", "cpp::iteration"),
    ("MessageCallback", "cpp::message"),
    ("ModifyCodeGenerationFromStringsCallback2", "cpp::modifyCode"),
    ("NearHeapLimitCallback", "cpp::nearLimit"),
    ("OOMErrorCallback", "cpp::fatal"),
    ("PrepareStackTraceCallback", "cpp::stackTrace"),
    ("PromiseHook", "cpp::promiseHook"),
    ("PromiseRejectCallback", "cpp::rejected"),
    ("WasmStreamingCallback", "cpp::function"),
    ("InterruptCallback", "cpp::interrupt"),
    ("MicrotaskCallback", "cpp::microtask"),
    ("ResolveModuleByIndexCallback", "cpp::resolveByIndex"),
    ("ResolveModuleCallback", "cpp::resolve"),
    ("ResolveSourceByIndexCallback", "cpp::resolveByIndex"),
    ("ResolveSourceCallback", "cpp::resolve"),
    ("v8::BackingStore::DeleterCallback", "cpp::deleter"),
];

/// A type without the words that change nothing here.
fn plain(ty: &str) -> String {
    let ty = ty
        .replace("v8::Local<", "Local<")
        .replace("v8::MaybeLocal<", "MaybeLocal<")
        .replace("v8::Isolate", "Isolate");
    let ty = ty.strip_prefix("const ").unwrap_or(&ty).trim().to_string();
    ty.trim_end_matches(" const").trim().to_string()
}

/// How an argument of C++ becomes a value: the step that does it, and the value.
fn given(ty: &str, x: &str) -> Option<String> {
    let whole = plain(ty);
    let is_reference = whole.ends_with('&');
    let of = whole.trim_end_matches('&').trim();
    Some(if matches!(of, "Isolate *" | "internal::Isolate *") {
        "isolate".to_string()
    } else if (of.starts_with("Local<") || of.starts_with("MaybeLocal<")) && of.ends_with('>')
        || (of.starts_with("PersistentBase<") || of.starts_with("Global<")) && is_reference
    {
        format!("(← atLocal {x})")
    } else if let Some((_, word)) = READ
        .iter()
        .find(|(name, _)| *name == of.trim_end_matches('*').trim() && (is_reference || of.ends_with('*')))
    {
        format!("(← {word} {x})")
    } else if of == "PropertyDescriptor" && is_reference {
        format!("(← atObject {x})")
    } else if of == "bool" {
        format!("(.bool {x})")
    } else if of == "double" {
        format!("(.num {x})")
    } else if NUMBERS.contains(&of) {
        format!("(.math (.int (toInt {x})))")
    } else if let Some((_, kind)) = CALLBACKS.iter().find(|(name, _)| *name == of) {
        format!("(callback n%\"{kind}\" {x})")
    } else if of.strip_suffix(" *").is_some_and(|class| OBJECTS.contains(&class)) {
        format!("(← atObject {x})")
    } else if of.starts_with("std::shared_ptr<") || of.starts_with("std::unique_ptr<") {
        format!("(← atOwner {x})")
    } else if is_reference && OBJECTS.contains(&of) {
        format!("(← atObject {x})")
    } else if of.ends_with('*') || is_reference {
        format!("(ofPtr {x})")
    } else {
        return None;
    })
}

/// What C++ gets of a value: the steps, where `v` is the value and `result` the place of an object that is given.
fn back(ty: &str, ret: &str) -> Option<String> {
    let of = plain(ty);
    Some(if of == "void" {
        "return ()".to_string()
    } else if of.starts_with("Local<") || of.starts_with("MaybeLocal<") {
        "putLocal result v".to_string()
    } else if of == "bool" {
        "truth v".to_string()
    } else if of == "double" {
        "real v".to_string()
    } else if of == "char *" {
        "toText v".to_string()
    } else if of == "void *" {
        "toPtr v".to_string()
    } else if of == "Maybe<bool>" {
        "putMaybe result truth v".to_string()
    } else if of == "Maybe<void>" {
        "putMaybeNothing result v".to_string()
    } else if of == "Maybe<double>" {
        "putMaybe result real v".to_string()
    } else if let Some(inner) = of.strip_prefix("Maybe<").and_then(|rest| rest.strip_suffix('>')) {
        let ty = match inner {
            "int" | "int32_t" => "Int32",
            "int64_t" => "Int64",
            "uint32_t" | "PropertyAttribute" => "UInt32",
            _ => return None,
        };
        format!("putMaybe result (whole : Val → M {ty}) v")
    } else if of.strip_suffix(" *").is_some_and(|class| OBJECTS.contains(&class)) {
        "toObject v".to_string()
    } else if of.starts_with("std::unique_ptr<") {
        "putOwner result v".to_string()
    } else if of.starts_with("std::shared_ptr<") {
        "putShared result v".to_string()
    } else if NUMBERS.contains(&of.as_str()) && ret != "Unit" {
        "whole v".to_string()
    } else {
        return None;
    })
}

/// A type as the old lists of parameters have it in the names of algorithms: `v8::Local<v8::Context>`, `uint64_t`, `char*`.
fn in_a_name(ty: &str) -> String {
    let of = plain(ty).replace(" *", "*").replace("size_t", "uint64_t");
    if of == "int" { "int32_t".to_string() } else { of }
}

/// How alike a function of C++ and the types in the name of an algorithm are.
fn is_alike(own: &str, named: &str) -> bool {
    // Two callbacks that only differ in what they are given.
    if own.ends_with("ByIndexCallback") != named.contains("uint64_t") && own.starts_with("Resolve") {
        return false;
    }
    let strip = |text: &str| {
        let text = text.replace("v8::", "").replace("internal::", "").replace(' ', "").replace("const", "");
        text.replace("size_t", "uint64_t").replace("[]", "*").trim_end_matches('&').to_string()
    };
    let (own, named) = (strip(&in_a_name(own)), strip(named));
    own == named
        || named.ends_with(")*") && !own.contains('<') && !own.ends_with('*')
        || named.starts_with("char[") && own == "char*"
        || own == "uint8_t*" && named == "char*"
}

/// The algorithm of a function.
fn algorithm<'a>(
    f: &Asked,
    all: &'a BTreeMap<String, Vec<&'a Algorithm>>,
) -> std::result::Result<&'a Algorithm, String> {
    let Some(named) = all.get(&f.of) else { return Err("nobody has written it".to_string()) };
    if let [one] = named[..] {
        return Ok(one);
    }
    let count = f.takes.len() + usize::from(!f.class.is_empty());
    let fits = |a: &&&Algorithm| {
        let types =
            a.id.strip_prefix(&f.of)
                .and_then(|rest| rest.strip_prefix('('))
                .and_then(|rest| rest.strip_suffix(')'));
        types.is_some_and(|types| {
            let types = split(types);
            types.len() == f.takes.len()
                && types.iter().zip(&f.takes).all(|(named, own)| is_alike(own, named))
        })
    };
    let fitting: Vec<&&Algorithm> = named.iter().filter(fits).collect();
    match fitting[..] {
        [one] => Ok(one),
        [] => Err(format!("none of {} algorithms takes ({}), of {count}", named.len(), f.takes.join(", "))),
        _ => Err("several algorithms take the same".to_string()),
    }
}

/// A function by hand: its name in Lean, the types of its parameters, and what it gives.
#[derive(Clone, Debug)]
pub struct Hand {
    lean: String,
    types: Vec<String>,
    ret: String,
}

/// The functions by hand, by their names in C++, which the comment on each says: `` /-- `v8::Local::New`, `v8::PersistentBase::Get`: … -/ ``.
fn by_hand(text: &str) -> BTreeMap<String, Vec<Hand>> {
    let mut out: BTreeMap<String, Vec<Hand>> = BTreeMap::new();
    let mut names: Vec<String> = Vec::new();
    for line in text.lines() {
        if let Some(mut rest) = line.strip_prefix("/-- ") {
            names.clear();
            while let Some((name, more)) = rest.strip_prefix('`').and_then(|r| r.split_once('`')) {
                names.push(name.to_string());
                rest = more.strip_prefix(", ").unwrap_or("");
            }
            continue;
        }
        let Some(def) = line.strip_prefix("def ") else { continue };
        let name = def.split_whitespace().next().unwrap_or_default();
        let head = def.split(" := ").next().unwrap_or(def).trim_end_matches(" :=");
        let (binders, ret) = head[name.len()..].rsplit_once(" : M ").unwrap_or(("", ""));
        let mut types = Vec::new();
        for group in binders.split(" (").filter_map(|g| g.trim().trim_start_matches('(').strip_suffix(')')) {
            let Some((own, ty)) = group.split_once(" : ") else { continue };
            types.extend(own.split_whitespace().map(|_| ty.to_string()));
        }
        let hand = Hand { lean: name.to_string(), types, ret: ret.trim().to_string() };
        names.drain(..).for_each(|of| out.entry(of).or_default().push(hand.clone()));
    }
    out
}

/// The module with all pieces, and what is missing, each with why. `by_hand_text` is the Lean by hand.
pub fn module(list: &str, operations: &[Algorithm], by_hand_text: &str) -> Result<(String, String)> {
    let by_hand = by_hand(by_hand_text);
    let mut named: BTreeMap<String, Vec<&Algorithm>> = BTreeMap::new();
    for a in operations {
        named.entry(crate::operations::without_types(&a.id).to_string()).or_default().push(a);
    }
    let functions = asked(list, "v8")?;
    ensure!(!functions.is_empty(), "no function of V8 in the list");
    let (mut out, mut fields) = (String::new(), String::new());
    let mut missing = String::from(
        "# What of V8's API stops with its name (spec 021 FR26), with a tab between: the function in C++, what it is given, and why. `cargo xtask gen node-host` writes this.\n",
    );
    let mut used: BTreeSet<&str> = BTreeSet::new();
    for f in &functions {
        let hand = by_hand.get(&f.of).into_iter().flatten().find(|h| h.types == f.types && h.ret == f.ret);
        if let Some(hand) = hand {
            used.insert(&hand.lean);
            writeln!(fields, "  {} := Hand.{}", f.name, hand.lean)?;
            continue;
        }
        match piece(f, &named) {
            Ok(text) => {
                out += &text;
                writeln!(fields, "  {} := Piece.{}", f.name, f.name)?;
            }
            Err(why) => {
                let args = if f.types.is_empty() {
                    String::new()
                } else {
                    format!("fun{} => ", " _".repeat(f.types.len()))
                };
                writeln!(fields, "  {} := {args}missing {:?}", f.name, f.of)?;
                writeln!(missing, "{}\t{}\t{why}", f.of, f.takes.join(", "))?;
            }
        }
    }
    // A callback whose steps nobody has written is given to V8 all the same, and stops when it is called.
    let named = [&out, by_hand_text].map(|text| text.split("callback n%\"").skip(1)).into_iter().flatten();
    let kinds: BTreeSet<&str> = named.filter_map(|rest| rest.split('"').next()).collect();
    for kind in kinds.into_iter().filter(|kind| operations.iter().all(|a| a.id != **kind)) {
        let of = CALLBACKS.iter().filter(|(_, own)| own == &kind).map(|(ty, _)| *ty).collect::<Vec<_>>();
        writeln!(missing, "{kind}\t{}\tnobody has written how it is called", of.join(", "))?;
    }
    let left: BTreeSet<&str> =
        by_hand.values().flatten().map(|h| h.lean.as_str()).filter(|h| !used.contains(h)).collect();
    ensure!(
        left.is_empty(),
        "by hand, and nobody calls it with these types: {}",
        left.into_iter().collect::<Vec<_>>().join(", ")
    );
    let text = format!(
        "-- Generated by `cargo xtask gen` from Node's source and `spec-data/node-source/`. Do not edit.\nimport NodeHost.Hand.V8\nimport NodeProgram.Gen.Others\n\n/-! What V8 does for Node's C++, each function by its declaration (spec 021 FR26). -/\n\nset_option linter.all false\n\nnamespace NodeHost.Gen\n\nopen Ecma Node.Cpp\n\nvariable [Runner]\n\nnamespace Piece\n\n{out}end Piece\n\n/-- V8, as Node's C++ calls it. -/\ndef v8Api : NodeProgram.Gen.OutsideV8 where\n{fields}\nend NodeHost.Gen\n"
    );
    Ok((text, missing))
}

fn piece(f: &Asked, named: &BTreeMap<String, Vec<&Algorithm>>) -> std::result::Result<String, String> {
    let a = algorithm(f, named)?;
    if a.is_missing() {
        return Err("its steps are not written".to_string());
    }
    let (mut binders, mut given_) = (String::new(), Vec::new());
    let gives = back(&f.gives, &f.ret).ok_or_else(|| format!("it gives `{}`", f.gives))?;
    let mut count = 0;
    let mut param = |name: &str, binders: &mut String| {
        write!(binders, " {name}").expect("a text takes everything");
        count += 1;
    };
    if gives.contains("result") {
        param("result", &mut binders);
    }
    let class = f.class.split('<').next().unwrap_or_default().trim_start_matches("v8::");
    if !f.class.is_empty() {
        param("this", &mut binders);
        let method = f.of.rsplit("::").next().unwrap_or_default();
        let is_beginning = f.of.ends_with(&format!("{class}::{method}")) && class.ends_with(method);
        given_.push(match class {
            "Isolate" => "isolate".to_string(),
            "PersistentBase" | "Global" => "(← atLocal this)".to_string(),
            _ if is_beginning && IN_PLACE.contains(&class) => {
                format!("(← begins n%\"v8::{class} Record\" this)")
            }
            _ if is_beginning => return Err("its object is C++'s own".to_string()),
            _ => "(← atObject this)".to_string(),
        });
    }
    for (i, ty) in f.takes.iter().enumerate() {
        let x = format!("a{i}");
        given_.push(given(ty, &x).ok_or_else(|| format!("it takes `{ty}`"))?);
        param(&x, &mut binders);
    }
    if count != f.types.len() {
        return Err(format!("{count} parameters here and {} there", f.types.len()));
    }
    let least = a.params.iter().filter(|p| p.parts()[0].text() == "required").count();
    if given_.len() < least || given_.len() > a.params.len() {
        return Err(format!("the algorithm takes {} values, and C++ gives {}", a.params.len(), given_.len()));
    }
    let binders: String =
        binders.split_whitespace().zip(&f.types).map(|(x, t)| format!(" ({x} : {t})")).collect();
    Ok(format!(
        "/-- `{}` -/\ndef {}{binders} : M {} := do\n  let v ← call n%{:?} [{}]\n  {gives}\n\n",
        f.of.replace("-/", "- /"),
        f.name,
        f.ret,
        a.id,
        given_.join(", ")
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::operations::of_text;

    const STEPS: &str = "\
clause v8-object.h

  operation v8::Object::Get(v8::Local<v8::Context>, v8::Local<v8::Value>)(object, context, key)
    return Get(object, key)

  operation v8::Object::Get(v8::Local<v8::Context>, uint32_t)(object, context, index)
    return Get(object, ! ToString(#toNumber(index)))

  operation v8::Object::Has(object, context, key)
    untranscribed

  operation v8::Isolate::SetMessages(isolate, callback)
    return ~unused~
";

    fn line(name: &str, of: &str, declared: &str, types: &str, ret: &str) -> String {
        format!("v8\t{name}\t{of}\t{declared}\t{types}\t{ret}\n")
    }

    /// spec 021 FR26: the declaration in C++ says what an algorithm is given and what becomes of its value. Of several with one name it is the one with these types; what has no steps stops with its name, and is
    /// in the list of what is to be written, and so is a callback that no steps call.
    #[test]
    fn a_declaration_says_what_is_given() {
        let operations = of_text(STEPS).unwrap();
        let list = [
            "# a remark\n".to_string(),
            "c\tabort\tabort\tvoid ()\t\tUnit\n".to_string(),
            line(
                "v8_Object_Get",
                "v8::Object::Get",
                "v8::Object:: MaybeLocal<Value> (Local<Context>, uint32_t)",
                "Ptr Ptr Ptr UInt32",
                "Unit",
            ),
            line(
                "v8_Object_Has",
                "v8::Object::Has",
                "v8::Object:: Maybe<bool> (Local<Context>, Local<Value>)",
                "Ptr Ptr Ptr Ptr",
                "Unit",
            ),
            line(
                "v8_Isolate_SetMessages",
                "v8::Isolate::SetMessages",
                "v8::Isolate:: void (GCCallbackWithData)",
                "Ptr Ptr",
                "Unit",
            ),
            line(
                "v8_HandleScope_end",
                "v8::HandleScope::~HandleScope",
                "v8::HandleScope:: void () noexcept",
                "Ptr",
                "Unit",
            ),
        ];
        let hand = "/-- `v8::HandleScope::~HandleScope`: nothing. -/\ndef ends (_this : Ptr) : M Unit := return ()\n";
        let (text, missing) = module(&list.concat(), &operations, hand).unwrap();
        let get = "def v8_Object_Get (result : Ptr) (this : Ptr) (a0 : Ptr) (a1 : UInt32) : M Unit := do\n  let v ← call n%\"v8::Object::Get(v8::Local<v8::Context>, uint32_t)\" \
                   [(← atObject this), (← atLocal a0), (.math (.int (toInt a1)))]\n  putLocal result v\n";
        assert!(text.contains(get), "{text}");
        let fields = "  v8_Object_Get := Piece.v8_Object_Get\n  v8_Object_Has := fun _ _ _ _ => missing \"v8::Object::Has\"\n  \
                      v8_Isolate_SetMessages := Piece.v8_Isolate_SetMessages\n  v8_HandleScope_end := Hand.ends\n";
        assert!(text.contains(fields), "{text}");
        let missing: Vec<&str> = missing.lines().skip(1).collect();
        assert_eq!(
            missing,
            [
                "v8::Object::Has\tLocal<Context>, Local<Value>\tits steps are not written",
                "cpp::collected\tGCCallbackWithData\tnobody has written how it is called"
            ]
        );
        // What is by hand and nobody asks for is an error, for its comment names another function then.
        let other = hand.replace("Ptr)", "UInt64)");
        assert!(
            module(&list.concat(), &operations, &other)
                .unwrap_err()
                .to_string()
                .ends_with("these types: ends")
        );
    }

    /// spec 021 FR26: types of C++ as a declaration has them, with types in them.
    #[test]
    fn parameters_are_read() {
        let of = |declared: &str| parts(declared).unwrap();
        let (gives, takes) =
            of("MaybeLocal<Array> (Local<Context>, size_t, std::function<MaybeLocal<v8::Value> ()>)");
        assert_eq!(gives, "MaybeLocal<Array>");
        assert_eq!(takes, ["Local<Context>", "size_t", "std::function<MaybeLocal<v8::Value> ()>"]);
        assert_eq!(of("int64_t () const"), ("int64_t".to_string(), vec![]));
        assert!(
            is_alike("size_t", "uint64_t")
                && is_alike("const char *", "char*")
                && !is_alike("int", "uint32_t")
        );
    }
}
