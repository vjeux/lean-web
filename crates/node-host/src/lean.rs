//! V8's algorithms as modules of Lean, one for each file of the notation, and one that has them all as a program.

use std::collections::BTreeMap;

use anyhow::Result;
use notation::code::{Code, Definitions, Module, atom, define, definition, module, module_of, table};

use crate::operations::{Algorithm, Kind, writer};

/// The namespace of the algorithms.
const NAMESPACE: &str = "NodeHost.Gen";

/// The modules by their paths.
pub type Files = BTreeMap<String, String>;

/// The modules. That each algorithm which one of them calls is somewhere, here or in the standards, is for the program to say when it is linked.
pub fn modules(all: &[Algorithm]) -> Result<Files> {
    let writer = writer()?;
    let mut parts: BTreeMap<String, Definitions> = BTreeMap::new();
    let (mut entries, mut fills) = (Vec::new(), Vec::new());
    for a in all {
        let file = a.at.split(['.', ':']).next().unwrap_or_default();
        let code = a.lean(&writer)?;
        define(&definition(&a.id), "Alg", "", &code, parts.entry(module_of(file)).or_default());
        match a.kind {
            Kind::Fill => fills.push(atom(definition(&a.id))),
            _ => entries.push((a.id.clone(), atom(definition(&a.id)))),
        }
    }
    let mut out = Files::new();
    let mut imports = vec![];
    for (part, definitions) in parts {
        let doc = format!("What V8 does for Node's C++: `{part}` (spec 021 FR26).");
        let text = module(
            &Module {
                imports: vec!["Ecma.Notation.Program".to_string()],
                doc,
                definitions,
                ..Module::default()
            },
            NAMESPACE,
        );
        imports.push(format!("{NAMESPACE}.{part}"));
        out.insert(format!("{part}.lean"), text);
    }
    let program = Code::Fields(vec![("algs", table(entries)), ("fills", Code::List(fills))]);
    let mut definitions = Definitions::new();
    define("v8", "Program", "What V8 does, to be linked with ECMA-262.", &program, &mut definitions);
    let options = vec!["maxRecDepth 100000".to_string()];
    let doc = "All that V8 does for Node's C++ (spec 021 FR26).".to_string();
    out.insert("V8.lean".to_string(), module(&Module { imports, doc, options, definitions }, NAMESPACE));
    Ok(out)
}
