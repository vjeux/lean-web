//! What OpenSSL calls things, as Lean (spec 021 FR25): its objects with their numbers, names and identifiers; the algorithms of its provider, and those that are older; its kinds of keys and its curves; the texts of its errors.
//! `node_source::openssl` reads them from the library's own files at the pinned commit, to which each list here has its link. What the library makes of them when it begins is written by hand in `lean/NodeHost/Openssl/Names.lean`.

use std::fmt::Write as _;

use anyhow::{Result, bail, ensure};
use node_source::openssl::{Added, Parameter, Provided, Tables};

fn list_of<T>(all: &[T], one: impl Fn(&T) -> String) -> String {
    format!("[{}]", all.iter().map(one).collect::<Vec<_>>().join(", "))
}

fn names(all: &[String]) -> String {
    list_of(all, |own| quoted(own))
}

/// Parameters as `Setting` has them.
fn settings(all: &[Parameter]) -> String {
    list_of(all, |(name, kind, size)| format!("({}, {kind}, {size})", quoted(name)))
}

fn numbers(all: &[u64]) -> String {
    all.iter().map(u64::to_string).collect::<Vec<_>>().join(", ")
}

fn maybe(text: Option<&String>) -> String {
    text.map_or("none".to_string(), |text| format!("some {}", quoted(text)))
}

/// The types of the lists.
const TYPES: &str = "/-- An object (`OBJ_nid2obj(3)`): its number in this library, its short and its long name, and its identifier, which not every one has. -/
structure Object where
  nid : Nat
  short : String
  long : String
  arcs : List Nat
deriving Repr, Inhabited

/-- What a digest says of itself that is older than providers: the numbers of its object and of its signature with RSA, its size, its flags, and the size of a block. -/
structure OlderDigest where
  nid : Nat
  signature : Nat
  size : Nat
  flags : Nat
  blockSize : Nat
deriving Repr, Inhabited

/-- What a cipher says of itself that is older than providers: the number of its object, the sizes of a block, a key and a vector, and its flags. -/
structure OlderCipher where
  nid : Nat
  blockSize : Nat
  keySize : Nat
  ivSize : Nat
  flags : Nat
deriving Repr, Inhabited

/-- What the library adds when it begins: a method, or another name and the one that it leads to. -/
inductive Added (α : Type) where
  | method (own : α)
  | alias (name to_ : String)
deriving Repr, Inhabited

/-- A kind of key that is older than providers: the number of its object, the one that it stands for, its flags, and its name in PEM. -/
structure KeyMethod where
  nid : Nat
  base : Nat
  flags : Nat
  name : Option String
deriving Repr, Inhabited

/-- A parameter that an algorithm takes: its name, the number of its type and how many bytes it has (`OSSL_PARAM(3)`). -/
abbrev Setting := String × Nat × Nat

/-- A digest of the provider: its names, its properties, the sizes of a block and of what comes out, its flags `PROV_DIGEST_FLAG_…`, and what a context takes. -/
structure Digest where
  names : List String
  properties : String
  blockSize : Nat
  size : Nat
  flags : Nat
  settings : List Setting
deriving Repr, Inhabited

/-- A cipher of the provider: its names, its properties, its mode `EVP_CIPH_…_MODE`, its flags `PROV_CIPHER_FLAG_…`, the bits of a key, a block and a vector, whether a function of its own takes a whole text, and what a context takes. -/
structure Cipher where
  names : List String
  properties : String
  mode : Nat
  flags : Nat
  keyBits : Nat
  blockBits : Nat
  ivBits : Nat
  isWhole : Bool
  settings : List Setting
deriving Repr, Inhabited

/-- Another algorithm of the provider: its names, its properties, what a context takes, and what its errors say of it. What reads or writes keys has the names of the keys, and its properties say from what or to what. -/
structure Algorithm where
  names : List String
  properties : String
  settings : List Setting
  description : String
deriving Repr, Inhabited

/-- A kind of key of the provider: its names, its properties, what a key takes, what the making of one takes, and what its errors say of it. -/
structure KeyKind where
  names : List String
  properties : String
  settings : List Setting
  forNew : List Setting
  description : String
deriving Repr, Inhabited

/-- A curve: its number, the name that a key says, what is said of it, and NIST's name for it if it has one. -/
structure Curve where
  nid : Nat
  name : String
  comment : String
  nist : Option String
deriving Repr, Inhabited

/-- A group for Diffie–Hellman with a name: its number in the library, how many bits a private key has when nobody says it, and the prime, the order and the generator. -/
structure Group where
  name : String
  number : Nat
  keyLength : Nat
  (p q g : Nat)
deriving Repr, Inhabited

";

fn added(all: &[Added]) -> Vec<String> {
    let one = |own: &Added| match own {
        Added::Method(says) => format!(".method ⟨{}⟩", numbers(says)),
        Added::Alias(name, to) => format!(".alias {} {}", quoted(name), quoted(to)),
    };
    all.iter().map(one).collect()
}

fn provided(kind: &str, own: &Provided) -> Result<String> {
    let (all, takes) = (format!("{}, {}", names(&own.names), quoted(&own.properties)), settings(&own.takes));
    Ok(match (kind, &own.says[..]) {
        ("digest", [block, size, flags]) => format!("⟨{all}, {block}, {size}, {flags}, {takes}⟩"),
        ("cipher", [says @ .., whole]) if says.len() == 5 => {
            format!("⟨{all}, {}, {}, {takes}⟩", numbers(says), *whole == 1)
        }
        ("digest" | "cipher", says) => bail!("{all} says {says:?} of itself"),
        ("key", _) => {
            format!("⟨{all}, {takes}, {}, {}⟩", settings(&own.takes_for_new), quoted(&own.description))
        }
        _ => format!("⟨{all}, {takes}, {}⟩", quoted(&own.description)),
    })
}

/// The lists of the provider: a kind, the name of the list, the type of an element, the list's name in C, and what it has.
const PROVIDED: [(&str, &str, &str, &str, &str); 13] = [
    ("digest", "digests", "Digest", "deflt_digests", "The digests"),
    ("cipher", "ciphers", "Cipher", "deflt_ciphers", "The ciphers"),
    ("mac", "macs", "Algorithm", "deflt_macs", "The message authentication codes"),
    ("kdf", "derivations", "Algorithm", "deflt_kdfs", "The key derivations"),
    ("random", "generators", "Algorithm", "deflt_rands", "What makes random numbers"),
    ("key", "keys", "KeyKind", "deflt_keymgmt", "The kinds of keys"),
    ("exchange", "exchanges", "Algorithm", "deflt_keyexch", "The key exchanges"),
    ("signature", "signatures", "Algorithm", "deflt_signature", "The signatures"),
    ("encryption", "encryptions", "Algorithm", "deflt_asym_cipher", "The ciphers with a public key"),
    ("encapsulation", "encapsulations", "Algorithm", "deflt_asym_kem", "The key encapsulations"),
    ("decoder", "decoders", "Algorithm", "deflt_decoder", "What reads keys"),
    ("encoder", "encoders", "Algorithm", "deflt_encoder", "What writes keys"),
    ("store", "stores", "Algorithm", "deflt_store", "What opens an address"),
];

/// The modules, by their names. `at` is the address of the library's files at the pinned commit.
pub fn modules(tables: &Tables, at: &str) -> Result<Vec<(String, String)>> {
    let link = |file: &str| format!("[`{file}`]({at}{file})");
    let mut of_names = String::from(TYPES);
    let objects: Vec<String> = tables
        .objects
        .iter()
        .map(|own| {
            format!("⟨{}, {}, {}, [{}]⟩", own.nid, quoted(&own.short), quoted(&own.long), numbers(&own.arcs))
        })
        .collect();
    let doc = format!(
        "The objects, by their numbers: {} with the numbers of {}.",
        link("crypto/objects/objects.txt"),
        link("crypto/objects/obj_mac.num")
    );
    of_names += &list("objects", "Object", &doc, &objects)?;
    writeln!(
        of_names,
        "/-- The objects whose identifier has one number or none, and so no octets: {}. -/\ndef bareObjects : List Nat := [{}]\n",
        link("crypto/objects/objects.txt"),
        numbers(&tables.bare)
    )?;
    let signatures: Vec<String> =
        tables.signatures.iter().map(|[a, b, c]| format!("({a}, {b}, {c})")).collect();
    let doc = format!(
        "The algorithms for signatures, by their numbers, each with its digest, or 0, and the algorithm of its keys: {}.",
        link("crypto/objects/obj_xref.txt")
    );
    of_names += &list("signatureParts", "(Nat × Nat × Nat)", &doc, &signatures)?;
    let doc = format!(
        "The digests and their other names, in the order in which the library adds them: {}.",
        link("crypto/evp/c_alld.c")
    );
    of_names += &list("addedDigests", "Added OlderDigest", &doc, &added(&tables.digests))?;
    writeln!(
        of_names,
        "/-- `EVP_md_null()`: {}. -/\ndef nullDigest : OlderDigest := ⟨{}⟩\n",
        link("crypto/evp/m_null.c"),
        numbers(&tables.null_digest)
    )?;
    let doc = format!(
        "The ciphers and their other names, in the order in which the library adds them: {}.",
        link("crypto/evp/c_allc.c")
    );
    of_names += &list("addedCiphers", "Added OlderCipher", &doc, &added(&tables.ciphers))?;
    writeln!(
        of_names,
        "/-- `EVP_enc_null()`: {}. -/\ndef nullCipher : OlderCipher := ⟨{}⟩\n",
        link("crypto/evp/e_null.c"),
        numbers(&tables.null_cipher)
    )?;
    let methods: Vec<String> = tables
        .key_methods
        .iter()
        .map(|own| format!("⟨{}, {}, {}, {}⟩", own.nid, own.base, own.flags, maybe(own.name.as_ref())))
        .collect();
    let doc = format!(
        "The kinds of keys that are older than providers, in the order of {}.",
        link("crypto/asn1/standard_methods.h")
    );
    of_names += &list("keyMethods", "KeyMethod", &doc, &methods)?;
    for (kind, name, element, in_c, what) in PROVIDED {
        let all = tables.provided.get(kind).map_or(&[][..], Vec::as_slice);
        let all = all.iter().map(|own| provided(kind, own)).collect::<Result<Vec<_>>>()?;
        let doc =
            format!("{what} of the provider, in its order: `{in_c}` in {}.", link("providers/defltprov.c"));
        of_names += &list(name, element, &doc, &all)?;
    }
    let curves: Vec<String> = tables
        .curves
        .iter()
        .map(|own| {
            let (name, comment) = (quoted(&own.name), quoted(&own.comment));
            format!("⟨{}, {name}, {comment}, {}⟩", own.nid, maybe(own.nist.as_ref()))
        })
        .collect();
    let doc = format!(
        "The curves, in the order of `EC_get_builtin_curves(3)`: {}, with their names in {}.",
        link("crypto/ec/ec_curve.c"),
        link("crypto/evp/ec_support.c")
    );
    of_names += &list("curves", "Curve", &doc, &curves)?;
    let groups: Vec<String> = tables
        .groups
        .iter()
        .map(|own| {
            let (name, number, length) = (quoted(&own.name), own.number, own.key_length);
            format!("⟨{name}, {number}, {length}, 0x{}, 0x{}, 0x{}⟩", own.p, own.q, own.g)
        })
        .collect();
    let doc = format!(
        "The groups for Diffie–Hellman that have a name: {}, with the numbers in {}.",
        link("crypto/ffc/ffc_dh.c"),
        link("crypto/bn/bn_dh.c")
    );
    of_names += &list("groups", "Group", &doc, &groups)?;

    let mut of_errors = String::new();
    let pair = |(n, text): &(u64, String)| format!("({n}, {})", quoted(text));
    let doc = format!(
        "The parts of the library that an error can be of, by their numbers (`ERR_lib_error_string(3)`): `ERR_str_libraries` in {}.",
        link("crypto/err/err.c")
    );
    of_errors += &list("parts", "(Nat × String)", &doc, &tables.parts.iter().map(pair).collect::<Vec<_>>())?;
    let reasons: Vec<String> =
        tables.reasons.iter().map(|(part, n, text)| format!("({part}, {n}, {})", quoted(text))).collect();
    let doc = format!(
        "The reasons, each with its part and its number there (`ERR_reason_error_string(3)`): `ERR_str_reasons` in {}, of the part 0, which every part has too, and behind them those of each part, in the order of {}.",
        link("crypto/err/err.c"),
        link("crypto/err/err_all.c")
    );
    of_errors += &list("reasons", "(Nat × Nat × String)", &doc, &reasons)?;
    let doc = format!(
        "What `X509_verify_cert_error_string(3)` says of each result of a verification: {}.",
        link("crypto/x509/x509_txt.c")
    );
    of_errors += &list(
        "verifications",
        "(Nat × String)",
        &doc,
        &tables.verifications.iter().map(pair).collect::<Vec<_>>(),
    )?;

    let module = |what: &str, text: &str| {
        format!(
            "-- Generated by `cargo xtask gen node-host` from the files of OpenSSL that each list names. Do not edit.\n\n/-! {what} (spec 021 FR25), under OpenSSL's license: `spec-data/openssl/3.5.10/LICENSE.md`. -/\n\nset_option linter.all false\n\nnamespace NodeHost.Openssl.Gen\n\n{text}end NodeHost.Openssl.Gen\n"
        )
    };
    Ok(vec![
        ("OpensslErrors.lean".to_string(), module("The texts of OpenSSL's errors", &of_errors)),
        (
            "OpensslNames.lean".to_string(),
            module("What OpenSSL calls its objects and its algorithms", &of_names),
        ),
    ])
}

/// A list, in pieces of a hundred where it is a long one: Lean takes much longer for one large literal.
pub fn list(name: &str, element: &str, doc: &str, lines: &[String]) -> Result<String> {
    ensure!(!lines.is_empty(), "nothing stands in the list `{name}`");
    let element = if element.contains(' ') && !element.starts_with('(') {
        format!("({element})")
    } else {
        element.to_string()
    };
    let parts: Vec<&[String]> = lines.chunks(100).collect();
    let mut out = String::new();
    if parts.len() > 1 {
        for (i, part) in parts.iter().enumerate() {
            writeln!(out, "def {name}{i} : List {element} := [\n  {}]\n", part.join(",\n  "))?;
        }
    }
    let whole = match parts.len() {
        1 => format!("[\n  {}]", lines.join(",\n  ")),
        n => (0..n).map(|i| format!("{name}{i}")).collect::<Vec<_>>().join(" ++ "),
    };
    writeln!(out, "/-- {doc} -/\ndef {name} : List {element} := {whole}\n")?;
    Ok(out)
}

/// A text as Lean writes it.
pub fn quoted(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' | '\\' => out.extend(['\\', c]),
            '\n' => out += "\\n",
            '\t' => out += "\\t",
            c => out.push(c),
        }
    }
    out + "\""
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use node_source::openssl::{Curve, Group, KeyMethod, Object};

    use super::*;

    fn some() -> Tables {
        let takes = vec![("key".to_string(), 5, 0)];
        let one = |kind: &str| Provided {
            names: vec!["A".into(), "1.2".into()],
            properties: "provider=default".into(),
            says: match kind {
                "digest" => vec![64, 20, 1],
                "cipher" => vec![2, 4, 128, 64, 32, 1],
                _ => vec![],
            },
            takes: takes.clone(),
            takes_for_new: vec![],
            description: if kind == "key" { "a kind" } else { "" }.into(),
        };
        Tables {
            objects: vec![Object {
                nid: 6,
                short: "rsa\"".into(),
                long: "rsaEncryption".into(),
                arcs: vec![1, 2],
            }],
            bare: vec![0, 181],
            parts: vec![(6, "digital envelope routines".into())],
            reasons: vec![(0, 7, "seven".into()), (6, 100, "bad decrypt".into())],
            verifications: vec![(0, "ok".into())],
            signatures: vec![[7, 3, 6], [912, 0, 912]],
            digests: vec![
                Added::Method(vec![257, 396, 16, 0, 64]),
                Added::Alias("ssl3-md4".into(), "MD4".into()),
            ],
            null_digest: vec![0, 0, 0, 0, 0],
            ciphers: vec![Added::Method(vec![913, 1, 32, 16, 66673])],
            null_cipher: vec![0, 1, 0, 0, 0],
            key_methods: vec![
                KeyMethod { nid: 6, base: 6, flags: 4, name: Some("RSA".into()) },
                KeyMethod { nid: 19, base: 6, flags: 1, name: None },
            ],
            provided: PROVIDED.iter().map(|own| (own.0, vec![one(own.0)])).collect::<BTreeMap<_, _>>(),
            curves: vec![Curve {
                nid: 704,
                name: "secp112r1".into(),
                comment: "a\n\tcurve".into(),
                nist: None,
            }],
            groups: vec![Group {
                name: "group".into(),
                number: 3,
                key_length: 225,
                p: "1f".into(),
                q: "b".into(),
                g: "2".into(),
            }],
        }
    }

    /// spec 021 FR25: each table becomes a list with its link, and an empty one is refused.
    #[test]
    fn openssl_s_tables_become_lists() {
        let made = modules(&some(), "https://example.org/c0/").unwrap();
        let (errors, names) = (&made[0].1, &made[1].1);
        for (text, has) in [
            (names, "def objects : List Object := [\n  ⟨6, \"rsa\\\"\", \"rsaEncryption\", [1, 2]⟩]"),
            (names, "[`crypto/objects/objects.txt`](https://example.org/c0/crypto/objects/objects.txt)"),
            (names, "def bareObjects : List Nat := [0, 181]"),
            (names, "def signatureParts : List (Nat × Nat × Nat) := [\n  (7, 3, 6),\n  (912, 0, 912)]"),
            (
                names,
                "def addedDigests : List (Added OlderDigest) := [\n  .method ⟨257, 396, 16, 0, 64⟩,\n  .alias \"ssl3-md4\" \"MD4\"]",
            ),
            (names, "def nullCipher : OlderCipher := ⟨0, 1, 0, 0, 0⟩"),
            (names, "  ⟨6, 6, 4, some \"RSA\"⟩,\n  ⟨19, 6, 1, none⟩]"),
            (
                names,
                "def digests : List Digest := [\n  ⟨[\"A\", \"1.2\"], \"provider=default\", 64, 20, 1, [(\"key\", 5, 0)]⟩]",
            ),
            (
                names,
                "def ciphers : List Cipher := [\n  ⟨[\"A\", \"1.2\"], \"provider=default\", 2, 4, 128, 64, 32, true, [(\"key\", 5, 0)]⟩]",
            ),
            (
                names,
                "def macs : List Algorithm := [\n  ⟨[\"A\", \"1.2\"], \"provider=default\", [(\"key\", 5, 0)], \"\"⟩]",
            ),
            (
                names,
                "def keys : List KeyKind := [\n  ⟨[\"A\", \"1.2\"], \"provider=default\", [(\"key\", 5, 0)], [], \"a kind\"⟩]",
            ),
            (
                names,
                "def stores : List Algorithm := [\n  ⟨[\"A\", \"1.2\"], \"provider=default\", [(\"key\", 5, 0)], \"\"⟩]",
            ),
            (names, "⟨704, \"secp112r1\", \"a\\n\\tcurve\", none⟩"),
            (names, "⟨\"group\", 3, 225, 0x1f, 0xb, 0x2⟩"),
            (
                errors,
                "def reasons : List (Nat × Nat × String) := [\n  (0, 7, \"seven\"),\n  (6, 100, \"bad decrypt\")]",
            ),
        ] {
            assert!(text.contains(has), "{has} is not in {text}");
        }
        let none = Tables { curves: vec![], ..some() };
        assert!(modules(&none, "").unwrap_err().to_string().contains("nothing stands in the list `curves`"));
        let mut other = some();
        other.provided.get_mut("digest").unwrap()[0].says = vec![1];
        assert!(modules(&other, "").unwrap_err().to_string().contains("says [1] of itself"));
    }
}
