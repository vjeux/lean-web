//! The IDL of the web standards (Web IDL §2): what their pages declare, as data.
//!
//! A standard's IDL is spread over its page in blocks, and an interface over several standards: partial
//! interfaces, and mixins that others include. `Idl::read` takes all blocks of a page; `Idl::interface`
//! puts an interface together.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, bail, ensure};

use crate::whatwg::{Element, Node};

/// The extended attributes there are, for which what a page sees of each is known. An unknown one is refused: it may
/// be why a read-only attribute can be assigned to (spec 020 FR16).
const KNOWN: &[&str] = &[
    // Where something is, which `exposed` decides. A page of ours is a secure context, and not cross-origin isolated.
    "Exposed",
    "SecureContext",
    "CrossOriginIsolated",
    // What Web IDL's algorithms ask for: a field of the declaration, or a list that it is in (`bindings.rs`).
    "Default",
    "Global",
    "HTMLConstructor",
    "LegacyFactoryFunction",
    "LegacyLenientSetter",
    "LegacyLenientThis",
    "LegacyNamespace",
    "LegacyNoInterfaceObject",
    "LegacyNullToEmptyString",
    "LegacyOverrideBuiltIns",
    "LegacyTreatNonObjectAsNull",
    "LegacyUnenumerableNamedProperties",
    "LegacyUnforgeable",
    "LegacyWindowAlias",
    "PutForwards",
    "Replaceable",
    "Unscopable",
    // Conversions that are not transcribed: a run that needs one stops.
    "AllowResizable",
    "AllowShared",
    "Clamp",
    "EnforceRange",
    // What the steps of a member do, which are transcribed or stop a run.
    "NewObject",
    "Reflect",
    "ReflectDefault",
    "ReflectNonNegative",
    "ReflectPositive",
    "ReflectPositiveWithFallback",
    "ReflectRange",
    "ReflectSetter",
    "ReflectURL",
    "SameObject",
    "URL",
    "WebGLHandlesContextLoss",
    // Custom elements, structured clones and agent clusters, which are not modeled.
    "CEReactions",
    "SameAgentCluster",
    "Serializable",
    "Transferable",
];

/// What extended attributes were called before Web IDL gave them the names of today.
const RENAMED: &[(&str, &str)] = &[
    ("LenientSetter", "LegacyLenientSetter"),
    ("LenientThis", "LegacyLenientThis"),
    ("NamedConstructor", "LegacyFactoryFunction"),
    ("NoInterfaceObject", "LegacyNoInterfaceObject"),
    ("OverrideBuiltins", "LegacyOverrideBuiltIns"),
    ("TreatNonObjectAsNull", "LegacyTreatNonObjectAsNull"),
    ("Unforgeable", "LegacyUnforgeable"),
];

/// An extended attribute: `[Exposed=(Window,Worker)]`, `[PutForwards=href]`, `[Reflect="class"]`. Two are the same wherever they lead.
#[derive(Clone, Debug)]
pub struct Extended {
    pub name: String,
    /// What follows the `=`: one identifier, string or `*`, or a list of them.
    pub values: Vec<String>,
    /// The arguments: `[LegacyFactoryFunction=Image(…)]`.
    pub arguments: Vec<Argument>,
    /// The definition that the first of its values leads to: `html#dom-image`.
    pub link: String,
}

impl PartialEq for Extended {
    fn eq(&self, other: &Extended) -> bool {
        (&self.name, &self.values, &self.arguments) == (&other.name, &other.values, &other.arguments)
    }
}

impl Eq for Extended {}

/// A type, with the extended attributes that apply to it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Type {
    pub kind: Kind,
    pub extended: Vec<Extended>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    /// An interface, a dictionary, an enumeration, a callback, or a typedef.
    Named(String),
    /// `any`, `undefined`, `boolean`, `object`, `symbol`, `bigint`, `DOMString`, `USVString`, `ByteString`.
    Plain(String),
    /// The bit length, and whether it is signed.
    Integer(u32, bool),
    /// Whether it is unrestricted, and whether it is a `float`.
    Float(bool, bool),
    Nullable(Box<Type>),
    Union(Vec<Type>),
    /// `sequence`, `Promise`, `record`, `FrozenArray`, `ObservableArray`, `async_sequence`.
    Of(String, Vec<Type>),
}

/// A default value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Null,
    Undefined,
    Bool(bool),
    /// As it is written.
    Number(String),
    Text(String),
    /// `[]`
    List,
    /// `{}`
    Dictionary,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Argument {
    pub name: String,
    pub ty: Type,
    pub optional: bool,
    pub variadic: bool,
    pub default: Option<Value>,
}

/// A member of an interface, a mixin or a namespace. Two are the same wherever they lead.
#[derive(Clone, Debug)]
pub struct Member {
    pub kind: MemberKind,
    pub extended: Vec<Extended>,
    pub is_static: bool,
    /// The interface or the mixin it is declared in.
    pub of: String,
    /// The definition that its name leads to, or is: `dom#dom-node-appendchild`.
    pub link: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MemberKind {
    Constant {
        name: String,
        ty: Type,
        value: Value,
    },
    /// Whether it `inherits`: then its getter is that of the attribute with its name further up (Web IDL §2.5.2).
    Attribute {
        name: String,
        ty: Type,
        read_only: bool,
        inherits: bool,
    },
    /// `special` is `getter`, `setter`, `deleter` or `stringifier`; the name can be empty then.
    Operation {
        name: String,
        returns: Type,
        arguments: Vec<Argument>,
        special: Option<String>,
    },
    Constructor {
        arguments: Vec<Argument>,
    },
    /// `iterable` for a value iterator, `pair iterable` for a pair iterator, `async_iterable` and `pair
    /// async_iterable`, `maplike`, `setlike`.
    Collection(String),
    /// `stringifier;`
    Stringifier,
}

impl PartialEq for Member {
    fn eq(&self, other: &Member) -> bool {
        (&self.kind, &self.extended, self.is_static, &self.of)
            == (&other.kind, &other.extended, other.is_static, &other.of)
    }
}

impl Eq for Member {}

impl Member {
    /// The identifier; empty for a member without one.
    pub fn name(&self) -> &str {
        match &self.kind {
            MemberKind::Constant { name, .. }
            | MemberKind::Attribute { name, .. }
            | MemberKind::Operation { name, .. } => name,
            _ => "",
        }
    }
}

/// An interface with everything its partial definitions and its mixins add.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Interface {
    pub name: String,
    pub parent: Option<String>,
    pub extended: Vec<Extended>,
    pub members: Vec<Member>,
}

/// A member of a dictionary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Field {
    pub name: String,
    pub ty: Type,
    pub required: bool,
    pub default: Option<Value>,
    /// The definition that its name leads to, or is: `streams#dom-readablestreamreadresult-value`.
    pub link: String,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Dictionary {
    pub parent: Option<String>,
    pub members: Vec<Field>,
}

/// A callback function: its return type and whether it has [LegacyTreatNonObjectAsNull].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Callback {
    pub returns: Type,
    pub extended: Vec<Extended>,
}

/// What a name in a block of IDL is, where it is declared.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Said {
    /// An interface, a mixin, a namespace, a callback, a typedef or an enumeration.
    Interface(String),
    Dictionary(String),
    /// An attribute.
    Field(String),
    /// A member of a dictionary.
    Entry(String),
    /// A value of an enumeration.
    Value(String),
    Constant(Value),
}

/// Everything that some pages declare.
#[derive(Clone, Debug, Default)]
pub struct Idl {
    /// The definitions that the blocks have themselves, by their addresses.
    pub said: BTreeMap<String, Said>,
    interfaces: BTreeMap<String, Interface>,
    mixins: BTreeMap<String, Interface>,
    partials: BTreeMap<String, Vec<Interface>>,
    includes: BTreeMap<String, Vec<String>>,
    pub callback_interfaces: BTreeMap<String, Interface>,
    pub namespaces: BTreeMap<String, Interface>,
    pub dictionaries: BTreeMap<String, Dictionary>,
    pub enumerations: BTreeMap<String, Vec<String>>,
    pub typedefs: BTreeMap<String, Type>,
    pub callbacks: BTreeMap<String, Callback>,
    /// Whether something is in the syntax of its time, which Web IDL has no more: `in float x`, `raises (DOMException)`, several parents, `[Constructor]`, `implements`.
    pub is_old: bool,
}

impl Idl {
    /// Add some IDL.
    pub fn read_text(&mut self, block: &str) -> Result<()> {
        let mut parser = Parser { tokens: tokens(block)?, at: 0, is_old: false, others: vec![] };
        while parser.at < parser.tokens.len() {
            let start = parser.at;
            parser.definition(self).with_context(|| {
                let near: Vec<&str> =
                    parser.tokens[start..].iter().take(12).map(|t| t.text.as_str()).collect();
                format!("in the IDL `{} …`", near.join(" "))
            })?;
        }
        self.is_old |= parser.is_old;
        Ok(())
    }

    /// What of old blocks, or of the next version of their text, something is done of, with these members only: each interface is one of a window's, as all were then. One that is the second parent of
    /// another is a mixin, also where it stands first, and whoever has it has its parents too: `SVGGElement : SVGElement, SVGTransformable`, and `SVGTransformable : SVGLocatable`. The steps of a
    /// mixin's member have its name, or that of an interface that includes it.
    pub fn of_its_time(mut self, has_steps: impl Fn(&str, &str) -> bool) -> Idl {
        let named = self.includes.values().flatten().chain(self.mixins.keys());
        let mixins: std::collections::BTreeSet<String> = named.cloned().collect();
        for (name, one) in &mut self.interfaces {
            if one.parent.as_ref().is_some_and(|parent| mixins.contains(parent) || mixins.contains(name)) {
                let parent = one.parent.take().expect("it is there");
                add(self.includes.entry(name.clone()).or_default(), parent);
            }
        }
        let includes: BTreeMap<String, Vec<String>> =
            self.includes.keys().map(|name| (name.clone(), self.all_mixins_of(name))).collect();
        let is_done_of_a_host = |mixin: &str, member: &str| {
            let hosts = includes.iter().filter(|(_, all)| all.iter().any(|one| one == mixin));
            hosts.map(|(host, _)| host).any(|host| has_steps(host, member))
        };
        let (mut interfaces, mut mixed) = (BTreeMap::new(), BTreeMap::new());
        for (name, mut one) in self.interfaces.into_iter().chain(self.mixins) {
            let is_a_mixin = mixins.contains(&name);
            let is_done = |member: &Member| {
                let named = match member.kind {
                    MemberKind::Constructor { .. } => "constructor",
                    _ => member.name(),
                };
                has_steps(&name, named) || is_a_mixin && is_done_of_a_host(&name, named)
            };
            if !one.members.iter().any(is_done) {
                continue;
            }
            // A constant needs no steps.
            one.members
                .retain(|member| matches!(member.kind, MemberKind::Constant { .. }) || is_done(member));
            if is_a_mixin {
                mixed.insert(name, one);
                continue;
            }
            if !one.extended.iter().any(|extended| extended.name == "Exposed") {
                let (name, values) = ("Exposed".to_string(), vec!["Window".to_string()]);
                one.extended.push(Extended { name, values, arguments: vec![], link: String::new() });
            }
            interfaces.insert(name, one);
        }
        if interfaces.is_empty() && mixed.is_empty() {
            self.dictionaries.clear();
        }
        let (said, dictionaries) = (self.said, self.dictionaries);
        Idl { said, dictionaries, includes, interfaces, mixins: mixed, ..Idl::default() }
    }

    /// The mixins that an interface includes, and those that these include.
    fn all_mixins_of(&self, name: &str) -> Vec<String> {
        let mut out: Vec<String> = Vec::new();
        let mut open = vec![name.to_string()];
        while let Some(one) = open.pop() {
            for mixin in self.mixins_of(&one) {
                if !out.iter().any(|known| known == mixin) {
                    out.push(mixin.to_string());
                    open.push(mixin.to_string());
                }
            }
        }
        out
    }

    /// An old mixin that today is one interface, from which others inherit that had it: “Turned SVGLocatable and SVGTransformable into SVGGraphicsElement” (SVG 2, changes). It is the only one that
    /// has members of the mixin itself, `has`, and what is left of the mixin is its alone.
    fn became(&self, mixin: &str, hosts: &[&str], has: &[String]) -> Option<&str> {
        let is_above = |name: &str, host: &str| {
            std::iter::successors(self.parent_of(host), |above| self.parent_of(above))
                .any(|above| above == name)
        };
        let has_one = |one: &&Interface| {
            one.name != mixin && one.members.iter().any(|member| has.iter().any(|name| name == member.name()))
        };
        let mut found = self.interfaces.values().filter(has_one).map(|one| one.name.as_str());
        let (Some(name), None) = (found.next(), found.next()) else { return None };
        hosts.iter().any(|host| is_above(name, host)).then_some(name)
    }

    /// The names of the members that each mixin of old blocks has.
    pub fn members_by_name(&self) -> BTreeMap<String, Vec<String>> {
        let names = |one: &Interface| one.members.iter().map(|member| member.name().to_string()).collect();
        self.interfaces
            .values()
            .chain(self.mixins.values())
            .map(|one| (one.name.clone(), names(one)))
            .collect()
    }

    /// Add what `of_its_time` gave, and say what of it is new here. An interface that is there gets the members that it has not. One with the name that a newer text gives another as an alias takes
    /// the name back: Geometry has `[LegacyWindowAlias=SVGPoint] interface DOMPoint`, and SVG 2 says that no browser has it so. `has` are the members of the old mixins, also those that nobody has
    /// written steps for.
    pub fn add_old(&mut self, mut old: Idl, has: &BTreeMap<String, Vec<String>>) -> Idl {
        for one in self.interfaces.values_mut() {
            for extended in one.extended.iter_mut().filter(|extended| extended.name == "LegacyWindowAlias") {
                extended.values.retain(|alias| !old.interfaces.contains_key(alias));
            }
            one.extended
                .retain(|extended| extended.name != "LegacyWindowAlias" || !extended.values.is_empty());
        }
        for mixin in old.mixins.keys() {
            let hosts: Vec<&str> = old
                .includes
                .iter()
                .filter(|(_, all)| all.contains(mixin))
                .map(|(name, _)| name.as_str())
                .collect();
            let has = has.get(mixin).map_or(&[][..], Vec::as_slice);
            if let Some(name) = self.became(mixin, &hosts, has).map(str::to_string) {
                old.includes.values_mut().for_each(|all| all.retain(|one| one != mixin));
                old.includes.entry(name).or_default().push(mixin.clone());
            }
        }
        // An interface that is there has the mixins that its own text gives it, and those that only the old one has.
        let is_there = |name: &String, idl: &Idl| idl.mixins.contains_key(name);
        let includes = std::mem::take(&mut old.includes);
        for (name, mut mixins) in includes {
            let is_new = old.interfaces.contains_key(&name) && !self.interfaces.contains_key(&name);
            let has: Vec<String> = self.mixins_of(&name).map(str::to_string).collect();
            mixins.retain(|mixin| {
                !has.contains(mixin) && (old.mixins.contains_key(mixin) || is_new && is_there(mixin, self))
            });
            if !mixins.is_empty() && (is_new || self.interfaces.contains_key(&name)) {
                old.includes.insert(name, mixins);
            }
        }
        for (name, mut one) in std::mem::take(&mut old.interfaces) {
            if !self.interfaces.contains_key(&name) {
                old.interfaces.insert(name, one);
                continue;
            }
            let has: Vec<String> = self.members_of(&name).map(|member| member.name().to_string()).collect();
            one.members.retain(|member| !has.iter().any(|known| known == member.name()));
            if !one.members.is_empty() {
                old.partials.entry(name).or_default().push(one);
            }
        }
        old.mixins.retain(|name, _| !self.mixins.contains_key(name));
        self.add(old.clone());
        old
    }

    /// Add the IDL of another standard. What is declared here already stays as it is, because the standard itself says it;
    /// what the other one adds to it is added.
    pub fn add_text(&mut self, block: &str) -> Result<()> {
        self.add(Idl::of(block)?);
        Ok(())
    }

    /// What a block declares by itself.
    pub fn of(block: &str) -> Result<Idl> {
        let mut own = Idl::default();
        own.read_text(block)?;
        Ok(own)
    }

    /// Add what other blocks declare.
    pub fn add(&mut self, mut other: Idl) {
        fn missing<T>(from: BTreeMap<String, T>, to: &mut BTreeMap<String, T>) {
            from.into_iter().for_each(|(name, one)| {
                to.entry(name).or_insert(one);
            });
        }
        for (name, dictionary) in std::mem::take(&mut other.dictionaries) {
            let one = self.dictionaries.entry(name).or_default();
            one.parent = one.parent.take().or(dictionary.parent);
            dictionary.members.into_iter().for_each(|member| add(&mut one.members, member));
        }
        for (name, namespace) in std::mem::take(&mut other.namespaces) {
            let one = self.namespaces.entry(name.clone()).or_default();
            one.name = name;
            namespace.members.into_iter().for_each(|member| add(&mut one.members, member));
            namespace.extended.into_iter().for_each(|e| add(&mut one.extended, e));
        }
        missing(other.said, &mut self.said);
        missing(other.interfaces, &mut self.interfaces);
        missing(other.mixins, &mut self.mixins);
        missing(other.enumerations, &mut self.enumerations);
        missing(other.typedefs, &mut self.typedefs);
        missing(other.callbacks, &mut self.callbacks);
        missing(other.callback_interfaces, &mut self.callback_interfaces);
        for (name, parts) in other.partials {
            parts.into_iter().for_each(|part| add(self.partials.entry(name.clone()).or_default(), part));
        }
        for (name, mixins) in other.includes {
            mixins.into_iter().for_each(|mixin| add(self.includes.entry(name.clone()).or_default(), mixin));
        }
    }

    /// The names of everything that has members.
    pub fn names(&self) -> impl Iterator<Item = &str> {
        let all = [&self.interfaces, &self.mixins, &self.namespaces, &self.callback_interfaces];
        all.into_iter().flat_map(|map| map.keys().map(String::as_str))
    }

    /// The members that are declared for an interface, a mixin or a namespace itself, in all of its definitions.
    pub fn members_of(&self, name: &str) -> impl Iterator<Item = &Member> {
        let whole = [&self.interfaces, &self.mixins, &self.namespaces, &self.callback_interfaces];
        let whole = whole.into_iter().filter_map(|map| map.get(name)).collect::<Vec<_>>();
        whole.into_iter().chain(self.partials.get(name).into_iter().flatten()).flat_map(|one| &one.members)
    }

    /// Every definition that has members, the partial ones among them.
    pub fn parts(&self) -> impl Iterator<Item = &Interface> {
        let whole = [&self.interfaces, &self.mixins, &self.namespaces, &self.callback_interfaces];
        whole.into_iter().flat_map(BTreeMap::values).chain(self.partials.values().flatten())
    }

    /// Every member that is declared.
    pub fn members(&self) -> impl Iterator<Item = &Member> {
        self.parts().flat_map(|one| &one.members)
    }

    /// Everything that is declared by its name, with what is said of it: a member behind the name of what has it, `WebAssembly.promising`, and the extended attributes of a definition as `[WebAssembly]`. A definition
    /// that only adds members to another one is these members.
    pub fn declared(&self) -> BTreeSet<(String, String)> {
        let mut out = BTreeSet::new();
        let mut add = |name: String, says: String| {
            out.insert((name, says));
        };
        for one in self.parts() {
            for extended in &one.extended {
                let Extended { name, values, arguments, .. } = extended;
                add(format!("[{}]", one.name), format!("{name} {values:?} {arguments:?}"));
            }
            for member in &one.members {
                let Member { kind, extended, is_static, of, .. } = member;
                let own = match kind {
                    MemberKind::Constructor { .. } => "constructor",
                    _ => member.name(),
                };
                add(format!("{of}.{own}"), format!("{is_static} {kind:?} {extended:?}"));
            }
        }
        for one in [&self.interfaces, &self.mixins, &self.callback_interfaces].into_iter().flatten() {
            add(one.0.clone(), format!("{:?}", one.1.parent));
        }
        for (name, one) in &self.dictionaries {
            for Field { name: own, ty, required, default, .. } in &one.members {
                add(format!("{name}.{own}"), format!("{ty:?} {required} {default:?}"));
            }
        }
        self.enumerations.iter().for_each(|(name, one)| add(name.clone(), format!("{one:?}")));
        self.typedefs.iter().for_each(|(name, one)| add(name.clone(), format!("{one:?}")));
        self.callbacks.iter().for_each(|(name, one)| add(name.clone(), format!("{one:?}")));
        for (name, mixins) in &self.includes {
            mixins.iter().for_each(|mixin| add(format!("{name} includes {mixin}"), String::new()));
        }
        out
    }

    /// The names of the interfaces, mixins and namespaces whose member leads to the same definition as this one, but for its own: “The ⟦`x`⟧ attribute”
    /// is defined once for `DOMPointReadOnly` and `DOMPoint` (Geometry §2), and its steps are those of both. In alphabetical order.
    pub fn also<'a>(&'a self, member: &'a Member) -> Vec<&'a str> {
        let is_one = |other: &&Member| {
            other.link == member.link
                && other.name() == member.name()
                && other.is_static == member.is_static
                && other.of != member.of
        };
        let found: std::collections::BTreeSet<&str> = match member.link.is_empty() {
            true => Default::default(),
            false => self.members().filter(is_one).map(|other| other.of.as_str()).collect(),
        };
        found.into_iter().collect()
    }

    /// The names of the interfaces, in alphabetical order.
    pub fn interfaces(&self) -> impl Iterator<Item = &Interface> {
        self.interfaces.values()
    }

    /// The names of what an object can be, each with the interface, mixin or callback interface that it names. An interface can have more than one:
    /// `[LegacyWindowAlias=SVGPoint] interface DOMPoint` (Web IDL §3.4.8).
    pub fn names_of_interfaces(&self) -> impl Iterator<Item = (&str, &str)> {
        let all = [&self.interfaces, &self.mixins, &self.callback_interfaces];
        let own = all.into_iter().flat_map(|map| map.keys().map(|name| (name.as_str(), name.as_str())));
        let others = self.interfaces.values().flat_map(|one| {
            let aliases = one.extended.iter().filter(|extended| extended.name == "LegacyWindowAlias");
            aliases.flat_map(|extended| &extended.values).map(|alias| (alias.as_str(), one.name.as_str()))
        });
        own.chain(others)
    }

    /// The mixins that an interface includes.
    pub fn mixins_of(&self, name: &str) -> impl Iterator<Item = &str> {
        self.includes.get(name).into_iter().flatten().map(String::as_str)
    }

    /// The interfaces that include a mixin.
    pub fn hosts_of(&self, mixin: &str) -> impl Iterator<Item = &str> {
        self.includes
            .iter()
            .filter(move |(_, all)| all.iter().any(|one| one == mixin))
            .map(|(name, _)| name.as_str())
    }

    /// The interface that another one inherits from.
    pub fn parent_of(&self, name: &str) -> Option<&str> {
        self.interfaces.get(name)?.parent.as_deref()
    }
}

/// Add a part once: a page repeats all of its IDL in an index at its end.
fn add<T: PartialEq>(parts: &mut Vec<T>, part: T) {
    if !parts.contains(&part) {
        parts.push(part);
    }
}

/// Declarations in the syntax of today's Web IDL, for what is read by its grammar (`lean/Web/Idl/Parse.lean`). What this module's reading of IDL keeps too little of is an error.
impl Idl {
    pub fn written(&self) -> Result<String> {
        let mut out: Vec<String> = Vec::new();
        for (name, one) in &self.interfaces {
            let parent = one.parent.as_ref().map_or(String::new(), |parent| format!(" : {parent}"));
            out.push(format!(
                "{}interface {name}{parent} {}",
                extended_written(&one.extended, "\n")?,
                members_written(one)?
            ));
        }
        for (name, one) in &self.mixins {
            // That there is no interface object is what a mixin means (Web IDL §2.3).
            let has_none = |extended: &&Extended| extended.name != "LegacyNoInterfaceObject";
            let extended: Vec<Extended> = one.extended.iter().filter(has_none).cloned().collect();
            out.push(format!(
                "{}interface mixin {name} {}",
                extended_written(&extended, "\n")?,
                members_written(one)?
            ));
        }
        for (name, parts) in &self.partials {
            for one in parts {
                // Where the whole of it is exposed is said there.
                out.push(format!("partial interface {name} {}", members_written(one)?));
            }
        }
        for (name, one) in &self.dictionaries {
            let parent = one.parent.as_ref().map_or(String::new(), |parent| format!(" : {parent}"));
            let field = |field: &Field| -> Result<String> {
                let required = if field.required { "required " } else { "" };
                let default =
                    field.default.as_ref().map_or(String::new(), |value| format!(" = {}", value.written()));
                Ok(format!("  {required}{} {}{default};\n", field.ty.written()?, field.name))
            };
            let fields: String = one.members.iter().map(field).collect::<Result<_>>()?;
            out.push(format!("dictionary {name}{parent} {{\n{fields}}};"));
        }
        for (name, mixins) in &self.includes {
            out.extend(mixins.iter().map(|mixin| format!("{name} includes {mixin};")));
        }
        ensure!(
            self.namespaces.is_empty()
                && self.enumerations.is_empty()
                && self.typedefs.is_empty()
                && self.callbacks.is_empty()
                && self.callback_interfaces.is_empty(),
            "a namespace, an enumeration, a typedef or a callback is not written"
        );
        Ok(out.join("\n\n") + if out.is_empty() { "" } else { "\n" })
    }
}

fn extended_written(all: &[Extended], behind: &str) -> Result<String> {
    let one = |one: &Extended| -> Result<String> {
        let values = match one.values.as_slice() {
            [] => String::new(),
            [value] => format!("={value}"),
            values => format!("=({})", values.join(",")),
        };
        let arguments =
            if one.arguments.is_empty() { String::new() } else { arguments_written(&one.arguments)? };
        Ok(format!("{}{values}{arguments}", one.name))
    };
    let all = all.iter().map(one).collect::<Result<Vec<String>>>()?;
    Ok(if all.is_empty() { String::new() } else { format!("[{}]{behind}", all.join(", ")) })
}

fn members_written(of: &Interface) -> Result<String> {
    let mut out = String::from("{\n");
    for member in &of.members {
        let word = if member.is_static { "static " } else { "" };
        let written = match &member.kind {
            MemberKind::Constant { name, ty, value } => {
                format!("const {} {name} = {}", ty.written()?, value.written())
            }
            MemberKind::Attribute { name, ty, read_only, inherits } => {
                format!(
                    "{word}{}{}attribute {} {name}",
                    if *inherits { "inherit " } else { "" },
                    if *read_only { "readonly " } else { "" },
                    ty.written()?
                )
            }
            MemberKind::Operation { name, returns, arguments, special: None } => {
                format!("{word}{} {name}{}", returns.written()?, arguments_written(arguments)?)
            }
            MemberKind::Constructor { arguments } => format!("constructor{}", arguments_written(arguments)?),
            MemberKind::Stringifier => "stringifier".to_string(),
            other => bail!("a member of `{}` is not written: {other:?}", of.name),
        };
        out += &format!("  {}{written};\n", extended_written(&member.extended, " ")?);
    }
    Ok(out + "};")
}

fn arguments_written(all: &[Argument]) -> Result<String> {
    let one = |one: &Argument| -> Result<String> {
        let (optional, more) =
            (if one.optional { "optional " } else { "" }, if one.variadic { "..." } else { "" });
        let default = one.default.as_ref().map_or(String::new(), |value| format!(" = {}", value.written()));
        Ok(format!("{optional}{}{more} {}{default}", one.ty.written()?, one.name))
    };
    Ok(format!("({})", all.iter().map(one).collect::<Result<Vec<String>>>()?.join(", ")))
}

impl Type {
    fn written(&self) -> Result<String> {
        let all = |types: &[Type], between: &str| -> Result<String> {
            Ok(types.iter().map(Type::written).collect::<Result<Vec<_>>>()?.join(between))
        };
        let kind = match &self.kind {
            Kind::Named(name) | Kind::Plain(name) => name.clone(),
            Kind::Integer(8, signed) => if *signed { "byte" } else { "octet" }.to_string(),
            Kind::Integer(bits, signed) => {
                let word = match bits {
                    16 => "short",
                    32 => "long",
                    _ => "long long",
                };
                format!("{}{word}", if *signed { "" } else { "unsigned " })
            }
            Kind::Float(unrestricted, is_float) => {
                let word = if *is_float { "float" } else { "double" };
                format!("{}{word}", if *unrestricted { "unrestricted " } else { "" })
            }
            Kind::Nullable(inner) => format!("{}?", inner.written()?),
            Kind::Union(members) => format!("({})", all(members, " or ")?),
            Kind::Of(word, of) => format!("{word}<{}>", all(of, ", ")?),
        };
        Ok(format!("{}{kind}", extended_written(&self.extended, " ")?))
    }
}

impl Value {
    fn written(&self) -> String {
        match self {
            Value::Null => "null".to_string(),
            Value::Undefined => "undefined".to_string(),
            Value::Bool(is) => is.to_string(),
            Value::Number(as_it_is) => as_it_is.clone(),
            Value::Text(text) => format!("\"{text}\""),
            Value::List => "[]".to_string(),
            Value::Dictionary => "{}".to_string(),
        }
    }
}

/// The IDL of a page, by block.
pub fn blocks(page: &Element) -> Vec<String> {
    let mut out = Vec::new();
    blocks_of(page, &mut out);
    out
}

/// A block whose links to its own text have the name of that text: `dom#dom-node-appendchild`.
pub fn in_text(block: &str, name: &str) -> String {
    block.replace(&format!("{LINK}#"), &format!("{LINK}{name}#"))
}

/// The words of a block, without where they lead.
pub fn without_links(block: &str) -> String {
    block.split(LINK).step_by(2).collect()
}

/// Whether a name of `Idl::declared` is about the extended attributes of a definition.
pub fn is_of_attributes(name: &str) -> bool {
    name.starts_with('[')
}

/// The text of the IDL blocks in an element: `<pre class="… idl …">`, and `<pre><code class="idl">`. An example
/// declares nothing, and neither does the block that HTML shows its typographic conventions with (`extract`).
fn blocks_of(element: &Element, out: &mut Vec<String>) {
    let is_block =
        |e: &Element| e.has_class("idl") && (e.name == "pre" || e.name == "code" && element.name == "pre");
    for node in &element.children {
        if let Node::Element(inner) = node
            && !inner.has_class("example")
            && !inner.has_class("extract")
        {
            match is_block(inner) {
                true => out.push(text_of(inner)),
                false => blocks_of(inner, out),
            }
        }
    }
}

/// Around the address of a link, in front of the words that it is on.
const LINK: char = '\u{1}';

pub fn text_of(element: &Element) -> String {
    let part = |node: &Node| match node {
        Node::Text(text) => text.words.clone(),
        // ReSpec puts a heading into the block.
        Node::Element(element) if element.has_class("idlHeader") => String::new(),
        Node::Element(element) => {
            let link = match element.name.as_str() {
                "a" => element.attribute("href").to_string(),
                "dfn" if !element.attribute("id").is_empty() => format!("#{}", element.attribute("id")),
                _ => String::new(),
            };
            let mark = if link.is_empty() || link.contains(LINK) {
                String::new()
            } else {
                format!("{LINK}{link}{LINK}")
            };
            format!("{mark}{}", text_of(element))
        }
    };
    element.children.iter().map(part).collect()
}

/// A token, and whether it is a string.
#[derive(Clone, Debug)]
struct Token {
    text: String,
    string: bool,
    /// Where the words lead.
    link: String,
}

fn tokens(text: &str) -> Result<Vec<Token>> {
    let mut out = Vec::new();
    let mut rest = text.trim_start();
    let mut link = String::new();
    while let Some(first) = rest.chars().next() {
        if first == LINK {
            let (address, more) = rest[1..].split_once(LINK).context("a link without its end")?;
            (link, rest) = (address.to_string(), more.trim_start());
            continue;
        }
        let numeric = first.is_ascii_digit() || first == '-' || first == '.';
        let word = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '-' || numeric && c == '.';
        let end = if let Some(comment) = rest.strip_prefix("//") {
            rest = comment.split_once('\n').map_or("", |(_, more)| more).trim_start();
            continue;
        } else if let Some(comment) = rest.strip_prefix("/*") {
            rest = comment.split_once("*/").context("a comment without its end")?.1.trim_start();
            continue;
        } else if first == '"' {
            let end = rest[1..].find('"').context("a string without its end")?;
            out.push(Token {
                text: rest[1..=end].replace(LINK, ""),
                string: true,
                link: std::mem::take(&mut link),
            });
            rest = rest[end + 2..].trim_start();
            continue;
        } else if rest.starts_with("...") {
            3
        } else if word(first) {
            rest.find(|c: char| !word(c)).unwrap_or(rest.len())
        } else {
            first.len_utf8()
        };
        out.push(Token { text: rest[..end].to_string(), string: false, link: std::mem::take(&mut link) });
        rest = rest[end..].trim_start();
    }
    Ok(out)
}

struct Parser {
    tokens: Vec<Token>,
    at: usize,
    is_old: bool,
    /// The parents of an interface behind its first, `interface SVGSVGElement : SVGElement, SVGTests, SVGZoomAndPan`: what is a mixin today.
    others: Vec<String>,
}

impl Parser {
    fn peek(&self) -> &str {
        self.tokens.get(self.at).filter(|t| !t.string).map_or("", |t| &t.text)
    }

    fn is(&self, text: &str) -> bool {
        self.peek() == text
    }

    fn take(&mut self, text: &str) -> bool {
        let found = self.is(text);
        self.at += usize::from(found);
        found
    }

    /// A word that only old blocks have.
    fn old(&mut self, text: &str) -> bool {
        let found = self.take(text);
        self.is_old |= found;
        found
    }

    /// `raises (A, B)`: an old block names what a member throws, and what `set` or `get` of an attribute does.
    fn raised(&mut self) -> Result<()> {
        while self.old("raises") || self.old("setraises") || self.old("getraises") {
            self.expect("(")?;
            while !self.take(")") {
                self.identifier()?;
                self.take(",");
            }
        }
        Ok(())
    }

    fn expect(&mut self, text: &str) -> Result<()> {
        ensure!(self.take(text), "expected `{text}`, found `{}`", self.peek());
        Ok(())
    }

    fn next(&mut self) -> Result<Token> {
        let token = self.tokens.get(self.at).context("the block ends here")?.clone();
        self.at += 1;
        Ok(token)
    }

    /// An identifier; a leading `_` only keeps it apart from keywords (Web IDL §2.1).
    fn identifier(&mut self) -> Result<String> {
        let token = self.next()?;
        let good = !token.string && token.text.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_');
        ensure!(good, "expected an identifier, found `{}`", token.text);
        Ok(token.text.strip_prefix('_').unwrap_or(&token.text).to_string())
    }

    /// The name of what is declared here, and where it is defined.
    fn declared(&mut self, idl: &mut Idl, said: impl Fn(String) -> Said) -> Result<String> {
        let link = self.tokens.get(self.at).map(|token| token.link.clone()).unwrap_or_default();
        let name = self.identifier()?;
        if !link.is_empty() {
            idl.said.entry(link).or_insert_with(|| said(name.clone()));
        }
        Ok(name)
    }

    fn extended(&mut self) -> Result<Vec<Extended>> {
        let mut out = Vec::new();
        if !self.take("[") {
            return Ok(out);
        }
        loop {
            let name = self.identifier()?;
            let mut one = Extended { name, values: vec![], arguments: vec![], link: String::new() };
            if let Some((_, today)) = RENAMED.iter().find(|(then, _)| *then == one.name) {
                (one.name, self.is_old) = (today.to_string(), true);
            }
            self.is_old |= one.name == "Constructor";
            ensure!(
                KNOWN.contains(&one.name.as_str()) || one.name == "Constructor",
                "[{}] is an extended attribute that is not known",
                one.name
            );
            if self.take("=") {
                if self.take("(") {
                    while !self.take(")") {
                        one.values.push(self.next()?.text);
                        self.take(",");
                    }
                } else {
                    let value = self.next()?;
                    one.link = value.link;
                    one.values.push(value.text);
                }
            }
            if self.is("(") {
                one.arguments = self.arguments()?;
            }
            out.push(one);
            if !self.take(",") {
                self.expect("]")?;
                return Ok(out);
            }
        }
    }

    fn ty(&mut self) -> Result<Type> {
        let extended = self.extended()?;
        let kind = if self.take("(") {
            let mut members = vec![self.ty()?];
            while self.take("or") {
                members.push(self.ty()?);
            }
            self.expect(")")?;
            Kind::Union(members)
        } else {
            self.single_type()?
        };
        let ty = Type { kind, extended };
        Ok(match self.take("?") {
            true => Type { kind: Kind::Nullable(Box::new(ty)), extended: vec![] },
            false => ty,
        })
    }

    fn single_type(&mut self) -> Result<Kind> {
        let word = self.identifier()?;
        let unsigned = word == "unsigned";
        let unrestricted = word == "unrestricted";
        let word = if unsigned || unrestricted { self.identifier()? } else { word };
        Ok(match word.as_str() {
            "any" | "undefined" | "boolean" | "object" | "symbol" | "bigint" | "DOMString" | "USVString"
            | "ByteString" => Kind::Plain(word),
            "byte" => Kind::Integer(8, true),
            "octet" => Kind::Integer(8, false),
            "short" => Kind::Integer(16, !unsigned),
            "long" if self.take("long") => Kind::Integer(64, !unsigned),
            "long" => Kind::Integer(32, !unsigned),
            // The name that this type had before (`docs/spec-issues/idl-of-its-time.md`). Everything else in a block with it can be of today.
            "void" => Kind::Plain("undefined".to_string()),
            "float" => Kind::Float(unrestricted, true),
            "double" => Kind::Float(unrestricted, false),
            "sequence" | "async_sequence" | "Promise" | "record" | "FrozenArray" | "ObservableArray" => {
                self.expect("<")?;
                let mut of = vec![self.ty()?];
                while self.take(",") {
                    of.push(self.ty()?);
                }
                self.expect(">")?;
                Kind::Of(word, of)
            }
            _ => Kind::Named(word),
        })
    }

    fn value(&mut self) -> Result<Value> {
        let token = self.next()?;
        if token.string {
            return Ok(Value::Text(token.text));
        }
        Ok(match token.text.as_str() {
            "null" => Value::Null,
            "undefined" => Value::Undefined,
            "true" => Value::Bool(true),
            "false" => Value::Bool(false),
            "[" => {
                self.expect("]")?;
                Value::List
            }
            "{" => {
                self.expect("}")?;
                Value::Dictionary
            }
            number => {
                let digits = number.trim_start_matches('-');
                let is_number =
                    digits.starts_with(|c: char| c.is_ascii_digit()) || matches!(digits, "Infinity" | "NaN");
                ensure!(is_number, "expected a value, found `{number}`");
                Value::Number(number.to_string())
            }
        })
    }

    fn arguments(&mut self) -> Result<Vec<Argument>> {
        self.expect("(")?;
        let mut out = Vec::new();
        while !self.take(")") {
            let extended = self.extended()?;
            self.old("in");
            let optional = self.take("optional");
            let mut ty = self.ty()?;
            ty.extended.extend(extended);
            let variadic = self.take("...");
            let name = self.identifier()?;
            let default = if self.take("=") { Some(self.value()?) } else { None };
            out.push(Argument { name, ty, optional, variadic, default });
            self.take(",");
        }
        Ok(out)
    }

    /// `: Name`, if it is there.
    fn parent(&mut self) -> Result<Option<String>> {
        if !self.take(":") {
            return Ok(None);
        }
        let first = self.identifier()?;
        while self.old(",") {
            let other = self.identifier()?;
            self.others.push(other);
        }
        Ok(Some(first))
    }

    fn definition(&mut self, idl: &mut Idl) -> Result<()> {
        let extended = self.extended()?;
        let partial = self.take("partial");
        match self.identifier()?.as_str() {
            "interface" => {
                let mixin = self.take("mixin");
                let name = self.declared(idl, Said::Interface)?;
                let parent = self.parent()?;
                for other in std::mem::take(&mut self.others) {
                    add(idl.includes.entry(name.clone()).or_default(), other);
                }
                let mut members = self.members(idl, &name)?;
                let (constructors, extended): (Vec<_>, Vec<_>) =
                    extended.into_iter().partition(|one| one.name == "Constructor");
                members.extend(constructors.into_iter().map(|one| Member {
                    kind: MemberKind::Constructor { arguments: one.arguments },
                    extended: vec![],
                    is_static: false,
                    of: name.clone(),
                    link: String::new(),
                }));
                let one = Interface { name: name.clone(), parent, extended, members };
                match (partial, mixin) {
                    (true, _) => add(idl.partials.entry(name).or_default(), one),
                    (false, true) => drop(idl.mixins.insert(name, one)),
                    (false, false) => drop(idl.interfaces.insert(name, one)),
                }
            }
            "namespace" => {
                let name = self.declared(idl, Said::Interface)?;
                let members = self.members(idl, &name)?;
                let one = idl.namespaces.entry(name.clone()).or_default();
                one.name = name;
                members.into_iter().for_each(|member| add(&mut one.members, member));
                extended.into_iter().for_each(|e| add(&mut one.extended, e));
            }
            "dictionary" => {
                let name = self.declared(idl, Said::Dictionary)?;
                let parent = self.parent()?;
                let own = name.clone();
                let one = idl.dictionaries.entry(name).or_default();
                one.parent = one.parent.take().or(parent);
                self.expect("{")?;
                while !self.take("}") {
                    let extended = self.extended()?;
                    let required = self.take("required");
                    let mut ty = self.ty()?;
                    ty.extended.extend(extended);
                    let link = self.tokens.get(self.at).map(|token| token.link.clone()).unwrap_or_default();
                    let name = self.declared(idl, Said::Entry)?;
                    let default = if self.take("=") { Some(self.value()?) } else { None };
                    self.expect(";")?;
                    let one = idl.dictionaries.get_mut(&own).expect("it is there");
                    add(&mut one.members, Field { name, ty, required, default, link });
                }
            }
            "enum" => {
                let name = self.declared(idl, Said::Interface)?;
                self.expect("{")?;
                let mut values = Vec::new();
                while !self.take("}") {
                    let value = self.next()?;
                    if !value.link.is_empty() {
                        idl.said.entry(value.link).or_insert_with(|| Said::Value(value.text.clone()));
                    }
                    values.push(value.text);
                    self.take(",");
                }
                idl.enumerations.insert(name, values);
            }
            "typedef" => {
                let ty = self.ty()?;
                let name = self.declared(idl, Said::Interface)?;
                idl.typedefs.insert(name, ty);
            }
            "callback" => {
                if self.take("interface") {
                    let name = self.declared(idl, Said::Interface)?;
                    let members = self.members(idl, &name)?;
                    let one = Interface { name: name.clone(), parent: None, extended, members };
                    idl.callback_interfaces.insert(name, one);
                } else {
                    self.take("constructor");
                    let name = self.declared(idl, Said::Interface)?;
                    self.expect("=")?;
                    let returns = self.ty()?;
                    self.arguments()?;
                    idl.callbacks.insert(name, Callback { returns, extended });
                }
            }
            name => {
                if !self.old("implements") {
                    self.expect("includes")?;
                }
                add(idl.includes.entry(name.to_string()).or_default(), self.identifier()?);
            }
        }
        self.take(";");
        Ok(())
    }

    fn members(&mut self, idl: &mut Idl, of: &str) -> Result<Vec<Member>> {
        self.expect("{")?;
        let mut out = Vec::new();
        while !self.take("}") {
            let member = self.member(of).with_context(|| format!("in `{of}`"))?;
            let said = match &member.kind {
                MemberKind::Constant { value, .. } => Some(Said::Constant(value.clone())),
                MemberKind::Attribute { name, .. } => Some(Said::Field(name.clone())),
                _ => None,
            };
            if let Some(said) = said.filter(|_| !member.link.is_empty()) {
                idl.said.entry(member.link.clone()).or_insert(said);
            }
            out.push(member);
        }
        Ok(out)
    }

    fn member(&mut self, of: &str) -> Result<Member> {
        let mut extended = self.extended()?;
        let start = self.at;
        let is_static = self.take("static");
        let mut special = None;
        for word in ["getter", "setter", "deleter", "stringifier"] {
            if self.take(word) {
                special = Some(word.to_string());
            }
        }
        let inherits = self.take("inherit");
        let kind = if special.as_deref() == Some("stringifier") && self.is(";") {
            MemberKind::Stringifier
        } else if self.take("const") {
            let ty = self.ty()?;
            let name = self.identifier()?;
            self.expect("=")?;
            MemberKind::Constant { name, ty, value: self.value()? }
        } else if self.is("constructor") {
            self.at += 1;
            MemberKind::Constructor { arguments: self.arguments()? }
        } else if matches!(self.peek(), "readonly" | "attribute") {
            let read_only = self.take("readonly");
            if matches!(self.peek(), "maplike" | "setlike") {
                self.collection()?
            } else {
                self.expect("attribute")?;
                let mut ty = self.ty()?;
                // What applies to types applies to the attribute's (Web IDL §2.13.33).
                let to_types = ["LegacyNullToEmptyString", "Clamp", "EnforceRange"];
                ty.extended.extend(extended.iter().filter(|e| to_types.contains(&e.name.as_str())).cloned());
                extended.retain(|e| !to_types.contains(&e.name.as_str()));
                MemberKind::Attribute { name: self.identifier()?, ty, read_only, inherits }
            }
        } else if matches!(self.peek(), "iterable" | "async_iterable" | "maplike" | "setlike") {
            self.collection()?
        } else {
            let returns = self.ty()?;
            let name = if self.is("(") { String::new() } else { self.identifier()? };
            // SVG Paths has `DOMString type;` in an interface.
            if self.is(";") {
                self.is_old = true;
                MemberKind::Attribute { name, ty: returns, read_only: false, inherits }
            } else {
                MemberKind::Operation { name, returns, arguments: self.arguments()?, special }
            }
        };
        self.raised()?;
        let mut member = Member { kind, extended, is_static, of: of.to_string(), link: String::new() };
        // The first token with the member's name is that name: an argument's comes after it, and a type is no member.
        let name = match &member.kind {
            MemberKind::Constructor { .. } => "constructor",
            _ => member.name(),
        };
        let own =
            self.tokens[start..self.at].iter().find(|t| !t.string && t.text.trim_start_matches('_') == name);
        member.link = own.map_or_else(String::new, |token| token.link.clone());
        self.expect(";")?;
        Ok(member)
    }

    fn collection(&mut self) -> Result<MemberKind> {
        let mut kind = self.identifier()?;
        let mut depth = 0;
        loop {
            match self.peek() {
                "<" | "(" => depth += 1,
                // “If two type parameters are given, then the interface has a pair iterator” (Web IDL §2.5.9).
                "," if depth == 1 && matches!(kind.as_str(), "iterable" | "async_iterable") => {
                    kind = format!("pair {kind}");
                }
                ">" | ")" => depth -= 1,
                ";" if depth == 0 => return Ok(MemberKind::Collection(kind)),
                "" => bail!("the block ends in `{kind}`"),
                _ => {}
            }
            self.at += 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(text: &str) -> Idl {
        let mut idl = Idl::default();
        let page =
            crate::whatwg::page(&format!("<pre class=\"def idl\">{text}</pre>")).expect("the page reads");
        blocks(&page).iter().for_each(|block| idl.read_text(block).expect("the IDL reads"));
        idl
    }

    /// spec 020 FR16: an extended attribute that is not known is an error: what a page sees of it would be missing without
    /// a word.
    #[test]
    fn unknown_extended_attributes_are_refused() {
        let error = Idl::default()
            .read_text("interface A { [Sticky] attribute long a; };")
            .expect_err("it is unknown");
        assert!(format!("{error:#}").contains("[Sticky]"), "{error:#}");
        Idl::default()
            .read_text("interface A { [PutForwards=b] readonly attribute A a; };")
            .expect("it reads");
    }

    /// spec 020 FR16: what another standard's extract says adds to a declaration, and never replaces it.
    #[test]
    fn extracts_only_add() {
        let mut idl = read("interface A { attribute long a; }; dictionary D { long d; }; typedef long T;");
        let more = "interface A { attribute long b; }; partial interface A { attribute long c; }; \
                    partial dictionary D { long e; }; typedef DOMString T; interface B {};";
        idl.add_text(more).expect("it reads");
        let names =
            |idl: &Idl| -> Vec<String> { idl.members_of("A").map(|m| m.name().to_string()).collect() };
        assert_eq!(names(&idl), ["a", "c"]);
        assert_eq!(
            idl.dictionaries["D"].members.iter().map(|m| m.name.as_str()).collect::<Vec<_>>(),
            ["d", "e"]
        );
        assert!(
            matches!(idl.typedefs["T"].kind, Kind::Integer(32, true)) && idl.interfaces.contains_key("B")
        );
    }

    /// spec 020 FR2: a block in the syntax of its time is read: what a member throws, `in`, several parents, `[Constructor]`, `implements`. What has steps is there, what a newer text
    /// says of an interface stays, and one that another implements is its mixin.
    #[test]
    fn old_blocks_are_read() {
        let old = Idl::of(
            "interface Old : Base, Other { attribute float x setraises(DOMException); void turn(in float angle) raises(A, B); };\
             [NoInterfaceObject] interface Part { DOMString type; }; New implements Part; [Constructor(long a)] interface New { attribute long b; attribute long c; };",
        );
        let old = old.expect("it reads");
        assert!(old.is_old && !Idl::of("interface A { void b(long c); };").expect("it reads").is_old);
        assert_eq!(
            (old.interfaces["Old"].parent.as_deref(), old.all_mixins_of("Old")),
            (Some("Base"), vec!["Other".to_string()])
        );
        assert!(
            matches!(&old.interfaces["Old"].members[1].kind, MemberKind::Operation { returns, arguments, .. }
            if returns.kind == Kind::Plain("undefined".to_string()) && arguments[0].name == "angle")
        );
        let done = ["Old.turn", "Part.type", "New.constructor", "New.b", "New.c"];
        let old =
            old.of_its_time(|interface, member| done.contains(&format!("{interface}.{member}").as_str()));
        assert_eq!(old.interfaces["Old"].members.len(), 1);
        let mut all = Idl::of("[Exposed=Window] interface New { attribute long b; }; [LegacyWindowAlias=(Old,Older), Exposed=Window] interface Newer { };").expect("it reads");
        let added = all.add_old(old, &BTreeMap::new());
        // What nobody else declares, for the text's own file.
        let own = |all: Vec<&String>| all.into_iter().cloned().collect::<Vec<_>>().join(" ");
        assert_eq!(own(added.interfaces.keys().collect()), "Old");
        assert_eq!(own(added.partials.keys().collect()), "New");
        assert_eq!(own(added.mixins.keys().collect()), "Part");
        let names =
            |name: &str| all.members_of(name).map(|member| member.name().to_string()).collect::<Vec<_>>();
        assert_eq!(
            (names("New"), names("Old"), names("Part")),
            (
                vec!["b".to_string(), "c".to_string(), String::new()],
                vec!["turn".to_string()],
                vec!["type".to_string()]
            )
        );
        assert_eq!(all.mixins_of("New").collect::<Vec<_>>(), ["Part"]);
        assert_eq!(
            all.names_of_interfaces()
                .filter(|(_, of)| *of == "Newer")
                .map(|(name, _)| name)
                .collect::<Vec<_>>(),
            ["Newer", "Older"]
        );
        for wrong in ["interface A { void b() raises; };", "interface A { attribute long b throws(C); };"] {
            assert!(Idl::of(wrong).is_err(), "{wrong}");
        }
    }

    /// spec 020 FR2: what is written in today's syntax reads as the same again, and what this reading of IDL keeps too little of is refused.
    #[test]
    fn old_blocks_are_written_in_todays_syntax() {
        let of = |text: &str| Idl::of(text).expect("it reads");
        let old = of(
            "[Constructor(in unsigned long long a, optional float b)] interface Old : Base { const unsigned short ONE = 1; attribute float x setraises(DOMException); static Old? \
             of(in octet a, any... rest) raises(E); readonly attribute (long or sequence<DOMString>) y; };\
             dictionary Init : More { required unrestricted double a; boolean b = false; sequence<long> c = []; DOMString d = \"e\"; };",
        );
        let written = old.written().expect("it can be written");
        assert!(
            written.starts_with(
                "interface Old : Base {\n  const unsigned short ONE = 1;\n  attribute float x;\n"
            ),
            "{written}"
        );
        assert!(
            written.contains("  static Old? of(octet a, any... rest);\n")
                && written.contains("  constructor(unsigned long long a, optional float b);\n"),
            "{written}"
        );
        let again = of(&written);
        assert!(!again.is_old);
        assert_eq!(again.interfaces, old.interfaces);
        assert_eq!(again.dictionaries, old.dictionaries);
        for kept_too_short in
            ["interface A { iterable<long>; };", "enum E { \"a\" };", "callback C = undefined ();"]
        {
            assert!(of(kept_too_short).written().is_err(), "{kept_too_short}");
        }
    }

    /// spec 020 FR2: a mixin that has become an interface gives it what is left of it, as `SVGLocatable` became `SVGGraphicsElement`, and steps under the name of an interface are its mixin's.
    #[test]
    fn a_mixin_can_have_become_an_interface() {
        let old = || {
            Idl::of("interface A : Element, Located { }; interface B : Element, Located { }; interface Located { readonly attribute A near; long box(); };").expect("it reads")
        };
        let has = old().members_by_name();
        let near = |interface: &str, member: &str| interface == "A" && member == "near";
        let mut all = Idl::of("interface Element { }; interface Drawn : Element { long box(); }; interface A : Drawn { }; interface B : Drawn { };").expect("it reads");
        let added = all.add_old(old().of_its_time(near), &has);
        assert_eq!(added.includes, BTreeMap::from([("Drawn".to_string(), vec!["Located".to_string()])]));
        assert_eq!(all.members_of("Located").map(Member::name).collect::<Vec<_>>(), ["near"]);
        // Nobody has another member of it, so each that had it has it still.
        let mut others =
            Idl::of("interface Element { }; interface A : Element { }; interface B : Element { };")
                .expect("it reads");
        let added = others.add_old(old().of_its_time(near), &has);
        assert_eq!(added.includes.keys().collect::<Vec<_>>(), ["A", "B"]);
    }

    /// spec 020 FR2: an interface has the members of its definition and of its partial ones, and names its mixins.
    #[test]
    fn an_interface_has_the_members_of_its_parts() {
        let idl = read(
            "[Exposed=Window] interface Node : EventTarget { const unsigned short A = 1; // a comment\n \
             readonly attribute Node? parent; };\n\
             interface mixin More { undefined add((Node or DOMString)... nodes); };\n\
             Node includes More;\n\
             [Exposed=Worker] partial interface Node { Node clone(optional boolean deep = false); };",
        );
        assert_eq!(idl.interfaces["Node"].parent.as_deref(), Some("EventTarget"));
        let names: Vec<&str> = idl.members_of("Node").map(Member::name).collect();
        assert_eq!(names, ["A", "parent", "clone"]);
        assert_eq!(idl.mixins_of("Node").collect::<Vec<_>>(), ["More"]);
        assert_eq!(idl.members_of("More").map(Member::name).collect::<Vec<_>>(), ["add"]);
    }

    /// spec 020 FR2: the types, the default values and the special members of the grammar.
    #[test]
    fn types_and_members_read() {
        let idl = read(
            "dictionary Init : Base { required unsigned long long size; (DOMString or sequence&lt;long>)? of = null; };\n\
             enum Mode { \"open\", \"closed\" };\n\
             typedef (Request or USVString) RequestInfo;\n\
             [LegacyTreatNonObjectAsNull] callback Handler = any (Event event);\n\
             interface Map { iterable&lt;DOMString, any>; readonly setlike&lt;DOMString>; stringifier; \
             getter DOMString item(unsigned long index); static Map of(any... values); };",
        );
        let init = &idl.dictionaries["Init"];
        assert_eq!(init.members[0].ty.kind, Kind::Integer(64, false));
        assert!(init.members[0].required);
        assert_eq!(init.members[1].default, Some(Value::Null));
        assert_eq!(idl.enumerations["Mode"], ["open", "closed"]);
        assert!(matches!(&idl.typedefs["RequestInfo"].kind, Kind::Union(members) if members.len() == 2));
        assert_eq!(idl.callbacks["Handler"].returns.kind, Kind::Plain("any".into()));
        let map = &idl.interfaces["Map"];
        assert_eq!(map.members[0].kind, MemberKind::Collection("pair iterable".into()));
        assert_eq!(map.members[1].kind, MemberKind::Collection("setlike".into()));
        assert_eq!(map.members[2].kind, MemberKind::Stringifier);
        assert!(map.members[4].is_static);
    }

    /// spec 020 FR1, FR2: an interface can have other names on `Window` (Web IDL §3.4.8), and one definition can be that of the same member of several
    /// interfaces: “The ⟦`x`⟧ attribute” of `DOMPointReadOnly` and `DOMPoint` (Geometry §2).
    #[test]
    fn names_and_definitions_that_interfaces_share_are_known() {
        let idl = read(
            "interface Fixed { readonly attribute double <a href=#x>x</a>; static Fixed <a href=#of>of</a>(); };\n\
             [LegacyWindowAlias=(OldPoint,Older)] interface Point : Fixed { attribute double <a href=#x>x</a>; attribute double <a href=#x>y</a>; \
             Point <a href=#of>of</a>(); };\n\
             interface Other { attribute double x; }; interface mixin More {}; callback interface Back { undefined go(); };",
        );
        let names: BTreeMap<&str, &str> = idl.names_of_interfaces().collect();
        assert_eq!((names["Point"], names["OldPoint"], names["Older"]), ("Point", "Point", "Point"));
        assert_eq!((names["More"], names["Back"], names.len()), ("More", "Back", 7));
        let of = |name: &str| {
            idl.members_of(name).map(|member| (member.name(), idl.also(member))).collect::<Vec<_>>()
        };
        // What one of them has as a static member is another thing, and so is a member with another name.
        assert_eq!(of("Fixed"), [("x", vec!["Point"]), ("of", vec![])]);
        assert_eq!(of("Point"), [("x", vec!["Fixed"]), ("y", vec![]), ("of", vec![])]);
        assert_eq!(of("Other"), [("x", vec![])]);
    }
}
