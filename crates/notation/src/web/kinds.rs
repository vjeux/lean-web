//! The steps of all texts as one world to follow values through (`crate::flow`): the algorithms, what a program gives the members of interfaces by their IDL, and
//! what the texts say that objects and structs have.

use std::collections::btree_map::Entry;

use super::*;
#[cfg(test)]
use crate::flow::Beside;
#[cfg(test)]
use crate::flow::engine::Limits;
use crate::flow::prims::{self, Taken};
use crate::flow::tree::{self, Mode, Reader, Ty};
use crate::flow::value::{self as kinds, Name as Interned};
use crate::flow::{self, Algorithm, Doubt, Found, World};
use crate::term::head;
use notation::idl::{Kind as IdlKind, MemberKind, Type};

/// What the operations give that only the host has, where the phrasebook doesn't say it (`lean/Web/`).
const OF_THE_HOST: &[(&str, u32)] = &[("ByteSequenceOf", kinds::TEXT), ("ThePageToOpen", kinds::RECORD)];

/// The type of a value that IDL declares, as Web IDL's steps make it of what a program gives (§3.2).
fn of_idl(idl: &Idl, ty: &Type, depth: usize) -> Ty {
    let inner = |ty: &Type| of_idl(idl, ty, depth + 1);
    if depth > 12 {
        return Ty::Any;
    }
    match &ty.kind {
        IdlKind::Plain(name) => match name.as_str() {
            "undefined" => Ty::All(kinds::UNDEFINED),
            "boolean" => Ty::All(kinds::BOOLEAN),
            "object" => Ty::All(kinds::OBJECT),
            "symbol" => Ty::All(kinds::SYMBOL),
            "bigint" => Ty::All(kinds::BIGINT),
            "DOMString" | "USVString" => Ty::All(kinds::STRING),
            "ByteString" => Ty::All(kinds::TEXT),
            _ => Ty::All(kinds::LANGUAGE),
        },
        IdlKind::Integer(..) => Ty::All(kinds::MATH),
        IdlKind::Float(..) => Ty::All(kinds::NUMBER),
        IdlKind::Nullable(of) => Ty::Either(vec![Ty::All(kinds::NULL), inner(of)]),
        IdlKind::Union(all) => Ty::Either(all.iter().map(inner).collect()),
        IdlKind::Of(name, all) => match (name.as_str(), all.as_slice()) {
            ("sequence" | "FrozenArray", [of]) => Ty::List(Box::new(inner(of))),
            ("record", _) => Ty::Record(flow::engine::MAP),
            ("Promise" | "async_sequence", _) => Ty::All(kinds::RECORD),
            _ => Ty::Any,
        },
        IdlKind::Named(name) => {
            if idl.interfaces().any(|one| one.name == *name) {
                Ty::Object(head(name))
            } else if idl.enumerations.contains_key(name) {
                Ty::All(kinds::STRING)
            } else if idl.dictionaries.contains_key(name) {
                Ty::Record(flow::engine::MAP)
            } else if idl.callbacks.contains_key(name) || idl.callback_interfaces.contains_key(name) {
                Ty::All(kinds::RECORD)
            } else if let Some(of) = idl.typedefs.get(name) {
                inner(of)
            } else {
                Ty::Any
            }
        }
    }
}

/// What a member gets: the type of each of its arguments, by the name that the notation gives it.
fn arguments_of(idl: &Idl, member: &idl::Member) -> Vec<(String, Ty)> {
    let one = |argument: &idl::Argument| {
        let own = of_idl(idl, &argument.ty, 0);
        let own = match (argument.variadic, argument.optional && argument.default.is_none()) {
            (true, _) => Ty::List(Box::new(own)),
            (false, true) => Ty::Either(vec![own, Ty::All(kinds::ABSENT)]),
            // A default can be of another kind: `= {}` of a dictionary is one, and a number of a union.
            (false, false) => own,
        };
        (bulk::alias(&argument.name), own)
    };
    match &member.kind {
        MemberKind::Operation { arguments, .. } | MemberKind::Constructor { arguments } => {
            arguments.iter().map(one).collect()
        }
        MemberKind::Attribute { ty, .. } => vec![("value".to_string(), of_idl(idl, ty, 0))],
        _ => vec![],
    }
}

/// What the steps of a member have to give, so that Web IDL's steps make a value of the language of it that is one of its type (§3.2, `ConvertToJavaScript` of `spec-data/webidl/`). None for a constructor, whose
/// object is there before its steps, and for a type that everything can be of.
fn wanted_of(idl: &Idl, member: &idl::Member, is_a_getter: bool) -> Option<Ty> {
    match &member.kind {
        MemberKind::Operation { returns, special, .. } if special.as_deref() != Some("deleter") => {
            result_of(idl, returns, 0)
        }
        MemberKind::Attribute { ty, .. } if is_a_getter => result_of(idl, ty, 0),
        _ => None,
    }
}

fn result_of(idl: &Idl, ty: &Type, depth: usize) -> Option<Ty> {
    let inner = |ty: &Type| result_of(idl, ty, depth + 1);
    if depth > 12 {
        return None;
    }
    match &ty.kind {
        IdlKind::Plain(name) if name == "undefined" || name == "any" => None,
        // It takes a mathematical value for an integer, and either for the others.
        IdlKind::Float(..) => Some(Ty::All(kinds::MATH | kinds::NUMBER)),
        IdlKind::Nullable(of) => Some(Ty::Either(vec![Ty::All(kinds::NULL), inner(of)?])),
        IdlKind::Union(all) => Some(Ty::Either(all.iter().map(inner).collect::<Option<_>>()?)),
        // The array itself, which a page gets each time.
        IdlKind::Of(name, _) if name == "FrozenArray" || name == "ObservableArray" => {
            Some(Ty::All(kinds::OBJECT))
        }
        IdlKind::Named(name) if idl.typedefs.contains_key(name) => inner(&idl.typedefs[name]),
        _ => match of_idl(idl, ty, depth) {
            Ty::Any => None,
            // Null goes to the page as it is, whether the IDL has a `?` there or not.
            Ty::Object(name) => Some(Ty::Either(vec![Ty::All(kinds::NULL), Ty::Object(name)])),
            wanted => Some(wanted),
        },
    }
}

/// What the parameters of a member's steps get (`lean/Web/Idl/Bindings.lean`, `given`).
fn given(params: &[(Interned, Mode)], arguments: &[(String, Ty)], object: Option<Ty>) -> Vec<Option<Ty>> {
    let is_an_argument = |name: &str| arguments.iter().any(|(one, _)| one == name);
    let mut out = Vec::new();
    let mut rest = params;
    if let (Some(object), Some(((name, _), more))) = (object, params.split_first())
        && !is_an_argument(name)
    {
        out.push(Some(object));
        rest = more;
    }
    for (at, (name, _)) in rest.iter().enumerate() {
        let own = arguments
            .iter()
            .find(|(one, _)| one == name)
            .or_else(|| arguments.get(at).filter(|(one, _)| rest.iter().all(|(param, _)| param != one)));
        out.push(Some(own.map_or(Ty::All(kinds::ABSENT), |(_, ty)| ty.clone())));
    }
    out
}

/// Add the algorithms of a text, from the Lean that is generated for them.
fn add_steps(
    world: &mut World,
    reader: &mut Reader,
    text: Interned,
    book: &Phrasebook,
    codes: Vec<(Header, Code)>,
) -> Result<()> {
    for (header, code) in codes {
        let name = head(&program::alg_id(&header)?);
        let Code::Apply(_, steps) = &code else { continue };
        let Some(steps) = steps.first() else { continue };
        let mode = |param: &Term| match param.parts()[0].text() {
            "optional" => Mode::Optional,
            "rest" => Mode::Rest,
            _ => Mode::Required,
        };
        // The receiver of a method is there, too.
        let params: Vec<(Interned, Mode)> =
            header.given().iter().map(|param| (head(param.parts()[1].text()), mode(param))).collect();
        let mut given = vec![None; params.len()];
        if let Some((of, Some(_))) = &header.receiver {
            given[0] = Some(tree::ty(&program::type_of(book, of)?));
        }
        let algorithm = Algorithm {
            text,
            given,
            wanted: None,
            params,
            wraps: program::returns_completion(&header),
            steps: reader.steps(steps),
        };
        world.algorithms.entry(name).or_insert(algorithm);
    }
    Ok(())
}

/// The world of all texts.
pub fn world(library: &Library) -> Result<World> {
    let idl = all_idl(library)?;
    let mut world = World::default();
    let of_each = in_parallel(&library.webs, |web| -> Result<_> {
        let edition = web.edition();
        let target = target(&edition);
        let parts = web.settled(web.corrected()?)?;
        let codes = program::codes(&target, &web.book, &parts.iter().collect::<Vec<_>>())
            .with_context(|| format!("in {}", web.name))?;
        let mut members = Vec::new();
        for entry in web.sections()?.iter().flat_map(|section| &section.entries) {
            for (of, field, kind) in fields::all_members_of(entry) {
                members.push((head(of), head(field), tree::ty(&program::type_of(&web.book, kind)?)));
            }
        }
        Ok((web.name.clone(), codes, members, declared::members_of(library, web)?))
    });
    let mut reader = Reader::default();
    let mut others: BTreeMap<String, String> = BTreeMap::new();
    for (web, one) in library.webs.iter().zip(of_each) {
        let (text, codes, members, own) = one?;
        let text = head(&text);
        others.extend(own);
        for (of, field, ty) in members {
            world.fields.entry(of).or_default().insert(field, (Some(ty), true));
        }
        add_steps(&mut world, &mut reader, text, &web.book, codes)?;
    }
    for state in declared::first_states(library)?.into_values().flatten() {
        let own = world.fields.entry(head(&state.interface)).or_default();
        for slot in state.slots {
            own.entry(head(&slot)).or_insert((None, true));
        }
        if let Some(algorithm) = world.algorithms.get_mut(head(&state.algorithm)) {
            algorithm.given[0] = Some(Ty::Object(head(&state.interface)));
        }
    }
    world.written = world.algorithms.values().map(|algorithm| algorithm.text).collect();
    add_interfaces(&mut world, &idl, &others);
    let language = library.language_headers()?;
    for header in language {
        let Some(returns) = &header.returns else { continue };
        let name = head(&program::alg_id(header)?);
        if let Ok(code) = program::type_of(&Phrasebook::default(), returns) {
            world.results.insert(name, tree::ty(&code));
        }
    }
    for web in &library.webs {
        for (_, header) in &web.book.host {
            let header = file::header(header)?;
            let Some(returns) = &header.returns else { continue };
            world.results.insert(head(&header.name), tree::ty(&program::type_of(&web.book, returns)?));
        }
        for (child, parent) in &web.book.parents {
            world.parents.insert(head(child), head(parent));
        }
    }
    for (name, bits) in OF_THE_HOST {
        world.results.insert(name, Ty::All(*bits));
    }
    world.taken = Taken::of(&asked::read(Path::new(prims::TABLE))?)?;
    world.names = fields::given(library, Path::new("."))?;
    world.names.extend(world.above.keys());
    for (target, meaning) in vocabulary(library)?.iter() {
        if let (Meaning::Member(name), Some((text, _))) = (meaning, target.split_once('#')) {
            world.defined.entry(head(name)).or_default().insert(head(text));
        }
    }
    Ok(world)
}

/// Add what the IDL of all texts says: what implements what, and what a program gives the steps of each member. `others` are the members whose steps have another name.
fn add_interfaces(world: &mut World, idl: &Idl, others: &BTreeMap<String, String>) {
    for (address, said) in &idl.said {
        if let (idl::Said::Interface(name), Some((text, _))) = (said, address.split_once('#')) {
            world.declared.entry(head(name)).or_default().insert(head(text));
        }
    }
    for part in idl.parts() {
        let mut all: BTreeSet<Interned> = BTreeSet::new();
        let mut open = vec![part.name.clone()];
        while let Some(name) = open.pop() {
            if all.insert(head(&name)) {
                open.extend(idl.mixins_of(&name).map(str::to_string));
                open.extend(idl.parent_of(&name).map(str::to_string));
            }
        }
        world.above.entry(head(&part.name)).or_default().extend(all);
        let hosts: Vec<Interned> = idl.hosts_of(&part.name).map(head).collect();
        if !hosts.is_empty() {
            world.hosts.insert(head(&part.name), hosts);
        }
    }
    for part in idl.parts() {
        let mut before: BTreeMap<(bool, &str, bool), usize> = BTreeMap::new();
        for member in &part.members {
            let is_a_constructor = matches!(member.kind, MemberKind::Constructor { .. });
            let n = before.entry((member.is_static, member.name(), is_a_constructor)).or_default();
            let mut names = declared::own_names(member, *n);
            *n += 1;
            let of = head(&member.of);
            if let MemberKind::Attribute { name, .. } = &member.kind {
                let which = if member.is_static { "static " } else { "" };
                names = ["get", "set"].map(|how| format!("{how} {which}{of}.{name}")).to_vec();
            }
            let arguments = arguments_of(idl, member);
            // Those of event handlers are two algorithms for all of them, with the name of the attribute and then its object (HTML §8.1.8.1).
            if let MemberKind::Attribute { ty, .. } = &member.kind
                && declared::is_a_handler(ty)
            {
                for (name, value) in
                    declared::HANDLERS.iter().zip([None, arguments.first().map(|(_, ty)| ty.clone())])
                {
                    let Some(algorithm) = world.algorithms.get_mut(name) else { continue };
                    let own = [Some(Ty::All(kinds::STRING)), Some(Ty::Object(of)), value];
                    for (at, ty) in own.into_iter().enumerate().take(algorithm.params.len()) {
                        if let Some(ty) = ty {
                            algorithm.given[at] = Some(flow::either(algorithm.given[at].take(), ty));
                        }
                    }
                }
            }
            for name in names {
                let algorithm = head(others.get(&name).unwrap_or(&name));
                let Some(algorithm) = world.algorithms.get_mut(algorithm) else { continue };
                // A constructor's object is made before its steps run.
                let object = (!member.is_static).then_some(Ty::Object(of));
                let is_a_getter = name.starts_with("get ");
                // The setter of an indexed property has the getter's name with other words in front of it.
                if let Some(wanted) =
                    wanted_of(idl, member, is_a_getter).filter(|_| !name.starts_with("set "))
                {
                    algorithm.wanted = Some(flow::either(algorithm.wanted.take(), wanted));
                }
                let arguments = if is_a_getter { &[] } else { arguments.as_slice() };
                for (at, ty) in given(&algorithm.params, arguments, object).into_iter().enumerate() {
                    if let Some(ty) = ty {
                        algorithm.given[at] = Some(flow::either(algorithm.given[at].take(), ty));
                    }
                }
            }
        }
    }
    // “`supported property names of X`”: Web IDL calls them with an object of that interface. And “`after creating X`” with the namespace object of `X`, or with the interface object, which is a function and no `X`.
    for (name, algorithm) in &mut world.algorithms {
        let created = name.split_once("after creating ");
        if let Some((_, of)) = name.rsplit_once(" of ").or(created)
            && let Some((of, _)) = world.above.get_key_value(of)
            && algorithm.given.first().is_some_and(Option::is_none)
            && name.contains(' ')
        {
            let is_an_interface = created.is_some() && idl.interfaces().any(|one| one.name == *of);
            algorithm.given[0] = Some(if is_an_interface { Ty::All(kinds::OBJECT) } else { Ty::Object(of) });
        }
    }
    // “Their deserialization steps, given _serialized_ and _value_, are”: a text describes them for an interface and has a name of its own for them (`where called("… of X")`). The object is
    // the parameter that every one of the four calls _value_ (HTML §2.7.1, §2.7.2).
    for (name, algorithm) in others {
        if let Some((what, of)) = name.rsplit_once(" of ")
            && OF_PASSING.contains(&what)
            && let Some((of, _)) = world.above.get_key_value(of)
            && let Some(algorithm) = world.algorithms.get_mut(algorithm.as_str())
        {
            for at in (0..algorithm.params.len()).filter(|at| algorithm.params[*at].0 == "value") {
                algorithm.given[at] = Some(flow::either(algorithm.given[at].take(), Ty::Object(of)));
            }
        }
    }
}

/// The steps that a text describes for an interface whose objects can be passed to another realm (HTML §2.7.1, §2.7.2).
const OF_PASSING: &[&str] =
    &["serialization steps", "deserialization steps", "transfer steps", "transfer-receiving steps"];

/// What stops in a text, by the doubt, the rule and what is wrong.
#[derive(Default)]
struct Stops<'f> {
    finds: BTreeMap<(usize, &'f str, &'f str), Vec<&'f Found>>,
    /// What a condition asks for and no value ever is.
    asked: BTreeMap<&'f str, Vec<&'f Found>>,
}

/// Whether a find waits for a text: nobody has written that yet, and it has to give the slot that is asked for.
fn waits(world: &World, one: &Found) -> bool {
    one.of.is_some_and(|text| !world.written.contains(text))
}

/// Which runs a step stops.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Who {
    /// Each that comes to it: `stops`.
    Every,
    /// Only those in which one of these gives it something: `may stop`.
    Only(BTreeSet<String>),
}

impl Who {
    fn of(one: &Found) -> Who {
        if one.is_always {
            return Who::Every;
        }
        let all = if one.to_blame.is_empty() { &one.by } else { &one.to_blame };
        match all.is_empty() {
            true => Who::Only(["a program".to_string()].into()),
            false => Who::Only(all.iter().map(ToString::to_string).collect()),
        }
    }

    fn are_among(&self, others: &Who) -> bool {
        match (self, others) {
            (_, Who::Every) => true,
            (Who::Every, Who::Only(_)) => false,
            (Who::Only(own), Who::Only(others)) => own.is_subset(others),
        }
    }

    fn join(&mut self, other: Who) {
        match (&mut *self, other) {
            (Who::Only(own), Who::Only(others)) => own.extend(others),
            (_, Who::Every) => *self = Who::Every,
            (Who::Every, _) => {}
        }
    }

    fn names(&self) -> String {
        match self {
            Who::Every => String::new(),
            Who::Only(all) => all.iter().map(String::as_str).collect::<Vec<_>>().join(", "),
        }
    }
}

/// Where what stops is kept, by a number of all that the steps are followed through and of the sources that follow them: a text of which only the lists are another one is the same world, and so is any text for a program that only reads
/// something else in another way.
///
/// For whoever thinks of following less (Jan 2 2027): over all texts two million walks go through 600,000 contexts, each as often as a cell that it has read grows, three times on average. The algorithms don't split: by what calls what,
/// 7,595 of 8,152 are one connected group in 52 texts, so that no text can be followed without the others, and no answer kept by text. What did help is that few walks that wait at the same time have to do with each other
/// (`flow::many`). To follow only what a change reaches would mean keeping the engine between runs, and proving that what is woken again gives what following from nothing gives; without that proof it would be a shortcut without its
/// theorem (the coordinator, Jan 1 2027). So only the world decides here.
const KEPT: &str = "target/notation/stops";

/// The sources that say what comes of a world: those that follow its steps, and this one, which makes the lines of what they find. What makes a world of the texts is none of them, for the world itself is in the number.
const FOLLOWS: &[(&str, &str)] = &[
    ("flow.rs", include_str!("../flow.rs")),
    ("flow/engine.rs", include_str!("../flow/engine.rs")),
    ("flow/prims.rs", include_str!("../flow/prims.rs")),
    ("flow/tree.rs", include_str!("../flow/tree.rs")),
    ("flow/value.rs", include_str!("../flow/value.rs")),
    ("flow/view.rs", include_str!("../flow/view.rs")),
    ("flow/walk.rs", include_str!("../flow/walk.rs")),
    ("flow/walk/conditions.rs", include_str!("../flow/walk/conditions.rs")),
    ("flow/walk/known.rs", include_str!("../flow/walk/known.rs")),
    ("web/kinds.rs", include_str!("kinds.rs")),
];

/// What stops in every text, as the last time where the world and what follows it are the same, and followed again where they are not.
fn kept_lines(world: &World) -> Result<Lines> {
    // All of a world is in maps by their keys, so it is shown in one order.
    let shown = format!("{world:?}");
    let of_all = [shown.as_str()].into_iter().chain(FOLLOWS.iter().map(|(_, source)| *source));
    let number = format!("{:016x}", asked::number_of(of_all));
    let path = Path::new(KEPT).join(format!("{number}.json"));
    if let Some(lines) =
        asked::is_file(&path).then(|| asked::read(&path).ok()).flatten().and_then(|text| of_json(&text))
    {
        return Ok(lines);
    }
    let lines = lines_of(world, &flow::found(world));
    std::fs::create_dir_all(KEPT).with_context(|| format!("creating {KEPT}"))?;
    let part = path.with_extension(std::process::id().to_string());
    std::fs::write(&part, as_json(&lines)).with_context(|| format!("writing {}", part.display()))?;
    std::fs::rename(&part, &path).with_context(|| format!("writing {}", path.display()))?;
    Ok(lines)
}

/// The lines as JSON: a text, its algorithm and rule, who comes there (nobody for every run), and what to say.
fn as_json(lines: &Lines) -> String {
    let all: Vec<serde_json::Value> = lines
        .iter()
        .flat_map(|(text, own)| own.iter().map(move |(about, (who, says))| (text, about, who, says)))
        .map(|(text, (algorithm, what), who, says)| {
            let who = match who {
                Who::Every => serde_json::Value::Null,
                Who::Only(all) => serde_json::json!(all),
            };
            serde_json::json!([text.to_string(), algorithm, what, who, says])
        })
        .collect();
    serde_json::Value::Array(all).to_string()
}

/// A line as JSON has it: the text, the algorithm and the rule, who comes there (none for every run), and what is said.
type AsKept = (String, String, String, Option<BTreeSet<String>>, String);

fn of_json(text: &str) -> Option<Lines> {
    let all: Vec<AsKept> = serde_json::from_str(text).ok()?;
    let mut lines = Lines::new();
    for (text, algorithm, what, who, says) in all {
        let who = who.map_or(Who::Every, Who::Only);
        lines.entry(head(&text)).or_default().insert((algorithm, what), (who, says));
    }
    Some(lines)
}

/// What stops in an algorithm: its name, and the rule with what the run can't get past.
type About = (String, String);

/// What stops in a text, with which runs that are, and what to say of it. Another caller of an algorithm changes nothing in it, but one that gives it something wrong.
type Lines = BTreeMap<Interned, BTreeMap<About, (Who, String)>>;

const STOPS: &str = ": stops: ";
const MAY_STOP: &str = ": may stop: ";
const FROM: &str = ", from ";

fn line((algorithm, what): &About, who: &Who) -> String {
    match who {
        Who::Every => format!("{algorithm}{STOPS}{what}"),
        Who::Only(_) => format!("{algorithm}{MAY_STOP}{what}{FROM}{}", who.names()),
    }
}

fn lines_of(world: &World, found: &[Found]) -> Lines {
    let mut out = Lines::new();
    let is_sure = |one: &&Found| one.doubt == Doubt::None && one.rule != flow::NEVER && !waits(world, one);
    for one in found.iter().filter(is_sure) {
        let about = (one.algorithm.to_string(), format!("{}: {}", one.rule, one.about));
        let who = Who::of(one);
        let says = format!("{}: {}: {}", step(one.algorithm, one.at), one.rule, one.what);
        match out.entry(one.text).or_default().entry(about) {
            Entry::Vacant(new) => drop(new.insert((who, says))),
            Entry::Occupied(mut old) => {
                let (known, said) = old.get_mut();
                // Say it of a step that stops every run, where there is one.
                if who == Who::Every && *known != Who::Every {
                    *said = says;
                }
                known.join(who);
            }
        }
    }
    out
}

/// The list of a text, beside its transcription.
pub const LIST: &str = "stops.txt";

/// What a list says of itself, behind its first line.
const HEAD: &str = "# `stops`: every run that comes to this step stops there, but one can go another way in the same algorithm. `may stop`: it stops only what those behind `from` give. What hangs on a condition in front of a step isn't here,\n\
                    # and much the rules can't see (docs/notation.md): a text without a list can stop too. `gen --check` refuses what isn't here (spec 020 FR1), and nobody writes a line in (`xtask/src/stops.rs`): `notation web stops lists` takes one\n\
                    # out when its step is repaired. `notation web stops <text>` says at which step each is, and what comes there.\n";

/// What a list has.
fn listed(text: &str) -> Result<BTreeMap<About, Who>> {
    let lines = text.lines().filter(|line| !line.is_empty() && !line.starts_with('#'));
    let read = |line: &str| {
        if let Some((algorithm, what)) = line.split_once(STOPS) {
            return Ok(((algorithm.to_string(), what.to_string()), Who::Every));
        }
        let (algorithm, what) = line.split_once(MAY_STOP).with_context(|| format!("“{line}”"))?;
        let (what, who) = what.split_once(FROM).with_context(|| format!("“{line}”"))?;
        let who = who.split(", ").map(str::to_string).collect();
        Ok(((algorithm.to_string(), what.to_string()), Who::Only(who)))
    };
    lines.map(read).collect()
}

/// The list without what stops no more, and with fewer runs where a step stops only some of those that it stopped; none when nothing is left.
fn shortened(list: &str, now: &BTreeMap<About, (Who, String)>) -> Result<Option<String>> {
    let mut out: String = list.split_inclusive('\n').take_while(|line| line.starts_with('#')).collect();
    let mut is_empty = true;
    for (about, known) in listed(list)? {
        let Some((who, _)) = now.get(&about) else { continue };
        writeln!(out, "{}", line(&about, if who.are_among(&known) { who } else { &known }))?;
        is_empty = false;
    }
    Ok((!is_empty).then_some(out))
}

/// Hold the texts to their lists (spec 020 FR1): a step that stops a run and that is in none has to be repaired before it lands, and what a list says of a step that is repaired goes. What there is to
/// say, and how much of that is to be repaired.
pub fn hold(library: &Library, texts: &[&Web], writes: bool) -> Result<(String, usize)> {
    let world = world(library)?;
    let lines = kept_lines(&world)?;
    let (mut out, mut wrong) = (String::new(), 0);
    for web in texts {
        let path = web.data.join(LIST);
        let list = if asked::is_file(&path) { asked::read(&path)? } else { String::new() };
        let of_this = || format!("a line of {} doesn't read", path.display());
        let none = BTreeMap::new();
        let now = lines.get(web.name.as_str()).unwrap_or(&none);
        let known = listed(&list).with_context(of_this)?;
        for (about, (who, says)) in now {
            if known.get(about).is_some_and(|known| who.are_among(known)) {
                continue;
            }
            match who {
                Who::Every => writeln!(out, "{}: a run stops in {says}", web.name)?,
                Who::Only(_) => {
                    writeln!(
                        out,
                        "{}: a run may stop in {says}, by what comes from {}",
                        web.name,
                        who.names()
                    )?;
                }
            }
            wrong += 1;
        }
        let left = shortened(&list, now)?;
        if left.as_deref().unwrap_or_default() == list {
            continue;
        }
        if !writes {
            writeln!(
                out,
                "{} has steps that are repaired: `notation web stops lists {}` takes them out",
                path.display(),
                web.name
            )?;
            wrong += 1;
            continue;
        }
        match left {
            Some(text) => edition::write(&path, &text)?,
            None => std::fs::remove_file(&path).with_context(|| format!("removing {}", path.display()))?,
        }
        writeln!(out, "{} is shorter now", path.display())?;
    }
    Ok((out, wrong))
}

/// How sure a find is.
fn grade(one: &Found) -> usize {
    match (one.doubt, one.is_always) {
        (Doubt::None, true) => 0,
        (Doubt::None, false) => 1,
        (Doubt::Condition, _) => 2,
        (Doubt::Unknown, _) => 3,
    }
}

/// What the grades mean. Those of the first two are refused.
const GRADES: [&str; 4] = [
    "stops: every run that comes there",
    "may stop: only what some give",
    "stops when a condition in front lets a run through",
    "stops when a condition about something unknown lets a run through",
];

/// How many algorithms have a step that stops every run that comes to it, how many others one that stops some, and how many let none through.
#[derive(Default)]
struct Sizes {
    all: usize,
    stop: usize,
    may_stop: usize,
    never: usize,
}

impl Sizes {
    /// Of one text, or of all.
    fn of(world: &World, lines: &Lines, never: &BTreeSet<Interned>, text: Option<Interned>) -> Sizes {
        let is_one = |of: Interned| text.is_none_or(|text| text == of);
        let own: Vec<(&About, &Who)> = lines
            .iter()
            .filter(|(of, _)| is_one(of))
            .flat_map(|(_, all)| all.iter().map(|(about, (who, _))| (about, who)))
            .collect();
        let of_each = |is_every: bool| -> BTreeSet<&str> {
            let those = own.iter().filter(|(_, who)| (**who == Who::Every) == is_every);
            those.map(|((algorithm, _), _)| algorithm.as_str()).collect()
        };
        let stop = of_each(true);
        Sizes {
            all: world.algorithms.values().filter(|one| is_one(one.text)).count(),
            may_stop: of_each(false).difference(&stop).count(),
            stop: stop.len(),
            never: never.iter().filter(|name| is_one(world.algorithms[*name].text)).count(),
        }
    }
}

impl std::fmt::Display for Sizes {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let Sizes { all, stop, may_stop, never } = self;
        write!(
            f,
            "{stop} of {all} algorithms have a step that stops every run that comes to it, {may_stop} others have one that stops some, and {never} let no run through (by a step of their own or of what they call)"
        )
    }
}

impl Stops<'_> {
    fn show(&self) {
        let mut last = None;
        for ((grade, rule, what), all) in &self.finds {
            if last.replace(grade) != Some(grade) {
                println!(" {}:", GRADES[*grade]);
            }
            println!("  {rule}: {what}");
            for one in all.iter().take(MOST) {
                let by: Vec<Interned> = one.by.iter().copied().take(3).collect();
                let by = match Who::of(one) {
                    who @ Who::Only(_) if *grade == 1 => format!("{FROM}{}", who.names()),
                    _ if by.is_empty() => String::new(),
                    _ => format!("{FROM}{}", by.join(", ")),
                };
                println!("    {}{by}", step(one.algorithm, one.at));
            }
            if all.len() > MOST {
                println!("    and {} more", all.len() - MOST);
            }
        }
        if !self.asked.is_empty() {
            println!(" asked in vain: the other way is never taken, or two names mean the same");
        }
        for (what, all) in &self.asked {
            let steps: Vec<String> = all.iter().take(MOST).map(|one| step(one.algorithm, one.at)).collect();
            println!("  {what}: {}", steps.join(", "));
        }
    }
}

/// `web stops [<text> …]`: where a run stops, by text. `web stops values <algorithm> …`: what these algorithms get and give, by the steps that call them. `web stops list <text> <commit>`: what its list would
/// be, for whoever may write one (`xtask/src/stops.rs`), at the commit that is checked out.
pub fn stops(library: &Library, wanted: &[&str]) -> Result<bool> {
    // `web stops lists [<text> …]`: the lists without what is repaired.
    if let ["lists", texts @ ..] = wanted {
        let texts = library.wanted(texts)?;
        let (said, wrong) = hold(library, &texts, true)?;
        print!("{said}");
        return Ok(wrong == 0);
    }
    let world = world(library)?;
    if let ["values", algorithms @ ..] = wanted {
        algorithms.iter().flat_map(|name| flow::values(&world, name)).for_each(|line| println!("{line}"));
        return Ok(true);
    }
    let found = flow::found(&world);
    let lines = lines_of(&world, &found);
    let never = flow::never_through(&world);
    if let ["list", text, commit] = wanted {
        let own = lines.get(text).with_context(|| format!("nothing stops in {text}"))?;
        let every = own.values().filter(|(who, _)| *who == Who::Every).count();
        let sizes = Sizes::of(&world, &lines, &never, Some(head(text)));
        let own: Vec<String> = own.iter().map(|(about, (who, _))| line(about, who)).collect();
        println!(
            "# At {commit}, where this list began: {sizes}. The list had {every} lines `stops` and {} `may stop`.",
            own.len() - every
        );
        println!("{HEAD}{}", own.join("\n"));
        return Ok(true);
    }
    let mut texts: BTreeMap<Interned, Stops> = BTreeMap::new();
    let mut waiting: BTreeMap<Interned, BTreeSet<&str>> = BTreeMap::new();
    for one in &found {
        if let Some(text) = one.of.filter(|_| waits(&world, one)) {
            waiting.entry(text).or_default().insert(&one.about);
            continue;
        }
        let own = texts.entry(one.text).or_default();
        match one.rule {
            flow::NEVER => own.asked.entry(&one.what).or_default().push(one),
            rule => own.finds.entry((grade(one), rule, &one.what)).or_default().push(one),
        }
    }
    let is_wanted = |text: &Interned| wanted.is_empty() || wanted.contains(text);
    texts.retain(|text, _| is_wanted(text));
    waiting.retain(|text, _| is_wanted(text));
    for (text, slots) in &waiting {
        let all: Vec<&str> = slots.iter().copied().collect();
        println!("{text}: not written yet, and {} of its slots are asked for: {}", all.len(), all.join(", "));
    }
    let waiting: usize = waiting.values().map(BTreeSet::len).sum();
    for (text, own) in &texts {
        println!("\n{text}: {}", Sizes::of(&world, &lines, &never, Some(text)));
        own.show();
    }
    println!(
        "\nall texts: {}. {waiting} slots wait for texts that are not written yet. A text with none of this can stop all the same: docs/notation.md says what isn't seen.",
        Sizes::of(&world, &lines, &never, None)
    );
    Ok(found.is_empty())
}

/// How many steps are shown for one thing.
const MOST: usize = 6;

fn step(algorithm: &str, at: &str) -> String {
    if at.is_empty() { algorithm.to_string() } else { format!("{algorithm} at {at}") }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A world with one text, `a`: its algorithms, what its entries `fields X` say that something has, and its IDL.
    fn small(notation: &str, idl: &str) -> World {
        let book = Phrasebook::parse(BOOK).expect("the phrasebook reads");
        let mut clauses = file::parse(notation).expect("the notation reads");
        for item in clauses.iter_mut().flat_map(|clause| &mut clause.items) {
            if let Item::Algorithm(_, lines) = item {
                ends::return_at_the_end(lines);
            }
        }
        let mut world = World::default();
        let mut reader = Reader::default();
        for clause in &clauses {
            for item in &clause.items {
                let Item::Members(members) = item else { continue };
                for member in &members.all {
                    let name = head(member.parts()[0].parts()[0].text());
                    let ty = tree::ty(&program::type_of(&book, &member.parts()[1]).expect("a type"));
                    world.fields.entry(head(&members.of)).or_default().insert(name, (Some(ty), true));
                }
            }
        }
        let is_steps = |clause: &&Clause| matches!(clause.items[..], [Item::Algorithm(..)]);
        let part = Transcribed {
            id: "a".into(),
            top: "a".into(),
            clauses: clauses.iter().filter(is_steps).cloned().collect(),
            layout: String::new(),
            words: crate::layout::Words::default(),
        };
        let target = Target { namespace: "Web.Gen.A", title: "A" };
        let codes = program::codes(&target, &book, &[&part]).expect("it generates");
        add_steps(&mut world, &mut reader, "a", &book, codes).expect("they read");
        world.written = ["a"].into();
        let machine = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").join(prims::TABLE);
        world.taken = Taken::of(&std::fs::read_to_string(machine).expect("it is there")).expect("it reads");
        let idl = Idl::of(&idl::in_text(idl, "a")).expect("the IDL reads");
        add_interfaces(&mut world, &idl, &BTreeMap::new());
        world.names = reader.given.clone();
        world.names.extend(world.fields.values().flat_map(BTreeMap::keys).chain(world.above.keys()));
        world
    }

    const BOOK: &str = "[atom]\n@var($x)\n  _$x_\n";

    /// The list that the text would have.
    fn listed_of(notation: &str, idl: &str) -> Vec<String> {
        let world = small(notation, idl);
        let all = lines_of(&world, &flow::found(&world)).remove("a").unwrap_or_default();
        all.iter().map(|(about, (who, _))| line(about, who)).collect()
    }

    /// Clauses with some algorithms, each its header and its steps.
    fn clauses(algorithms: &str) -> String {
        let one = |(i, one): (usize, &str)| {
            format!("clause c{i}\n\n  operation {}\n", one.trim().replace('\n', "\n  "))
        };
        algorithms.split("\n\n").enumerate().map(one).collect::<Vec<_>>().join("\n")
    }

    /// The list of a text with these.
    fn of(algorithms: &str) -> Vec<String> {
        listed_of(&clauses(algorithms), "")
    }

    /// Who gives what does not fit.
    fn callers_of(algorithms: &str) -> Vec<Interned> {
        flow::found(&small(&clauses(algorithms), "")).into_iter().flat_map(|one| one.to_blame).collect()
    }

    /// spec 020 FR1: a step that no value it can get fits stops whenever a run comes there, and each rule finds that by itself: what a primitive takes, what has items, what has fields and which, what
    /// can be called, what has a value, and what is a Completion Record.
    #[test]
    fn a_step_that_no_run_gets_past_is_found() {
        assert_eq!(of("A()\n  return #stringLength(3)"), ["A: stops: another kind: #stringLength"]);
        assert_eq!(
            of("A()\n  let x = \"a\"\n  if x < 3 then return 1 else return 2"),
            ["A: stops: another kind: a comparison"]
        );
        assert_eq!(
            of("A()\n  for each x in true do perform B(x)\n\nB(x)\n  return x"),
            ["A: stops: no List: for each"]
        );
        assert_eq!(
            of("A()\n  let x = B()\n  return x.[[a]]\n\nB()\n  return null"),
            ["A: stops: a field of something that has none: [[a]]"]
        );
        let record = "  let x = Record { [[a]]: 1 }\n  let y = Record { [[b]]: 1 }\n";
        assert_eq!(
            of(&format!("A()\n{record}  return x.[[b]]")),
            ["A: stops: a field that it hasn't: [[b]]"]
        );
        assert_eq!(
            of("A(x)\n  return x.[[c]]"),
            ["A: stops: nothing gives: [[c]]"],
            "no name that anything has"
        );
        assert_eq!(
            of("A()\n  let x = 3\n  return x.(1)"),
            ["A: stops: a call of something that is no algorithm: a call"]
        );
        let never = "C(x)\n  return B()\n\nB(optional x)\n  let y = x\n  return y";
        assert_eq!(of(never), ["B: stops: an alias without a value: x"]);
        // Somebody else gives it: then the one who doesn't has forgotten it.
        let sometimes = [never, "\n\nD()\n  return B(1)"].concat();
        assert_eq!(of(&sometimes), ["B: may stop: an alias without a value: x, from C"]);
        assert_eq!(of("A()\n  return ? B()\n\nB()\n  return 1"), ["A: stops: no Completion Record: ?"]);
        // And the other way round: a Completion Record is never `true`, and a condition that asks it goes on without a word.
        let asked = |how: &str| {
            of(&format!(
                "A()\n  let x = B(1)\n  if {how} then return 1 else return 2\n\nB(y): normal(Boolean) | throw\n  if y is 2 then throw TypeError\n  return true"
            ))
        };
        let unread = ["A: stops: a Completion Record that nothing looks into: a comparison"];
        assert_eq!(asked("x is true"), unread);
        assert_eq!(asked("true is x"), unread);
        assert_eq!(asked("x.[[Value]] is true"), [""; 0]);
        assert_eq!(asked("x is a throw"), [""; 0]);
        assert_eq!(of("A()\n  return A()"), ["A: stops: no end: no end"]);
    }

    /// spec 020 FR1: nothing is said of what can go well: a value that is one thing on one way and another on the other, one of which nothing is known, and what a condition keeps away.
    #[test]
    fn what_can_go_well_is_no_find() {
        for steps in [
            // Whoever calls it can give a String.
            "A(x)\n  return #stringLength(x)",
            "A(x)\n  if x is 1 then let y = \"a\" else let y = 1\n  return #stringLength(y)",
            "A(x)\n  if x is a Record then return x.[[a]]\n  return Record { [[a]]: x }",
            "A()\n  let x = B()\n  if x is null then return null\n  return x.[[a]]\n\nB()\n  if C() is true then return null\n  return Record { [[a]]: 1 }\n\nC()\n  return true",
            // A later step gives the Record its field.
            "A()\n  let x = Record { [[a]]: 1 }\n  perform B(x)\n  return x.[[b]]\n\nB(x)\n  set x.[[b]] = 2",
            // “if x is not present” asks for what isn't there.
            "A()\n  return B()\n\nB(optional x)\n  if x is not present then return 0\n  return x",
        ] {
            assert_eq!(of(steps), [""; 0], "{steps}");
        }
        // Only the Records of the right kind are left after a question about one of their fields.
        let paint = "A(x)\n  let y = B(x)\n  if y.[[kind]] is ~color~ then return y.[[color]]\n  return y.[[server]]\n\nB(x)\n  if x is 1 then return Record { [[kind]]: ~color~, [[color]]: 1 }\n  return Record { [[kind]]: ~server~, [[server]]: 2 }";
        assert_eq!(of(paint), [""; 0]);
        // One of the two is asked for a field that it hasn't, behind a condition about something else: a run can come there or not, and the list has only what is sure.
        let perhaps = "A(x)\n  let y = Record { [[a]]: 1 }\n  if x is 1 then return y.[[b]]\n  return B(Record { [[b]]: 1 })\n\nB(x)\n  return x.[[b]]";
        assert_eq!(of(perhaps), ["A: stops: a field that it hasn't: [[b]]"], "whenever a run comes there");
    }

    /// spec 020 FR1: it is the mistake of whoever gives an operation what does not fit, when others give it what does.
    #[test]
    fn a_find_is_with_whoever_gives_the_wrong_thing() {
        let both = "A()\n  return SizeInBytes(\"a\")\n\nB()\n  return SizeInBytes(null)\n\nSizeInBytes(x)\n  return #stringLength(x)";
        assert_eq!(of(both), ["SizeInBytes: may stop: another kind: #stringLength, from B"]);
        assert_eq!(callers_of(both), ["B"]);
        let alone = "B()\n  return SizeInBytes(null)\n\nSizeInBytes(x)\n  return #stringLength(x)";
        assert_eq!(of(alone), ["SizeInBytes: stops: another kind: #stringLength"]);
        assert_eq!(
            callers_of(alone),
            [""; 0],
            "nobody gives it a String, so it can be the mistake of either"
        );
    }

    /// spec 020 FR1: an object of an interface has the slots that the texts say, those of what is above it and of the mixins that it includes; and what the steps of a member get is what its IDL says.
    #[test]
    fn a_member_gets_what_its_idl_says() {
        let idl = "interface A : Up { undefined b(DOMString x, B y); attribute long c; }; interface Up {}; interface mixin M {}; interface B {}; B includes M; dictionary D { long m; }; \
                   partial interface Up { undefined d(D x); };";
        let fields = "clause f\n\n  fields Up\n    [[up]]: Number\n\nclause g\n\n  fields M\n    [[mixed]]: String\n\n";
        let steps = |header: &str, lines: &str| {
            let own =
                format!("{fields}clause s\n\n  operation {header}\n    {}\n", lines.replace('\n', "\n    "));
            listed_of(&own, idl)
        };
        assert_eq!(steps("A.b(thisObject, x, y)", "return #stringLength(x)"), [""; 0]);
        assert_eq!(
            steps("A.b(thisObject, x, y)", "return x.[[up]]"),
            ["A.b: stops: a field of something that has none: [[up]]"]
        );
        assert_eq!(steps("A.b(thisObject, x, y)", "return y.[[mixed]]"), [""; 0]);
        assert_eq!(steps("A.b(thisObject, x, y)", "return thisObject.[[up]]"), [""; 0]);
        assert_eq!(
            steps("get A.c(thisObject)", "return thisObject.[[mixed]]"),
            ["get A.c: stops: nothing gives: [[mixed]]"]
        );
        assert_eq!(
            steps("set A.c(thisObject, value)", "set thisObject.[[own]] = value"),
            ["set A.c: stops: nothing gives: [[own]]"]
        );
        // A dictionary is a map, and its members are no fields.
        assert_eq!(
            steps("Up.d(thisObject, x)", "return x.[[mixed]]"),
            ["Up.d: stops: a field that it hasn't: [[mixed]]"]
        );
        // What is there once an interface is made is its interface object, which has nothing that its objects have: the slot is not looked for there. A property key is no function.
        assert_eq!(steps("after creating Up(made)", "return #stringLength(made)").len(), 1);
        assert_eq!(steps("after creating Up(made)", "return made.[[up]]"), [""; 0]);
    }

    /// spec 020 FR1: what the steps of a member give has to be a value of the type that its IDL says. “Return” without a value gives ~unused~, and so does the end of the steps: a page would get that. Four members of
    /// DOM's `TreeWalker` did it, whose steps only perform another algorithm.
    #[test]
    fn a_member_gives_what_its_idl_says() {
        let idl = "interface A { A? b(); undefined c(); any d(); attribute unrestricted double e; readonly attribute FrozenArray<A> f; (A or DOMString) g(); long h(); A i(); getter A (unsigned long j); };";
        let result = |header: &str, lines: &str| {
            let own = format!("clause s\n\n  operation {header}\n    {}\n", lines.replace('\n', "\n    "));
            let all = listed_of(&own, idl);
            let told = |line: &String| line.contains("another result");
            all.iter().filter(|line| told(line)).count()
        };
        // No “return”, one without a value, and values of another kind.
        for (header, lines) in [
            ("A.b(thisObject)", "perform A.c(thisObject)"),
            ("A.b(thisObject)", "return true"),
            ("get A.e(thisObject)", "return \"1\""),
            ("get A.f(thisObject)", "return « thisObject »"),
            ("A.g(thisObject)", "return 1"),
            ("A.h(thisObject)", "if thisObject is null then return 1\nreturn ~unused~"),
            ("determine the value of an indexed property of A(thisObject, j)", "return « »"),
        ] {
            assert_eq!(result(header, lines), 1, "{header}: {lines}");
        }
        for (header, lines) in [
            ("A.b(thisObject)", "if thisObject is null then return null\nreturn thisObject"),
            // It is for a page to see.
            ("A.b(thisObject)", "return ThrowCompletion(1)"),
            ("A.c(thisObject)", "set thisObject = 1"),
            ("A.d(thisObject)", "set thisObject = 1"),
            ("get A.e(thisObject)", "return 1"),
            ("set A.e(thisObject, value)", "set value = 1"),
            ("A.g(thisObject)", "return \"a\""),
            // A mixin of SVG 2 gives null without a `?` in its IDL: a page gets null.
            ("A.i(thisObject)", "return null"),
            // Nobody comes behind the last of these cases, as DOM's `nodeType` has them.
            ("A.h(thisObject)", "if thisObject is an Object with slot [[A]] then return 1"),
        ] {
            assert_eq!(result(header, lines), 0, "{header}: {lines}");
        }
    }

    /// spec 020 FR1: a condition takes values of its own kinds, as a primitive does, and some have one name for both. A wrong one is found in each place where a condition can have one, by the kinds that the
    /// machine takes there; where Infra says what the words of a condition mean, in its operation, with whoever asks.
    #[test]
    fn a_condition_takes_its_kinds_too() {
        let asks = |condition: &str| {
            format!(
                "A(x)\n  if {condition} then return 1\n  return Record {{ [[a]]: x, [[b]]: Record {{ [[c]]: 1 }} }}"
            )
        };
        for (condition, about) in [
            ("#startsWith(\"a\", null)", "another kind: #startsWith"),
            ("#startsWith(1, \"a\")", "another kind: #startsWith"),
            ("#isEven(\"2\")", "another kind: #isEven"),
            ("#isValidUtf8(\"a\")", "another kind: #isValidUtf8"),
            // A primitive in a condition.
            ("#stringLength(1) is 2", "another kind: #stringLength"),
            ("1 < \"a\"", "another kind: a comparison"),
            ("some one in 1 satisfies (one is 2)", "no List: a search"),
            ("null has field [[a]]", "a field of something that has none: [[a]]"),
            ("Record { [[c]]: 1 }.[[a]] is 1", "a field that it hasn't: [[a]]"),
        ] {
            // By itself, behind another one, and turned around.
            for condition in
                [condition.to_string(), format!("x is 3 or {condition}"), format!("not ({condition})")]
            {
                assert_eq!(of(&asks(&condition)), [format!("A: stops: {about}")], "{condition}");
            }
        }
        // Infra's operations, and somebody who asks them right.
        let infra = "\n\nHasNoItems(things)\n  if #isEmpty(things) then return true else return false\n\n\
                     IsAnItemOf(item, things)\n  if things contains item then return true else return false\n\n\
                     B()\n  if #isEmpty(« ») or « 1 » contains 1 then return 1 else return 2";
        for (condition, found) in [
            ("#isEmpty(1)", "HasNoItems: may stop: another kind: #isEmpty, from A"),
            ("null contains 1", "IsAnItemOf: may stop: no List: a search, from A"),
        ] {
            assert_eq!(of(&(asks(condition) + infra)), [found], "{condition}");
        }
        for condition in
            ["#isEmpty(\"\")", "« x » contains 1", "#startsWith(\"a\", \"\")", "#isEven(2)", "1 < 2"]
        {
            assert_eq!(of(&(asks(condition) + infra)), [""; 0], "{condition}");
        }
    }

    /// spec 020 FR1, spec 004 FR10: contexts that are followed beside each other end where they do when one is followed after the other, to the number of every context and of every place: in programs that nobody has thought of, which call
    /// each other in a ring, give their Records to each other and change them, with limits that they reach, so that the order decides what is told apart.
    #[test]
    fn beside_each_other_it_ends_as_one_after_the_other() {
        let (mut again, mut beyond, mut sizes) = (0, 0, BTreeSet::new());
        for seed in 1..=250 {
            let notation = clauses(&program_of(seed));
            let world = small(&notation, "");
            // Where a call gives another one a new Record each time, no run is short with limits of thousands.
            for limits in [
                Limits { contexts: 60, from: 80 },
                Limits { contexts: 3, from: 4 },
                Limits { contexts: 1, from: 2 },
            ] {
                let one = Beside { threads: 1, most: 1, few: 1 };
                let (alone, _) = flow::known_of(&world, limits, one);
                sizes.insert(alone.len());
                beyond += usize::from(limits.contexts < 4 && alone.contains("Rest("));
                for how in [
                    Beside { threads: 3, most: 2, few: 1 },
                    Beside { threads: 2, most: 7, few: 2 },
                    Beside { threads: 4, most: 512, few: 2 },
                ] {
                    let (beside, repeated) = flow::known_of(&world, limits, how);
                    again += repeated;
                    assert!(alone == beside, "{how:?} ends otherwise with {seed}:\n{notation}");
                }
            }
        }
        // Each case comes up: some are followed again, algorithms come to their limit, and the programs are of many sizes.
        assert!(again > 500 && beyond > 150 && sizes.len() > 300, "{again} {beyond} {}", sizes.len());
    }

    /// spec 020 FR1, spec 004 FR10: what is kept goes when one of the sources that follow a world is another one: each file of `flow/` is in the number, also one that somebody adds.
    #[test]
    fn what_follows_a_world_is_in_its_number() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
        let mut all = vec!["flow.rs".to_string(), "web/kinds.rs".to_string()];
        let mut open = vec![root.join("flow")];
        while let Some(directory) = open.pop() {
            for entry in std::fs::read_dir(directory).unwrap() {
                let path = entry.unwrap().path();
                match path.is_dir() {
                    true => open.push(path),
                    false => all.push(path.strip_prefix(&root).unwrap().display().to_string()),
                }
            }
        }
        all.sort();
        let named: Vec<&str> = FOLLOWS.iter().map(|(name, _)| *name).collect();
        assert_eq!(named, all);
        for (name, source) in FOLLOWS {
            assert_eq!(std::fs::read_to_string(root.join(name)).unwrap(), *source, "{name}");
        }
    }

    /// A program of a few algorithms, by a number.
    fn program_of(seed: u64) -> String {
        let mut number = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
        let mut next = |most: usize| -> usize {
            number = number.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            (number >> 33) as usize % most
        };
        let params: Vec<usize> = (0..3 + next(4)).map(|_| next(4)).collect();
        let mut out = Vec::new();
        for (own, count) in params.iter().enumerate() {
            let mut names: Vec<String> = (0..*count).map(|at| format!("x{at}")).collect();
            let mut lines = vec![format!("A{own}({})", names.join(", "))];
            for at in 0..2 + next(4) {
                let mut value = |names: &[String]| -> String {
                    let constants = ["null", "1", "2", "\"a\"", "true", "« »"];
                    let fields = ["a", "b", "c"];
                    match (next(5), names.len()) {
                        (0, _) | (_, 0) => constants[next(constants.len())].to_string(),
                        (1, len) => format!("{}.[[{}]]", names[next(len)], fields[next(3)]),
                        (_, len) => names[next(len)].clone(),
                    }
                };
                let (one, other, third) = (value(&names), value(&names), value(&names));
                let called = next(params.len());
                let args =
                    [&one, &other, &third].into_iter().take(params[called]).cloned().collect::<Vec<_>>();
                let call = format!("A{called}({})", args.join(", "));
                let field = ["a", "b", "c"][next(3)];
                let known = if names.is_empty() { None } else { Some(names[next(names.len())].clone()) };
                let (line, defines) = match (next(10), known) {
                    (0 | 1, _) => (format!("Record {{ [[a]]: {one}, [[b]]: {other} }}"), true),
                    (2, _) => (format!("« {one}, {other} »"), true),
                    (3 | 4, _) => (call, true),
                    (5, Some(known)) => (format!("set {known}.[[{field}]] = {one}"), false),
                    (6, Some(known)) => {
                        let args = vec!["one"; params[called]].join(", ");
                        (format!("for each one in {known} do perform A{called}({args})"), false)
                    }
                    (7, _) => (format!("closure(y)\n    return {call}"), true),
                    (8, Some(known)) => (format!("{known}({one})"), true),
                    _ => (format!("if {one} is {other} then return {third}"), false),
                };
                lines.push(if defines { format!("  let v{at} = {line}") } else { format!("  {line}") });
                if defines {
                    names.push(format!("v{at}"));
                }
            }
            lines.push(match names.last() {
                Some(name) => format!("  return {name}"),
                None => "  return 1".to_string(),
            });
            out.push(lines.join("\n"));
        }
        out.join("\n\n")
    }

    /// spec 020 FR1, spec 004 FR10: what stops in every text is kept as it was followed, with who comes there and what is said, and nothing that cannot be read is taken for it.
    #[test]
    fn what_stops_is_kept_as_it_was_followed() {
        let only = |names: &[&str]| Who::Only(names.iter().map(ToString::to_string).collect());
        let mut lines = Lines::new();
        let own = lines.entry(head("fetch")).or_default();
        own.insert(
            ("A".to_string(), "nothing gives: [[x]]".to_string()),
            (Who::Every, "A at 1: nothing gives: [[x]]".to_string()),
        );
        own.insert(
            ("B".to_string(), "another kind: #add".to_string()),
            (only(&["C", "D"]), "B at 2.1: another kind: #add".to_string()),
        );
        lines.entry(head("webidl")).or_default();
        let back = of_json(&as_json(&lines)).unwrap();
        let shown = |lines: &Lines| -> Vec<String> {
            lines
                .iter()
                .flat_map(|(text, own)| {
                    own.iter()
                        .map(move |(about, (who, says))| format!("{text} {about:?} {} {says}", who.names()))
                })
                .collect()
        };
        assert_eq!(shown(&back), shown(&lines));
        assert!(of_json("[1, 2").is_none() && of_json("{}").is_none());
    }

    /// spec 020 FR1: a list has no line about what does not stop any more, and none about more runs than stop; its first line stays, and with nothing left there is no list.
    #[test]
    fn a_list_only_gets_shorter() {
        let about = |algorithm: &str, what: &str| (algorithm.to_string(), what.to_string());
        let only = |names: &[&str]| Who::Only(names.iter().map(ToString::to_string).collect());
        let list = "# Why\nA: stops: no List: for each\nB: may stop: another kind: #add, from C, D\nE: stops: no end: no end\n";
        let now = |all: &[(About, Who)]| {
            all.iter().cloned().map(|(about, who)| (about, (who, String::new()))).collect()
        };
        let after = |all: &[(About, Who)]| shortened(list, &now(all)).unwrap();
        let (a, b, e) =
            (about("A", "no List: for each"), about("B", "another kind: #add"), about("E", "no end: no end"));
        let all = [(a.clone(), Who::Every), (b.clone(), only(&["C", "D"])), (e.clone(), Who::Every)];
        assert_eq!(after(&all).as_deref(), Some(list));
        // A is repaired, D gives the right thing now, and only F asks E for something that has no end.
        let left = "# Why\nB: may stop: another kind: #add, from C\nE: may stop: no end: no end, from F\n";
        assert_eq!(after(&[(b.clone(), only(&["C"])), (e, only(&["F"]))]).as_deref(), Some(left));
        // One that gives something wrong now, too, gets into no list by that.
        let left = "# Why\nB: may stop: another kind: #add, from C, D\n";
        assert_eq!(after(&[(b.clone(), only(&["C", "D", "G"]))]).as_deref(), Some(left));
        assert_eq!(after(&[(b, Who::Every)]).as_deref(), Some(left));
        assert_eq!(after(&[(about("G", "no end: no end"), Who::Every)]), None);
        assert!(listed(HEAD).unwrap().is_empty(), "every line of it is a remark");
        assert!(listed("A: no List: for each").is_err(), "it says neither of the two");
    }

    /// spec 020 FR1: what the rules see of a mistake, and what they don't. A second reader's questions to SVG 2's steps got 15 runs stuck on Dec 31 2026. Here is each kind of mistake that did it, planted, with
    /// how many of the 15 it was. `docs/notation.md` has these numbers: a text without a list can stop all the same.
    #[test]
    fn what_the_rules_see_of_the_mistakes_of_svg_2() {
        let idl = "interface A { attribute A b; attribute long c; };";
        let (mut refused, mut shown, mut unseen) = (0, 0, 0);
        for (runs, algorithms) in [
            // No text gives the object the slot: `currentTranslate`, `viewBox.baseVal`.
            (2, "get A.c(thisObject)\n  return thisObject.[[current translate]]"),
            // The name of an interface stands where the interface is meant: the event handlers of a window.
            (
                1,
                "A()\n  return NamesOf(« \"WindowEventHandlers\" »)\n\nNamesOf(interfaces)\n  for each one in interfaces do perform B(one.[[identifier]])\n  return 0\n\nB(x)\n  return Record { [[identifier]]: x }",
            ),
            // An argument is null, and the steps want an object: `createSVGTransformFromMatrix`.
            (
                1,
                "A()\n  return RealmOf(null)\n\nRealmOf(object)\n  return object.[[Realm]]\n\nB(x)\n  return Record { [[Realm]]: x }",
            ),
            // The arguments are in another order, behind a condition that another text decides: two URLs.
            (
                1,
                "A()\n  if WrittenElsewhere() is true then return SizeOf(true)\n  return 0\n\nB()\n  return SizeOf(\"a\")\n\nSizeOf(x)\n  return #stringLength(x)",
            ),
            // DOM gives the attribute, and the steps take it for its text: `systemLanguage`, `requiredExtensions`, `role`, `refX`.
            (
                4,
                "A(element)\n  let value = AttributeWith(element, null, \"role\")\n  if value is null then return 0\n  return #stringLength(value)",
            ),
            // What CSS gives is no number and has no unit: `rx` with `auto`, the constant of its unit, 2em without an element.
            (3, "A()\n  return ParseAPropertyValue(\"font-size\", \"medium\") * 2"),
            // Another operation gives the slot its value, and nobody knows whether of this object: a `use` without `href`, `currentScale`.
            (
                2,
                "A(use)\n  return use.[[referenced element]]\n\nB(use, element)\n  set use.[[referenced element]] = element",
            ),
            // A Record without the field, in an object that another text makes: whether an attribute is there.
            (
                1,
                "A(element)\n  let object = NewObject(\"A\")\n  set object.[[attribute]] = Record { [[element]]: element }\n  return object\n\nB(object)\n  return object.[[attribute]].[[namespace]]\n\nC(x)\n  return Record { [[namespace]]: x }",
            ),
        ] {
            let found = flow::found(&small(&clauses(algorithms), idl));
            let found = found.iter().filter(|one| one.rule != flow::NEVER);
            match found.map(|one| one.doubt).min() {
                Some(Doubt::None) => refused += runs,
                Some(_) => shown += runs,
                None => unseen += runs,
            }
        }
        assert_eq!((refused, shown, unseen), (4, 1, 10));
    }
}
