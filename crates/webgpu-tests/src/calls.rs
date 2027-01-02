//! Programs for `cargo xtask differential webgpu`: calls on a device, one after the other, that nobody wrote (spec 026 FR17). `calls.js` runs them, in a browser and on our own page.
//!
//! A program is made of calls that make sense together, by one of the families below. Then some of them get something else at one place, and what can stand there is what the IDL of WebGPU says: another value of an
//! enumeration, a number beside a limit, another object, a member that is not there. So most calls are right, and a wrong one is wrong in one thing.
//!
//! **Everything that is read back is exact.** Colors are 0 and 1, triangles cover the whole viewport, and depths are equal only where they have no rounding. So two implementations have to leave the same bytes.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result};
use notation::idl::{Argument, Field, Idl, Kind, MemberKind, Type};
use numbers::Random;
use serde::{Deserialize, Serialize};
use serde_json::{Map, Value, json};

/// `[name, on, method, arguments]`: what comes of it is called `name`, or `_` when nobody needs it.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Call(pub String, pub String, pub String, pub Vec<Value>);

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Program {
    /// The features of its device.
    pub features: Vec<String>,
    pub calls: Vec<Call>,
}

/// A family of programs: its name, and what writes one of them.
type Family = (&'static str, fn(&mut Writer));

/// The families of programs.
pub const FAMILIES: [Family; 7] = [
    ("buffers", |writer| writer.buffers()),
    ("textures", |writer| writer.textures()),
    ("bindings", |writer| writer.bindings()),
    ("compute", |writer| writer.compute()),
    ("drawing", |writer| writer.drawing()),
    ("encoders", |writer| writer.encoders()),
    ("queries", |writer| writer.queries()),
];

/// The features that Chromium and Firefox both have on SwiftShader.
const FEATURES: [&str; 14] = [
    "bgra8unorm-storage",
    "clip-distances",
    "depth-clip-control",
    "depth32float-stencil8",
    "float32-blendable",
    "float32-filterable",
    "indirect-first-instance",
    "rg11b10ufloat-renderable",
    "texture-compression-astc",
    "texture-compression-bc",
    "texture-compression-etc2",
    "texture-compression-astc-sliced-3d",
    "texture-compression-bc-sliced-3d",
    "timestamp-query",
];

/// A place in a value: the members and the indices that lead there, with the type that stands there, and whether there is something now.
struct Place<'a> {
    path: Vec<Step>,
    ty: &'a Type,
    is_there: bool,
}

#[derive(Clone)]
enum Step {
    Member(String),
    Index(usize),
}

/// What a format takes in a buffer: the width and the height of a block, and its bytes.
fn block_of(format: &str) -> (u64, u64, u64) {
    let of_compressed = |width: u64, height: u64, bytes: u64| (width, height, bytes);
    if let Some(rest) = format.strip_prefix("astc-") {
        let size = rest.split('-').next().unwrap_or("4x4");
        let (width, height) = size.split_once('x').unwrap_or(("4", "4"));
        return of_compressed(width.parse().unwrap_or(4), height.parse().unwrap_or(4), 16);
    }
    if format.starts_with("bc1")
        || format.starts_with("bc4")
        || format.starts_with("etc2-rgb8")
        || format.starts_with("eac-r11")
    {
        return of_compressed(4, 4, 8);
    }
    if format.starts_with("bc") || format.starts_with("etc2") || format.starts_with("eac") {
        return of_compressed(4, 4, 16);
    }
    let bytes = match format {
        "rgb9e5ufloat" | "rgb10a2uint" | "rgb10a2unorm" | "rg11b10ufloat" | "depth32float"
        | "depth24plus" => 4,
        "stencil8" => 1,
        "depth16unorm" => 2,
        "depth32float-stencil8" | "depth24plus-stencil8" => 4,
        _ => {
            let digits = |text: &str| text.chars().filter(char::is_ascii_digit).collect::<String>();
            let name = format.split('-').next().unwrap_or(format);
            let bits: u64 = digits(name).parse().unwrap_or(8);
            let channels = name.chars().take_while(|c| !c.is_ascii_digit()).count() as u64;
            channels * bits / 8
        }
    };
    (1, 1, bytes)
}

/// Whether a format has a depth or a stencil.
fn is_of_depth(format: &str) -> bool {
    format.starts_with("depth") || format == "stencil8"
}

/// What a shader gives or reads of a format.
fn scalar_of(format: &str) -> &'static str {
    match format {
        _ if format.ends_with("uint") => "u32",
        _ if format.ends_with("sint") => "i32",
        _ => "f32",
    }
}

/// A texture that a program has made, as far as later calls want to know it.
#[derive(Clone)]
struct Texture {
    name: String,
    format: String,
    size: [u64; 3],
    levels: u64,
    samples: u64,
    dimension: &'static str,
}

impl Texture {
    /// The size of a level, in texels of whole blocks.
    fn level(&self, level: u64) -> [u64; 3] {
        let (width, height, _) = block_of(&self.format);
        let of = |size: u64| (size >> level).max(1);
        let depth = if self.dimension == "3d" { of(self.size[2]) } else { self.size[2] };
        [of(self.size[0]).next_multiple_of(width), of(self.size[1]).next_multiple_of(height), depth]
    }

    fn aspect(&self) -> &'static str {
        match self.format.as_str() {
            "stencil8" | "depth24plus-stencil8" | "depth32float-stencil8" => "stencil-only",
            _ => "all",
        }
    }

    /// The layout of a level in a buffer, and how many bytes that is.
    fn layout(&self, level: u64) -> (Value, u64) {
        let (width, height, bytes) = block_of(&self.format);
        let bytes = if self.aspect() == "stencil-only" { 1 } else { bytes };
        let [w, h, d] = self.level(level);
        let (columns, rows) = (w / width, h / height);
        let row = (columns * bytes).next_multiple_of(256);
        (json!({ "bytesPerRow": row, "rowsPerImage": rows }), row * rows * d)
    }
}

pub struct Writer<'a> {
    random: Random,
    idl: &'a Idl,
    features: Vec<String>,
    calls: Vec<Call>,
    /// The objects that there are, by their interfaces.
    objects: BTreeMap<&'static str, Vec<String>>,
    textures: Vec<Texture>,
    /// The buffers, each with its size and its usage.
    buffers: Vec<(String, u64, u64)>,
    /// Of a hundred calls so many get something else at a place.
    changes: u64,
}

const BUFFER: &str = "GPUBuffer";
const TEXTURE: &str = "GPUTexture";

/// The usages of buffers and textures that the templates need.
mod usage {
    pub const MAP_READ: u64 = 1;
    pub const MAP_WRITE: u64 = 2;
    pub const COPY_SRC: u64 = 4;
    pub const COPY_DST: u64 = 8;
    pub const INDEX: u64 = 16;
    pub const VERTEX: u64 = 32;
    pub const UNIFORM: u64 = 64;
    pub const STORAGE: u64 = 128;
    pub const INDIRECT: u64 = 256;
    pub const QUERY: u64 = 512;
    /// Of a texture.
    pub const FROM: u64 = 1;
    pub const TO: u64 = 2;
    pub const BINDING: u64 = 4;
    pub const STORED: u64 = 8;
    pub const ATTACHED: u64 = 16;
}

/// A program by chance: which family it is of, and its calls.
pub fn program(idl: &Idl, seed: u64) -> (&'static str, Program) {
    let mut random = Random(seed);
    let features = match random.below(2) {
        0 => vec![],
        _ => FEATURES.iter().filter(|_| random.below(3) == 0).map(ToString::to_string).collect::<Vec<_>>(),
    };
    // What is sliced needs the format itself (§3.6.1.2).
    let has = |name: &str| features.iter().any(|own| own == name);
    let features: Vec<String> = features
        .iter()
        .filter(|name| !name.ends_with("-sliced-3d") || has(&name.replace("-sliced-3d", "")))
        .cloned()
        .collect();
    let changes = [0, 4, 8, 15][random.below(4) as usize];
    let (family, write) = FAMILIES[random.below(FAMILIES.len() as u64) as usize];
    let mut writer = Writer {
        random,
        idl,
        features,
        calls: vec![],
        objects: BTreeMap::new(),
        textures: vec![],
        buffers: vec![],
        changes,
    };
    write(&mut writer);
    (family, Program { features: writer.features, calls: writer.calls })
}

fn reference(name: &str) -> Value {
    json!({ "$": name })
}

impl Writer<'_> {
    fn below(&mut self, n: u64) -> u64 {
        self.random.below(n)
    }

    /// Whether something happens that happens once in `n` times.
    fn once_in(&mut self, n: u64) -> bool {
        self.below(n) == 0
    }

    fn one<T: Clone>(&mut self, all: &[T]) -> T {
        all[self.below(all.len() as u64) as usize].clone()
    }

    /// The digits of some bytes by chance.
    fn bytes(&mut self, count: u64) -> Value {
        let digits: String = (0..count).map(|_| format!("{:02x}", self.below(256))).collect();
        json!({ "bytes": digits })
    }

    fn named(&mut self, interface: &'static str) -> Option<String> {
        let all = self.objects.get(interface)?.clone();
        (!all.is_empty()).then(|| self.one(&all))
    }

    /// The operation of an interface that has room for so many arguments.
    fn operation(&self, interface: &str, method: &str, count: usize) -> Option<&[Argument]> {
        let names = std::iter::once(interface).chain(self.idl.mixins_of(interface));
        let members = names.flat_map(|name| self.idl.members_of(name));
        let mut own = members.filter_map(|member| match &member.kind {
            MemberKind::Operation { name, arguments, .. } if name == method => Some(arguments.as_slice()),
            _ => None,
        });
        own.find(|arguments| {
            arguments.len() >= count && arguments.iter().filter(|one| !one.optional).count() <= count
        })
    }

    /// A call whose result is a new object of an interface.
    fn make(
        &mut self,
        interface: &'static str,
        on: (&str, &str),
        method: &str,
        arguments: Vec<Value>,
    ) -> String {
        let count = self.objects.values().map(Vec::len).sum::<usize>();
        let name = format!("{}{count}", interface.trim_start_matches("GPU").to_lowercase());
        self.call(&name, on, method, arguments);
        self.objects.entry(interface).or_default().push(name.clone());
        name
    }

    /// A call on an object, `(its name, its interface)`, which gets something else at a place now and then.
    fn call(&mut self, name: &str, on: (&str, &str), method: &str, mut arguments: Vec<Value>) {
        if self.below(100) < self.changes && !method.starts_with('#') {
            self.change(on.1, method, &mut arguments);
        }
        self.calls.push(Call(name.to_string(), on.0.to_string(), method.to_string(), arguments));
    }

    fn device(&mut self, method: &str, arguments: Vec<Value>) {
        self.call("_", ("device", "GPUDevice"), method, arguments);
    }

    /// Changes one place of the arguments.
    fn change(&mut self, interface: &str, method: &str, arguments: &mut Vec<Value>) {
        let Some(declared) = self.operation(interface, method, arguments.len()).map(<[Argument]>::to_vec)
        else {
            return;
        };
        let mut places = Vec::new();
        for (i, argument) in declared.iter().enumerate() {
            let path = vec![Step::Index(i)];
            places_of(self.idl, &argument.ty, arguments.get(i), path, &mut places);
        }
        if places.is_empty() {
            return;
        }
        let Place { path, ty, is_there } = &places[self.below(places.len() as u64) as usize];
        let old = at(arguments, path).cloned();
        let new = if *is_there && self.once_in(6) { None } else { Some(self.other(ty, old.as_ref(), 0)) };
        // An argument in the middle can't be left out, so it is undefined.
        let new = match (&path[..], new) {
            ([Step::Index(_)], None) => Some(json!({ "#": "undefined" })),
            (_, new) => new,
        };
        put(arguments, path, new);
    }

    /// Another value of a type.
    fn other(&mut self, ty: &Type, old: Option<&Value>, depth: u32) -> Value {
        match &ty.kind {
            Kind::Nullable(inner) if self.once_in(3) || depth > 4 => {
                let _ = inner;
                Value::Null
            }
            Kind::Nullable(inner) => self.other(inner, old, depth + 1),
            Kind::Union(all) => {
                let one = self.one(all);
                self.other(&one, old, depth + 1)
            }
            Kind::Integer(bits, _) => self.number(old, *bits),
            Kind::Float(..) => {
                let all = [0.0, 1.0, -1.0, 2.0, 1000.0];
                if self.once_in(8) {
                    json!({ "#": self.one(&["NaN", "Infinity", "-Infinity", "-0"]) })
                } else {
                    json!(self.one(&all))
                }
            }
            Kind::Plain(name) => match name.as_str() {
                "boolean" => json!(old != Some(&Value::Bool(true))),
                "DOMString" | "USVString" => json!(self.one(&["", "a", "main", "rgba", "bgr1"])),
                _ => Value::Null,
            },
            Kind::Of(name, of) if name == "sequence" => match old {
                Some(Value::Array(all)) if !all.is_empty() && self.once_in(2) => {
                    let mut all = all.clone();
                    let one = self.one(&all);
                    if self.once_in(2) {
                        all.push(one)
                    } else {
                        all.pop().map_or((), drop)
                    }
                    Value::Array(all)
                }
                _ => {
                    let count = self.below(3);
                    Value::Array((0..count).map(|_| self.other(&of[0], None, depth + 1)).collect())
                }
            },
            Kind::Of(..) => json!({}),
            Kind::Named(name) => self.other_named(name, old, depth),
        }
    }

    fn other_named(&mut self, name: &str, old: Option<&Value>, depth: u32) -> Value {
        if let Some(values) = self.idl.enumerations.get(name) {
            let values = values.clone();
            return if self.once_in(20) { json!("other") } else { json!(self.one(&values)) };
        }
        if let Some(ty) = self.idl.typedefs.get(name) {
            return self.other(&ty.clone(), old, depth + 1);
        }
        if let Some(members) = members_of(self.idl, name) {
            if depth > 4 {
                return json!({});
            }
            let mut out = Map::new();
            for field in members.into_iter().cloned().collect::<Vec<Field>>() {
                if field.required || self.once_in(3) {
                    out.insert(field.name.clone(), self.other(&field.ty, None, depth + 1));
                }
            }
            return Value::Object(out);
        }
        let own = self.objects.get(name).cloned().unwrap_or_default();
        if own.is_empty() || self.once_in(12) {
            let all: Vec<String> = self.objects.values().flatten().cloned().collect();
            return if all.is_empty() || self.once_in(4) { Value::Null } else { reference(&self.one(&all)) };
        }
        reference(&self.one(&own))
    }

    /// A number beside something that counts.
    fn number(&mut self, old: Option<&Value>, bits: u32) -> Value {
        if let Some(old) = old.and_then(Value::as_i64).filter(|_| self.once_in(2)) {
            return json!(self.one(&[old + 1, old - 1, old * 2, old / 2, old + 4, old - 4, old + 256]));
        }
        if self.once_in(12) {
            return self.one(&[
                json!(1.5),
                json!(-1),
                json!({ "#": "NaN" }),
                json!(4_294_967_296_i64),
                json!("3"),
                json!(-1.5),
            ]);
        }
        let small = [0, 1, 2, 3, 4, 5, 7, 8, 12, 15, 16, 17, 31, 32, 64, 255, 256, 257, 512];
        let large = [65_535_u64, 65_536, 4_294_967_295, 9_007_199_254_740_991];
        if self.once_in(6) {
            json!(self.one(&large[..if bits > 32 { 4 } else { 3 }]))
        } else {
            json!(self.one(&small))
        }
    }
}

/// The members of a dictionary and of those that it inherits from.
fn members_of<'a>(idl: &'a Idl, name: &str) -> Option<Vec<&'a Field>> {
    let mut all = Vec::new();
    let mut next = Some(name);
    while let Some(name) = next {
        let own = idl.dictionaries.get(name)?;
        all.extend(&own.members);
        next = own.parent.as_deref();
    }
    Some(all)
}

/// The type of a union that a value is of.
fn of_union<'a>(idl: &'a Idl, all: &'a [Type], value: &Value) -> Option<&'a Type> {
    let is = |ty: &&Type| {
        let ty = ty.named(idl);
        match value {
            Value::Array(_) => matches!(&ty.kind, Kind::Of(name, _) if name == "sequence"),
            Value::Object(own) if own.contains_key("$") => {
                matches!(&ty.kind, Kind::Named(name) if !idl.dictionaries.contains_key(name) && !idl.enumerations.contains_key(name))
            }
            Value::Object(_) => matches!(&ty.kind, Kind::Named(name) if idl.dictionaries.contains_key(name)),
            Value::String(_) => {
                matches!(&ty.kind, Kind::Named(name) if idl.enumerations.contains_key(name))
                    || matches!(ty.kind, Kind::Plain(_))
            }
            _ => matches!(ty.kind, Kind::Integer(..) | Kind::Float(..) | Kind::Plain(_)),
        }
    };
    all.iter().find(is)
}

/// A type without the names that stand for another one.
trait Named {
    fn named<'a>(&'a self, idl: &'a Idl) -> &'a Type;
}

impl Named for Type {
    fn named<'a>(&'a self, idl: &'a Idl) -> &'a Type {
        match &self.kind {
            Kind::Named(name) => idl.typedefs.get(name).map_or(self, |ty| ty.named(idl)),
            Kind::Nullable(inner) => inner.named(idl),
            _ => self,
        }
    }
}

/// Every place of a value, with what can stand there.
fn places_of<'a>(
    idl: &'a Idl,
    ty: &'a Type,
    value: Option<&Value>,
    path: Vec<Step>,
    out: &mut Vec<Place<'a>>,
) {
    out.push(Place { path: path.clone(), ty, is_there: value.is_some() });
    let Some(value) = value else { return };
    let mut ty = ty.named(idl);
    if let Kind::Union(all) = &ty.kind {
        match of_union(idl, all, value) {
            Some(one) => ty = one.named(idl),
            None => return,
        }
    }
    let further = |step: Step| path.iter().cloned().chain([step]).collect::<Vec<Step>>();
    match (&ty.kind, value) {
        (Kind::Of(name, of), Value::Array(all)) if name == "sequence" => {
            for (i, one) in all.iter().enumerate() {
                places_of(idl, &of[0], Some(one), further(Step::Index(i)), out);
            }
        }
        (Kind::Named(name), Value::Object(own)) if !own.contains_key("$") => {
            for field in members_of(idl, name).unwrap_or_default() {
                places_of(
                    idl,
                    &field.ty,
                    own.get(&field.name),
                    further(Step::Member(field.name.clone())),
                    out,
                );
            }
        }
        _ => {}
    }
}

/// What stands at a place.
fn at<'a>(arguments: &'a [Value], path: &[Step]) -> Option<&'a Value> {
    let [Step::Index(first), rest @ ..] = path else { return None };
    rest.iter().try_fold(arguments.get(*first)?, |value, step| match step {
        Step::Member(name) => value.get(name),
        Step::Index(i) => value.get(i),
    })
}

/// Puts a value at a place, or takes away what is there.
fn put(arguments: &mut Vec<Value>, path: &[Step], new: Option<Value>) {
    let [Step::Index(first), rest @ ..] = path else { return };
    while arguments.len() <= *first {
        arguments.push(json!({ "#": "undefined" }));
    }
    let Some((last, before)) = rest.split_last() else {
        arguments[*first] = new.unwrap_or(Value::Null);
        return;
    };
    let mut value = &mut arguments[*first];
    for step in before {
        let next = match step {
            Step::Member(name) => value.get_mut(name),
            Step::Index(i) => value.get_mut(i),
        };
        let Some(next) = next else { return };
        value = next;
    }
    match (last, value, new) {
        (Step::Member(name), Value::Object(own), Some(new)) => drop(own.insert(name.clone(), new)),
        (Step::Member(name), Value::Object(own), None) => drop(own.remove(name)),
        (Step::Index(i), Value::Array(all), Some(new)) if *i < all.len() => all[*i] = new,
        (Step::Index(i), Value::Array(all), None) if *i < all.len() => drop(all.remove(*i)),
        _ => {}
    }
}

/// What the templates are made of.
impl Writer<'_> {
    const DEVICE: (&'static str, &'static str) = ("device", "GPUDevice");
    const QUEUE: (&'static str, &'static str) = ("queue", "GPUQueue");

    fn buffer(&mut self, size: u64, usage: u64) -> String {
        let name =
            self.make(BUFFER, Self::DEVICE, "createBuffer", vec![json!({ "size": size, "usage": usage })]);
        self.buffers.push((name.clone(), size, usage));
        name
    }

    /// A buffer with one of these usages, if there is one.
    fn buffer_with(&mut self, usage: u64) -> Option<(String, u64, u64)> {
        let own: Vec<_> = self.buffers.iter().filter(|(.., own)| own & usage != 0).cloned().collect();
        (!own.is_empty()).then(|| self.one(&own))
    }

    /// A buffer that holds these numbers of 32 bits.
    fn buffer_of(&mut self, numbers: &[u32], usage: u64) -> String {
        let digits: String = numbers.iter().map(|n| format!("{:08x}", n.swap_bytes())).collect();
        let name = self.buffer(4 * numbers.len() as u64, usage | usage::COPY_DST);
        self.call(
            "_",
            Self::QUEUE,
            "writeBuffer",
            vec![reference(&name), json!(0), json!({ "bytes": digits })],
        );
        name
    }

    fn encoder(&mut self) -> String {
        self.make("GPUCommandEncoder", Self::DEVICE, "createCommandEncoder", vec![])
    }

    /// Ends an encoder and gives what it has to the queue.
    fn submit(&mut self, encoder: &str) {
        let name = self.make("GPUCommandBuffer", (encoder, "GPUCommandEncoder"), "finish", vec![]);
        self.call("_", Self::QUEUE, "submit", vec![json!([reference(&name)])]);
    }

    /// What every buffer and every texture holds in the end.
    fn read_all(&mut self) {
        for (name, ..) in self.buffers.clone().into_iter().filter(|(.., usage)| usage & usage::COPY_SRC != 0)
        {
            self.calls.push(Call("_".into(), name, "#bytes".into(), vec![]));
        }
        for texture in self.textures.clone() {
            self.read(&texture);
        }
    }

    /// The texels of a texture, of every level.
    fn read(&mut self, texture: &Texture) {
        if texture.samples > 1 || texture.format.starts_with("depth24plus") && texture.aspect() == "all" {
            return;
        }
        for level in 0..texture.levels.min(3) {
            let (layout, size) = texture.layout(level);
            let place = json!({ "mipLevel": level, "aspect": texture.aspect() });
            let arguments = vec![json!(size), place, layout, json!(texture.level(level))];
            self.calls.push(Call("_".into(), texture.name.clone(), "#texels".into(), arguments));
        }
    }

    fn format(&mut self) -> String {
        let all = self.idl.enumerations.get("GPUTextureFormat").cloned().unwrap_or_default();
        let has = |name: &str| self.features.iter().any(|own| own == name);
        let is_there = |format: &String| match format.split('-').next().unwrap_or_default() {
            "astc" => has("texture-compression-astc"),
            "etc2" | "eac" => has("texture-compression-etc2"),
            "depth32float" => format == "depth32float" || has("depth32float-stencil8"),
            own if own.starts_with("bc") => has("texture-compression-bc"),
            // What the browsers have no feature for here.
            own => !matches!(
                own,
                "r16unorm" | "r16snorm" | "rg16unorm" | "rg16snorm" | "rgba16unorm" | "rgba16snorm"
            ),
        };
        let all: Vec<String> = all.into_iter().filter(is_there).collect();
        // Those with blocks are many, and would be most of them.
        let plain: Vec<String> = all.iter().filter(|format| block_of(format).0 == 1).cloned().collect();
        if self.once_in(4) { self.one(&all) } else { self.one(&plain) }
    }

    fn texture(&mut self, format: String, usage: u64) -> Texture {
        let (width, height, _) = block_of(&format);
        let is_plain = (width, height) == (1, 1) && !is_of_depth(&format);
        let dimension = match self.below(8) {
            0 if is_plain => "1d",
            1 if is_plain => "3d",
            _ => "2d",
        };
        let side = [1, 2, 3, 4, 7, 8];
        let layers = if dimension == "1d" || self.once_in(2) { 1 } else { 1 + self.below(4) };
        let size =
            [self.one(&side) * width, if dimension == "1d" { 1 } else { self.one(&side) * height }, layers];
        let most = if dimension == "1d" { 1 } else { u64::from(size[0].max(size[1]).ilog2()) + 1 };
        let levels = if self.once_in(2) { 1 } else { 1 + self.below(most) };
        self.texture_of(format, size, (levels, 1), dimension, usage)
    }

    fn texture_of(
        &mut self,
        format: String,
        size: [u64; 3],
        (levels, samples): (u64, u64),
        dimension: &'static str,
        usage: u64,
    ) -> Texture {
        let mut descriptor = json!({ "format": format, "size": size, "usage": usage });
        if levels > 1 {
            descriptor["mipLevelCount"] = json!(levels);
        }
        if samples > 1 {
            descriptor["sampleCount"] = json!(samples);
        }
        if dimension != "2d" {
            descriptor["dimension"] = json!(dimension);
        }
        let name = self.make(TEXTURE, Self::DEVICE, "createTexture", vec![descriptor]);
        let texture = Texture { name, format, size, levels, samples, dimension };
        self.textures.push(texture.clone());
        texture
    }

    /// Writes texels by chance into a level.
    fn fill(&mut self, texture: &Texture, level: u64) {
        let (layout, size) = texture.layout(level);
        let bytes = self.exact_bytes(&texture.format, size);
        let to =
            json!({ "texture": reference(&texture.name), "mipLevel": level, "aspect": texture.aspect() });
        self.call("_", Self::QUEUE, "writeTexture", vec![to, bytes, layout, json!(texture.level(level))]);
    }

    /// Bytes that a copy keeps as they are. What is no number, and a zero with a sign, can change when a texel is copied in a format of numbers.
    fn exact_bytes(&mut self, format: &str, size: u64) -> Value {
        if format.contains("float") || format.contains("snorm") || format == "depth16unorm" {
            let one = self.one(&["00000000", "0000003f", "0000803f"]);
            let all: String = (0..size / 4).map(|_| one).collect();
            return json!({ "bytes": all });
        }
        self.bytes(size)
    }
}

/// The families.
impl Writer<'_> {
    fn buffers(&mut self) {
        use usage::{COPY_DST, COPY_SRC, MAP_READ, MAP_WRITE};
        let count = 2 + self.below(2);
        for _ in 0..count {
            let size = 4 * (1 + self.below(8));
            let usage = self.one(&[
                COPY_SRC | COPY_DST,
                COPY_SRC | COPY_DST,
                MAP_READ | COPY_DST,
                MAP_WRITE | COPY_SRC,
                COPY_SRC | COPY_DST | usage::STORAGE,
            ]);
            let is_mapped = self.once_in(3);
            let mut descriptor = json!({ "size": size, "usage": usage });
            if is_mapped {
                descriptor["mappedAtCreation"] = json!(true);
            }
            let name = self.make(BUFFER, Self::DEVICE, "createBuffer", vec![descriptor]);
            self.buffers.push((name.clone(), size, usage));
            if is_mapped {
                let (from, bytes) = (0, self.bytes(size));
                self.call("_", (&name, BUFFER), "#write", vec![json!(from), json!(4), bytes]);
                if !self.once_in(5) {
                    self.call("_", (&name, BUFFER), "unmap", vec![]);
                }
            }
        }
        let steps = 3 + self.below(6);
        for _ in 0..steps {
            // Where the change of a call does not say otherwise, a range is inside of its buffer, and each buffer does what it is for.
            let part = |writer: &mut Self, size: u64| {
                let from = 4 * writer.below(size / 4);
                (from, 4 * (1 + writer.below((size - from) / 4)))
            };
            match self.below(10) {
                0 | 1 => {
                    let Some((name, size, _)) = self.buffer_with(COPY_DST) else { continue };
                    let (from, count) = part(self, size);
                    let bytes = self.bytes(count);
                    self.call("_", Self::QUEUE, "writeBuffer", vec![reference(&name), json!(from), bytes]);
                }
                2..=4 => {
                    let Some((one, size, _)) = self.buffer_with(COPY_SRC) else { continue };
                    let Some((other, room, _)) = self.buffer_with(COPY_DST) else { continue };
                    let (from, count) = part(self, size.min(room));
                    let encoder = self.encoder();
                    let on = (encoder.as_str(), "GPUCommandEncoder");
                    let to = 4 * self.below((room - count) / 4 + 1);
                    if one != other || self.once_in(8) {
                        let arguments =
                            vec![reference(&one), json!(from), reference(&other), json!(to), json!(count)];
                        self.call("_", on, "copyBufferToBuffer", arguments);
                    }
                    if self.once_in(2) {
                        let (from, count) = part(self, room);
                        let arguments = vec![reference(&other), json!(from), json!(count)];
                        self.call("_", on, "clearBuffer", arguments);
                    }
                    self.submit(&encoder);
                }
                5..=7 => {
                    let Some((name, size, usage)) = self.buffer_with(MAP_READ | MAP_WRITE) else { continue };
                    let on = (name.as_str(), BUFFER);
                    let mode = if self.once_in(20) { 3 - (usage & 3) } else { usage & 3 };
                    self.call("_", on, "mapAsync", vec![json!(mode)]);
                    let from = 8 * self.below(size.div_ceil(8));
                    let arguments = vec![json!(from), json!(4 * (1 + self.below((size - from) / 4)))];
                    if mode == MAP_READ || self.once_in(3) {
                        self.call("_", on, "#range", arguments);
                    } else {
                        let bytes = self.bytes(size);
                        let arguments = arguments.into_iter().chain([bytes]).collect();
                        self.call("_", on, "#write", arguments);
                    }
                    if !self.once_in(6) {
                        self.call("_", on, "unmap", vec![]);
                    }
                }
                8 => {
                    let Some((name, _, usage)) = self.buffer_with(MAP_READ | MAP_WRITE) else { continue };
                    let then = self.one(&["unmap", "destroy", "mapAsync", "getMappedRange"]);
                    self.call("_", (&name, BUFFER), "#mapping", vec![json!(usage & 3), json!(then)]);
                }
                _ => {
                    let Some(name) = self.named(BUFFER) else { continue };
                    let method = if self.once_in(4) { "destroy" } else { "get mapState" };
                    self.call("_", (&name, BUFFER), method, vec![]);
                }
            }
        }
        self.read_all();
    }

    fn textures(&mut self) {
        let count = 1 + self.below(2);
        for _ in 0..count {
            let format = self.format();
            let texture = self.texture(format, usage::FROM | usage::TO | usage::BINDING);
            let level = self.below(texture.levels);
            self.fill(&texture, level);
        }
        let steps = 1 + self.below(4);
        for _ in 0..steps {
            let all = self.textures.clone();
            let texture = self.one(&all);
            let level = self.below(texture.levels);
            let [width, height, depth] = texture.level(level);
            let (columns, rows, _) = block_of(&texture.format);
            // A part of the level, in whole blocks.
            let mut part = |size: u64, block: u64| {
                let all = size / block;
                let from = self.below(all);
                (from * block, (self.below(all - from) + 1) * block)
            };
            let (x, w) = part(width, columns);
            let (y, h) = part(height, rows);
            let (z, d) = part(depth, 1);
            let place = json!({ "texture": reference(&texture.name), "mipLevel": level, "origin": [x, y, z], "aspect": texture.aspect() });
            let (layout, size) = texture.layout(level);
            match self.below(5) {
                0 => {
                    let bytes = self.exact_bytes(&texture.format, size);
                    self.call("_", Self::QUEUE, "writeTexture", vec![place, bytes, layout, json!([w, h, d])]);
                }
                1 | 2 => {
                    let buffer = self.buffer(size, usage::COPY_SRC | usage::COPY_DST);
                    if !is_of_depth(&texture.format) {
                        let bytes = self.exact_bytes(&texture.format, size);
                        self.call("_", Self::QUEUE, "writeBuffer", vec![reference(&buffer), json!(0), bytes]);
                    }
                    let encoder = self.encoder();
                    let on = (encoder.as_str(), "GPUCommandEncoder");
                    let mut info = layout;
                    info["buffer"] = reference(&buffer);
                    let extent = json!([w, h, d]);
                    if self.once_in(2) {
                        self.call("_", on, "copyBufferToTexture", vec![info, place, extent]);
                    } else {
                        self.call("_", on, "copyTextureToBuffer", vec![place, info, extent]);
                    }
                    self.submit(&encoder);
                }
                3 => {
                    let other = if self.once_in(3) { self.one(&all) } else { texture.clone() };
                    let encoder = self.encoder();
                    let to =
                        json!({ "texture": reference(&other.name), "mipLevel": self.below(other.levels) });
                    let from = json!({ "texture": reference(&texture.name), "mipLevel": level });
                    let extent = json!([w, h, 1]);
                    self.call(
                        "_",
                        (&encoder, "GPUCommandEncoder"),
                        "copyTextureToTexture",
                        vec![from, to, extent],
                    );
                    self.submit(&encoder);
                }
                _ => {
                    self.view(&texture);
                    if self.once_in(4) {
                        self.call("_", (&texture.name, TEXTURE), "destroy", vec![]);
                    }
                }
            }
        }
        self.read_all();
    }

    fn view(&mut self, texture: &Texture) -> String {
        let descriptor = match self.below(3) {
            0 => json!({}),
            1 => json!({ "baseMipLevel": self.below(texture.levels), "mipLevelCount": 1 }),
            _ => {
                let layer = if texture.dimension == "2d" { self.below(texture.size[2]) } else { 0 };
                json!({ "dimension": texture.dimension, "baseArrayLayer": layer, "arrayLayerCount": 1, "format": texture.format })
            }
        };
        self.make("GPUTextureView", (&texture.name, TEXTURE), "createView", vec![descriptor])
    }

    /// An entry of a layout, and something that fits it.
    fn entry(&mut self, binding: u64) -> (Value, Value) {
        let visibility = 1 + self.below(7);
        let (member, layout, resource) = match self.below(5) {
            0 | 1 => {
                let (ty, usage) = self.one(&[
                    ("uniform", usage::UNIFORM),
                    ("storage", usage::STORAGE),
                    ("read-only-storage", usage::STORAGE),
                ]);
                let size = 4 * (4 + self.below(8));
                let buffer = self.buffer(size, usage | usage::COPY_SRC | usage::COPY_DST);
                let mut layout = json!({ "type": ty });
                if self.once_in(4) {
                    layout["minBindingSize"] = json!(4 * self.below(8));
                }
                let whole = json!({ "buffer": reference(&buffer) });
                let resource = match self.below(3) {
                    0 => json!(reference(&buffer)),
                    1 => whole,
                    _ => json!({ "buffer": reference(&buffer), "offset": 0, "size": size }),
                };
                // A stage of vertices can't write (§8.1.1).
                let visibility = if ty == "storage" { visibility & 6 } else { visibility };
                let entry = json!({ "binding": binding, "visibility": visibility.max(2), "buffer": layout });
                return (entry, json!({ "binding": binding, "resource": resource }));
            }
            2 => {
                let ty = self.one(&["filtering", "non-filtering", "comparison"]);
                let descriptor = match ty {
                    "filtering" => json!({ "magFilter": "linear", "minFilter": "linear" }),
                    "comparison" => json!({ "compare": "less" }),
                    _ => json!({}),
                };
                let sampler = self.make("GPUSampler", Self::DEVICE, "createSampler", vec![descriptor]);
                ("sampler", json!({ "type": ty }), sampler)
            }
            3 => {
                let (ty, format) = self.one(&[
                    ("float", "rgba8unorm"),
                    ("uint", "r32uint"),
                    ("sint", "rgba16sint"),
                    ("unfilterable-float", "r32float"),
                    ("depth", "depth32float"),
                ]);
                let (size, count) = ([4, 4, 1], (1, 1));
                let texture = self.texture_of(
                    format.into(),
                    size,
                    count,
                    "2d",
                    usage::BINDING | usage::FROM | usage::TO,
                );
                ("texture", json!({ "sampleType": ty }), texture.name)
            }
            _ => {
                let format = self.one(&["rgba8unorm", "r32uint", "rgba16float", "rgba32sint", "r32float"]);
                let texture =
                    self.texture_of(format.into(), [4, 4, 1], (1, 1), "2d", usage::STORED | usage::FROM);
                let access = self.one(&["write-only", "read-only"]);
                let layout = json!({ "format": format, "access": access });
                let entry = json!({ "binding": binding, "visibility": (visibility & 6).max(4), "storageTexture": layout });
                return (entry, json!({ "binding": binding, "resource": reference(&texture.name) }));
            }
        };
        let mut entry = json!({ "binding": binding, "visibility": visibility });
        entry[member] = layout;
        (entry, json!({ "binding": binding, "resource": reference(&resource) }))
    }

    fn bindings(&mut self) {
        let mut layouts = Vec::new();
        let count = 1 + self.below(3);
        for _ in 0..count {
            let entries: Vec<(Value, Value)> = (0..self.below(4)).map(|i| self.entry(i)).collect();
            let (layout, group): (Vec<Value>, Vec<Value>) = entries.into_iter().unzip();
            let own = self.make(
                "GPUBindGroupLayout",
                Self::DEVICE,
                "createBindGroupLayout",
                vec![json!({ "entries": layout })],
            );
            let descriptor = json!({ "layout": reference(&own), "entries": group });
            self.make("GPUBindGroup", Self::DEVICE, "createBindGroup", vec![descriptor]);
            layouts.push(own);
        }
        let all: Vec<Value> = layouts.iter().map(|name| reference(name)).collect();
        self.make(
            "GPUPipelineLayout",
            Self::DEVICE,
            "createPipelineLayout",
            vec![json!({ "bindGroupLayouts": all })],
        );
        // Each group in a pass that does nothing else.
        let encoder = self.encoder();
        let pass =
            self.make("GPUComputePassEncoder", (&encoder, "GPUCommandEncoder"), "beginComputePass", vec![]);
        for (i, group) in self.objects.get("GPUBindGroup").cloned().unwrap_or_default().iter().enumerate() {
            self.call(
                "_",
                (&pass, "GPUComputePassEncoder"),
                "setBindGroup",
                vec![json!(i), reference(group)],
            );
        }
        self.call("_", (&pass, "GPUComputePassEncoder"), "end", vec![]);
        self.submit(&encoder);
    }

    fn compute(&mut self) {
        let size = [1 + self.below(4), 1 + self.below(2), 1];
        let has_constant = self.once_in(3);
        let constant = if has_constant { "override k: u32 = 3;" } else { "const k = 3u;" };
        let code = format!(
            "{constant}\n@group(0) @binding(0) var<uniform> u: vec4u;\n@group(0) @binding(1) var<storage, read_write> s: array<atomic<u32>>;\n\
             @compute @workgroup_size({}, {}, {}) fn main(@builtin(global_invocation_id) id: vec3u, @builtin(num_workgroups) n: vec3u) {{\n\
             \x20 let i = id.x + 4 * id.y + 16 * id.z;\n  if (i < arrayLength(&s)) {{ atomicAdd(&s[i], u.x * i + k + n.x); }}\n}}",
            size[0], size[1], size[2]
        );
        let module =
            self.make("GPUShaderModule", Self::DEVICE, "createShaderModule", vec![json!({ "code": code })]);
        let mut stage = json!({ "module": reference(&module) });
        if self.once_in(2) {
            stage["entryPoint"] = json!("main");
        }
        if has_constant {
            stage["constants"] = json!({ "k": self.below(5) });
        }
        let is_dynamic = self.once_in(3);
        let layout = if self.once_in(2) && !is_dynamic {
            json!("auto")
        } else {
            let entries = json!([
                { "binding": 0, "visibility": 4, "buffer": { "type": "uniform" } },
                { "binding": 1, "visibility": 4, "buffer": { "type": "storage", "hasDynamicOffset": is_dynamic } },
            ]);
            let own = self.make(
                "GPUBindGroupLayout",
                Self::DEVICE,
                "createBindGroupLayout",
                vec![json!({ "entries": entries })],
            );
            reference(&self.make(
                "GPUPipelineLayout",
                Self::DEVICE,
                "createPipelineLayout",
                vec![json!({ "bindGroupLayouts": [reference(&own)] })],
            ))
        };
        let descriptor = json!({ "layout": layout, "compute": stage });
        let method = self.one(&["createComputePipeline", "createComputePipelineAsync"]);
        let pipeline = self.make("GPUComputePipeline", Self::DEVICE, method, vec![descriptor]);
        let uniform = [0, 1, 2, 3].map(|_| self.below(9) as u32);
        let uniform = self.buffer_of(&uniform, usage::UNIFORM);
        let storage = self
            .buffer(if is_dynamic { 512 } else { 64 }, usage::STORAGE | usage::COPY_SRC | usage::COPY_DST);
        let of_pipeline = self.make(
            "GPUBindGroupLayout",
            (&pipeline, "GPUComputePipeline"),
            "getBindGroupLayout",
            vec![json!(0)],
        );
        let second = if is_dynamic {
            json!({ "buffer": reference(&storage), "size": 64 })
        } else {
            json!({ "buffer": reference(&storage) })
        };
        let entries = json!([{ "binding": 0, "resource": { "buffer": reference(&uniform) } }, { "binding": 1, "resource": second }]);
        let group = self.make(
            "GPUBindGroup",
            Self::DEVICE,
            "createBindGroup",
            vec![json!({ "layout": reference(&of_pipeline), "entries": entries })],
        );
        let counts = [1 + self.below(3) as u32, 1 + self.below(2) as u32, self.below(2) as u32];
        let indirect = self.buffer_of(&counts, usage::INDIRECT);
        let encoder = self.encoder();
        let passes = 1 + self.below(2);
        for _ in 0..passes {
            let pass = self.make(
                "GPUComputePassEncoder",
                (&encoder, "GPUCommandEncoder"),
                "beginComputePass",
                vec![],
            );
            let on = (pass.as_str(), "GPUComputePassEncoder");
            let mut first = vec![
                ("setPipeline", vec![reference(&pipeline)]),
                (
                    "setBindGroup",
                    if is_dynamic {
                        vec![json!(0), reference(&group), json!([256 * self.below(2)])]
                    } else {
                        vec![json!(0), reference(&group)]
                    },
                ),
            ];
            if self.once_in(2) {
                first.reverse();
            }
            for (method, arguments) in first {
                if !self.once_in(25) {
                    self.call("_", on, method, arguments);
                }
            }
            if self.once_in(2) {
                self.call("_", on, "dispatchWorkgroups", counts.iter().map(|n| json!(n)).collect());
            }
            if self.once_in(2) {
                self.call("_", on, "dispatchWorkgroupsIndirect", vec![reference(&indirect), json!(0)]);
            }
            self.call("_", on, "end", vec![]);
        }
        self.submit(&encoder);
        self.read_all();
    }

    /// The colors that stay as they are in every format.
    fn color(&mut self) -> Value {
        json!([self.below(2), self.below(2), self.below(2), self.below(2)])
    }

    /// The color of a clear. One of eight has a number that is no integer, or that no integer type has; what a number beyond `f16` is in a format of that, no text says (`docs/open-points.md`).
    fn clear_color(&mut self, format: &str) -> Value {
        let mut all = self.color();
        if !format.ends_with("16float") && self.once_in(8) {
            all[self.below(4) as usize] =
                self.one(&[json!(-1), json!(1.75), json!(-0.5), json!(3e9), json!(-3e9), json!(1e10)]);
        }
        all
    }

    fn drawing(&mut self) {
        let all = [
            "rgba8unorm",
            "bgra8unorm",
            "rgba8unorm-srgb",
            "r8unorm",
            "rg8snorm",
            "rgba16float",
            "r32float",
            "rg16uint",
            "rgba32sint",
            "rgb10a2unorm",
            "r8uint",
        ];
        let count = 1 + self.below(2);
        let samples = if self.once_in(4) { 4 } else { 1 };
        let size = [1 + self.below(6), 1 + self.below(6), 1];
        let formats: Vec<&str> =
            (0..count).map(|_| self.one(if samples > 1 { &all[..5] } else { &all[..] })).collect();
        let mut attachments = Vec::new();
        for format in &formats {
            let usage = usage::ATTACHED | usage::FROM | usage::BINDING;
            let texture = self.texture_of(
                format.to_string(),
                size,
                (1, samples),
                "2d",
                if samples > 1 { usage::ATTACHED } else { usage },
            );
            let mut attachment = json!({ "view": reference(&texture.name), "loadOp": self.one(&["clear", "clear", "load"]), "storeOp": self.one(&["store", "store", "store", "discard"]) });
            if self.once_in(2) {
                attachment["clearValue"] = self.clear_color(format);
            }
            if samples > 1 && !is_of_depth(format) && scalar_of(format) == "f32" {
                let target = self.texture_of(format.to_string(), size, (1, 1), "2d", usage);
                attachment["resolveTarget"] = reference(&target.name);
            }
            attachments.push(attachment);
        }
        let depth = if self.once_in(2) {
            Some(self.one(&[
                "depth32float",
                "depth16unorm",
                "stencil8",
                "depth24plus-stencil8",
                "depth24plus",
            ]))
        } else {
            None
        };
        let (has_depth, has_stencil) =
            (depth.is_some_and(|own| own != "stencil8"), depth.is_some_and(|own| own.contains("stencil")));
        let depth_texture = depth
            .map(|own| self.texture_of(own.into(), size, (1, samples), "2d", usage::ATTACHED | usage::FROM));
        // The shader gives the same to each target, and the vertices of the triangle cover everything.
        let (z, value) = (self.one(&["0", "0.75", "1"]), [0, 1, 2, 3].map(|_| self.below(2)));
        let outputs: String = formats
            .iter()
            .enumerate()
            .map(|(i, format)| {
                let scalar = scalar_of(format);
                let [r, g, b, a] = value;
                format!("  @location({i}) c{i}: vec4<{scalar}>,\n")
                    .replace("\n", &format!(" // {r}{g}{b}{a}\n"))
            })
            .collect();
        let values: Vec<String> = formats
            .iter()
            .map(|format| {
                let scalar = scalar_of(format);
                let [r, g, b, a] = value;
                // No text says what an integer is that a format of 8 or 16 bits has not (`docs/open-points.md`), and a first instance can be 65,535.
                let instance = if scalar == "f32" { "0".to_string() } else { format!("{scalar}(i % 200)") };
                format!("vec4<{scalar}>({r} + {instance}, {g}, {b}, {a})")
            })
            .collect();
        let uses_buffer = self.once_in(2);
        let position = if uses_buffer { "@location(0) p: vec2f" } else { "@builtin(vertex_index) n: u32" };
        let place = if uses_buffer { "p" } else { "array(vec2f(-1, -1), vec2f(3, -1), vec2f(-1, 3))[n % 3]" };
        let code = format!(
            "struct V {{ @builtin(position) p: vec4f, @location(0) @interpolate(flat) i: u32 }}\nstruct F {{\n{outputs}}}\n\
             @vertex fn v({position}, @builtin(instance_index) i: u32) -> V {{ return V(vec4f({place}, {z}, 1), i); }}\n\
             @fragment fn f(@location(0) @interpolate(flat) i: u32) -> F {{ return F({}); }}",
            values.join(", ")
        );
        let module =
            self.make("GPUShaderModule", Self::DEVICE, "createShaderModule", vec![json!({ "code": code })]);
        let mut targets = Vec::new();
        for format in &formats {
            let mut target = json!({ "format": format });
            if self.once_in(4) {
                target["writeMask"] = json!(self.below(16));
            }
            if self.once_in(3) && scalar_of(format) == "f32" && *format != "r32float" {
                let factors = [
                    "zero",
                    "one",
                    "src",
                    "one-minus-src",
                    "src-alpha",
                    "dst",
                    "dst-alpha",
                    "one-minus-dst-alpha",
                    "constant",
                ];
                let mut part = || json!({ "operation": self.one(&["add", "subtract", "reverse-subtract"]), "srcFactor": self.one(&factors), "dstFactor": self.one(&factors) });
                target["blend"] = json!({ "color": part(), "alpha": part() });
            }
            targets.push(target);
        }
        let mut vertex = json!({ "module": reference(&module) });
        if uses_buffer {
            vertex["buffers"] = json!([{ "arrayStride": 8, "attributes": [{ "format": "float32x2", "offset": 0, "shaderLocation": 0 }] }]);
        }
        let mut descriptor = json!({ "layout": "auto", "vertex": vertex, "fragment": { "module": reference(&module), "targets": targets } });
        let topology = self.one(&["triangle-list", "triangle-list", "triangle-strip"]);
        let mut primitive = json!({ "topology": topology, "cullMode": self.one(&["none", "none", "back", "front"]), "frontFace": self.one(&["ccw", "cw"]) });
        let index = self.one(&["uint16", "uint32"]);
        if topology == "triangle-strip" {
            primitive["stripIndexFormat"] = json!(index);
        }
        descriptor["primitive"] = primitive;
        if samples > 1 {
            descriptor["multisample"] = json!({ "count": samples, "alphaToCoverageEnabled": self.once_in(3) && scalar_of(formats[0]) == "f32" && formats[0].starts_with("rgba") });
        }
        let compares =
            ["never", "less", "equal", "less-equal", "greater", "not-equal", "greater-equal", "always"];
        if let Some(format) = depth {
            let mut state = json!({ "format": format });
            if has_depth {
                state["depthWriteEnabled"] = json!(self.once_in(2));
                state["depthCompare"] = json!(self.one(&compares));
            }
            if has_stencil {
                let operations = [
                    "keep",
                    "zero",
                    "replace",
                    "invert",
                    "increment-clamp",
                    "decrement-clamp",
                    "increment-wrap",
                    "decrement-wrap",
                ];
                let mut face = || json!({ "compare": self.one(&compares), "failOp": self.one(&operations), "depthFailOp": self.one(&operations), "passOp": self.one(&operations) });
                let (front, back) = (face(), face());
                state["stencilFront"] = front;
                state["stencilBack"] = back;
            }
            descriptor["depthStencil"] = state;
        }
        let method = self.one(&["createRenderPipeline", "createRenderPipelineAsync"]);
        let pipeline = self.make("GPURenderPipeline", Self::DEVICE, method, vec![descriptor]);
        let corners = [-1.0_f32, -1.0, 3.0, -1.0, -1.0, 3.0].map(f32::to_bits);
        let vertices = uses_buffer.then(|| self.buffer_of(&corners, usage::VERTEX));
        let indices: Vec<u32> = if index == "uint32" { vec![0, 1, 2, 0] } else { vec![0x0001_0000, 2] };
        let indices = self.buffer_of(&indices, usage::INDEX);
        let indirect = [3, 1 + self.below(2) as u32, 0, 0, 0];
        let indirect = self.buffer_of(&indirect, usage::INDIRECT);
        let encoder = self.encoder();
        let mut pass = json!({ "colorAttachments": attachments });
        if let Some(texture) = &depth_texture {
            let mut own = json!({ "view": reference(&texture.name) });
            if has_depth {
                own["depthLoadOp"] = json!(self.one(&["clear", "clear", "load"]));
                own["depthStoreOp"] = json!(self.one(&["store", "store", "discard"]));
                own["depthClearValue"] = json!(self.one(&[0.0, 0.25, 1.0]));
            }
            if has_stencil {
                own["stencilLoadOp"] = json!(self.one(&["clear", "clear", "load"]));
                own["stencilStoreOp"] = json!(self.one(&["store", "store", "discard"]));
                own["stencilClearValue"] = json!(self.below(256));
            }
            pass["depthStencilAttachment"] = own;
        }
        let pass =
            self.make("GPURenderPassEncoder", (&encoder, "GPUCommandEncoder"), "beginRenderPass", vec![pass]);
        // A bundle has the same commands as the pass, but for those of the whole pass.
        let bundle = self.once_in(4).then(|| {
            let mut descriptor = json!({ "colorFormats": formats, "sampleCount": samples });
            if let Some(format) = depth {
                descriptor["depthStencilFormat"] = json!(format);
            }
            let own = self.make(
                "GPURenderBundleEncoder",
                Self::DEVICE,
                "createRenderBundleEncoder",
                vec![descriptor],
            );
            self.draws(
                (&own, "GPURenderBundleEncoder"),
                (&pipeline, vertices.as_deref(), &indices, index, &indirect),
            );
            self.make("GPURenderBundle", (&own, "GPURenderBundleEncoder"), "finish", vec![])
        });
        let on = (pass.as_str(), "GPURenderPassEncoder");
        if self.once_in(3) {
            let (x, y) = (self.below(size[0]), self.below(size[1]));
            self.call(
                "_",
                on,
                "setScissorRect",
                vec![json!(x), json!(y), json!(size[0] - x), json!(size[1] - y)],
            );
        }
        if self.once_in(3) {
            let (x, y) = (self.below(size[0]), self.below(size[1]));
            self.call(
                "_",
                on,
                "setViewport",
                vec![json!(x), json!(y), json!(size[0] - x), json!(size[1] - y), json!(0), json!(1)],
            );
        }
        if self.once_in(3) {
            let color = self.color();
            self.call("_", on, "setBlendConstant", vec![color]);
        }
        if self.once_in(3) {
            let reference = self.below(256);
            self.call("_", on, "setStencilReference", vec![json!(reference)]);
        }
        match bundle {
            Some(bundle) => self.call("_", on, "executeBundles", vec![json!([reference(&bundle)])]),
            None => self.draws(on, (&pipeline, vertices.as_deref(), &indices, index, &indirect)),
        }
        self.call("_", on, "end", vec![]);
        self.submit(&encoder);
        self.read_all();
    }

    /// The commands that draw: in a pass or in a bundle.
    fn draws(
        &mut self,
        on: (&str, &str),
        (pipeline, vertices, indices, format, indirect): (&str, Option<&str>, &str, &str, &str),
    ) {
        if !self.once_in(25) {
            self.call("_", on, "setPipeline", vec![reference(pipeline)]);
        }
        if let Some(vertices) = vertices.filter(|_| !self.once_in(25)) {
            self.call("_", on, "setVertexBuffer", vec![json!(0), reference(vertices)]);
        }
        if !self.once_in(25) {
            self.call("_", on, "setIndexBuffer", vec![reference(indices), json!(format)]);
        }
        let count = 1 + self.below(2);
        for _ in 0..count {
            let instances = 1 + self.below(2);
            match self.below(4) {
                0 | 1 => self.call("_", on, "draw", vec![json!(3), json!(instances)]),
                2 => self.call("_", on, "drawIndexed", vec![json!(3), json!(instances)]),
                _ => {
                    let method = self.one(&["drawIndirect", "drawIndexedIndirect"]);
                    self.call("_", on, method, vec![reference(indirect), json!(0)]);
                }
            }
        }
    }

    /// The state of an encoder: what may be called when, and what an error does to it.
    fn encoders(&mut self) {
        let buffer = self
            .buffer(64, usage::COPY_SRC | usage::COPY_DST | usage::INDEX | usage::VERTEX | usage::INDIRECT);
        let texture =
            self.texture_of("rgba8unorm".into(), [4, 4, 1], (1, 1), "2d", usage::ATTACHED | usage::FROM);
        let encoder = self.encoder();
        let on = (encoder.as_str(), "GPUCommandEncoder");
        let steps = 3 + self.below(7);
        let mut passes: Vec<(String, &'static str)> = Vec::new();
        for _ in 0..steps {
            let of_pass = passes.last().cloned();
            match (self.below(12), of_pass) {
                (0, _) => {
                    let pass = self.make("GPUComputePassEncoder", on, "beginComputePass", vec![]);
                    passes.push((pass, "GPUComputePassEncoder"));
                }
                (1, _) => {
                    let attachment = json!({ "view": reference(&texture.name), "loadOp": "clear", "storeOp": "store", "clearValue": self.color() });
                    let pass = self.make(
                        "GPURenderPassEncoder",
                        on,
                        "beginRenderPass",
                        vec![json!({ "colorAttachments": [attachment] })],
                    );
                    passes.push((pass, "GPURenderPassEncoder"));
                }
                (2 | 3, Some((pass, interface))) => {
                    self.call("_", (&pass, interface), "end", vec![]);
                    if !self.once_in(4) {
                        passes.pop();
                    }
                }
                (4, of_pass) => {
                    let own = of_pass.unwrap_or((encoder.clone(), "GPUCommandEncoder"));
                    self.call("_", (&own.0, own.1), "pushDebugGroup", vec![json!("a")]);
                }
                (5, of_pass) => {
                    let own = of_pass.unwrap_or((encoder.clone(), "GPUCommandEncoder"));
                    self.call("_", (&own.0, own.1), "popDebugGroup", vec![]);
                }
                (6, Some((pass, "GPURenderPassEncoder"))) => {
                    self.call(
                        "_",
                        (&pass, "GPURenderPassEncoder"),
                        "setIndexBuffer",
                        vec![reference(&buffer), json!("uint16")],
                    );
                }
                (7, Some((pass, "GPURenderPassEncoder"))) => {
                    let slot = self.below(3);
                    self.call(
                        "_",
                        (&pass, "GPURenderPassEncoder"),
                        "setVertexBuffer",
                        vec![json!(slot), reference(&buffer)],
                    );
                }
                (8, Some((pass, "GPURenderPassEncoder"))) => {
                    let corners = [self.below(5), self.below(5), self.below(5), self.below(5)];
                    self.call(
                        "_",
                        (&pass, "GPURenderPassEncoder"),
                        "setScissorRect",
                        corners.iter().map(|n| json!(n)).collect(),
                    );
                }
                (9, Some((pass, interface))) => {
                    self.call("_", (&pass, interface), "insertDebugMarker", vec![json!("a")])
                }
                _ => {
                    let arguments =
                        vec![reference(&buffer), json!(4 * self.below(4)), json!(4 * self.below(4))];
                    self.call("_", on, "clearBuffer", arguments);
                }
            }
        }
        if !self.once_in(4) {
            for (pass, interface) in passes.iter().rev() {
                self.call("_", (pass, interface), "end", vec![]);
            }
        }
        self.submit(&encoder);
        if self.once_in(4) {
            self.submit(&encoder);
        }
        self.read_all();
    }

    fn queries(&mut self) {
        let count = 1 + self.below(4);
        let queries = self.make(
            "GPUQuerySet",
            Self::DEVICE,
            "createQuerySet",
            vec![json!({ "type": "occlusion", "count": count })],
        );
        let texture =
            self.texture_of("rgba8unorm".into(), [4, 4, 1], (1, 1), "2d", usage::ATTACHED | usage::FROM);
        let code = "@vertex fn v(@builtin(vertex_index) n: u32) -> @builtin(position) vec4f { return vec4f(array(vec2f(-1, -1), vec2f(3, -1), vec2f(-1, 3))[n % 3], 0, 1); }\n\
                    @fragment fn f() -> @location(0) vec4f { return vec4f(1); }";
        let module =
            self.make("GPUShaderModule", Self::DEVICE, "createShaderModule", vec![json!({ "code": code })]);
        let stage = json!({ "module": reference(&module), "targets": [{ "format": "rgba8unorm" }] });
        let descriptor =
            json!({ "layout": "auto", "vertex": { "module": reference(&module) }, "fragment": stage });
        let pipeline = self.make("GPURenderPipeline", Self::DEVICE, "createRenderPipeline", vec![descriptor]);
        let encoder = self.encoder();
        let attachment = json!({ "view": reference(&texture.name), "loadOp": "clear", "storeOp": "store" });
        let pass = json!({ "colorAttachments": [attachment], "occlusionQuerySet": reference(&queries) });
        let pass =
            self.make("GPURenderPassEncoder", (&encoder, "GPUCommandEncoder"), "beginRenderPass", vec![pass]);
        let on = (pass.as_str(), "GPURenderPassEncoder");
        self.call("_", on, "setPipeline", vec![reference(&pipeline)]);
        for i in 0..count {
            if self.once_in(4) {
                continue;
            }
            self.call("_", on, "beginOcclusionQuery", vec![json!(i)]);
            if self.once_in(2) {
                self.call("_", on, "draw", vec![json!(3)]);
            }
            if !self.once_in(15) {
                self.call("_", on, "endOcclusionQuery", vec![]);
            }
        }
        self.call("_", on, "end", vec![]);
        let buffer = self.buffer(256 + 8 * count, usage::QUERY | usage::COPY_SRC);
        let arguments =
            vec![reference(&queries), json!(0), json!(count), reference(&buffer), json!(256 * self.below(2))];
        self.call("_", (&encoder, "GPUCommandEncoder"), "resolveQuerySet", arguments);
        if self.once_in(8) {
            self.call("_", (&queries, "GPUQuerySet"), "destroy", vec![]);
        }
        self.submit(&encoder);
        self.calls.push(Call("_".into(), buffer, "#flags".into(), vec![]));
        let (filter, count) = (self.one(&["validation", "out-of-memory", "internal"]), self.below(3));
        self.device("pushErrorScope", vec![json!(filter)]);
        self.device("createQuerySet", vec![json!({ "type": "occlusion", "count": count })]);
        self.device("popErrorScope", vec![]);
        if self.once_in(4) {
            self.device("popErrorScope", vec![]);
        }
    }
}

/// The IDL of WebGPU, as the checkout that this runs in has it, with the three types of HTML that it names.
pub fn idl(text: &str) -> Result<Idl> {
    Idl::of(text).context("the IDL of WebGPU")
}
