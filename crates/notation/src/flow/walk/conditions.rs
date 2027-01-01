//! What a condition says of the values on both of its ways.

use super::*;

/// Kinds that can be the same value: a Number and a mathematical value count by their value in the texts of the web.
fn alike(kinds: u32) -> u32 {
    if kinds & (NUMBER | MATH) != 0 { kinds | NUMBER | MATH } else { kinds }
}

/// What of a value can be a constant, and what is left without it.
fn split(value: &Value, constant: &Value) -> (Value, Value) {
    let is_text = |kind: u32| value.bits & (ANY | kind) != 0;
    let can_be = match constant.refs.first() {
        None => value.bits & (ANY | constant.bits) != 0,
        Some(one @ Ref::Enum(_)) => is_text(ENUM) || value.refs.contains(one),
        Some(one @ Ref::Text(_)) => is_text(STRING) || value.refs.contains(one),
        Some(_) => true,
    };
    let yes = if can_be { constant.clone() } else { Value::default() };
    let mut no = value.clone();
    if !value.is_any() {
        no.bits &= !(constant.bits & (UNDEFINED | NULL | TRUE | FALSE));
        no.refs.retain(|one| !constant.refs.contains(one));
    }
    (yes, no)
}

impl Walk<'_, '_> {
    /// Say on a way what the value of an expression is there.
    fn say(way: Way, path: Option<&Path>, value: Value) -> Way {
        let mut way = way?;
        if value.is_none() {
            return None;
        }
        if let Some(path) = path {
            way.insert(path.clone(), value);
        }
        Some(way)
    }

    /// What is known when a condition holds, and when it does not.
    pub fn cond(&mut self, cond: &Cond, mut known: Known) -> (Way, Way) {
        match cond {
            Cond::Not(of) => {
                let (yes, no) = self.cond(of, known);
                (no, yes)
            }
            Cond::And(all) => {
                let before = self.doubt;
                let (mut yes, mut no, mut is_unknown) = (Some(known), None, false);
                for one in all {
                    let Some(known) = yes else { break };
                    let (is_so, is_not) = self.cond(one, known);
                    is_unknown |= self.is_of_something_unknown;
                    self.doubts(&is_so, &is_not);
                    yes = is_so;
                    no = join(no, is_not);
                }
                self.doubt = before;
                self.is_of_something_unknown = is_unknown;
                (yes, no)
            }
            Cond::Or(all) => {
                let before = self.doubt;
                let (mut yes, mut no, mut is_unknown) = (None, Some(known), false);
                for one in all {
                    let Some(known) = no else { break };
                    let (is_so, is_not) = self.cond(one, known);
                    is_unknown |= self.is_of_something_unknown;
                    self.doubts(&is_so, &is_not);
                    yes = join(yes, is_so);
                    no = is_not;
                }
                self.doubt = before;
                self.is_of_something_unknown = is_unknown;
                (yes, no)
            }
            Cond::Is(a, b) => {
                let Some(one) = self.exp(a, &mut known) else { return (None, None) };
                self.is_of_something_unknown |= one.is_any();
                let Some(other) = self.exp(b, &mut known) else { return (None, None) };
                // What a closure gives in an algorithm that returns Completion Records is one, and then “if _filter_(_node_) is true” is never so, and no run stops.
                for (value, beside) in [(&one, &other), (&other, &one)] {
                    let is_unread = !value.is_any() && value.can_be(COMPLETION);
                    if is_unread && beside.constant().is_some() && !beside.can_be(COMPLETION) {
                        let what = format!("{} is compared with {}", in_words(value), in_words(beside));
                        self.stops("a Completion Record that nothing looks into", "a comparison", what);
                    }
                }
                let (is_said, is_also) = (matches!(b, Exp::Lit(_)), matches!(a, Exp::Lit(_)));
                let (a, b) = (self.path(a), self.path(b));
                // “_referenceChild_ is _node_” says nothing of a _node_ of which nothing is known.
                if let Some(constant) = other.constant().filter(|_| is_said || !one.is_any()) {
                    let (yes, no) = split(&one, &constant);
                    self.compared(a.as_ref(), &one, &constant, &yes);
                    let is_so = self
                        .with_field(known.clone(), a.as_ref(), |field| !split(field, &constant).0.is_none());
                    let is_not = self.with_field(known, a.as_ref(), |field| *field != constant);
                    return (Walk::say(is_so, a.as_ref(), yes), Walk::say(is_not, a.as_ref(), no));
                }
                if let Some(constant) = one.constant().filter(|_| is_also || !other.is_any()) {
                    let (yes, no) = split(&other, &constant);
                    return (
                        Walk::say(Some(known.clone()), b.as_ref(), yes),
                        Walk::say(Some(known), b.as_ref(), no),
                    );
                }
                let kinds = |value: &Value| if value.is_any() { !0 } else { alike(value.kinds()) };
                let both = kinds(&one) & kinds(&other);
                if both == 0 {
                    return (None, Some(known));
                }
                // What is the same as something unknown is not known better by that.
                let same = |value: &Value| if value.is_any() { value.clone() } else { value.only(both) };
                let yes = Walk::say(Some(known.clone()), a.as_ref(), same(&one));
                (Walk::say(yes, b.as_ref(), same(&other)), Some(known))
            }
            Cond::OneOf(a, all) => {
                let Some(one) = self.exp(a, &mut known) else { return (None, None) };
                self.is_of_something_unknown |= one.is_any();
                let path = self.path(a);
                let (mut yes, mut no) = (Value::default(), one.clone());
                for other in all {
                    let Some(other) = self.exp(other, &mut known) else { return (None, None) };
                    match other.constant() {
                        Some(constant) => {
                            yes.join(&split(&one, &constant).0);
                            no = split(&no, &constant).1;
                        }
                        None => {
                            yes.join(&one.only(if other.is_any() { !0 } else { alike(other.kinds()) }));
                        }
                    }
                }
                (
                    Walk::say(Some(known.clone()), path.as_ref(), yes),
                    Walk::say(Some(known), path.as_ref(), no),
                )
            }
            Cond::IsA(of, ty) => {
                let path = self.path(of);
                let value = match (of, &path) {
                    // “If _x_ is a T” of an alias without a value stops.
                    (Exp::Var(name), _) => self.alias(name, &known),
                    _ => match self.exp(of, &mut known) {
                        Some(value) => value,
                        None => return (None, None),
                    },
                };
                let value = value.without(ABSENT);
                self.is_of_something_unknown |= value.is_any();
                let (yes, no) = self.of_type(&value, ty);
                (
                    Walk::say(Some(known.clone()), path.as_ref(), yes),
                    Walk::say(Some(known), path.as_ref(), no),
                )
            }
            Cond::Compare(a, b) => {
                let Some(one) = self.exp(a, &mut known) else { return (None, None) };
                self.is_of_something_unknown |= one.is_any();
                let Some(other) = self.exp(b, &mut known) else { return (None, None) };
                let numbers = self.engine.world.taken.at(Of::Compare, "numbers", 0);
                for value in [&one, &other] {
                    let what = || format!("{} is compared as a number", in_words(value));
                    if !value.can_be(numbers) && self.stops("another kind", "a comparison", what()).is_none()
                    {
                        return (None, None);
                    }
                }
                (Some(known.clone()), Some(known))
            }
            Cond::Present(of) => {
                let path = self.path(of);
                let value = match of {
                    Exp::Var(name) => self.alias(name, &known),
                    _ => match self.exp(of, &mut known) {
                        Some(value) => value,
                        None => return (None, None),
                    },
                };
                self.is_of_something_unknown |= value.is_any();
                let is_there = value.without(ABSENT);
                let is_not = if value.is_any() { Value::of(ABSENT) } else { value.only(ABSENT | OTHER) };
                (
                    Walk::say(Some(known.clone()), path.as_ref(), is_there),
                    Walk::say(Some(known), path.as_ref(), is_not),
                )
            }
            Cond::HasField(of, field) => {
                let Some(value) = self.exp(of, &mut known) else { return (None, None) };
                self.is_of_something_unknown |= value.is_any();
                if !value.can_be(RECORD | OBJECT | COMPLETION) {
                    let what = format!("whether {} has [[{field}]]", in_words(&value));
                    return self.stops_at(
                        "a field of something that has none",
                        format!("[[{field}]]"),
                        what,
                        known,
                    );
                }
                let (mut with, mut without) = (value.clone(), value.clone());
                if !matches!(*field, "Type" | "Value" | "Target") {
                    with = with.without(COMPLETION);
                }
                // Nothing has a field that nobody gives, but for what is not written yet.
                if !self.is_a_name(field) && !value.is_waiting() {
                    return (None, Some(known));
                }
                for one in &value.refs {
                    if let Ref::Record(place) = one {
                        let is_open = self.engine.is_there(Key::Field(*place, ANY_FIELD));
                        if self.engine.places[*place as usize].fields.contains(field) {
                            without.refs.retain(|other| other != one);
                        } else if !is_open && !self.engine.is_there(Key::Field(*place, field)) {
                            with.refs.retain(|other| other != one);
                        }
                    }
                }
                let path = self.path(of);
                let mut no = Walk::say(Some(known.clone()), path.as_ref(), without);
                if let (Some(no), Some(path)) = (&mut no, &path) {
                    no.insert(path.field(field), Value::of(ABSENT));
                }
                (Walk::say(Some(known), path.as_ref(), with), no)
            }
            Cond::HasSlot(of, slot) => {
                let Some(value) = self.exp(of, &mut known) else { return (None, None) };
                self.is_of_something_unknown |= value.is_any();
                if !value.can_be(OBJECT) {
                    let what = format!("whether {} has a slot [[{slot}]]", in_words(&value));
                    return self.stops_at(
                        "a field of something that has none",
                        format!("[[{slot}]]"),
                        what,
                        known,
                    );
                }
                let path = self.path(of);
                let yes = match self.engine.world.above.contains_key(slot) {
                    true => self.of_type(&value, &Ty::Object(slot)).0,
                    false => self.with_slot(&value, slot),
                };
                (Walk::say(Some(known.clone()), path.as_ref(), yes), Some(known))
            }
            Cond::Contains(all, one) => {
                let Some(all) = self.exp(all, &mut known) else { return (None, None) };
                self.is_of_something_unknown |= all.is_any();
                let path = self.path(one);
                let Some(one) = self.exp(one, &mut known) else { return (None, None) };
                if !all.can_be(LIST | TEXT | STRING | OTHER) {
                    let what = format!("whether {} contains something", in_words(&all));
                    return self.stops_at("no List", "a search".to_string(), what, known);
                }
                if all.kinds() & !LIST != 0 {
                    return (Some(known.clone()), Some(known));
                }
                let items = self.item(&all, None);
                let is_known = !items.is_any() && !one.is_any();
                let both = alike(items.kinds()) & alike(one.kinds());
                let yes = if items.is_none() { None } else { Some(known.clone()) };
                let narrowed = if is_known { one.only(both) } else { one };
                (Walk::say(yes, path.as_ref(), narrowed), Some(known))
            }
            Cond::Element(name, all, of) => {
                let Some(all) = self.exp(all, &mut known) else { return (None, None) };
                self.is_of_something_unknown |= all.is_any();
                if !all.can_be(LIST) {
                    let what = format!("something is looked for in {}", in_words(&all));
                    if self.stops("no List", "a search", what).is_none() {
                        return (None, None);
                    }
                }
                let element = self.item(&all, None);
                let mut without = known.clone();
                self.assign(&mut without, name, element.clone().with(&Value::of(ABSENT)));
                if element.is_none() {
                    return (Some(without.clone()), Some(without));
                }
                self.assign(&mut known, name, element);
                let (yes, _) = self.cond(of, known);
                (join(yes, Some(without.clone())), Some(without))
            }
            Cond::Pred(name, args) => {
                let Some(args) = self.args(Of::Pred, name, args, &mut known) else { return (None, None) };
                self.is_of_something_unknown |= args.iter().any(Value::is_any);
                args.iter().for_each(|arg| self.hand_over(arg));
                (Some(known.clone()), Some(known))
            }
            Cond::Unknown(args) => {
                for arg in args {
                    if self.exp(arg, &mut known).is_none() {
                        return (None, None);
                    }
                }
                (Some(known.clone()), Some(known))
            }
        }
    }

    /// A condition that stops: when it goes on, it can be so or not.
    fn stops_at(&mut self, rule: &'static str, about: String, what: String, known: Known) -> (Way, Way) {
        match self.stops(rule, about, what) {
            Some(()) => (Some(known.clone()), Some(known)),
            None => (None, None),
        }
    }

    /// Note what is compared with a constant: when no context has it, nobody asks for that on purpose. An alias of the generator's own has a space in its name.
    fn compared(&mut self, path: Option<&Path>, value: &Value, constant: &Value, yes: &Value) {
        let is_named = matches!(constant.refs.as_slice(), [Ref::Enum(_) | Ref::Text(_)]);
        if !is_named || path.is_some_and(|path| path[0].contains(' ')) {
            return;
        }
        let all = self.compared.entry((self.at, constant.clone())).or_default();
        all.0 |= !yes.is_none();
        all.1.join(value);
    }

    /// What is left of a value of which a condition doesn't say whether it is of a type: nothing is known of it any more, for the text asks because it is one or the other.
    fn unsure(value: &Value, kinds: u32) -> Value {
        match value.can_be(kinds) {
            true => value.without(kinds).with(&Value::any()),
            false => value.clone(),
        }
    }

    /// What a condition about a field says of the Record that has it: “if _paint_'s kind is color” leaves those Records whose kind can be that.
    fn with_field(&mut self, mut known: Known, path: Option<&Path>, is_one: impl Fn(&Value) -> bool) -> Way {
        let Some((field, of)) =
            path.and_then(|path| path.split_last()).filter(|(field, of)| !of.is_empty() && **field != CALLED)
        else {
            return Some(known);
        };
        let Some(value) = known.get(of).filter(|value| !value.is_any()) else { return Some(known) };
        let mut value = value.clone();
        let mut left = Vec::new();
        for one in &value.refs {
            let keeps = match one {
                Ref::Record(place) => {
                    let own = self.engine.read(Key::Field(*place, field));
                    let is_open = self.engine.is_there(Key::Field(*place, ANY_FIELD));
                    own.is_none() || is_open || is_one(&own)
                }
                _ => true,
            };
            if keeps {
                left.push(*one);
            }
        }
        value.refs = left;
        if value.is_none() {
            return None;
        }
        known.insert(Path::of(of), value);
        Some(known)
    }

    /// The objects among some values that can have a slot.
    fn with_slot(&self, value: &Value, slot: Name) -> Value {
        let mut yes = value.only(OBJECT);
        yes.refs.retain(|one| match one {
            Ref::Object(interface) => !self.owners(interface, slot).is_empty(),
            _ => true,
        });
        yes
    }

    /// What of a value is of a type, and what is not.
    pub fn of_type(&mut self, value: &Value, ty: &Ty) -> (Value, Value) {
        match ty {
            Ty::Any => (value.clone(), Value::default()),
            Ty::All(kinds) => (value.only(*kinds), value.without(*kinds)),
            Ty::Some(kinds) => (value.only(*kinds), Walk::unsure(value, *kinds)),
            Ty::Lit(constant) => match constant.constant() {
                Some(constant) => split(value, &constant),
                None => (value.only(alike(constant.kinds())), Walk::unsure(value, alike(constant.kinds()))),
            },
            Ty::List(_) => (value.only(LIST), Walk::unsure(value, LIST)),
            Ty::RecordWith(..) => (value.only(RECORD), Walk::unsure(value, RECORD)),
            Ty::Record("Completion Record") => (value.only(COMPLETION), value.without(COMPLETION)),
            Ty::Record(name) => {
                let own = value.only(RECORD);
                let (mut yes, mut no) = (own.clone(), value.clone());
                if own.bits & RECORD == 0 {
                    let is_one = |one: &Ref| match one {
                        Ref::Record(place) => {
                            self.engine.is_a(self.engine.places[*place as usize].schema, name)
                        }
                        Ref::Struct(schema) => self.engine.is_a(schema, name),
                        _ => *name == "Record",
                    };
                    yes.refs.retain(|one| is_one(one));
                    no.refs.retain(|one| !yes.refs.contains(one));
                } else {
                    no = Walk::unsure(value, RECORD);
                }
                (yes, no)
            }
            Ty::Object(name) => {
                let own = value.only(OBJECT);
                let above = &self.engine.world.above;
                if !above.contains_key(name) {
                    return (self.with_slot(value, name), Walk::unsure(value, OBJECT));
                }
                let (mut yes, mut no) = (Value::default(), value.clone());
                if own.bits & OBJECT != 0 {
                    yes = Value::one(Ref::Object(name));
                }
                for one in &own.refs {
                    let Ref::Object(interface) = one else { continue };
                    if above.get(interface).is_some_and(|all| all.contains(name)) {
                        yes.join(&Value::one(*one));
                        no.refs.retain(|other| other != one);
                    } else if above[name].contains(interface) || self.engine.have_an_heir(interface, name) {
                        yes.join(&Value::one(Ref::Object(name)));
                    }
                }
                (yes, no)
            }
            Ty::Completion(is_normal, is_abrupt, _) => {
                let own = value.only(COMPLETION);
                let (mut yes, mut no) = (own.clone(), value.clone());
                if !is_abrupt {
                    yes.bits &= !ABRUPT;
                    no.inner = None;
                }
                if !is_normal {
                    yes.inner = None;
                    no.bits &= !ABRUPT;
                }
                (yes, no)
            }
            Ty::Either(all) => {
                let (mut yes, mut no) = (Value::default(), value.clone());
                for one in all {
                    let (is_so, is_not) = self.of_type(&no, one);
                    yes.join(&is_so);
                    no = is_not;
                }
                (yes, no)
            }
            Ty::ButNot(of, not) => {
                let (is_so, is_not) = self.of_type(value, of);
                let (is_other, rest) = self.of_type(&is_so, not);
                (rest, is_not.with(&is_other))
            }
        }
    }
}
