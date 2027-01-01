//! Loops whose variable is there for all functions, and what runs inside them.
//!
//! The texts name their counters with a small letter, which is one of the function, but H.264 has `N` for the macroblock to the left and the one above. A loop over such a variable
//! that runs a process with a loop of its own over the same one would end behind the first turn, and nothing else would say so.

use std::collections::{BTreeMap, BTreeSet};

use crate::scopes::{Routine, Scopes};
use crate::tree::{Expr, Stmt};

/// What a statement calls, by the names of the functions.
fn called(step: &Stmt, names: &BTreeMap<&str, &str>, all: &mut BTreeSet<String>) {
    step.walk(&mut |one| {
        if let Stmt::Invoke(name, ..) = one {
            all.insert(name.clone());
        }
        for own in one.expressions() {
            own.walk(&mut |own| {
                if let Expr::Call(name, _) = own {
                    all.insert(names.get(&**name).map_or(name.clone(), |own| own.to_string()));
                }
            });
        }
    });
}

/// The variables that a statement gives a value.
fn written(step: &Stmt, all: &mut BTreeSet<String>) {
    let mut add = |own: &Expr| all.extend(own.base().map(str::to_string));
    step.walk(&mut |one| match one {
        Stmt::Set(to, ..) | Stmt::Read(to, _) | Stmt::Copy(to, _) | Stmt::Forget(to) => add(to),
        Stmt::Invoke(_, _, outputs) => outputs.iter().for_each(|own| add(&own.to)),
        Stmt::Do(Expr::After(to, _)) => add(to),
        _ => {}
    });
}

/// Each loop over a shared variable that something in it changes, other than the loop itself: with the function that does it.
pub fn changed(routines: &[Routine], scopes: &Scopes, calls: &BTreeMap<&str, &str>) -> Vec<String> {
    let shared: BTreeSet<&str> = scopes.shared.iter().map(|own| &*own.name).collect();
    // What each function calls, and which shared variables it writes by itself.
    let mut inside: BTreeMap<&str, (BTreeSet<String>, BTreeSet<String>)> = BTreeMap::new();
    for (own, scope) in routines.iter().zip(&scopes.all) {
        let (mut calling, mut writing) = (BTreeSet::new(), BTreeSet::new());
        for step in &own.function.body {
            called(step, calls, &mut calling);
            written(step, &mut writing);
        }
        let is_own = |name: &String| {
            scope.locals.iter().any(|own| own.name == *name)
                || scope.parameters.iter().any(|own| own.variable.name == *name)
        };
        writing.retain(|name| shared.contains(&**name) && !is_own(name));
        inside.insert(&own.function.name, (calling, writing));
    }
    let mut found = Vec::new();
    for (own, scope) in routines.iter().zip(&scopes.all) {
        for step in &own.function.body {
            step.walk(&mut |one| {
                let Stmt::For(Some(first), _, _, body) = one else { return };
                let Stmt::Set(Expr::Name(counter), ..) = &**first else { return };
                if !shared.contains(&**counter) || scope.locals.iter().any(|own| own.name == *counter) {
                    return;
                }
                // All that runs in it, whoever calls it.
                let mut next = BTreeSet::new();
                called(body, calls, &mut next);
                let mut seen: BTreeSet<String> = BTreeSet::new();
                while let Some(name) = next.pop_first() {
                    let Some((calling, writing)) = inside.get(&*name) else { continue };
                    if writing.contains(counter) {
                        let by = format!("{} {}", own.section, own.function.name);
                        found.push(format!("{by}: {name} changes {counter} in a loop over it"));
                    }
                    if seen.insert(name.clone()) {
                        next.extend(calling.iter().filter(|own| !seen.contains(*own)).cloned());
                    }
                }
            });
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse;
    use crate::scopes::{self, Kind, Names};
    use crate::signs::{Form, Piece};
    use crate::tree::Item;

    fn of(sources: &[&str]) -> Vec<String> {
        let one = |source: &&str| {
            let piece = Piece::cut(source, Form::Code, 1).unwrap();
            let Some(Item::Function(function)) = parse::items(&piece.signs).unwrap().into_iter().next()
            else {
                panic!("no function")
            };
            Routine {
                section: "1".into(),
                function,
                first: 0,
                outputs: vec![],
                own: BTreeSet::new(),
                kind: Kind::Code,
            }
        };
        let routines: Vec<Routine> = sources.iter().map(one).collect();
        let names = Names {
            tables: BTreeMap::new(),
            constants: BTreeSet::new(),
            calls: BTreeMap::new(),
            everywhere: BTreeSet::new(),
        };
        let scopes = scopes::scopes(&routines, &names).unwrap();
        changed(&routines, &scopes, &names.calls)
    }

    /// spec 068 FR21: a loop over a variable that all functions see may run nothing that changes it, as the two loops over `N` of H.264 §9.3.3.1.1.9 and §6.4.11.4 would.
    #[test]
    fn loops_keep_their_counters() {
        let outer = "f( ) {\n  for ( N = 0; N < 2; N++ )\n    g( )\n}";
        let middle = "g( ) {\n  h( )\n}";
        let inner = "h( ) {\n  for ( N = 0; N < 2; N++ )\n    Wool = N\n}";
        assert_eq!(of(&[outer, middle, inner]), ["1 f: h changes N in a loop over it"]);
        let own = "h( ) {\n  for ( n = 0; n < 2; n++ )\n    Wool = n\n}";
        assert_eq!(of(&[outer, middle, own]), [""; 0]);
        let local = "f( ) {\n  for ( n = 0; n < 2; n++ )\n    g( )\n}";
        assert_eq!(of(&[local, middle, inner]), [""; 0]);
    }
}
