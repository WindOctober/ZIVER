//! Pointwise multiset bus balance with cancellation, disjoint-slot pruning, and sink projection.
use super::{
    engine::Engine,
    range::{Ranges, type_interval},
    state::BusEvent,
};
use crate::{
    dsl::ast::{Balance, Side},
    ir::*,
};
use std::collections::{HashMap, HashSet};
pub(super) fn encode_bus_balance(engine: &mut Engine<'_>, mut sinks: HashSet<String>) -> Formula {
    let events = std::mem::take(&mut engine.state.bus_events);
    if !sinks.is_empty() {
        let mut seen = HashSet::new();
        for e in &events {
            for n in rewrite::term_vars(&e.mult)
                .into_iter()
                .chain(rewrite::free_vars(&e.guard))
            {
                sinks.remove(&n);
            }
            for t in &e.tuple {
                if let SymExpr::Var(n, _) = &**t {
                    if !seen.insert(n) {
                        sinks.remove(n);
                    }
                } else {
                    for n in rewrite::term_vars(t) {
                        sinks.remove(&n);
                    }
                }
            }
        }
    }
    let mut channels: HashMap<&str, Vec<&BusEvent>> = HashMap::new();
    for event in &events {
        if !known(&event.mult).is_some_and(num_traits::Zero::is_zero) {
            channels.entry(&event.channel).or_default().push(event);
        }
    }
    if channels.is_empty() {
        engine.state.bus_events = events;
        return boolean(true);
    }
    let facts: Vec<_> = engine
        .state
        .path_conditions
        .iter()
        .flat_map(reduce::conjuncts)
        .collect();
    let mut ranges = Ranges::default();
    let mut keys = rewrite::TermKeys::default();
    let mut distinct = HashSet::new();
    for h in &facts {
        ranges.refine(h, &engine.modulus);
        if let BoolExpr::Ne(a, b) | BoolExpr::Lt(a, b) | BoolExpr::Gt(a, b) = &**h {
            let (a, b) = (keys.key(a), keys.key(b));
            distinct.insert((a, b));
            distinct.insert((b, a));
        }
    }
    let mut checks = vec![];
    for (name, mut group) in channels {
        if engine.mod_opt {
            let mut counts = std::collections::BTreeMap::new();
            for &event in &group {
                let key = (
                    event.tuple.iter().map(|t| keys.key(t)).collect::<Vec<_>>(),
                    keys.key(&event.mult),
                );
                let (s, r) = counts
                    .entry(key)
                    .or_insert_with(|| (Vec::new(), Vec::new()));
                if event.side == Side::Send {
                    s.push(event);
                } else {
                    r.push(event);
                }
            }
            group = counts
                .into_values()
                .flat_map(|(s, r)| {
                    let pairs = s.len().min(r.len());
                    s.into_iter().skip(pairs).chain(r.into_iter().skip(pairs))
                })
                .collect();
        }
        if !sinks.is_empty()
            && let Some(bindings) =
                sink_completion(&group, &sinks, &mut ranges, &engine.modulus, &mut keys)
        {
            checks.extend(bindings);
            continue;
        }
        let tags: Vec<Vec<_>> = group
            .iter()
            .map(|e| e.tuple.iter().map(|t| keys.key(t)).collect())
            .collect();
        let intervals: Vec<Vec<_>> = group
            .iter()
            .map(|e| {
                e.tuple
                    .iter()
                    .map(|t| ranges.interval(t, &engine.modulus))
                    .collect()
            })
            .collect();
        let can_collide = |i: usize, j: usize| {
            let distinct_tag = tags[i]
                .iter()
                .zip(&tags[j])
                .any(|(&a, &b)| distinct.contains(&(a, b)));
            let disjoint_slot = intervals[i]
                .iter()
                .zip(&intervals[j])
                .any(|(a, b)| matches!((a,b), (Some((lo,hi)), Some((x,y))) if hi < x || y < lo));
            !distinct_tag && !disjoint_slot
        };
        let neighbors: Vec<Vec<_>> = (0..group.len())
            .map(|i| (0..group.len()).filter(|&j| can_collide(i, j)).collect())
            .collect();
        for (i, anchor) in group.iter().enumerate() {
            if engine.mod_opt
                && let [j, k] = neighbors[i].as_slice()
            {
                let other = if i == *j { *k } else { *j };
                let peer = group[other];
                if neighbors[other].len() == 2
                    && peer.side != anchor.side
                    && keys.key(&peer.mult) == keys.key(&anchor.mult)
                {
                    if i < other {
                        checks.push(implies(
                            nonzero(anchor.mult.clone()),
                            tuple_eq(&anchor.tuple, &peer.tuple),
                        ))
                    }
                    continue;
                }
            }
            let sum_weights = |side| {
                add(neighbors[i]
                    .iter()
                    .map(|&j| group[j])
                    .filter(|e| e.side == side)
                    .map(|e| ite(tuple_eq(&anchor.tuple, &e.tuple), e.mult.clone(), int(0))))
            };
            let send = sum_weights(Side::Send);
            let receive = sum_weights(Side::Receive);
            checks.push(match engine.program.buses[name].balance {
                Balance::Int => eq(send, receive),
                Balance::Field => engine.residue_zero_of(sub(send, receive)),
            });
        }
    }
    engine.state.bus_events = events;
    and(checks)
}

/// When a channel reduces to matching sends and fresh candidate receive sinks,
/// binds each sink directly to its source tuple to reconstruct a balanced multiset.
fn sink_completion<'a>(
    group: &[&'a BusEvent],
    sinks: &HashSet<String>,
    ranges: &mut Ranges,
    p: &num_bigint::BigInt,
    keys: &mut rewrite::TermKeys<'a>,
) -> Option<Vec<Formula>> {
    let mut sends = HashMap::<_, Vec<_>>::new();
    for e in group.iter().filter(|e| e.side == Side::Send) {
        sends.entry(keys.key(&e.mult)).or_default().push(e);
    }
    let mut bindings = vec![];
    for sink in group.iter().filter(|e| e.side == Side::Receive) {
        let source = sends.get_mut(&keys.key(&sink.mult))?.pop()?;
        if sink.tuple.len() != source.tuple.len() {
            return None;
        }
        for (slot, t) in sink.tuple.iter().zip(&source.tuple) {
            let SymExpr::Var(n, ty) = &**slot else {
                return None;
            };
            if !sinks.contains(n) {
                return None;
            }
            if let Some((lo, hi)) = type_interval(*ty, p)
                && !ranges
                    .interval(t, p)
                    .is_some_and(|(a, b)| lo <= a && b <= hi)
            {
                return None;
            }
            bindings.push(eq(slot.clone(), t.clone()));
        }
    }
    sends.values().all(Vec::is_empty).then_some(bindings)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn fresh_sink_projection_preserves_exactly_the_source_valuations() {
        let prog = resolve(
            crate::dsl::parse("field Custom(5); bus B(x:int) { balance: int; } table T {}")
                .unwrap(),
        )
        .unwrap();
        let make = |aliased, project| {
            let mut engine = Engine::new(&prog, "test", false, true);
            for (side, t) in [
                (Side::Send, var("x", SymType::Bool)),
                (Side::Send, int(1)),
                (Side::Receive, var("u", SymType::Bool)),
                (
                    Side::Receive,
                    var(if aliased { "u" } else { "v" }, SymType::Bool),
                ),
            ] {
                engine.state.bus_events.push(BusEvent {
                    side,
                    channel: "B".into(),
                    tuple: vec![t],
                    mult: int(1),
                    guard: boolean(true),
                });
            }
            encode_bus_balance(
                &mut engine,
                if project {
                    HashSet::from(["u".into(), "v".into()])
                } else {
                    HashSet::new()
                },
            )
        };
        for alias in [false, true] {
            let exact = make(alias, false);
            let projected = make(alias, true);
            for x in 0..2 {
                let mut some = [false; 2];
                for u in 0..2 {
                    for v in 0..2 {
                        let mut sub = rewrite::Rewrite::default();
                        sub.replacements.extend([
                            ("x".into(), int(x)),
                            ("u".into(), int(u)),
                            ("v".into(), int(v)),
                        ]);
                        let a = truth(&sub.pred(&exact)).unwrap();
                        let b = truth(&sub.pred(&projected)).unwrap();
                        assert!(!b || a);
                        some[0] |= a;
                        some[1] |= b;
                        if alias {
                            assert_eq!(a, b);
                        }
                    }
                }
                assert_eq!(some[0], some[1]);
            }
        }
    }

    #[test]
    fn balance_equals_pointwise_signed_counts() {
        let x = var("x", SymType::Uint(2));
        let y = var("y", SymType::Uint(2));
        for kind in ["int", "field"] {
            let prog = resolve(
                crate::dsl::parse(&format!(
                    "field Custom(5); bus B(x:int) {{ balance: {kind}; }} table T {{}}"
                ))
                .unwrap(),
            )
            .unwrap();
            let mut e = Engine::new(&prog, "test", false, true);
            let weights = [
                (Side::Send, x.clone(), 2),
                (Side::Receive, x.clone(), 2),
                (Side::Receive, x.clone(), -1),
                (Side::Send, y.clone(), 4),
                (Side::Send, int(12), 1),
                (Side::Receive, int(12), 1),
            ];
            for (side, key, w) in &weights {
                e.state.bus_events.push(BusEvent {
                    side: *side,
                    channel: "B".into(),
                    tuple: vec![key.clone()],
                    mult: int(if kind == "field" {
                        i32::rem_euclid(*w, 5)
                    } else {
                        *w
                    }),
                    guard: boolean(true),
                })
            }
            let f = encode_bus_balance(&mut e, HashSet::new());
            assert_eq!(e.state.bus_events.len(), weights.len());
            for a in 0..4 {
                for b in 0..4 {
                    let mut s = rewrite::Rewrite::default();
                    s.replacements
                        .extend([("x".into(), int(a)), ("y".into(), int(b))]);
                    assert_eq!(truth(&s.pred(&f)), Some(kind == "field" && a == b));
                }
            }
        }
    }
}
