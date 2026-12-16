//! `SOL-202` (unused ontology preamble is omitted) and `SOL-203` (native concept-DAG decisions).

use bil::smt::{Prover, SubsumptionResult, Verdict};

const TAXONOMY: &str = "
    concept Entity { id: String }
    concept Device <: Entity { active: Bool }
    concept Pump <: Device { rate: Int }
    concept Valve <: Device { position: Int }
";

fn with(extra: &str) -> String {
    format!("{TAXONOMY}{extra}")
}

fn refutations(src: &str) -> Vec<String> {
    bil::verify_source(src)
        .expect("verify")
        .into_iter()
        .filter_map(|o| o.smt2_script)
        .collect()
}

const ARITHMETIC: &str = "fn inc(x: Int) -> Int requires x > 0 ensures result > 1 = x + 1\n";

#[test]
fn goals_without_entities_omit_the_preamble() {
    let scripts = refutations(&with(ARITHMETIC));
    assert!(!scripts.is_empty());
    for s in scripts {
        assert!(!s.contains("Entity"), "{s}");
        assert!(!s.contains("subClassOf"), "{s}");
    }
}

#[test]
fn entity_goals_and_axioms_keep_the_preamble() {
    let entity = "fn rate_of(p: Pump) -> Int requires p.rate > 0 ensures result > 0 = p.rate\n";
    let scripts = refutations(&with(entity));
    assert!(!scripts.is_empty());
    assert!(scripts.iter().all(|s| s.contains("(declare-sort Entity 0)")));

    let axiom = format!("axiom a: forall p in Pump : p.rate >= 0\n{ARITHMETIC}");
    let scripts = refutations(&with(&axiom));
    assert!(!scripts.is_empty());
    assert!(scripts.iter().all(|s| s.contains("(declare-sort Entity 0)")));
}

#[test]
fn native_subsumption_agrees_with_z3() {
    let src = with("");
    let concepts = ["Entity", "Device", "Pump", "Valve"];
    for child in concepts {
        for parent in concepts {
            let native = bil::prove_subsumption_source(&src, child, parent, Prover::Auto).unwrap();
            let z3 = bil::prove_subsumption_source(&src, child, parent, Prover::Z3).unwrap();
            match (&native, &z3) {
                (
                    SubsumptionResult::Subsumed { prover },
                    SubsumptionResult::Subsumed { .. } | SubsumptionResult::Unknown { .. },
                )
                | (
                    SubsumptionResult::NotSubsumed { prover, .. },
                    SubsumptionResult::NotSubsumed { .. } | SubsumptionResult::Unknown { .. },
                ) => assert_eq!(prover, "dag"),
                _ => panic!("{child} <: {parent}: {native:?} vs {z3:?}"),
            }
        }
    }
}

#[test]
fn contradictory_axioms_still_reach_the_solver() {
    let src = with("axiom no: false\n");
    let (res, _) = bil::solve_ontology_source(&src, Prover::Auto).unwrap();
    assert_ne!(res.prover, "dag");
    assert_ne!(res.verdict, Verdict::Consistent);
    let sub = bil::prove_subsumption_source(&src, "Pump", "Valve", Prover::Auto).unwrap();
    assert!(!matches!(sub, SubsumptionResult::NotSubsumed { .. }), "{sub:?}");
}

#[test]
fn axiom_free_consistency_is_native() {
    let (res, smt2) = bil::solve_ontology_source(&with(""), Prover::Auto).unwrap();
    assert_eq!((res.prover.as_str(), res.verdict), ("dag", Verdict::Consistent));
    assert!(smt2.contains("subClassOf"));
}
