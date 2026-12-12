//! `bil emit-verus` output must compile and verify under Verus
//! (see docs/superpowers/specs/2026-10-25-system-to-verus-refinement-design.md).
//! Skips when no Verus binary is found: `$VERUS`, then `verus` on `PATH`.

use std::path::{Path, PathBuf};
use std::process::Command;

const BIL: &str = env!("CARGO_BIN_EXE_bil");

/// Domain examples whose emission is known not to verify yet, each with the reason.
/// This list only shrinks.
const ALLOWLIST: &[(&str, &str)] = &[];

fn verus_bin() -> Option<PathBuf> {
    let candidate = std::env::var_os("VERUS")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("verus"));
    let ok = Command::new(&candidate)
        .arg("--version")
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false);
    ok.then_some(candidate)
}

/// Emits `bil_file` and runs Verus on it. `Ok(n)` is the verified count with 0 errors.
fn emit_and_verify(verus: &Path, bil_file: &Path) -> Result<u32, String> {
    let emitted = Command::new(BIL)
        .arg("emit-verus")
        .arg(bil_file)
        .output()
        .expect("spawn bil");
    if !emitted.status.success() {
        return Err(format!(
            "emit-verus failed: {}",
            String::from_utf8_lossy(&emitted.stderr)
        ));
    }
    let dir = std::env::temp_dir().join("bil_verus_emit");
    std::fs::create_dir_all(&dir).unwrap();
    let stem = bil_file.file_stem().unwrap().to_string_lossy();
    let rs = dir.join(format!("{stem}.rs"));
    std::fs::write(&rs, &emitted.stdout).unwrap();

    let out = Command::new(verus)
        .arg(&rs)
        .arg("--crate-type=lib")
        .output()
        .expect("spawn verus");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let summary = text
        .lines()
        .find_map(|l| l.strip_prefix("verification results:: "));
    match summary {
        Some(s) if s.ends_with("0 errors") => {
            Ok(s.split_whitespace().next().unwrap().parse().unwrap())
        }
        _ => Err(text.lines().take(12).collect::<Vec<_>>().join("\n")),
    }
}

fn domain_examples() -> Vec<PathBuf> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/domains");
    let mut v: Vec<PathBuf> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "bil"))
        .collect();
    v.sort();
    v
}

#[test]
fn domain_examples_emit_verifying_verus() {
    let Some(verus) = verus_bin() else {
        eprintln!("verus: skipped (no Verus binary; set $VERUS)");
        return;
    };
    let mut failures = Vec::new();
    for path in domain_examples() {
        let name = path.file_stem().unwrap().to_string_lossy().to_string();
        if ALLOWLIST.iter().any(|(n, _)| *n == name) {
            continue;
        }
        if let Err(why) = emit_and_verify(&verus, &path) {
            failures.push(format!("--- {name}\n{why}"));
        }
    }
    assert!(
        failures.is_empty(),
        "{} example(s) do not verify:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

#[test]
fn allowlist_entries_name_a_reason_and_a_real_example() {
    let names: Vec<String> = domain_examples()
        .iter()
        .map(|p| p.file_stem().unwrap().to_string_lossy().to_string())
        .collect();
    for (n, reason) in ALLOWLIST {
        assert!(names.contains(&n.to_string()), "unknown example {n}");
        assert!(!reason.is_empty(), "{n} needs a reason");
    }
}

#[test]
fn mutex_protocol_emits_one_verified_step_per_transition() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/mutex_protocol.bil");
    let emitted = Command::new(BIL)
        .arg("emit-verus")
        .arg(&path)
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&emitted.stdout);
    for i in 0..6 {
        assert!(
            text.contains(&format!("pub fn step_{i}(&mut self)")),
            "missing step_{i}"
        );
    }
    assert!(!text.contains("step_6"), "only six transitions");
    let Some(verus) = verus_bin() else {
        eprintln!("verus: skipped (no Verus binary; set $VERUS)");
        return;
    };
    let n = emit_and_verify(&verus, &path).unwrap_or_else(|e| panic!("{e}"));
    assert!(
        n >= 6,
        "expected the six steps among the verified items, got {n}"
    );
}

#[test]
fn timed_system_emits_lowered_invariants_and_next_relation() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/domains/semiconductor_se_spe.bil");
    let emitted = Command::new(BIL)
        .arg("emit-verus")
        .arg(&path)
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&emitted.stdout);
    for needle in [
        "/* Deadline_CutOnDetect */",
        "/* Latch_CutOnDetect */",
        "/* Stall_CutOnDetect */",
        "pub open spec fn next(pre: SpeAnnealState, post: SpeAnnealState) -> bool",
    ] {
        assert!(text.contains(needle), "missing `{needle}`");
    }
    let Some(verus) = verus_bin() else {
        eprintln!("verus: skipped (no Verus binary; set $VERUS)");
        return;
    };
    emit_and_verify(&verus, &path).unwrap_or_else(|e| panic!("{e}"));
}

/// Seeded bugs whose violated property is a safety invariant: Verus must reject the
/// emitted `step_*` (a "postcondition not satisfied" error). Arithmetic-overflow
/// errors do not count; these files carry no range bounds, so they appear regardless.
const SEEDED_SAFETY: &[&str] = &[
    "bms_fault_always_opens",
    "mqtt_unordered_transport",
    "reactor_slow_sis",
    "spe_late_cutoff",
    "spe_overtemp_only_in_soak",
    "spe_slow_thermal_loop",
];

/// Seeded bugs outside the discrete safety refinement, each with the reason.
const SEEDED_OUT_OF_SCOPE: &[(&str, &str)] = &[
    (
        "infusion_alarm_always_cleared",
        "violates an LTL liveness property; step functions only prove safety",
    ),
    (
        "robotics_stop_always_clears",
        "violates an LTL liveness property; step functions only prove safety",
    ),
    (
        "cyber_noncompliant_grant",
        "model-check passes; the bug is in a runtime axiom, not the transition system",
    ),
    (
        "reactor_trip_shared_input",
        "model-check passes; the bug is in a runtime axiom, not the transition system",
    ),
    (
        "tls_early_finished",
        "model-check passes; the bug is in a runtime axiom, not the transition system",
    ),
];

fn seeded_bug_files() -> Vec<PathBuf> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/domains/seeded_bugs");
    let mut v: Vec<PathBuf> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "bil"))
        .collect();
    v.sort();
    v
}

#[test]
fn every_seeded_bug_is_classified() {
    let names: Vec<String> = seeded_bug_files()
        .iter()
        .map(|p| p.file_stem().unwrap().to_string_lossy().to_string())
        .collect();
    for n in &names {
        let in_scope = SEEDED_SAFETY.contains(&n.as_str());
        let out = SEEDED_OUT_OF_SCOPE.iter().any(|(o, _)| o == n);
        assert!(
            in_scope ^ out,
            "{n} must be in exactly one of SEEDED_SAFETY / SEEDED_OUT_OF_SCOPE"
        );
    }
    for n in SEEDED_SAFETY
        .iter()
        .copied()
        .chain(SEEDED_OUT_OF_SCOPE.iter().map(|(n, _)| *n))
    {
        assert!(names.iter().any(|x| x == n), "unknown seeded bug {n}");
    }
    assert!(SEEDED_OUT_OF_SCOPE.iter().all(|(_, why)| !why.is_empty()));
}

#[test]
fn verus_rejects_seeded_safety_bugs() {
    let Some(verus) = verus_bin() else {
        eprintln!("verus: skipped (no Verus binary; set $VERUS)");
        return;
    };
    let dir = std::env::temp_dir().join("bil_verus_emit_neg");
    std::fs::create_dir_all(&dir).unwrap();
    let mut missed = Vec::new();
    for name in SEEDED_SAFETY {
        let src = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join(format!("examples/domains/seeded_bugs/{name}.bil"));
        let emitted = Command::new(BIL)
            .arg("emit-verus")
            .arg(&src)
            .output()
            .unwrap();
        assert!(emitted.status.success(), "{name}: emit-verus failed");
        let rs = dir.join(format!("{name}.rs"));
        std::fs::write(&rs, &emitted.stdout).unwrap();
        let out = Command::new(&verus)
            .arg(&rs)
            .arg("--crate-type=lib")
            .output()
            .unwrap();
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        if !text.contains("postcondition not satisfied") {
            missed.push(*name);
        }
    }
    assert!(
        missed.is_empty(),
        "Verus did not reject seeded bug(s): {missed:?}"
    );
}

fn run_verus_on_source(
    verus: &Path,
    name: &str,
    bil_src: &str,
) -> Result<(u32, String), (String, String)> {
    let emitted = bil::emit_verus_source(bil_src)
        .unwrap_or_else(|e| panic!("{name}: emit_verus_source failed: {e}"));
    let dir = std::env::temp_dir().join("bil_verus_emit_9_2");
    std::fs::create_dir_all(&dir).unwrap();
    let rs = dir.join(format!("{name}.rs"));
    std::fs::write(&rs, &emitted).unwrap();

    let out = Command::new(verus)
        .arg(&rs)
        .arg("--crate-type=lib")
        .output()
        .expect("spawn verus");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let summary = text
        .lines()
        .find_map(|l| l.strip_prefix("verification results:: "));
    match summary {
        Some(s) if s.ends_with("0 errors") && out.status.success() => {
            let n = s.split_whitespace().next().unwrap().parse().unwrap();
            Ok((n, emitted))
        }
        _ => Err((emitted, text)),
    }
}

#[test]
fn record_with_verifies_in_spec_invariant_and_exec() {
    let src = r#"
concept CellPair {
  a: Int,
  b: Int
}

concept Pipe {
  id: String,
  pressure: Int
}

fn bump_cell(c: CellPair) -> CellPair
  requires c.a >= 0 && c.a < 1000
  ensures  result == (c with { a: c.a + 1 })
=
  c with { a: c.a + 1 }

fn swap_cells(c: CellPair) -> CellPair
  ensures result.a == c.b && result.b == c.a
=
  c with { a: c.b, b: c.a }

fn depressurize(p: Pipe) -> Pipe
  requires p.pressure > 10
  ensures  result.pressure == p.pressure - 10 && result.id == p.id
=
  p with { pressure: p.pressure - 10 }

system PairMover {
  state c: CellPair = CellPair { a: 0, b: 10 }

  invariant NonNegAndReset: c.a >= 0 && (c with { a: 0 }).a == 0

  transition
     c.a < 10 -> c := c with { a: c.a + 1 }
}
"#;
    let emitted = bil::emit_verus_source(src).expect("emit_verus_source");
    assert!(
        !emitted.contains(".clone()"),
        "RecordWith must not emit .clone():\n{emitted}"
    );
    assert!(
        emitted.contains("..c"),
        "expected functional/non-cloning update with ..c:\n{emitted}"
    );
    assert!(
        emitted.contains("..p"),
        "expected non-cloning update with ..p:\n{emitted}"
    );
    let Some(verus) = verus_bin() else {
        eprintln!("verus: skipped (no Verus binary; set $VERUS)");
        return;
    };
    let (n, _) = run_verus_on_source(&verus, "record_with", src)
        .unwrap_or_else(|(rs, err)| panic!("Verus failed:\n{err}\n--- emitted ---\n{rs}"));
    assert!(n >= 5, "expected at least 5 verified items, got {n}");
}

#[test]
fn let_in_and_match_verify_in_spec_and_exec() {
    let src = r#"
type Opt = None | Some(Int)

fn unwrap_or_zero(o: Opt) -> Int
  ensures result == match o { None -> 0 Some(v) -> v }
=
  match o {
    None -> 0
    Some(v) -> v
  }

fn int_classify(x: Int) -> Int
  requires x >= 0 && x < 1000
  ensures  result >= 0
=
  let y = x + 1 in
  match y {
    0 -> 10
    1 -> 20
    _ -> y
  }

fn bool_to_int(b: Bool) -> Int
  ensures (b => result == 1) && (!b => result == 0)
=
  match b {
    true -> 1
    false -> 0
  }

fn tag_code(s: String) -> Int
  ensures (s == "ok" => result == 1) && (s != "ok" => result == 0)
=
  match s {
    "ok" -> 1
    _ -> 0
  }
"#;
    let emitted = bil::emit_verus_source(src).expect("emit_verus_source");
    assert!(
        emitted.contains("pub open spec fn spec_unwrap_or_zero"),
        "missing spec twin:\n{emitted}"
    );
    assert!(
        emitted.contains("pub open spec fn spec_int_classify"),
        "missing spec twin:\n{emitted}"
    );
    assert!(
        emitted.contains(".as_str() == \"ok\""),
        "expected string match:\n{emitted}"
    );
    let Some(verus) = verus_bin() else {
        eprintln!("verus: skipped (no Verus binary; set $VERUS)");
        return;
    };
    let (n, _) = run_verus_on_source(&verus, "let_match", src)
        .unwrap_or_else(|(rs, err)| panic!("Verus failed:\n{err}\n--- emitted ---\n{rs}"));
    assert!(n >= 4, "expected at least 4 verified items, got {n}");
}

#[test]
fn do_od_propagates_fn_requires_including_expression_position() {
    let src = r#"
fn count_up(bound: Int) -> Int
  requires bound >= 0 && bound <= 1000
  ensures  result == bound
=
  do i = 0
    invariant 0 <= i && i <= bound
    variant   bound - i
  :
    i < bound -> i := i + 1
  od
  then i

fn nested_count_up(bound: Int) -> Int
  requires bound >= 0 && bound <= 1000
  ensures  result == bound + 1
=
  let base = 0 in
  let total = do i = base
    invariant 0 <= i && i <= bound
    variant   bound - i
  :
    i < bound -> i := i + 1
  od
  then i
  in total + 1
"#;
    let emitted = bil::emit_verus_source(src).expect("emit_verus_source");
    assert!(
        emitted.contains("((bound >= 0) && (bound <= 1000))"),
        "fn requires missing:\n{emitted}"
    );
    let Some(verus) = verus_bin() else {
        eprintln!("verus: skipped (no Verus binary; set $VERUS)");
        return;
    };
    let (n, _) = run_verus_on_source(&verus, "dood_requires", src)
        .unwrap_or_else(|(rs, err)| panic!("Verus failed:\n{err}\n--- emitted ---\n{rs}"));
    assert!(n >= 2, "expected 2 verified functions, got {n}");
}

#[test]
fn lists_verify_and_unsupported_constructs_emit_compile_error() {
    let list_src = r#"
axiom ListContains: 2 in [1, 2]

fn pair_list(a: Int, b: Int) -> List<Int> =
  [a, b]

fn empty_list() -> List<Int> =
  [ ]
"#;
    let list_rs = bil::emit_verus_source(list_src).expect("emit list_src");
    assert!(
        list_rs.contains("(seq![1int, 2int]).contains(2int)"),
        "missing spec seq membership:\n{list_rs}"
    );
    assert!(
        list_rs.contains("vec![a, b]"),
        "missing vec![a, b]:\n{list_rs}"
    );
    assert!(
        list_rs.contains("Vec::new()"),
        "missing Vec::new():\n{list_rs}"
    );

    let bad_src = r#"
fn bad_range(x: Int) -> List<Int> =
  1..x
"#;
    let bad_rs = bil::emit_verus_source(bad_src).expect("emit bad_src");
    assert!(
        bad_rs.contains("compile_error!("),
        "expected compile_error! for unsupported range, got:\n{bad_rs}"
    );
    assert!(
        !bad_rs.contains("(1 == x)"),
        "must not fall back to `==` for unsupported BinOp:\n{bad_rs}"
    );

    let Some(verus) = verus_bin() else {
        eprintln!("verus: skipped (no Verus binary; set $VERUS)");
        return;
    };
    let (n, _) = run_verus_on_source(&verus, "lists_ok", list_src).unwrap_or_else(|(rs, err)| {
        panic!("Verus failed on list_src:\n{err}\n--- emitted ---\n{rs}")
    });
    assert!(n >= 2, "expected 2 verified list fns, got {n}");

    let err = run_verus_on_source(&verus, "unsupported_bad", bad_src)
        .expect_err("Verus must reject compile_error! for unsupported range");
    assert!(
        err.1.contains("bil emit-verus:"),
        "expected bil emit-verus compile_error diagnostic, got:\n{}",
        err.1
    );
}
