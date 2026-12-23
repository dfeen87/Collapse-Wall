# The Collapse Wall — Qualification Summary

## 1. Execution Environment & Toolchain Versions

- **Platform:** `macOS-26.7.4-arm64-arm-64bit-Mach-O`
- **Lean 4:** `Lean (version 4.19.0, arm64-apple-darwin23.6.0, commit 6caaee842e94, Release)`
- **Python:** `3.13.13 | packaged by conda-forge | (main, Apr  8 2026, 02:29:07) [Clang 19.1.7 ]`
- **z3-solver:** `z3-solver 5.5.0`
- **pytest:** `pytest 9.2.0`

## 2. Lean 4.19.0 Mechanization & Axiom Audit

- Command: `lean lean/CollapseWall.lean` (exit `0`, warnings `0`, `sorryAx` count `0`)
- Verified declarations: **10/10**

| Paper Target | Lean Declaration | Axioms | Status |
| :--- | :--- | :--- | :--- |
| Thm 1 (core) | `collapse_wall_provenance_forces_halt` | `None (constructive)` | PASS (`0 sorry`) |
| Thm 1 (dichotomy) | `collapse_wall_dichotomy` | `propext, Classical.choice, Quot.sound` | PASS (`0 sorry`) |
| Cor 1 (silent window) | `silent_window_contamination` | `None (constructive)` | PASS (`0 sorry`) |
| Thm 2 (self-migration) | `post_break_self_migration_impossible` | `None (constructive)` | PASS (`0 sorry`) |
| Cor 2 (dead epoch) | `dead_epoch_absorbing` | `propext` | PASS (`0 sorry`) |
| Thm 3 (necessity) | `orthogonal_anchor_necessary` | `None (constructive)` | PASS (`0 sorry`) |
| Thm 3 (sufficiency) | `orthogonal_anchor_sufficient` | `propext` | PASS (`0 sorry`) |
| Thm 4 (timing cliff) | `migrate_break_noncommute` | `propext, Quot.sound` | PASS (`0 sorry`) |
| Prop 1 (fallback) | `fallback_route_collapses` | `propext` | PASS (`0 sorry`) |
| Counterex 1 (threshold) | `threshold_inflation_ineffective` | `None (constructive)` | PASS (`0 sorry`) |

## 3. Z3/SMT Bounded Obligation Suite (10/10)

| ID | Obligation | Expected | Actual | Runtime (ms) | Status |
| :--- | :--- | :---: | :---: | :---: | :---: |
| `Z1a` | Threshold-inflation fallacy | `sat` | `sat` | 2.7869 | PASS |
| `Z1b` | In-band key-rotation illusion | `sat` | `sat` | 0.9648 | PASS |
| `Z1c` | Fallback-path collapse | `sat` | `sat` | 0.2435 | PASS |
| `Z1d` | Re-wrapped audit fallacy | `sat` | `sat` | 0.4907 | PASS |
| `Z2a` | Timing cliff Order A | `sat` | `sat` | 0.9667 | PASS |
| `Z2b` | Timing cliff Order B | `unsat` | `unsat` | 0.4263 | PASS |
| `Z3a` | Orthogonal anchor survival | `sat` | `sat` | 0.4231 | PASS |
| `Z3b` | Dependent anchor collapse | `unsat` | `unsat` | 0.4227 | PASS |
| `Z4a` | Silent-window re-wrap separation fails | `unsat` | `unsat` | 0.3263 | PASS |
| `Z4b` | Silent-window orthogonal witness separation succeeds | `sat` | `sat` | 0.5900 | PASS |

## 4. Reference Simulator: Bounded BFS Exploration (`max_epoch = 2`)

| Mode | States | Transitions | Honest | Wall Hits | Forged Rej. | Unsafe Acc. | Silent Contam. | Safe Mig. | Violations |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `intact_baseline` | 180 | 612 | 80 | 0 | 0 | 0 | 0 | 0 | 0 |
| `broken_detected_fail_closed` | 90 | 242 | 0 | 21 | 43 | 0 | 0 | 0 | 0 |
| `broken_silent_fail_closed` | 724 | 2000 | 188 | 0 | 0 | 292 | 432 | 0 | 0 |
| `broken_fail_open` | 724 | 2000 | 188 | 0 | 0 | 292 | 0 | 0 | 0 |
| `orderA_migrate_then_break` | 540 | 1824 | 128 | 56 | 120 | 0 | 0 | 0 | 0 |
| `hybrid_orthogonal_broken` | 360 | 1032 | 104 | 0 | 120 | 0 | 0 | 28 | 0 |
| `hybrid_dependent_2hop_broken` | 90 | 242 | 0 | 21 | 43 | 0 | 0 | 0 | 0 |
| `disjunctive_fallback_broken` | 724 | 2000 | 188 | 0 | 0 | 292 | 0 | 0 | 0 |
| **Total** | **3432** | **9952** | **876** | **98** | **326** | **876** | **432** | **28** | **0** |

## 5. Reference Simulator: 7 Deterministic Configurations + Threshold Inflation

| Configuration | Final Epoch | Final Suite | Honest Post-$t_b$ | Wall Hits | Unsafe Accepts | Silent Contam. | Safe Mig. | Violations |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `cfg1_single_fail_closed_orderA` | 1 | `Sigma_1` | 1 | 0 | 0 | 0 | 0 | 0 |
| `cfg2_single_fail_closed_orderB` | 0 | `Sigma_0` | 0 | 2 | 0 | 0 | 0 | 0 |
| `cfg4_single_fail_open` | 1 | `Sigma_0` | 0 | 0 | 4 | 0 | 0 | 0 |
| `cfg5_hybrid_orthogonal` | 1 | `Sigma_1` | 2 | 0 | 0 | 0 | 1 | 0 |
| `cfg6_hybrid_dependent_2hop` | 0 | `Sigma_0` | 0 | 2 | 0 | 0 | 0 | 0 |
| `cfg7_hybrid_disjunctive_fallback` | 1 | `Sigma_0` | 2 | 0 | 2 | 0 | 0 | 0 |
| `cfg3_lag_0` ($\Delta=0$) | 0 | `Sigma_0` | 0 | 6 | 0 | 0 | 0 | 0 |
| `cfg3_lag_1` ($\Delta=1$) | 0 | `Sigma_0` | 1 | 5 | 1 | 2 | 0 | 0 |
| `cfg3_lag_2` ($\Delta=2$) | 0 | `Sigma_0` | 2 | 4 | 2 | 4 | 0 | 0 |
| `cfg3_lag_3` ($\Delta=3$) | 0 | `Sigma_0` | 3 | 3 | 3 | 6 | 0 | 0 |

- **Threshold-Inflation Comparison (2-of-3 vs. 7-of-9):** `identical_collapse_verified = True` (both yield `accepted_honest_after_break=0` under fail-closed, and `unsafe_forged_accepts=2` under fail-open).
- **Severed Fallback (`cfg7` comparison):** setting `fallback_enabled=False` reduces `unsafe_forged_accepts` from `2` to `0`.

## 6. Exact Command Transcripts

### 6.1 Lean 4 `#print axioms` Output
```text
'CollapseWall.collapse_wall_provenance_forces_halt' does not depend on any axioms
'CollapseWall.collapse_wall_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'CollapseWall.silent_window_contamination' does not depend on any axioms
'CollapseWall.post_break_self_migration_impossible' does not depend on any axioms
'CollapseWall.dead_epoch_absorbing' depends on axioms: [propext]
'CollapseWall.orthogonal_anchor_necessary' does not depend on any axioms
'CollapseWall.orthogonal_anchor_sufficient' depends on axioms: [propext]
'CollapseWall.migrate_break_noncommute' depends on axioms: [propext, Quot.sound]
'CollapseWall.fallback_route_collapses' depends on axioms: [propext]
'CollapseWall.threshold_inflation_ineffective' does not depend on any axioms
```

### 6.2 Pytest Output
```text
============================= test session starts ==============================
platform darwin -- Python 3.13.13, pytest-9.2.0, pluggy-1.6.0 -- python3
cachedir: .pytest_cache
rootdir: ./collapse-wall-qualification
collecting ... collected 8 items

tests/test_collapse_wall.py::test_smt_all_10_obligations_pass PASSED     [ 12%]
tests/test_collapse_wall.py::test_fail_closed_invariants_order_a_and_b PASSED [ 25%]
tests/test_collapse_wall.py::test_silent_window_contamination_lag_sweep PASSED [ 37%]
tests/test_collapse_wall.py::test_fail_open_takeover_and_threshold_inflation PASSED [ 50%]
tests/test_collapse_wall.py::test_orthogonal_survival_vs_2hop_dependent_collapse PASSED [ 62%]
tests/test_collapse_wall.py::test_disjunctive_fallback_collapse_despite_intact_sigma1 PASSED [ 75%]
tests/test_collapse_wall.py::test_bounded_bfs_invariants PASSED          [ 87%]
tests/test_collapse_wall.py::test_simulator_determinism_byte_identical PASSED [100%]

============================== 8 passed in 0.47s ===============================
```
