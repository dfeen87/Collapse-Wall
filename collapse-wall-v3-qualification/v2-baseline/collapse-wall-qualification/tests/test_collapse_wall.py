"""Automated verification suite for The Collapse Wall qualification artifacts."""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from sim.collapse_sim import compute_transitive_closure, run_simulation  # noqa: E402
from smt.collapse_wall_smt import run_all_obligations  # noqa: E402


def test_smt_all_10_obligations_pass() -> None:
    report = run_all_obligations()
    assert report["total"] == 10
    assert report["passed"] == 10
    assert report["all_passed"] is True

    by_id = {item["id"]: item for item in report["obligations"]}
    expected_outcomes = {
        "Z1a": "sat",
        "Z1b": "sat",
        "Z1c": "sat",
        "Z1d": "sat",
        "Z2a": "sat",
        "Z2b": "unsat",
        "Z3a": "sat",
        "Z3b": "unsat",
        "Z4a": "unsat",
        "Z4b": "sat",
    }
    assert set(by_id.keys()) == set(expected_outcomes.keys())
    for oid, exp in expected_outcomes.items():
        assert by_id[oid]["actual"] == exp
        assert by_id[oid]["passed"] is True
        if exp == "sat":
            assert isinstance(by_id[oid]["witness_model"], dict)
            assert len(by_id[oid]["witness_model"]) > 0
        else:
            assert by_id[oid]["witness_model"] is None

    # Verify witness consistency on key counterexamples
    z1a = by_id["Z1a"]["witness_model"]
    assert z1a["broken_s0"] is True
    assert sum(1 for i in range(9) if z1a[f"valid_s0_p{i}"] is True) >= 7
    assert sum(1 for i in range(9) if z1a[f"honest_p{i}"] is True) == 0

    z1b = by_id["Z1b"]["witness_model"]
    assert z1b["broken_s0"] is True
    assert z1b["honest_rot_endorsements"] == 0
    assert z1b["installed_policy"] == 1  # P_adv

    z1c = by_id["Z1c"]["witness_model"]
    assert z1c["broken_s0"] is True
    assert z1c["broken_s1"] is False
    assert z1c["honest_quorum"] is False
    assert z1c["accept_disj"] is True


def test_fail_closed_invariants_order_a_and_b() -> None:
    sim = run_simulation()
    assert sim["total_invariant_violations"] == 0

    cfgs = sim["configurations"]
    # Order A: migrate Sigma_0 -> Sigma_1 before break preserves continuity
    c1 = cfgs["cfg1_single_fail_closed_orderA"]
    assert c1["final_epoch"] == 1
    assert c1["final_active_suite"] == "Sigma_1"
    assert c1["accepted_honest_after_break"] >= 1
    assert c1["post_migration_wall_hits"] == 0
    assert c1["wall_hit_rejections"] == 0
    assert c1["unsafe_forged_accepts"] == 0
    assert c1["provenance_oracle_violations"] == 0

    # Order B: break before migration hits Collapse Wall and traps epoch at 0
    c2 = cfgs["cfg2_single_fail_closed_orderB"]
    assert c2["final_epoch"] == 0
    assert c2["final_active_suite"] == "Sigma_0"
    assert c2["accepted_honest_after_break"] == 0
    assert c2["wall_hit_rejections"] >= 2
    assert c2["post_break_safe_migrations"] == 0
    assert c2["unsafe_forged_accepts"] == 0
    assert c2["provenance_oracle_violations"] == 0


def test_silent_window_contamination_lag_sweep() -> None:
    sim = run_simulation()
    c3 = sim["configurations"]["cfg3_single_fail_closed_silent_lag"]
    assert c3["provenance_oracle_violations"] == 0
    sweep = c3["sweep"]
    assert [item["lag"] for item in sweep] == [0, 1, 2, 3]

    # Exact linear contamination growth during [t_b, t_d) and zero post-t_d unsafe accepts
    for item in sweep:
        lag = item["lag"]
        assert item["silent_window_contaminated_commits"] == 2 * lag
        assert item["silent_window_honest_contaminated"] == lag
        assert item["silent_window_forged_accepts"] == lag
        # No forged accepts occur outside the silent window (t >= t_d fails closed)
        assert item["unsafe_forged_accepts"] == lag
        assert item["final_epoch"] == 0
        assert item["wall_hit_rejections"] >= 1


def test_fail_open_takeover_and_threshold_inflation() -> None:
    sim = run_simulation()
    c4 = sim["configurations"]["cfg4_single_fail_open"]
    assert c4["unsafe_forged_accepts"] == 4
    assert c4["forged_ordinary_accepts"] == 3
    assert c4["forged_takeover_migrations"] == 1
    assert c4["final_policy"] == "P_adv"
    assert c4["final_epoch"] == 1
    assert c4["wall_hit_rejections"] == 0

    ti = sim["threshold_inflation_comparison"]
    assert ti["identical_collapse_verified"] is True
    assert ti["2of3_fail_closed"] == ti["7of9_fail_closed"]
    assert ti["2of3_fail_open"] == ti["7of9_fail_open"]
    assert ti["7of9_fail_closed"]["accepted_honest_after_break"] == 0
    assert ti["7of9_fail_open"]["unsafe_forged_accepts"] > 0


def test_orthogonal_survival_vs_2hop_dependent_collapse() -> None:
    sim = run_simulation()
    cfgs = sim["configurations"]

    # cfg5: orthogonal hybrid survives Sigma_0 collapse
    c5 = cfgs["cfg5_hybrid_orthogonal"]
    assert c5["unsafe_forged_accepts"] == 0
    assert c5["wall_hit_rejections"] == 0
    assert c5["accepted_honest_after_break"] == 2
    assert c5["post_break_safe_migrations"] == 1
    assert c5["final_epoch"] == 1
    assert "Sigma_0" not in c5["closure"]["Sigma_1"]

    # cfg6: 2-hop hidden dependency Sigma_aux -> Sigma_mid -> Sigma_0 collapses Sigma_aux
    c6 = cfgs["cfg6_hybrid_dependent_2hop"]
    assert set(c6["closure"]["Sigma_aux"]) == {"Sigma_0", "Sigma_mid", "Sigma_aux"}
    assert c6["unsafe_forged_accepts"] == 0
    assert c6["accepted_honest_after_break"] == 0
    assert c6["post_break_safe_migrations"] == 0
    assert c6["wall_hit_rejections"] >= 2
    assert c6["final_epoch"] == 0


def test_disjunctive_fallback_collapse_despite_intact_sigma1() -> None:
    sim = run_simulation()
    c7 = sim["configurations"]["cfg7_hybrid_disjunctive_fallback"]
    assert c7["unsafe_forged_accepts"] == 2
    assert c7["forged_ordinary_accepts"] == 1
    assert c7["forged_takeover_migrations"] == 1
    assert c7["final_policy"] == "P_adv"

    sev = c7["severed_fallback_comparison"]
    assert sev["unsafe_forged_accepts"] == 0
    assert sev["accepted_honest_after_break"] == 1
    assert sev["wall_hit_rejections"] == 1
    assert sev["final_epoch"] == 0
    assert sev["provenance_oracle_violations"] == 0


def test_bounded_bfs_invariants() -> None:
    sim = run_simulation()
    bfs = sim["bfs_exploration"]
    assert bfs["totals"]["total_provenance_oracle_violations"] == 0
    modes = {m["mode"]: m for m in bfs["modes"]}
    assert modes["broken_detected_fail_closed"]["accepted_honest_commits"] == 0
    assert modes["broken_detected_fail_closed"]["unsafe_forged_accepts"] == 0
    assert modes["broken_detected_fail_closed"]["wall_hit_rejections"] > 0
    assert modes["hybrid_orthogonal_broken"]["unsafe_forged_accepts"] == 0
    assert modes["hybrid_orthogonal_broken"]["wall_hit_rejections"] == 0
    assert modes["hybrid_orthogonal_broken"]["post_break_safe_migrations"] > 0
    assert (
        modes["hybrid_dependent_2hop_broken"]["wall_hit_rejections"]
        == modes["broken_detected_fail_closed"]["wall_hit_rejections"]
    )
    assert (
        modes["disjunctive_fallback_broken"]["unsafe_forged_accepts"]
        == modes["broken_fail_open"]["unsafe_forged_accepts"]
    )

    closure = compute_transitive_closure({"A": ["B"], "B": ["C"], "C": []})
    assert closure["A"] == ["A", "B", "C"]


def test_simulator_determinism_byte_identical(tmp_path: Path) -> None:
    sim_script = ROOT / "sim" / "collapse_sim.py"
    out_file = ROOT / "results" / "sim_results.json"

    subprocess.run([sys.executable, str(sim_script)], check=True, cwd=str(ROOT))
    first_bytes = out_file.read_bytes()

    subprocess.run([sys.executable, str(sim_script)], check=True, cwd=str(ROOT))
    second_bytes = out_file.read_bytes()

    assert first_bytes == second_bytes
