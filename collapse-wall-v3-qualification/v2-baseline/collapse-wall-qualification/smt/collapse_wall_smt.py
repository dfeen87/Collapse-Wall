"""Z3/SMT Bounded Obligation Suite for "The Collapse Wall".

Implements 10 symbolic bounded SMT obligations (Z1a-Z1d, Z2a-Z2b, Z3a-Z3b, Z4a-Z4b)
using z3-solver and writes structured results (including concrete SAT witness models
and solver runtimes) to results/smt_results.json.
"""

from __future__ import annotations

import json
import time
from pathlib import Path
from typing import Any, Callable, Dict, List, Tuple

import z3


def _extract_model_dict(model: z3.ModelRef) -> Dict[str, Any]:
    """Convert a Z3 model into deterministic JSON-serializable entries."""
    out: Dict[str, Any] = {}
    decls = sorted(model.decls(), key=lambda d: d.name())
    for d in decls:
        val = model[d]
        if isinstance(val, z3.FuncInterp):
            entries = []
            for i in range(val.num_entries()):
                e = val.entry(i)
                args = [str(e.arg_value(j)) for j in range(e.num_args())]
                entries.append(f"({', '.join(args)}) -> {e.value()}")
            entries.append(f"else -> {val.else_value()}")
            out[d.name()] = "; ".join(entries)
        else:
            s = str(val)
            if s == "True":
                out[d.name()] = True
            elif s == "False":
                out[d.name()] = False
            else:
                try:
                    out[d.name()] = int(s)
                except ValueError:
                    out[d.name()] = s
    return out


def _solve_obligation(
    oid: str,
    title: str,
    expected: str,
    description: str,
    build_fn: Callable[[z3.Solver], None],
) -> Dict[str, Any]:
    solver = z3.Solver()
    build_fn(solver)
    t0 = time.perf_counter()
    status = solver.check()
    elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 4)
    actual = str(status)
    passed = actual == expected
    witness: Dict[str, Any] | None = None
    if status == z3.sat:
        witness = _extract_model_dict(solver.model())
    return {
        "id": oid,
        "title": title,
        "expected": expected,
        "actual": actual,
        "passed": passed,
        "runtime_ms": elapsed_ms,
        "description": description,
        "witness_model": witness,
    }


def _build_z1a(s: z3.Solver) -> None:
    """Z1a (SAT): Threshold-inflation fallacy (7-of-9 satisfied by valid_s0 with 0 honest)."""
    broken_s0 = z3.Bool("broken_s0")
    q_baseline = z3.Int("q_baseline")
    q_elevated = z3.Int("q_elevated")
    honest = [z3.Bool(f"honest_p{i}") for i in range(9)]
    valid_s0 = [z3.Bool(f"valid_s0_p{i}") for i in range(9)]

    s.add(q_baseline == 2, q_elevated == 7, q_elevated >= q_baseline)
    for i in range(9):
        # Soundness only binds in the intact regime (¬broken_s0).
        s.add(z3.Implies(z3.Not(broken_s0), z3.Implies(valid_s0[i], honest[i])))

    valid_count = z3.Sum([z3.If(valid_s0[i], 1, 0) for i in range(9)])
    honest_count = z3.Sum([z3.If(honest[i], 1, 0) for i in range(9)])

    s.add(broken_s0 == True)
    s.add(valid_count >= q_elevated)
    s.add(honest_count == 0)


def _build_z1b(s: z3.Solver) -> None:
    """Z1b (SAT): In-band key-rotation illusion (fail-open installs P_adv under broken_s0)."""
    P_HON, P_ADV = 0, 1
    broken_s0 = z3.Bool("broken_s0")
    initial_policy = z3.Int("initial_policy")
    candidate_policy = z3.Int("candidate_policy")
    installed_policy = z3.Int("installed_policy")
    quorum_ren = z3.Int("quorum_ren")
    honest_rot_endorsements = z3.Int("honest_rot_endorsements")
    valid_rot_s0 = z3.Bool("valid_rot_s0")
    fail_open_accept = z3.Bool("fail_open_accept")

    s.add(initial_policy == P_HON, quorum_ren == 2)
    s.add(z3.Or(candidate_policy == P_HON, candidate_policy == P_ADV))
    s.add(
        z3.Implies(
            z3.Not(broken_s0),
            z3.Implies(valid_rot_s0, honest_rot_endorsements >= quorum_ren),
        )
    )
    s.add(fail_open_accept == valid_rot_s0)
    s.add(installed_policy == z3.If(fail_open_accept, candidate_policy, initial_policy))

    s.add(broken_s0 == True)
    s.add(candidate_policy == P_ADV)
    s.add(valid_rot_s0 == True)
    s.add(honest_rot_endorsements == 0)
    s.add(installed_policy == P_ADV)


def _build_z1c(s: z3.Solver) -> None:
    """Z1c (SAT): Fallback-path collapse ((Sigma_0 && Sigma_1) || fallback(Sigma_0)) despite intact Sigma_1."""
    broken_s0 = z3.Bool("broken_s0")
    broken_s1 = z3.Bool("broken_s1")
    valid_s0 = z3.Bool("valid_s0")
    valid_s1 = z3.Bool("valid_s1")
    honest_quorum = z3.Bool("honest_quorum")

    s.add(z3.Implies(z3.Not(broken_s0), z3.Implies(valid_s0, honest_quorum)))
    s.add(z3.Implies(z3.Not(broken_s1), z3.Implies(valid_s1, honest_quorum)))

    accept_hyb = z3.Bool("accept_hyb")
    accept_fb = z3.Bool("accept_fb")
    accept_disj = z3.Bool("accept_disj")
    s.add(accept_hyb == z3.And(valid_s0, valid_s1))
    s.add(accept_fb == valid_s0)
    s.add(accept_disj == z3.Or(accept_hyb, accept_fb))

    s.add(broken_s0 == True)
    s.add(broken_s1 == False)
    s.add(honest_quorum == False)
    s.add(accept_disj == True)


def _build_z1d(s: z3.Solver) -> None:
    """Z1d (SAT): Re-wrapped audit fallacy in [t_b, t_d)."""
    t_b, t_commit, t_d = z3.Ints("t_b t_commit t_d")
    broken_at_commit = z3.Bool("broken_at_commit")
    honest_hon = z3.Bool("honest_hon")
    honest_adv = z3.Bool("honest_adv")
    valid_s0_hon = z3.Bool("valid_s0_hon")
    valid_s0_adv = z3.Bool("valid_s0_adv")
    obs_s0_hon = z3.Int("obs_s0_hon")
    obs_s0_adv = z3.Int("obs_s0_adv")
    rewrap = z3.Function("rewrap", z3.IntSort(), z3.IntSort())
    audit = z3.Function("audit", z3.IntSort(), z3.BoolSort())

    s.add(0 <= t_b, t_b <= t_commit, t_commit < t_d)
    s.add(broken_at_commit == (t_commit >= t_b))
    s.add(honest_hon == True, honest_adv == False)
    s.add(valid_s0_hon == True, valid_s0_adv == True)
    s.add(
        z3.Implies(
            z3.And(broken_at_commit, valid_s0_hon, valid_s0_adv),
            obs_s0_hon == obs_s0_adv,
        )
    )
    s.add(audit(rewrap(obs_s0_hon)) == True)
    s.add(audit(rewrap(obs_s0_hon)) == audit(rewrap(obs_s0_adv)))


def _build_z2a(s: z3.Solver) -> None:
    """Z2a (SAT): Timing cliff Order A (t_mig < t_b(Sigma_0) < t_exec) preserves provenance & liveness."""
    t_mig, t_b_s0, t_exec = z3.Ints("t_mig t_b_s0 t_exec")
    broken_s0_at_mig = z3.Bool("broken_s0_at_mig")
    broken_s1_at_exec = z3.Bool("broken_s1_at_exec")
    honest_mig = z3.Bool("honest_mig")
    forged_mig = z3.Bool("forged_mig")
    valid_s0_mig_hon = z3.Bool("valid_s0_mig_hon")
    valid_s0_mig_forged = z3.Bool("valid_s0_mig_forged")
    honest_exec = z3.Bool("honest_exec")
    forged_exec = z3.Bool("forged_exec")
    valid_s1_exec_hon = z3.Bool("valid_s1_exec_hon")
    valid_s1_exec_forged = z3.Bool("valid_s1_exec_forged")
    epoch_after_mig = z3.Int("epoch_after_mig")

    s.add(0 <= t_mig, t_mig < t_b_s0, t_b_s0 < t_exec)
    s.add(broken_s0_at_mig == (t_mig >= t_b_s0))
    s.add(broken_s1_at_exec == False)

    s.add(honest_mig == True, forged_mig == False)
    s.add(honest_exec == True, forged_exec == False)

    s.add(z3.Implies(z3.Not(broken_s0_at_mig), z3.Implies(valid_s0_mig_forged, forged_mig)))
    s.add(z3.Implies(z3.Not(broken_s1_at_exec), z3.Implies(valid_s1_exec_forged, forged_exec)))

    mig_accepts_hon = valid_s0_mig_hon
    mig_accepts_forged = valid_s0_mig_forged
    exec_accepts_hon = z3.And(epoch_after_mig == 1, valid_s1_exec_hon)
    exec_accepts_forged = z3.And(epoch_after_mig == 1, valid_s1_exec_forged)

    s.add(epoch_after_mig == z3.If(mig_accepts_hon, 1, 0))
    s.add(mig_accepts_hon == True)
    s.add(mig_accepts_forged == False)
    s.add(exec_accepts_hon == True)
    s.add(exec_accepts_forged == False)


def _build_z2b(s: z3.Solver) -> None:
    """Z2b (UNSAT): Timing cliff Order B (t_b(Sigma_0) <= t_mig) cannot satisfy both honest accept and forged reject."""
    t_b_s0, t_mig = z3.Ints("t_b_s0 t_mig")
    broken_s0 = z3.Bool("broken_s0")
    obs_hon = z3.Int("obs_hon")
    obs_adv = z3.Int("obs_adv")
    E = z3.Function("E_mig", z3.IntSort(), z3.BoolSort())

    s.add(0 <= t_b_s0, t_b_s0 <= t_mig)
    s.add(broken_s0 == (t_mig >= t_b_s0))
    s.add(z3.Implies(broken_s0, obs_hon == obs_adv))
    s.add(E(obs_hon) == True)
    s.add(E(obs_adv) == False)


def _add_3suite_dep_graph(
    s: z3.Solver,
) -> Tuple[List[List[z3.BoolRef]], List[List[z3.BoolRef]], List[z3.BoolRef]]:
    """Construct 3-suite dependency graph {0: Sigma_0, 1: Sigma_mid, 2: Sigma_aux} with cl(.) and break propagation."""
    direct = [[z3.Bool(f"direct_{i}_{j}") for j in range(3)] for i in range(3)]
    cl = [[z3.Bool(f"cl_{i}_{j}") for j in range(3)] for i in range(3)]
    broken = [z3.Bool(f"broken_{i}") for i in range(3)]

    for i in range(3):
        for j in range(3):
            two_hop = z3.Or([z3.And(direct[i][k], direct[k][j]) for k in range(3)])
            s.add(cl[i][j] == z3.Or(i == j, direct[i][j], two_hop))

    for i in range(3):
        for j in range(3):
            for k in range(3):
                s.add(z3.Implies(z3.And(cl[i][k], cl[k][j]), cl[i][j]))

    for i in range(3):
        for j in range(3):
            s.add(z3.Implies(z3.And(cl[i][j], broken[j]), broken[i]))

    return direct, cl, broken


def _build_z3a(s: z3.Solver) -> None:
    """Z3a (SAT): Orthogonal anchor survival (3-suite graph, Sigma_0 not in cl(Sigma_aux), intact Sigma_aux)."""
    direct, cl, broken = _add_3suite_dep_graph(s)
    valid_s0_hon = z3.Bool("valid_s0_hon")
    valid_saux_hon = z3.Bool("valid_saux_hon")
    valid_s0_adv = z3.Bool("valid_s0_adv")
    valid_saux_adv = z3.Bool("valid_saux_adv")
    honest_mig_hon = z3.Bool("honest_mig_hon")
    honest_mig_adv = z3.Bool("honest_mig_adv")

    s.add(broken[0] == True)
    s.add(z3.Not(cl[2][0]))
    s.add(broken[2] == False)
    s.add(honest_mig_hon == True, honest_mig_adv == False)

    # Intact Sigma_aux preserves provenance soundness.
    s.add(z3.Implies(z3.Not(broken[2]), z3.Implies(valid_saux_adv, honest_mig_adv)))
    # Adversary can forge Sigma_0 even on forged request.
    s.add(valid_s0_adv == True)

    accept_hon = z3.And(valid_s0_hon, valid_saux_hon)
    accept_adv = z3.And(valid_s0_adv, valid_saux_adv)
    s.add(accept_hon == True)
    s.add(accept_adv == False)


def _build_z3b(s: z3.Solver) -> None:
    """Z3b (UNSAT): Dependent anchor collapse (2-hop Sigma_aux -> Sigma_mid -> Sigma_0 makes safe recovery impossible)."""
    direct, _cl, broken = _add_3suite_dep_graph(s)
    obs_comb_hon = z3.Int("obs_comb_hon")
    obs_comb_adv = z3.Int("obs_comb_adv")
    E_rec = z3.Function("E_rec", z3.IntSort(), z3.BoolSort())

    # 2-hop hidden dependency: Sigma_aux (2) -> Sigma_mid (1) -> Sigma_0 (0)
    s.add(direct[2][1] == True)
    s.add(direct[1][0] == True)
    s.add(broken[0] == True)

    # Once both Sigma_0 and Sigma_aux are broken, combined observation collapses.
    s.add(z3.Implies(z3.And(broken[0], broken[2]), obs_comb_hon == obs_comb_adv))
    s.add(E_rec(obs_comb_hon) == True)
    s.add(E_rec(obs_comb_adv) == False)


def _build_z4a(s: z3.Solver) -> None:
    """Z4a (UNSAT): Silent-window audit separation fails using only Sigma_0 artifacts and post-t_d re-wrapping."""
    t_b, t_commit, t_d = z3.Ints("t_b t_commit t_d")
    broken_s0 = z3.Bool("broken_s0")
    obs_s0_hon = z3.Int("obs_s0_hon")
    obs_s0_adv = z3.Int("obs_s0_adv")
    rewrap = z3.Function("rewrap_z4a", z3.IntSort(), z3.IntSort())
    audit = z3.Function("audit_z4a", z3.IntSort(), z3.BoolSort())

    s.add(0 <= t_b, t_b <= t_commit, t_commit < t_d)
    s.add(broken_s0 == (t_commit >= t_b))
    s.add(z3.Implies(broken_s0, obs_s0_hon == obs_s0_adv))

    # Separation fails: cannot accept honest commit while rejecting forged commit.
    s.add(audit(rewrap(obs_s0_hon)) == True)
    s.add(audit(rewrap(obs_s0_adv)) == False)


def _build_z4b(s: z3.Solver) -> None:
    """Z4b (SAT): Silent-window audit separation succeeds with unbroken contemporaneous orthogonal witness across [t_b, t_d)."""
    t_b, t_commit, t_d = z3.Ints("t_b t_commit t_d")
    broken_s0 = z3.Bool("broken_s0")
    broken_wit = z3.Bool("broken_wit")
    obs_s0_hon = z3.Int("obs_s0_hon")
    obs_s0_adv = z3.Int("obs_s0_adv")
    honest_hon = z3.Bool("honest_hon")
    honest_adv = z3.Bool("honest_adv")
    wit_hon = z3.Bool("wit_hon")
    wit_adv = z3.Bool("wit_adv")
    audit_joint = z3.Function("audit_joint", z3.IntSort(), z3.BoolSort(), z3.BoolSort())

    s.add(0 <= t_b, t_b <= t_commit, t_commit < t_d)
    s.add(broken_s0 == (t_commit >= t_b))
    s.add(broken_wit == False)
    s.add(obs_s0_hon == obs_s0_adv)
    s.add(honest_hon == True, honest_adv == False)

    # Orthogonal witness recorded contemporaneously across [t_b, t_d) remains sound & complete.
    s.add(
        z3.Implies(
            z3.Not(broken_wit),
            z3.And(
                z3.Implies(honest_hon, wit_hon),
                z3.Implies(wit_adv, honest_adv),
            ),
        )
    )
    s.add(audit_joint(obs_s0_hon, wit_hon) == True)
    s.add(audit_joint(obs_s0_adv, wit_adv) == False)


OBLIGATIONS: List[Tuple[str, str, str, str, Callable[[z3.Solver], None]]] = [
    (
        "Z1a",
        "Threshold-inflation fallacy",
        "sat",
        "7-of-9 quorum satisfied by valid_s0 with 0 honest endorsements under broken_s0.",
        _build_z1a,
    ),
    (
        "Z1b",
        "In-band key-rotation illusion",
        "sat",
        "Fail-open executor installs attacker policy P_adv under broken_s0 with 0 honest endorsements.",
        _build_z1b,
    ),
    (
        "Z1c",
        "Fallback-path collapse",
        "sat",
        "Disjunctive rule (Sigma_0 && Sigma_1) || fallback(Sigma_0) accepts forged request even while Sigma_1 is intact.",
        _build_z1c,
    ),
    (
        "Z1d",
        "Re-wrapped audit fallacy",
        "sat",
        "Post-t_d re-wrapping yields identical audit verdict for honest and forged commits in [t_b, t_d).",
        _build_z1d,
    ),
    (
        "Z2a",
        "Timing cliff Order A",
        "sat",
        "t_mig < t_b(Sigma_0) < t_exec satisfies both genuine provenance and honest liveness.",
        _build_z2a,
    ),
    (
        "Z2b",
        "Timing cliff Order B",
        "unsat",
        "t_b(Sigma_0) <= t_mig under single-suite Sigma_0 cannot satisfy both honest migration acceptance and forged rejection.",
        _build_z2b,
    ),
    (
        "Z3a",
        "Orthogonal anchor survival",
        "sat",
        "3-suite transitive dependency graph with Sigma_0 not in cl(Sigma_aux) and intact Sigma_aux allows safe post-break recovery.",
        _build_z3a,
    ),
    (
        "Z3b",
        "Dependent anchor collapse",
        "unsat",
        "2-hop hidden dependency Sigma_aux -> Sigma_mid -> Sigma_0 (Sigma_0 in cl(Sigma_aux)) makes safe post-break recovery impossible.",
        _build_z3b,
    ),
    (
        "Z4a",
        "Silent-window re-wrap separation fails",
        "unsat",
        "Silent-window audit separation fails using only Sigma_0 artifacts and post-t_d re-wrapping.",
        _build_z4a,
    ),
    (
        "Z4b",
        "Silent-window orthogonal witness separation succeeds",
        "sat",
        "Silent-window audit separation succeeds when an unbroken contemporaneous orthogonal witness covers [t_b, t_d).",
        _build_z4b,
    ),
]


def run_all_obligations() -> Dict[str, Any]:
    results = [_solve_obligation(*spec) for spec in OBLIGATIONS]
    passed_count = sum(1 for r in results if r["passed"])
    return {
        "z3_version": z3.get_version_string(),
        "total": len(results),
        "passed": passed_count,
        "all_passed": passed_count == len(results),
        "obligations": results,
    }


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    out_dir = root / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    report = run_all_obligations()
    out_path = out_dir / "smt_results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    for r in report["obligations"]:
        print(f"[{r['id']}] {r['title']}: expected={r['expected']} actual={r['actual']} ({r['runtime_ms']} ms) -> {'PASS' if r['passed'] else 'FAIL'}")
    if not report["all_passed"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
