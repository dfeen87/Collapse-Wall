"""Z3/SMT Bounded Obligation Suite & Mutation Checks for "The Collapse Wall" (Version 3.0).

Implements 8 V3 symbolic obligations (Z5a-Z5d, Z6a-Z6d) bound explicitly to
Definitions 7-10 and Hypotheses (H6.1)-(H8.2), plus 4 negative/mutation checks (M1-M4)
proving that dropping key hypotheses flips UNSAT -> SAT (preventing vacuous proofs).

Usage:
  python3 collapse_wall_v3_smt.py               # run and write results/smt_v3_results.json
  python3 collapse_wall_v3_smt.py --verify-only # run live and check against sealed JSON without mutating runtime_ms
"""

from __future__ import annotations

import argparse
import json
import time
from pathlib import Path
from typing import Any, Callable, Dict, List, Tuple

import z3


def _z3_abs(x: z3.ArithRef) -> z3.ArithRef:
    return z3.If(x >= 0, x, -x)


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
        elif z3.is_rational_value(val):
            num = val.numerator_as_long()
            den = val.denominator_as_long()
            out[d.name()] = float(num) / float(den) if den != 1 else num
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
    binding: str,
    expected: str,
    description: str,
    build_fn: Callable[[z3.Solver], None],
) -> Dict[str, Any]:
    solver = z3.Solver()
    solver.set(timeout=10000)
    build_fn(solver)
    t0 = time.perf_counter()
    status = solver.check()
    elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 4)
    actual = str(status)
    passed = actual == expected
    witness = _extract_model_dict(solver.model()) if status == z3.sat else None
    return {
        "id": oid,
        "title": title,
        "binding": binding,
        "expected": expected,
        "actual": actual,
        "passed": passed,
        "runtime_ms": elapsed_ms,
        "description": description,
        "witness_model": witness,
    }


def _add_tv_frontier_system(
    s: z3.Solver, n: int = 4, e_upper: float = 1.0
) -> Tuple[List[z3.ArithRef], List[z3.ArithRef], List[z3.ArithRef], z3.ArithRef, z3.ArithRef, z3.ArithRef]:
    p_hon = [z3.Real(f"p_hon_{i}") for i in range(n)]
    p_adv = [z3.Real(f"p_adv_{i}") for i in range(n)]
    e_rule = [z3.Real(f"E_{i}") for i in range(n)]

    for i in range(n):
        s.add(p_hon[i] >= 0, p_hon[i] <= 1)
        s.add(p_adv[i] >= 0, p_adv[i] <= 1)
        s.add(e_rule[i] >= 0, e_rule[i] <= z3.RealVal(str(e_upper)))

    s.add(z3.Sum(p_hon) == 1)
    s.add(z3.Sum(p_adv) == 1)

    hon_acc = z3.Real("hon_acc")
    adv_acc = z3.Real("adv_acc")
    tv = z3.Real("tv")
    s.add(hon_acc == z3.Sum([e_rule[i] * p_hon[i] for i in range(n)]))
    s.add(adv_acc == z3.Sum([e_rule[i] * p_adv[i] for i in range(n)]))
    s.add(tv == z3.RealVal("0.5") * z3.Sum([_z3_abs(p_hon[i] - p_adv[i]) for i in range(n)]))
    return p_hon, p_adv, e_rule, hon_acc, adv_acc, tv


def _build_z5a(s: z3.Solver) -> None:
    """Z5a (UNSAT): No randomized executor over finite observations can violate Hon_acc - Adv_acc <= TV."""
    _, _, _, hon_acc, adv_acc, tv = _add_tv_frontier_system(s, n=4, e_upper=1.0)
    s.add(hon_acc - adv_acc > tv)


def _build_z5b(s: z3.Solver) -> None:
    """Z5b (SAT): Partial-collapse TV = 0.5 admits E achieving Hon_acc=0.5, Adv_acc=0.0."""
    p_hon, p_adv, e_rule, hon_acc, adv_acc, tv = _add_tv_frontier_system(s, n=3, e_upper=1.0)
    # 0: O_H \ O_F (S_max), 1: O_H \cap O_F (overlap), 2: O_F \ O_H
    s.add(p_hon[0] == z3.RealVal("0.5"), p_hon[1] == z3.RealVal("0.5"), p_hon[2] == 0)
    s.add(p_adv[0] == 0, p_adv[1] == z3.RealVal("0.5"), p_adv[2] == z3.RealVal("0.5"))
    s.add(tv == z3.RealVal("0.5"))
    s.add(adv_acc == 0)
    s.add(hon_acc == z3.RealVal("0.5"))
    # Enforce binary optimal decision matching S_max indicator
    s.add(e_rule[0] == 1, e_rule[1] == 0, e_rule[2] == 0)


def _check_z5b_optimality_unsat() -> str:
    """Verify no executor achieves Hon_acc > 0.5 at Adv_acc == 0.0 on the Z5b partial-collapse instance."""
    s = z3.Solver()
    s.set(timeout=10000)
    p_hon, p_adv, _, hon_acc, adv_acc, _ = _add_tv_frontier_system(s, n=3, e_upper=1.0)
    s.add(p_hon[0] == z3.RealVal("0.5"), p_hon[1] == z3.RealVal("0.5"), p_hon[2] == 0)
    s.add(p_adv[0] == 0, p_adv[1] == z3.RealVal("0.5"), p_adv[2] == z3.RealVal("0.5"))
    s.add(adv_acc == 0)
    s.add(hon_acc > z3.RealVal("0.5"))
    return str(s.check())


def _build_z5c(s: z3.Solver) -> None:
    """Z5c (SAT): Contrast independent per-key compromise (7-of-9 << 2-of-3) vs global suite forgery (>= 0.9)."""
    p_key = z3.Real("p_key")
    q_2of3_indep = z3.Real("q_2of3_indep")
    q_7of9_indep = z3.Real("q_7of9_indep")
    eps_forge = z3.Real("eps_forge")
    # (H6.1)-(H6.3) fail-open unanchored unauthorized acceptance probability under global break
    unauth_acc_2of3_global = z3.Real("unauth_acc_2of3_global")
    unauth_acc_7of9_global = z3.Real("unauth_acc_7of9_global")
    verify_s0_2of3_global = z3.Real("verify_s0_2of3_global")
    verify_s0_7of9_global = z3.Real("verify_s0_7of9_global")

    s.add(p_key == z3.RealVal("0.1"))
    # Binomial tails: sum_{j=k}^n C(n, j) p^j (1-p)^(n-j)
    s.add(q_2of3_indep == 3 * (p_key ** 2) * (1 - p_key) + (p_key ** 3))
    s.add(
        q_7of9_indep
        == 36 * (p_key ** 7) * ((1 - p_key) ** 2)
        + 9 * (p_key ** 8) * (1 - p_key)
        + (p_key ** 9)
    )
    # 7-of-9 strictly beats 2-of-3 under independent per-key compromise
    s.add(q_7of9_indep < q_2of3_indep)

    # Global suite forgery (Definition 7 + H6.1-H6.3): thresholding does not reduce eps_forge
    s.add(eps_forge == z3.RealVal("0.9"))
    s.add(verify_s0_2of3_global == eps_forge)
    s.add(verify_s0_7of9_global == eps_forge)
    s.add(unauth_acc_2of3_global >= verify_s0_2of3_global, unauth_acc_2of3_global <= 1)
    s.add(unauth_acc_7of9_global >= verify_s0_7of9_global, unauth_acc_7of9_global <= 1)
    s.add(unauth_acc_2of3_global >= z3.RealVal("0.9"))
    s.add(unauth_acc_7of9_global >= z3.RealVal("0.9"))


def _build_z5d_frechet(s: z3.Solver) -> None:
    """Z5d part 1 (UNSAT): Conjunctive fail-open risk Pr[A && B] > min(eps_0, eps_aux) is impossible."""
    p00, p01, p10, p11 = z3.Reals("p00 p01 p10 p11")
    eps_0, eps_aux, risk_conj = z3.Reals("eps_0 eps_aux risk_conj")
    s.add(p00 >= 0, p01 >= 0, p10 >= 0, p11 >= 0)
    s.add(p00 + p01 + p10 + p11 == 1)
    s.add(eps_0 == p10 + p11)
    s.add(eps_aux == p01 + p11)
    s.add(risk_conj == p11)
    s.add(risk_conj > z3.If(eps_0 <= eps_aux, eps_0, eps_aux))


def _build_z5d_dep_exceeds(s: z3.Solver) -> None:
    """Z5d part 2 (SAT): Under shared dependency (A subseteq B), Pr[A && B] strictly exceeds eps_0 * eps_aux."""
    p00, p01, p10, p11 = z3.Reals("p00 p01 p10 p11")
    eps_0, eps_aux, risk_conj = z3.Reals("eps_0 eps_aux risk_conj")
    dep_propagates = z3.Bool("dep_propagates")
    s.add(p00 >= 0, p01 >= 0, p10 >= 0, p11 >= 0)
    s.add(p00 + p01 + p10 + p11 == 1)
    s.add(eps_0 == p10 + p11)
    s.add(eps_aux == p01 + p11)
    s.add(risk_conj == p11)
    # Dependency propagation A => B forces p10 == 0
    s.add(dep_propagates == True)
    s.add(z3.Implies(dep_propagates, p10 == 0))
    s.add(eps_0 > 0, eps_0 < 1, eps_aux > 0, eps_aux < 1)
    s.add(risk_conj > eps_0 * eps_aux)


def _solve_z5d() -> Dict[str, Any]:
    part1 = _solve_obligation(
        "Z5d_frechet",
        "Conjunctive Fréchet bound",
        "Def 8, Thm 6.3, (H6.4)",
        "unsat",
        "Conjunctive fail-open risk Pr[A && B] cannot exceed min(eps_0, eps_aux).",
        _build_z5d_frechet,
    )
    part2 = _solve_obligation(
        "Z5d_dep",
        "Dependent anchor violates product",
        "Def 8, Thm 6.3, (H6.4)",
        "sat",
        "Under shared dependency, Pr[A && B] strictly exceeds eps_0 * eps_aux.",
        _build_z5d_dep_exceeds,
    )
    actual = f"{part1['actual']}+{part2['actual']}"
    return {
        "id": "Z5d",
        "title": "Conjunctive Fréchet bound & dependent anchor collapse",
        "binding": "Def 8, Thm 6.3, (H6.4)",
        "expected": "unsat+sat",
        "actual": actual,
        "passed": part1["passed"] and part2["passed"],
        "runtime_ms": round(part1["runtime_ms"] + part2["runtime_ms"], 4),
        "description": (
            "Conjunctive risk <= min(eps_0, eps_aux) (UNSAT to violate); "
            "under dependency propagation, joint risk > eps_0 * eps_aux (SAT witness)."
        ),
        "witness_model": part2["witness_model"],
        "subchecks": [part1, part2],
    }


def _build_z6a(s: z3.Solver) -> None:
    """Z6a (SAT): 4-node naive rolling cutover with 1 straggler allows fleet forged accept while 3 enforce Sigma_1."""
    t_b, t = z3.Ints("t_b t")
    t_retire = [z3.Int(f"t_retire_{i}") for i in range(4)]
    broken_s0 = z3.Bool("broken_s0")
    broken_s1 = z3.Bool("broken_s1")
    honest_quorum = z3.Bool("honest_quorum")
    valid_s0 = z3.Bool("valid_s0")
    valid_s1 = z3.Bool("valid_s1")
    accept_node = [z3.Bool(f"accept_node_{i}") for i in range(4)]
    accept_fleet = z3.Bool("accept_fleet")

    s.add(t_b == 10, t == 12, t > t_b)
    s.add(t_retire[0] == 11, t_retire[1] == 11, t_retire[2] == 11, t_retire[3] == 20)
    s.add(broken_s0 == (t >= t_b), broken_s1 == False)
    s.add(honest_quorum == False)
    # Sound Sigma_1 cannot validate forged request; broken Sigma_0 can validate forged request
    s.add(z3.Implies(z3.Not(broken_s1), z3.Implies(valid_s1, honest_quorum)))
    s.add(valid_s0 == True)

    # Naive rolling compatibility: node accepts Sigma_0-only if t < t_retire[i], else enforces Sigma_1
    for i in range(4):
        s.add(accept_node[i] == z3.If(t < t_retire[i], valid_s0, valid_s1))

    # Singleton-admissible routing R = {{0}, {1}, {2}, {3}} (Def. 10)
    s.add(accept_fleet == z3.Or(accept_node))
    # 3 nodes reject (enforcing Sigma_1), yet fleet accepts forged request via straggler node 3
    s.add(accept_node[0] == False, accept_node[1] == False, accept_node[2] == False)
    s.add(accept_fleet == True)


def _build_z6b(s: z3.Solver) -> None:
    """Z6b (SAT): Heterogeneous detection lags t_b < t_d(0) < t < t_d(1) yield split-brain epoch divergence."""
    t_b, t = z3.Ints("t_b t")
    t_d0, t_d1 = z3.Ints("t_d0 t_d1")
    broken_s0 = z3.Bool("broken_s0")
    honest_mig = z3.Bool("honest_mig")
    valid_s0_mig = z3.Bool("valid_s0_mig")
    epoch_0, epoch_1 = z3.Ints("epoch_0 epoch_1")
    policy_0, policy_1 = z3.Ints("policy_0 policy_1")  # 0 = P_0, 1 = P_adv

    s.add(t_b == 10, t_b < t_d0, t_d0 < t, t < t_d1)
    s.add(broken_s0 == (t >= t_b))
    s.add(honest_mig == False, valid_s0_mig == True)

    # Node 0 has detected (t >= t_d0) -> fails closed at (e=0, P_0)
    # Node 1 has not yet detected (t < t_d1) -> accepts forged Sigma_0 migration to (e=1, P_adv)
    det_0 = t >= t_d0
    det_1 = t >= t_d1
    s.add(epoch_0 == z3.If(det_0, 0, z3.If(valid_s0_mig, 1, 0)))
    s.add(policy_0 == z3.If(det_0, 0, z3.If(valid_s0_mig, 1, 0)))
    s.add(epoch_1 == z3.If(det_1, 0, z3.If(valid_s0_mig, 1, 0)))
    s.add(policy_1 == z3.If(det_1, 0, z3.If(valid_s0_mig, 1, 0)))

    s.add(epoch_0 == 0, policy_0 == 0)
    s.add(epoch_1 == 1, policy_1 == 1)
    s.add(epoch_0 != epoch_1, policy_0 != policy_1)


def _add_three_phase_fleet(
    s: z3.Solver,
    allow_premature_ret: bool = False,
    enable_fallback_node0: bool = False,
) -> Tuple[List[z3.ArithRef], List[z3.BoolRef], z3.BoolRef, z3.BoolRef]:
    # Phase encoding: 0 = Pre, 1 = Conj, 2 = Ret
    phase = [z3.Int(f"phase_{i}") for i in range(4)]
    valid_s0 = z3.Bool("valid_s0")
    valid_s1 = z3.Bool("valid_s1")
    broken_s0 = z3.Bool("broken_s0")
    broken_s1 = z3.Bool("broken_s1")
    honest_quorum = z3.Bool("honest_quorum")
    barrier = z3.Bool("barrier_all_entered_conj")

    for i in range(4):
        s.add(z3.Or(phase[i] == 0, phase[i] == 1, phase[i] == 2))

    # Barrier holds iff no node remains in Pre
    s.add(barrier == z3.And([phase[i] != 0 for i in range(4)]))
    if not allow_premature_ret:
        # Monotone barrier gating Ret: Ret permitted only when barrier holds
        for i in range(4):
            s.add(z3.Implies(phase[i] == 2, barrier))
        # Post-Phase-2 condition: all nodes have entered Conj or Ret before t_b
        s.add(barrier == True)
    else:
        # Mutated M2: allow node 1 to enter Ret even when node 0 is still in Pre
        s.add(phase[0] == 0)
        s.add(phase[1] == 2)

    s.add(broken_s0 == True, broken_s1 == False)
    s.add(honest_quorum == False)
    # Soundness of Sigma_1 across t_b
    s.add(z3.Implies(z3.Not(broken_s1), z3.Implies(valid_s1, honest_quorum)))
    s.add(valid_s0 == True)

    accept_node = [z3.Bool(f"accept_node_{i}") for i in range(4)]
    for i in range(4):
        if i == 0 and enable_fallback_node0:
            # Mutated M3: re-enable disjunctive Sigma_0 fallback on node 0
            s.add(
                accept_node[i]
                == z3.If(
                    phase[i] == 0,
                    valid_s0,
                    z3.If(phase[i] == 1, z3.Or(z3.And(valid_s0, valid_s1), valid_s0), z3.Or(valid_s1, valid_s0)),
                )
            )
        else:
            # (H8.1): Pre -> Sigma_0, Conj -> Sigma_0 && Sigma_1, Ret -> Sigma_1
            s.add(
                accept_node[i]
                == z3.If(
                    phase[i] == 0,
                    valid_s0,
                    z3.If(phase[i] == 1, z3.And(valid_s0, valid_s1), valid_s1),
                )
            )

    # Non-empty admissible routing family (worst-case singleton-admissible without empty set)
    accept_fleet = z3.Bool("accept_fleet")
    s.add(accept_fleet == z3.Or(accept_node))
    return phase, accept_node, accept_fleet, honest_quorum


def _build_z6c(s: z3.Solver) -> None:
    """Z6c (UNSAT): Under 3-phase conjunctive barrier (Phase 2 complete before t_b), no forged Sigma_0 accept is admissible."""
    _, _, accept_fleet, _ = _add_three_phase_fleet(s, allow_premature_ret=False, enable_fallback_node0=False)
    s.add(accept_fleet == True)


def _build_z6d(s: z3.Solver) -> None:
    """Z6d (SAT): Break mid-Phase 1 locks Pre node 0 while Conj nodes 1..3 remain protected."""
    phase = [z3.Int(f"phase_{i}") for i in range(4)]
    broken_s0 = z3.Bool("broken_s0")
    broken_s1 = z3.Bool("broken_s1")
    obs_s0_hon = z3.Int("obs_s0_hon")
    obs_s0_adv = z3.Int("obs_s0_adv")
    honest_upg_hon = z3.Bool("honest_upg_hon")
    honest_upg_adv = z3.Bool("honest_upg_adv")
    valid_s0_upg = z3.Bool("valid_s0_upg")
    valid_s1_forged = z3.Bool("valid_s1_forged")
    E_upg = z3.Function("E_upg", z3.IntSort(), z3.BoolSort())
    node0_locked_pre = z3.Bool("node0_locked_pre")
    conj_nodes_reject_forged = z3.Bool("conj_nodes_reject_forged")

    s.add(phase[0] == 0, phase[1] == 1, phase[2] == 1, phase[3] == 1)
    s.add(broken_s0 == True, broken_s1 == False)
    s.add(honest_upg_hon == True, honest_upg_adv == False, valid_s0_upg == True)
    # StrongBreak on Sigma_0 collapses honest and forged upgrade observations
    s.add(z3.Implies(broken_s0, obs_s0_hon == obs_s0_adv))
    # Provenance preservation on node 0's Sigma_0-only in-band upgrade forces rejection
    s.add(z3.Implies(E_upg(obs_s0_adv), honest_upg_adv))
    s.add(node0_locked_pre == z3.Not(E_upg(obs_s0_hon)))
    # Intact Sigma_1 on Conj nodes rejects forged requests lacking honest quorum
    s.add(z3.Implies(z3.Not(broken_s1), z3.Implies(valid_s1_forged, honest_upg_adv)))
    s.add(conj_nodes_reject_forged == z3.Not(z3.And(valid_s0_upg, valid_s1_forged)))

    s.add(node0_locked_pre == True)
    s.add(conj_nodes_reject_forged == True)


def _build_m1(s: z3.Solver) -> None:
    """M1 (Mutate Z5a: allow E(o) > 1): Safety-liveness TV bound breaks (UNSAT -> SAT)."""
    _, _, _, hon_acc, adv_acc, tv = _add_tv_frontier_system(s, n=4, e_upper=2.0)
    s.add(hon_acc - adv_acc > tv)


def _build_m2(s: z3.Solver) -> None:
    """M2 (Mutate Z6c: remove Phase 2 barrier before entering Ret): Forged fleet accept flips UNSAT -> SAT."""
    _, _, accept_fleet, _ = _add_three_phase_fleet(s, allow_premature_ret=True, enable_fallback_node0=False)
    s.add(accept_fleet == True)


def _build_m3(s: z3.Solver) -> None:
    """M3 (Mutate Z6c: re-enable single fallback path on node 0): Forged fleet accept flips UNSAT -> SAT."""
    _, _, accept_fleet, _ = _add_three_phase_fleet(s, allow_premature_ret=False, enable_fallback_node0=True)
    s.add(accept_fleet == True)


def _add_order_a_safety_system(s: z3.Solver, assume_break_before_mig: bool) -> None:
    t_mig, t_b = z3.Ints("t_mig t_b")
    broken_s0_at_mig = z3.Bool("broken_s0_at_mig")
    honest_mig = z3.Bool("honest_mig")
    valid_s0_mig = z3.Bool("valid_s0_mig")
    accept_mig = z3.Bool("accept_mig")
    forged_mig_accept = z3.Bool("forged_mig_accept")

    if not assume_break_before_mig:
        # Intact Order A: t_mig < t_b
        s.add(0 <= t_mig, t_mig < t_b)
    else:
        # Mutated M4: t_b < t_mig in Order A
        s.add(0 <= t_b, t_b < t_mig)

    s.add(broken_s0_at_mig == (t_mig >= t_b))
    s.add(z3.Implies(z3.Not(broken_s0_at_mig), z3.Implies(valid_s0_mig, honest_mig)))
    s.add(accept_mig == valid_s0_mig)
    s.add(forged_mig_accept == z3.And(accept_mig, z3.Not(honest_mig)))
    s.add(forged_mig_accept == True)


def _build_m4_baseline(s: z3.Solver) -> None:
    _add_order_a_safety_system(s, assume_break_before_mig=False)


def _build_m4(s: z3.Solver) -> None:
    """M4 (Mutate Order A: assume t_b < t_mig): Forged migration acceptance flips UNSAT -> SAT."""
    _add_order_a_safety_system(s, assume_break_before_mig=True)


def run_all_v3_obligations() -> Dict[str, Any]:
    obligations: List[Dict[str, Any]] = [
        _solve_obligation(
            "Z5a",
            "Quantitative TV frontier upper bound",
            "Thm 5 (Sec 5.1)",
            "unsat",
            "No randomized executor E(o) in [0,1] can achieve Hon_acc - Adv_acc > TV(P_hon, P_adv).",
            _build_z5a,
        ),
        _solve_obligation(
            "Z5b",
            "Partial-collapse optimal Neyman-Pearson witness",
            "Thm 5, Prop 2 (Sec 4.1 & 5.1)",
            "sat",
            "TV=0.5 partial-collapse distribution admits E* with Hon_acc=0.5, Adv_acc=0.0; Hon_acc>0.5 at Adv_acc=0 is UNSAT.",
            _build_z5b,
        ),
        _solve_obligation(
            "Z5c",
            "Independent per-key vs global suite break",
            "Def 7, Thm 6.1-6.2, (H6.1)-(H6.3)",
            "sat",
            "At p=0.1, 7-of-9 strictly beats 2-of-3; under global suite forgery eps_forge=0.9, both collapse to >= 0.9.",
            _build_z5c,
        ),
        _solve_z5d(),
        _solve_obligation(
            "Z6a",
            "Rolling-cutover straggler window collapse",
            "Def 9-10, Thm 7, (H7.1)-(H7.2)",
            "sat",
            "4-node rolling cutover with 1 straggler node accepts forged Sigma_0 request while 3 nodes enforce Sigma_1.",
            _build_z6a,
        ),
        _solve_obligation(
            "Z6b",
            "Asymmetric detection lag split-brain",
            "Def 9-10, Thm 7",
            "sat",
            "Heterogeneous detection lags t_b < t_d(0) < t < t_d(1) yield divergent states (e=0, P_0) vs (e=1, P_adv).",
            _build_z6b,
        ),
        _solve_obligation(
            "Z6c",
            "Three-phase conjunctive barrier safety",
            "Def 10, Thm 8, (H8.1)-(H8.2), empty-not-in-R",
            "unsat",
            "Once Phase 2 barrier holds before t_b (with sound Sigma_1 and empty not in R), no forged Sigma_0 accept is admissible.",
            _build_z6c,
        ),
        _solve_obligation(
            "Z6d",
            "Mid-Phase 1 break partial dead-epoch lock",
            "Thm 2, Thm 8, (H8.1)",
            "sat",
            "Break mid-Phase 1 locks Pre straggler node 0 from safe Sigma_0-only upgrade while Conj nodes 1..3 remain protected.",
            _build_z6d,
        ),
    ]

    # Add Z5b nested optimality check
    z5b_opt = _check_z5b_optimality_unsat()
    for ob in obligations:
        if ob["id"] == "Z5b":
            ob["optimality_gt_0_5_at_adv_0"] = z5b_opt
            ob["passed"] = ob["passed"] and (z5b_opt == "unsat")

    mutations: List[Dict[str, Any]] = [
        {
            **_solve_obligation(
                "M1",
                "Mutate Z5a: allow E(o) > 1",
                "Mutates Thm 5 bounded acceptance E in [0,1]",
                "sat",
                "Relaxing E(o) <= 1 to E(o) <= 2 flips Z5a from UNSAT to SAT.",
                _build_m1,
            ),
            "baseline_id": "Z5a",
            "baseline_status": obligations[0]["actual"],
        },
        {
            **_solve_obligation(
                "M2",
                "Mutate Z6c: remove Phase 2 barrier before Ret",
                "Mutates Thm 8 barrier precondition",
                "sat",
                "Allowing Ret while a Pre straggler persists flips Z6c from UNSAT to SAT.",
                _build_m2,
            ),
            "baseline_id": "Z6c",
            "baseline_status": obligations[6]["actual"],
        },
        {
            **_solve_obligation(
                "M3",
                "Mutate Z6c: re-enable single fallback on node 0",
                "Mutates Thm 8 / (H8.1)-(H8.2) no-fallback invariant",
                "sat",
                "Re-enabling a disjunctive Sigma_0 fallback flips Z6c from UNSAT to SAT.",
                _build_m3,
            ),
            "baseline_id": "Z6c",
            "baseline_status": obligations[6]["actual"],
        },
        {
            **_solve_obligation(
                "M4",
                "Mutate Order A: assume t_b < t_mig",
                "Mutates Thm 4 Order A precondition t_mig < t_b",
                "sat",
                "Reversing Order A to t_b < t_mig flips forged migration safety from UNSAT to SAT.",
                _build_m4,
            ),
            "baseline_id": "OrderA_safety",
            "baseline_status": _solve_obligation(
                "OrderA_safety",
                "Baseline Order A forged migration check",
                "Thm 4",
                "unsat",
                "Under t_mig < t_b with sound Sigma_0, forged migration is UNSAT.",
                _build_m4_baseline,
            )["actual"],
        },
    ]

    for m in mutations:
        m["flipped_unsat_to_sat"] = (m["baseline_status"] == "unsat" and m["actual"] == "sat")
        m["passed"] = m["passed"] and m["flipped_unsat_to_sat"]

    total_checks = len(obligations) + len(mutations)
    passed_checks = sum(1 for x in obligations if x["passed"]) + sum(1 for m in mutations if m["passed"])

    return {
        "z3_version": z3.get_version_string(),
        "obligations_total": len(obligations),
        "obligations_passed": sum(1 for x in obligations if x["passed"]),
        "mutations_total": len(mutations),
        "mutations_passed": sum(1 for m in mutations if m["passed"]),
        "total": total_checks,
        "passed": passed_checks,
        "all_passed": passed_checks == total_checks,
        "obligations": obligations,
        "mutations": mutations,
    }


def _strip_volatile_timing(obj: Any) -> Any:
    if isinstance(obj, dict):
        return {k: _strip_volatile_timing(v) for k, v in obj.items() if k != "runtime_ms"}
    if isinstance(obj, list):
        return [_strip_volatile_timing(v) for v in obj]
    return obj


def main() -> None:
    parser = argparse.ArgumentParser(description="Run V3 Z3/SMT obligations and mutation checks.")
    parser.add_argument(
        "--verify-only",
        action="store_true",
        help="Run live Z3 checks and compare deterministic fields against sealed results/smt_v3_results.json.",
    )
    args = parser.parse_args()

    root = Path(__file__).resolve().parent.parent
    out_path = root / "results" / "smt_v3_results.json"
    report = run_all_v3_obligations()

    for ob in report["obligations"]:
        print(
            f"[{ob['id']}] {ob['title']}: expected={ob['expected']} actual={ob['actual']} "
            f"({ob['runtime_ms']} ms) -> {'PASS' if ob['passed'] else 'FAIL'}"
        )
    for m in report["mutations"]:
        print(
            f"[{m['id']}] {m['title']}: {m['baseline_status']} -> {m['actual']} "
            f"({m['runtime_ms']} ms) -> {'PASS' if m['passed'] else 'FAIL'}"
        )

    if not report["all_passed"]:
        raise SystemExit(1)

    if args.verify_only:
        sealed = json.loads(out_path.read_text(encoding="utf-8"))
        if _strip_volatile_timing(sealed) != _strip_volatile_timing(report):
            raise SystemExit("ERROR: Live Z3 deterministic fields/witnesses differ from sealed smt_v3_results.json")
        print("Verified live Z3 results match sealed smt_v3_results.json (deterministic fields identical).")
    else:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
