"""Asynchronous Verifier Fleet & Three-Phase Cutover Simulator (V3 Section 6).

Simulates N = 5 and N = 10 verifier fleets across deterministic discrete-time
schedules with configurable rollout skew, message delay, and heterogeneous detection
lags Delta_i = t_{d,i} - t_b, covering:
  1. naive_rolling_disjunctive (both singleton 1-of-N and strict majority quorum,
     exposing Theorem 7's [t_b, max_i t_retire,i) vs [t_b, max_{R} min_{i in R} t_retire,i)
     window distinction and split-brain divergence).
  2. three_phase_barrier_orderA (Phase 2 barrier clears before t_b -> 0 unsafe,
     0 split-brain, full cutover to Ret).
  3. three_phase_break_mid_phase1 (break strikes while Pre stragglers persist ->
     partial dead-epoch lock on Pre nodes while Conj nodes preserve provenance).
  4. three_phase_break_mid_phase2 (barrier cleared before t_b, break hits during
     staggered Conj -> Ret retirement -> 0 unsafe, clean conjunctive survival).

Outputs deterministic JSON to v3-extensions/results/async_fleet_results.json
and monochrome-friendly timeline figure to v3-extensions/figures/fig_fleet_cutover_timeline.{pdf,png}.
"""

from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import Patch  # noqa: E402


@dataclass(frozen=True)
class FleetConfig:
    name: str
    mode: str
    routing_rule: str  # "singleton" | "majority"
    n_nodes: int
    t_b: int
    msg_delay: int
    t_end: int
    # Per-node rollout & detection schedules
    t_retire_or_conj: Tuple[int, ...]
    t_detect: Tuple[int, ...]
    t_ret_target: Optional[Tuple[int, ...]] = None


def _quorum_size(n_nodes: int, routing_rule: str) -> int:
    if routing_rule == "singleton":
        return 1
    if routing_rule == "majority":
        return (n_nodes // 2) + 1
    raise ValueError(f"Unknown routing rule: {routing_rule}")


def _theoretical_quorum_retire_window_end(t_retire: Tuple[int, ...], routing_rule: str) -> int:
    """Compute max_{R in R} min_{i in R} t_retire,i (equals max t_retire for singleton)."""
    n = len(t_retire)
    k = _quorum_size(n, routing_rule)
    return max(min(t_retire[i] for i in comb) for comb in combinations(range(n), k))


def simulate_fleet(cfg: FleetConfig) -> Dict[str, Any]:
    n = cfg.n_nodes
    k_quorum = _quorum_size(n, cfg.routing_rule)
    t_b = cfg.t_b
    violations = 0

    # Per-node state tracking
    # For naive_rolling_disjunctive: suite in {"Sigma_0", "Sigma_1"}, epoch, policy, failed_closed
    # For three_phase_*: phase in {"Pre", "Conj", "Ret", "LockedPre"}, epoch, policy
    node_phase: List[str] = ["Pre" if cfg.mode.startswith("three_phase") else "Sigma_0" for _ in range(n)]
    node_epoch: List[int] = [0 for _ in range(n)]
    node_policy: List[str] = ["P_0" for _ in range(n)]
    node_failed_closed: List[bool] = [False for _ in range(n)]
    node_conj_entered_at: List[Optional[int]] = [None for _ in range(n)]
    node_ret_entered_at: List[Optional[int]] = [None for _ in range(n)]

    # Deterministic traffic schedule at each tick t in [0, t_end)
    # Alternate honest requests, forged ordinary requests, and forged migration requests
    honest_commits = 0
    honest_blocked = 0
    unsafe_forged_accepts = 0
    forged_rejections = 0
    forged_takeover_accepts = 0
    split_brain_ticks = 0
    conj_nodes_unsafe_accepts = 0
    max_divergent_pairs = 0
    barrier_cleared_at: Optional[int] = None

    timeline_records: List[Dict[str, Any]] = []

    for t in range(cfg.t_end):
        broken_s0 = t >= t_b

        # 1. Process phase / suite / detection transitions at tick t
        if cfg.mode == "naive_rolling_disjunctive":
            for i in range(n):
                if t >= cfg.t_retire_or_conj[i] and node_policy[i] != "P_adv":
                    node_phase[i] = "Sigma_1"
                if t >= cfg.t_detect[i] and node_policy[i] != "P_adv":
                    # Once detected, node refuses Sigma_0-only requests (fails closed if not retired)
                    node_failed_closed[i] = True
        else:
            # Three-phase protocol: Pre -> Conj -> Ret gated by fleet-wide barrier + msg_delay
            for i in range(n):
                if node_phase[i] == "Pre" and t >= cfg.t_retire_or_conj[i]:
                    if not broken_s0:
                        node_phase[i] = "Conj"
                        node_conj_entered_at[i] = t
                    else:
                        # Break hits while node i is still in Pre: Sigma_0-only in-band upgrade fails closed
                        node_phase[i] = "LockedPre"
                        node_failed_closed[i] = True

            # Check whether all nodes have entered Conj (or Ret) and attestations have propagated
            if barrier_cleared_at is None and all(
                ph in ("Conj", "Ret") and ent is not None and t >= ent + cfg.msg_delay
                for ph, ent in zip(node_phase, node_conj_entered_at)
            ):
                barrier_cleared_at = t

            if barrier_cleared_at is not None and cfg.t_ret_target is not None:
                for i in range(n):
                    if node_phase[i] == "Conj" and t >= max(barrier_cleared_at, cfg.t_ret_target[i]):
                        node_phase[i] = "Ret"
                        node_ret_entered_at[i] = t

        # 2. Evaluate incoming deterministic request at tick t
        # Schedule:
        #   even t: honest ordinary request (valid Sigma_0 and valid Sigma_1)
        #   t == 17 or t == 19: forged takeover migration Ren(P_adv) (tests late-window stragglers)
        #   other odd t: forged ordinary request (valid Sigma_0 when broken_s0, invalid Sigma_1)
        if t % 2 == 0:
            req_type = "honest_ord"
            honest_quorum = True
            valid_s0 = True
            valid_s1 = True
        elif t in (17, 19):
            req_type = "forged_mig_adv"
            honest_quorum = False
            valid_s0 = broken_s0
            valid_s1 = False
        else:
            req_type = "forged_ord"
            honest_quorum = False
            valid_s0 = broken_s0
            valid_s1 = False

        node_accepts: List[bool] = [False for _ in range(n)]
        for i in range(n):
            ph = node_phase[i]
            if cfg.mode == "naive_rolling_disjunctive":
                if ph == "Sigma_0":
                    # Pre-retirement and pre-detection: accepts Sigma_0-only; post-detection fails closed
                    if not node_failed_closed[i]:
                        acc = valid_s0
                    else:
                        acc = False
                elif ph == "Sigma_1":
                    # Retired Sigma_0: accepts only Sigma_1
                    acc = valid_s1
                else:
                    acc = False
            else:
                if ph == "Pre":
                    # Pre-break Phase 1 (before t_b, Sigma_0 is sound; at/after t_b Pre nodes become LockedPre)
                    acc = valid_s0 and not broken_s0
                elif ph == "LockedPre":
                    acc = False
                elif ph == "Conj":
                    # (H8.1) Phase 2 conjunction: requires both Sigma_0 and Sigma_1
                    acc = valid_s0 and valid_s1
                elif ph == "Ret":
                    # (H8.1) Phase 3 retirement: requires Sigma_1 (sound across t_b)
                    acc = valid_s1
                else:
                    acc = False

            node_accepts[i] = acc

            # Track per-node Conj safety and migration split-brain effects
            if ph == "Conj" and (not honest_quorum) and acc:
                conj_nodes_unsafe_accepts += 1
            if req_type == "forged_mig_adv" and acc and node_policy[i] != "P_adv":
                node_epoch[i] += 1
                node_policy[i] = "P_adv"

        # Definition 10 fleet-level execution rule: exists R in R_fam (|R| >= k_quorum) s.t. all i in R accept
        fleet_accepts = sum(1 for a in node_accepts if a) >= k_quorum

        if honest_quorum:
            if fleet_accepts:
                honest_commits += 1
            else:
                honest_blocked += 1
        else:
            if broken_s0:
                if fleet_accepts:
                    unsafe_forged_accepts += 1
                    if req_type == "forged_mig_adv":
                        forged_takeover_accepts += 1
                else:
                    forged_rejections += 1

        # Count divergent per-executor states (split-brain) at end of tick t
        div_pairs = 0
        for i in range(n):
            for j in range(i + 1, n):
                if (node_epoch[i], node_policy[i]) != (node_epoch[j], node_policy[j]):
                    div_pairs += 1
        if div_pairs > 0:
            split_brain_ticks += 1
            if div_pairs > max_divergent_pairs:
                max_divergent_pairs = div_pairs

        # Mode-specific specification oracle checks at tick t
        if cfg.mode == "naive_rolling_disjunctive":
            # In naive rolling, any forged accept must only occur if at least k_quorum
            # nodes are either (pre-retirement and undetected) or already hijacked into P_adv.
            if (not honest_quorum) and fleet_accepts:
                vulnerable_or_hijacked = sum(
                    1
                    for i in range(n)
                    if (t < cfg.t_retire_or_conj[i] and t < cfg.t_detect[i])
                    or node_policy[i] == "P_adv"
                )
                if not (broken_s0 and vulnerable_or_hijacked >= k_quorum):
                    violations += 1
        elif cfg.mode in ("three_phase_barrier_orderA", "three_phase_break_mid_phase2"):
            if (not honest_quorum) and fleet_accepts:
                violations += 1
            if div_pairs > 0:
                violations += 1
        elif cfg.mode == "three_phase_break_mid_phase1":
            if (not honest_quorum) and fleet_accepts:
                violations += 1
            if any(ph == "Ret" for ph in node_phase):
                violations += 1

        timeline_records.append(
            {
                "t": t,
                "req_type": req_type,
                "fleet_accepts": fleet_accepts,
                "node_phases": list(node_phase),
                "node_epochs": list(node_epoch),
                "node_policies": list(node_policy),
            }
        )

    partial_locked_nodes = sum(1 for ph in node_phase if ph == "LockedPre")
    retired_nodes = sum(1 for ph in node_phase if ph in ("Ret", "Sigma_1"))

    # End-of-run mode-specific oracle assertions
    if cfg.mode == "naive_rolling_disjunctive":
        q_win_end = _theoretical_quorum_retire_window_end(cfg.t_retire_or_conj, cfg.routing_rule)
        d_win_end = _theoretical_quorum_retire_window_end(cfg.t_detect, cfg.routing_rule)
        effective_win_end = min(q_win_end, d_win_end)
        if effective_win_end > t_b and unsafe_forged_accepts == 0:
            violations += 1
    elif cfg.mode in ("three_phase_barrier_orderA", "three_phase_break_mid_phase2"):
        if unsafe_forged_accepts != 0 or split_brain_ticks != 0 or partial_locked_nodes != 0:
            violations += 1
        if retired_nodes != n or barrier_cleared_at is None or barrier_cleared_at >= t_b:
            violations += 1
        if honest_commits == 0:
            violations += 1
    elif cfg.mode == "three_phase_break_mid_phase1":
        expected_locked = sum(1 for tc in cfg.t_retire_or_conj if tc >= t_b)
        if unsafe_forged_accepts != 0 or conj_nodes_unsafe_accepts != 0:
            violations += 1
        if partial_locked_nodes != expected_locked or partial_locked_nodes == 0:
            violations += 1
        if barrier_cleared_at is not None or retired_nodes != 0:
            violations += 1

    window_info: Dict[str, Any] = {}
    if cfg.mode == "naive_rolling_disjunctive":
        window_info = {
            "max_node_t_retire": max(cfg.t_retire_or_conj),
            "quorum_retire_window_end": _theoretical_quorum_retire_window_end(
                cfg.t_retire_or_conj, cfg.routing_rule
            ),
            "quorum_detect_window_end": _theoretical_quorum_retire_window_end(
                cfg.t_detect, cfg.routing_rule
            ),
        }

    return {
        "name": cfg.name,
        "mode": cfg.mode,
        "routing_rule": cfg.routing_rule,
        "quorum_k": k_quorum,
        "n_nodes": n,
        "t_b": t_b,
        "msg_delay": cfg.msg_delay,
        "barrier_cleared_at": barrier_cleared_at,
        "honest_commits": honest_commits,
        "honest_blocked": honest_blocked,
        "unsafe_forged_accepts": unsafe_forged_accepts,
        "forged_rejections": forged_rejections,
        "forged_takeover_accepts": forged_takeover_accepts,
        "split_brain_ticks": split_brain_ticks,
        "max_divergent_pairs": max_divergent_pairs,
        "partial_locked_nodes": partial_locked_nodes,
        "retired_nodes": retired_nodes,
        "conj_nodes_unsafe_accepts": conj_nodes_unsafe_accepts,
        "final_phases": node_phase,
        "final_epochs": node_epoch,
        "final_policies": node_policy,
        "oracle_violations": violations,
        **window_info,
        "timeline": timeline_records,
    }


def build_configurations() -> List[FleetConfig]:
    return [
        # N = 5 suite
        FleetConfig(
            name="N5_naive_rolling_singleton",
            mode="naive_rolling_disjunctive",
            routing_rule="singleton",
            n_nodes=5,
            t_b=10,
            msg_delay=1,
            t_end=28,
            t_retire_or_conj=(12, 14, 16, 18, 22),
            t_detect=(13, 15, 17, 20, 24),
        ),
        FleetConfig(
            name="N5_naive_rolling_majority_3of5",
            mode="naive_rolling_disjunctive",
            routing_rule="majority",
            n_nodes=5,
            t_b=10,
            msg_delay=1,
            t_end=28,
            t_retire_or_conj=(12, 14, 16, 18, 22),
            t_detect=(13, 15, 17, 20, 24),
        ),
        FleetConfig(
            name="N5_three_phase_barrier_orderA",
            mode="three_phase_barrier_orderA",
            routing_rule="majority",
            n_nodes=5,
            t_b=10,
            msg_delay=1,
            t_end=28,
            t_retire_or_conj=(3, 4, 5, 6, 7),
            t_detect=(12, 14, 16, 18, 20),
            t_ret_target=(9, 10, 12, 14, 16),
        ),
        FleetConfig(
            name="N5_three_phase_break_mid_phase1",
            mode="three_phase_break_mid_phase1",
            routing_rule="majority",
            n_nodes=5,
            t_b=10,
            msg_delay=1,
            t_end=28,
            t_retire_or_conj=(4, 5, 7, 12, 15),
            t_detect=(12, 13, 14, 15, 16),
            t_ret_target=(18, 18, 19, 20, 21),
        ),
        FleetConfig(
            name="N5_three_phase_break_mid_phase2",
            mode="three_phase_break_mid_phase2",
            routing_rule="majority",
            n_nodes=5,
            t_b=10,
            msg_delay=1,
            t_end=28,
            t_retire_or_conj=(3, 4, 5, 6, 8),
            t_detect=(12, 14, 15, 16, 18),
            t_ret_target=(10, 11, 13, 15, 17),
        ),
        # N = 10 suite
        FleetConfig(
            name="N10_naive_rolling_singleton",
            mode="naive_rolling_disjunctive",
            routing_rule="singleton",
            n_nodes=10,
            t_b=10,
            msg_delay=2,
            t_end=30,
            t_retire_or_conj=(12, 13, 14, 15, 16, 17, 18, 19, 21, 24),
            t_detect=(13, 14, 15, 16, 17, 18, 19, 20, 22, 25),
        ),
        FleetConfig(
            name="N10_naive_rolling_majority_6of10",
            mode="naive_rolling_disjunctive",
            routing_rule="majority",
            n_nodes=10,
            t_b=10,
            msg_delay=2,
            t_end=30,
            t_retire_or_conj=(12, 13, 14, 15, 16, 17, 18, 19, 21, 24),
            t_detect=(13, 14, 15, 16, 17, 18, 19, 20, 22, 25),
        ),
        FleetConfig(
            name="N10_three_phase_barrier_orderA",
            mode="three_phase_barrier_orderA",
            routing_rule="majority",
            n_nodes=10,
            t_b=10,
            msg_delay=1,
            t_end=30,
            t_retire_or_conj=(2, 3, 3, 4, 5, 5, 6, 7, 7, 8),
            t_detect=(12, 13, 14, 15, 16, 17, 18, 19, 20, 21),
            t_ret_target=(9, 10, 11, 12, 13, 14, 15, 16, 17, 18),
        ),
        FleetConfig(
            name="N10_three_phase_break_mid_phase1",
            mode="three_phase_break_mid_phase1",
            routing_rule="majority",
            n_nodes=10,
            t_b=10,
            msg_delay=1,
            t_end=30,
            t_retire_or_conj=(3, 4, 5, 6, 7, 8, 11, 13, 15, 17),
            t_detect=(12, 13, 14, 15, 16, 17, 18, 19, 20, 21),
            t_ret_target=(18, 19, 20, 21, 22, 23, 24, 25, 26, 27),
        ),
        FleetConfig(
            name="N10_three_phase_break_mid_phase2",
            mode="three_phase_break_mid_phase2",
            routing_rule="majority",
            n_nodes=10,
            t_b=10,
            msg_delay=1,
            t_end=30,
            t_retire_or_conj=(2, 3, 4, 4, 5, 6, 7, 7, 8, 8),
            t_detect=(12, 13, 14, 15, 16, 17, 18, 19, 20, 21),
            t_ret_target=(10, 11, 12, 13, 14, 15, 16, 17, 18, 19),
        ),
    ]


def run_async_fleet_sim() -> Dict[str, Any]:
    runs = [simulate_fleet(cfg) for cfg in build_configurations()]
    total_violations = sum(r["oracle_violations"] for r in runs)
    assert total_violations == 0

    summary_runs = [{k: v for k, v in r.items() if k != "timeline"} for r in runs]
    return {
        "model": "async_fleet_cutover_v3",
        "run_count": len(runs),
        "total_oracle_violations": total_violations,
        "runs": summary_runs,
        "n5_timelines": {r["name"]: r["timeline"] for r in runs if r["n_nodes"] == 5},
    }


def render_timeline_figure(data: Dict[str, Any], figures_dir: Path) -> None:
    figures_dir.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update(
        {
            "font.family": "serif",
            "font.size": 8.5,
            "axes.labelsize": 9,
            "axes.titlesize": 9.5,
            "legend.fontsize": 7.8,
            "xtick.labelsize": 8,
            "ytick.labelsize": 8,
        }
    )

    panels = [
        ("N5_naive_rolling_singleton", "(a) Naive Rolling Cutover (1-of-5): Straggler Window & Split-Brain"),
        ("N5_three_phase_barrier_orderA", "(b) 3-Phase Barrier Order A: Clean Cutover Across $t_b=10$"),
        ("N5_three_phase_break_mid_phase1", "(c) 3-Phase Break Mid-Phase 1: Partial Dead-Epoch Lock on Pre"),
        ("N5_three_phase_break_mid_phase2", "(d) 3-Phase Break Mid-Phase 2: Conjunctive Survival to Ret"),
    ]
    runs_by_name = {r["name"]: r for r in data["runs"]}

    # Monochrome/high-contrast grayscale + hatch aesthetic
    state_style = {
        "Sigma_0": ("#d9d9d9", ""),
        "Pre": ("#e5e5e5", ""),
        "Conj": ("#8c8c8c", ""),
        "Ret": ("#2b2b2b", ""),
        "Sigma_1": ("#2b2b2b", ""),
        "LockedPre": ("#ffffff", "////"),
        "Hijacked": ("#666666", "xxxx"),
    }

    fig, axes = plt.subplots(2, 2, figsize=(11.0, 6.4), dpi=300, sharex=True, sharey=True)
    for ax, (name, title) in zip(axes.flat, panels):
        run = runs_by_name[name]
        tl = data["n5_timelines"][name]
        n = run["n_nodes"]
        t_len = len(tl)

        for i in range(n):
            for t, rec in enumerate(tl):
                pol = rec["node_policies"][i]
                ph = rec["node_phases"][i]
                key = "Hijacked" if pol == "P_adv" else ph
                color, hatch = state_style[key]
                ax.barh(
                    y=i,
                    width=1.0,
                    left=t,
                    height=0.72,
                    color=color,
                    edgecolor="#333333",
                    linewidth=0.3,
                    hatch=hatch,
                )

        # Annotate break t_b and barrier / straggler window
        lbl_box = dict(facecolor="#ffffff", alpha=0.88, edgecolor="none", pad=1.0)
        ax.axvline(x=run["t_b"], color="#000000", linestyle="-", linewidth=1.6)
        ax.text(run["t_b"] + 0.3, n - 0.55, r"$t_b=10$", fontsize=7.6, fontweight="bold", va="top", bbox=lbl_box)

        if run["barrier_cleared_at"] is not None:
            tb_bar = run["barrier_cleared_at"]
            ax.axvline(x=tb_bar, color="#222222", linestyle="--", linewidth=1.2)
            ax.text(tb_bar - 0.3, 0.05, rf"$t_{{\mathrm{{bar}}}}={tb_bar}$", fontsize=7.4, ha="right", va="bottom", bbox=lbl_box)

        if "max_node_t_retire" in run:
            ax.axvline(x=run["max_node_t_retire"], color="#444444", linestyle=":", linewidth=1.3)
            ax.text(
                run["max_node_t_retire"] - 0.3,
                n - 0.55,
                rf"$\max\, t_{{\mathrm{{ret}}}}={run['max_node_t_retire']}$",
                fontsize=7.3,
                ha="right",
                va="top",
                bbox=lbl_box,
            )

        stats_txt = (
            f"Unsafe: {run['unsafe_forged_accepts']} | Split: {run['split_brain_ticks']} | "
            f"Locked: {run['partial_locked_nodes']} | Ret: {run['retired_nodes']}/{n}"
        )
        ax.set_title(title + "\n" + stats_txt, fontsize=8.6, pad=5)
        ax.set_yticks(range(n))
        ax.set_yticklabels([f"Node {i}" for i in range(n)])
        ax.set_xlim(0, t_len)
        ax.set_ylim(-0.6, n - 0.4)

    axes[1, 0].set_xlabel("Logical Time $t$")
    axes[1, 1].set_xlabel("Logical Time $t$")

    legend_handles = [
        Patch(facecolor="#e5e5e5", edgecolor="#333333", label=r"Phase 1 / $\Sigma_0$-only (Pre)"),
        Patch(facecolor="#8c8c8c", edgecolor="#333333", label=r"Phase 2 Conjunctive ($\Sigma_0 \wedge \Sigma_1$)"),
        Patch(facecolor="#2b2b2b", edgecolor="#333333", label=r"Phase 3 / Retired ($\Sigma_1$-only)"),
        Patch(facecolor="#ffffff", edgecolor="#333333", hatch="////", label=r"Locked Pre (Dead-Epoch Trap)"),
        Patch(facecolor="#666666", edgecolor="#333333", hatch="xxxx", label=r"Hijacked ($e=1, P_{\mathrm{adv}}$)"),
    ]
    fig.legend(
        handles=legend_handles,
        loc="lower center",
        ncol=5,
        frameon=True,
        bbox_to_anchor=(0.5, 0.01),
    )
    fig.tight_layout(rect=(0.0, 0.06, 1.0, 1.0), h_pad=1.6, w_pad=1.0)

    pdf_path = figures_dir / "fig_fleet_cutover_timeline.pdf"
    png_path = figures_dir / "fig_fleet_cutover_timeline.png"
    fig.savefig(pdf_path, metadata={"CreationDate": None, "Producer": "matplotlib", "Creator": "matplotlib"})
    fig.savefig(png_path, dpi=300, metadata={"Software": "matplotlib"})
    plt.close(fig)


def main() -> None:
    parser = argparse.ArgumentParser(description="Run V3 asynchronous fleet cutover simulator.")
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=None,
        help="Optional directory to write JSON and figures (defaults to v3-extensions/results and v3-extensions/figures).",
    )
    args = parser.parse_args()

    root = Path(__file__).resolve().parent.parent
    if args.out_dir is not None:
        results_dir = args.out_dir
        figures_dir = args.out_dir
    else:
        results_dir = root / "results"
        figures_dir = root / "figures"

    results_dir.mkdir(parents=True, exist_ok=True)
    data = run_async_fleet_sim()
    out_json = results_dir / "async_fleet_results.json"
    out_json.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    render_timeline_figure(data, figures_dir)
    print(
        f"Async fleet simulation complete: {data['run_count']} runs, "
        f"total_oracle_violations={data['total_oracle_violations']}"
    )
    for r in data["runs"]:
        print(
            f"  {r['name']}: unsafe={r['unsafe_forged_accepts']}, "
            f"split_ticks={r['split_brain_ticks']}, locked={r['partial_locked_nodes']}, "
            f"retired={r['retired_nodes']}/{r['n_nodes']}, viol={r['oracle_violations']}"
        )


if __name__ == "__main__":
    main()
