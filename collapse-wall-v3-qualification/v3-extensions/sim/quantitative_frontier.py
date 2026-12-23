"""Quantitative Safety-Liveness Frontier & Threshold/Anchoring Simulator (V3 Section 5).

Implements:
  1. Exact Neyman-Pearson / Pareto safety-liveness frontiers across TV(P_hon, P_adv) in [0, 1]
     (Theorem 5 & Section 4.1 S_max reduction).
  2. Per-key independent compromise (binomial tail) vs. global suite-break advantage (eps_forge)
     comparing 2-of-3 and 7-of-9 quorums (Definition 7, Theorem 6.1-6.2).
  3. Conjunctive anchoring Fréchet bound vs. independent product vs. dependent collapse
     (Definition 8, Theorem 6.3).

Outputs deterministic JSON to v3-extensions/results/quantitative_frontier_results.json
and monochrome-friendly publication figures to v3-extensions/figures/fig_pareto_frontier.{pdf,png}.
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
from typing import Any, Dict, List, Tuple

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402


def _binomial_tail(n: int, k: int, p: float) -> float:
    return sum(math.comb(n, j) * (p ** j) * ((1.0 - p) ** (n - j)) for j in range(k, n + 1))


def compute_tv_pareto_curve(delta: float) -> Dict[str, Any]:
    """Compute exact Neyman-Pearson Pareto frontier for parameterized observation distributions.

    Observation space O = {o_smax, o_hon_lean, o_adv_lean, o_forged_only}:
      P_hon = [0.5 * delta, 0.5, 0.5 * (1 - delta), 0.0]
      P_adv = [0.0, 0.5 * (1 - delta), 0.5, 0.5 * delta]
    Exact TV(P_hon, P_adv) = delta for all delta in [0.0, 1.0].
    """
    p_hon = [0.5 * delta, 0.5, 0.5 * (1.0 - delta), 0.0]
    p_adv = [0.0, 0.5 * (1.0 - delta), 0.5, 0.5 * delta]
    tv = 0.5 * sum(abs(a - b) for a, b in zip(p_hon, p_adv))
    assert abs(tv - delta) < 1e-12

    # Neyman-Pearson order: o_smax (inf), o_hon_lean (1/(1-d)), o_adv_lean (1-d), o_forged_only (0)
    # Vertices of the optimal piecewise-linear ROC frontier (Adv_acc, Hon_acc)
    vertices: List[Tuple[float, float]] = [
        (0.0, 0.0),
        (0.0, round(p_hon[0], 12)),
        (round(p_adv[1], 12), round(p_hon[0] + p_hon[1], 12)),
        (round(p_adv[1] + p_adv[2], 12), round(p_hon[0] + p_hon[1] + p_hon[2], 12)),
        (1.0, 1.0),
    ]
    # Deduplicate consecutive identical points cleanly while keeping boundary semantics
    frontier_points = [
        {
            "adv_accept": round(ax, 8),
            "hon_accept": round(hx, 8),
            "advantage_gap": round(hx - ax, 8),
        }
        for ax, hx in vertices
    ]
    max_gap = max(pt["advantage_gap"] for pt in frontier_points)
    assert max_gap <= tv + 1e-9

    # Sample uniform grid of false-accept budgets alpha in [0, 1]
    budget_grid = []
    for step in range(21):
        alpha = round(step * 0.05, 4)
        # Piecewise linear interpolation along NP vertices starting after (0, p_hon[0])
        if alpha <= 0.0:
            hon_opt = p_hon[0]
        elif alpha < p_adv[1]:
            frac = alpha / p_adv[1]
            hon_opt = p_hon[0] + frac * p_hon[1]
        elif alpha < p_adv[1] + p_adv[2]:
            denom = p_adv[2]
            frac = (alpha - p_adv[1]) / denom if denom > 0 else 1.0
            hon_opt = p_hon[0] + p_hon[1] + frac * p_hon[2]
        else:
            hon_opt = 1.0
        assert hon_opt - alpha <= tv + 1e-9
        budget_grid.append(
            {
                "alpha_adv_budget": alpha,
                "max_hon_accept": round(hon_opt, 8),
                "gap": round(hon_opt - alpha, 8),
            }
        )

    return {
        "tv": round(tv, 6),
        "p_hon": [round(v, 8) for v in p_hon],
        "p_adv": [round(v, 8) for v in p_adv],
        "s_max_zero_false_accept_hon_rate": round(p_hon[0], 8),
        "max_advantage_gap": round(max_gap, 8),
        "theorem5_bound_satisfied": max_gap <= tv + 1e-9,
        "roc_vertices": frontier_points,
        "budget_grid": budget_grid,
    }


def compute_threshold_and_anchor_sweep() -> List[Dict[str, Any]]:
    rows: List[Dict[str, Any]] = []
    fixed_eps_aux = 0.10
    for step in range(21):
        x = round(step * 0.05, 4)
        indep_2of3 = _binomial_tail(3, 2, x)
        indep_7of9 = _binomial_tail(9, 7, x)
        global_2of3 = x  # Theorem 6.1-6.2: governed by eps_forge
        global_7of9 = x
        conj_indep = x * fixed_eps_aux
        conj_dep_frechet_upper = min(x, fixed_eps_aux)

        # Verify Theorem 6.2 & 6.3 invariants
        if 0.0 < x < 0.5:
            assert indep_7of9 < indep_2of3
        assert conj_indep <= conj_dep_frechet_upper + 1e-12

        rows.append(
            {
                "rate": x,
                "indep_2of3_compromise": round(indep_2of3, 10),
                "indep_7of9_compromise": round(indep_7of9, 10),
                "global_break_2of3": round(global_2of3, 10),
                "global_break_7of9": round(global_7of9, 10),
                "conj_indep_eps_aux_0_1": round(conj_indep, 10),
                "conj_dep_frechet_upper": round(conj_dep_frechet_upper, 10),
            }
        )
    return rows


def run_quantitative_sim() -> Dict[str, Any]:
    tv_sweep = [compute_tv_pareto_curve(round(step * 0.05, 4)) for step in range(21)]
    threshold_sweep = compute_threshold_and_anchor_sweep()

    # Verify Theorem 5 Collapse Wall reduction at TV = 0
    tv0 = tv_sweep[0]
    assert tv0["tv"] == 0.0
    assert tv0["s_max_zero_false_accept_hon_rate"] == 0.0
    assert tv0["max_advantage_gap"] == 0.0

    # Verify partial collapse at TV = 0.5 matching Z5b
    tv05 = tv_sweep[10]
    assert tv05["tv"] == 0.5
    assert tv05["s_max_zero_false_accept_hon_rate"] == 0.25
    assert tv05["max_advantage_gap"] == 0.5

    # Check Theorem 6.2 at p = 0.1
    row_p01 = next(r for r in threshold_sweep if r["rate"] == 0.1)
    assert abs(row_p01["indep_2of3_compromise"] - 0.028) < 1e-9
    assert abs(row_p01["indep_7of9_compromise"] - 2.998e-6) < 1e-10
    assert row_p01["global_break_7of9"] == 0.1

    return {
        "model": "quantitative_frontier_v3",
        "tv_sweep_count": len(tv_sweep),
        "threshold_sweep_count": len(threshold_sweep),
        "all_theorem5_bounds_satisfied": all(item["theorem5_bound_satisfied"] for item in tv_sweep),
        "tv_zero_recovers_collapse_wall": tv0["max_advantage_gap"] == 0.0
        and tv0["s_max_zero_false_accept_hon_rate"] == 0.0,
        "p01_snapshot": row_p01,
        "tv_sweep": tv_sweep,
        "threshold_and_anchor_sweep": threshold_sweep,
    }


def render_figure(data: Dict[str, Any], figures_dir: Path) -> None:
    figures_dir.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update(
        {
            "font.family": "serif",
            "font.size": 9,
            "axes.labelsize": 9.5,
            "axes.titlesize": 10,
            "legend.fontsize": 7.8,
            "xtick.labelsize": 8.5,
            "ytick.labelsize": 8.5,
            "axes.spines.top": False,
            "axes.spines.right": False,
        }
    )

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.1), dpi=300)

    # Panel (a): Neyman-Pearson Pareto Safety-Liveness Frontier
    selected_tvs = [
        (0.0, "-", "o", "#111111", "TV = 0.00 (Collapse Wall)"),
        (0.25, "--", "s", "#444444", "TV = 0.25"),
        (0.50, "-.", "^", "#666666", "TV = 0.50"),
        (0.75, ":", "D", "#888888", "TV = 0.75"),
        (1.00, "-", "v", "#000000", "TV = 1.00 (Full separation)"),
    ]
    by_tv = {item["tv"]: item for item in data["tv_sweep"]}
    for tv_val, ls, mk, col, lbl in selected_tvs:
        curve = by_tv[tv_val]["roc_vertices"]
        xs = [pt["adv_accept"] for pt in curve]
        ys = [pt["hon_accept"] for pt in curve]
        ax1.plot(
            xs,
            ys,
            linestyle=ls,
            marker=mk,
            markersize=4.5,
            linewidth=1.5,
            color=col,
            label=lbl,
        )

    ax1.scatter([0.0], [0.0], color="#000000", s=45, zorder=6)
    ax1.annotate(
        "Thm 1 Wall\n(0, 0) at TV=0",
        xy=(0.0, 0.0),
        xytext=(0.16, 0.06),
        arrowprops=dict(arrowstyle="->", color="#222222", lw=0.9),
        fontsize=8,
    )
    ax1.set_title("(a) Neyman–Pearson Safety–Liveness Frontier (Thm 5)")
    ax1.set_xlabel(r"Unauthorized / Forged Accept $\Pr_{P_{\mathrm{adv}}}[\mathrm{Accept}]$")
    ax1.set_ylabel(r"Honest Liveness $\Pr_{P_{\mathrm{hon}}}[\mathrm{Accept}]$")
    ax1.set_xlim(-0.03, 1.03)
    ax1.set_ylim(-0.03, 1.05)
    ax1.grid(True, linestyle=":", linewidth=0.5, alpha=0.6)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.95)

    # Panel (b): Independent Key Compromise vs. Global Suite Break & Anchoring
    rows = data["threshold_and_anchor_sweep"]
    xs = [r["rate"] for r in rows]
    ax2.plot(
        xs,
        [r["global_break_7of9"] for r in rows],
        linestyle="-",
        linewidth=1.8,
        color="#111111",
        marker="o",
        markevery=4,
        markersize=4.5,
        label=r"Global suite break $\varepsilon_{\mathrm{forge}}$ (2-of-3 & 7-of-9)",
    )
    ax2.plot(
        xs,
        [r["indep_2of3_compromise"] for r in rows],
        linestyle="--",
        linewidth=1.5,
        color="#444444",
        marker="s",
        markevery=4,
        markersize=4.0,
        label=r"Independent keys: 2-of-3 ($\Sigma_0$ intact)",
    )
    ax2.plot(
        xs,
        [r["indep_7of9_compromise"] for r in rows],
        linestyle="-.",
        linewidth=1.5,
        color="#777777",
        marker="^",
        markevery=4,
        markersize=4.5,
        label=r"Independent keys: 7-of-9 ($\Sigma_0$ intact)",
    )
    ax2.plot(
        xs,
        [r["conj_dep_frechet_upper"] for r in rows],
        linestyle=":",
        linewidth=1.6,
        color="#222222",
        label=r"Conjunctive dependent upper $\min(\varepsilon_0, 0.1)$",
    )
    ax2.plot(
        xs,
        [r["conj_indep_eps_aux_0_1"] for r in rows],
        linestyle=(0, (3, 1, 1, 1)),
        linewidth=1.4,
        color="#555555",
        label=r"Conjunctive indep. product $0.1\cdot\varepsilon_0$",
    )
    ax2.set_title(r"(b) Threshold vs. Global Suite Break & Anchoring (Thm 6)")
    ax2.set_xlabel(r"Per-Key Compromise $p$ or Suite-Forge Probability $\varepsilon_0$")
    ax2.set_ylabel("Unauthorized Accept / Quorum Compromise Prob.")
    ax2.set_xlim(-0.02, 1.02)
    ax2.set_ylim(-0.03, 1.04)
    ax2.grid(True, linestyle=":", linewidth=0.5, alpha=0.6)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.95)

    fig.tight_layout(pad=1.2)
    pdf_path = figures_dir / "fig_pareto_frontier.pdf"
    png_path = figures_dir / "fig_pareto_frontier.png"
    fig.savefig(pdf_path, metadata={"CreationDate": None, "Producer": "matplotlib", "Creator": "matplotlib"})
    fig.savefig(png_path, dpi=300, metadata={"Software": "matplotlib"})
    plt.close(fig)


def main() -> None:
    parser = argparse.ArgumentParser(description="Run V3 quantitative safety-liveness frontier simulator.")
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
    data = run_quantitative_sim()
    out_json = results_dir / "quantitative_frontier_results.json"
    out_json.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    render_figure(data, figures_dir)
    print(
        f"Quantitative frontier simulation complete: "
        f"{data['tv_sweep_count']} TV points, {data['threshold_sweep_count']} threshold points, "
        f"bounds_ok={data['all_theorem5_bounds_satisfied']}, "
        f"tv0_recovers_wall={data['tv_zero_recovers_collapse_wall']}"
    )


if __name__ == "__main__":
    main()
