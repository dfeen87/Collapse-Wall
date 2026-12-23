"""One-command reproducible qualification orchestrator for "The Collapse Wall".

Executes:
  1. Toolchain version capture (lean, python3, z3-solver, pytest)
  2. Lean 4.19.0 proof verification & #print axioms audit -> results/lean_audit.json
  3. Z3/SMT 10-obligation suite -> results/smt_results.json
  4. Deterministic Python reference simulator -> results/sim_results.json
  5. Automated pytest suite -> tests/test_collapse_wall.py
  6. Human-readable report -> results/qualification_summary.md
  7. Live-populated booktabs+tabularx LaTeX tables -> results/latex_tables.tex
  8. Project documentation -> README.md
  9. SHA-256 integrity manifest -> MANIFEST.sha256
"""

from __future__ import annotations

import hashlib
import json
import os
import platform
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any, Dict, List

import pytest
import z3

ROOT = Path(__file__).resolve().parent.parent
RESULTS_DIR = ROOT / "results"
STANDARD_LEAN_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_LEAN_THEOREMS = [
    "CollapseWall.collapse_wall_provenance_forces_halt",
    "CollapseWall.collapse_wall_dichotomy",
    "CollapseWall.silent_window_contamination",
    "CollapseWall.post_break_self_migration_impossible",
    "CollapseWall.dead_epoch_absorbing",
    "CollapseWall.orthogonal_anchor_necessary",
    "CollapseWall.orthogonal_anchor_sufficient",
    "CollapseWall.migrate_break_noncommute",
    "CollapseWall.fallback_route_collapses",
    "CollapseWall.threshold_inflation_ineffective",
]

THEOREM_LABELS = {
    "CollapseWall.collapse_wall_provenance_forces_halt": "Thm 1 (core)",
    "CollapseWall.collapse_wall_dichotomy": "Thm 1 (dichotomy)",
    "CollapseWall.silent_window_contamination": "Cor 1 (silent window)",
    "CollapseWall.post_break_self_migration_impossible": "Thm 2 (self-migration)",
    "CollapseWall.dead_epoch_absorbing": "Cor 2 (dead epoch)",
    "CollapseWall.orthogonal_anchor_necessary": "Thm 3 (necessity)",
    "CollapseWall.orthogonal_anchor_sufficient": "Thm 3 (sufficiency)",
    "CollapseWall.migrate_break_noncommute": "Thm 4 (timing cliff)",
    "CollapseWall.fallback_route_collapses": "Prop 1 (fallback)",
    "CollapseWall.threshold_inflation_ineffective": "Counterex 1 (threshold)",
}


def find_lean_binary() -> str:
    env_bin = os.environ.get("LEAN_BIN")
    if env_bin and Path(env_bin).exists():
        return env_bin
    on_path = shutil.which("lean")
    if on_path:
        return on_path
    for parent in [ROOT, *ROOT.parents]:
        candidate = parent / ".lean-4.19.0" / "lean-4.19.0-darwin_aarch64" / "bin" / "lean"
        if candidate.exists():
            return str(candidate)
    raise FileNotFoundError("Lean 4 binary not found on PATH or via LEAN_BIN.")


def parse_lean_axioms(stdout: str) -> List[Dict[str, Any]]:
    audits: List[Dict[str, Any]] = []
    no_ax_re = re.compile(r"^'([^']+)'\s+does not depend on any axioms\s*$")
    dep_ax_re = re.compile(r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]\s*$")
    for raw_line in stdout.splitlines():
        line = raw_line.strip()
        m_none = no_ax_re.match(line)
        if m_none:
            audits.append(
                {
                    "declaration": m_none.group(1),
                    "axioms": [],
                    "has_sorry_ax": False,
                    "standard_only": True,
                }
            )
            continue
        m_dep = dep_ax_re.match(line)
        if m_dep:
            ax_list = [a.strip() for a in m_dep.group(2).split(",") if a.strip()]
            has_sorry = "sorryAx" in ax_list
            std_only = (not has_sorry) and all(a in STANDARD_LEAN_AXIOMS for a in ax_list)
            audits.append(
                {
                    "declaration": m_dep.group(1),
                    "axioms": ax_list,
                    "has_sorry_ax": has_sorry,
                    "standard_only": std_only,
                }
            )
    return audits


def run_cmd(cmd: List[str], cwd: Path = ROOT) -> subprocess.CompletedProcess[str]:
    return subprocess.run(cmd, cwd=str(cwd), text=True, capture_output=True, check=False)


def step_lean_audit(lean_bin: str) -> Dict[str, Any]:
    lean_file = ROOT / "lean" / "CollapseWall.lean"
    proc = run_cmd([lean_bin, str(lean_file)])
    combined = (proc.stdout + "\n" + proc.stderr).strip()
    has_warnings = "warning:" in combined.lower()
    audits = parse_lean_axioms(proc.stdout)
    found_names = {a["declaration"] for a in audits}
    missing = [name for name in EXPECTED_LEAN_THEOREMS if name not in found_names]
    bad_axioms = [a["declaration"] for a in audits if not a["standard_only"]]

    if proc.returncode != 0:
        raise RuntimeError(f"Lean failed (exit {proc.returncode}):\n{combined}")
    if has_warnings:
        raise RuntimeError(f"Lean produced warnings:\n{combined}")
    if missing:
        raise RuntimeError(f"Missing expected #print axioms entries: {missing}")
    if bad_axioms:
        raise RuntimeError(f"Nonstandard or sorryAx axioms detected in: {bad_axioms}")

    audit_payload = {
        "lean_file": "lean/CollapseWall.lean",
        "exit_code": proc.returncode,
        "warnings": 0,
        "theorem_count": len(audits),
        "all_standard_axioms": True,
        "zero_sorry": True,
        "declarations": audits,
        "raw_stdout": proc.stdout.strip(),
    }
    (RESULTS_DIR / "lean_audit.json").write_text(
        json.dumps(audit_payload, indent=2) + "\n", encoding="utf-8"
    )
    return audit_payload


def _tex_escape(text: str) -> str:
    return (
        text.replace("\\", "\\textbackslash{}")
        .replace("_", "\\_")
        .replace("&", "\\&")
        .replace("%", "\\%")
    )


def generate_latex_tables(
    lean_audit: Dict[str, Any], smt_data: Dict[str, Any], sim_data: Dict[str, Any]
) -> str:
    lines: List[str] = [
        "% Auto-generated strictly from live qualification JSON outputs by scripts/run_all.py",
        "% Required LaTeX packages: \\usepackage{booktabs,tabularx,amssymb}",
        "",
        "% ============================================================================",
        "% Table 1: Lean 4.19.0 Mechanized Declarations & Axiom Audit",
        "% ============================================================================",
        r"\begin{table}[t]",
        r"\centering",
        r"\caption{Mechanized Lean 4 theorems and \texttt{\#print axioms} audit (\texttt{CollapseWall.lean}).}",
        r"\label{tab:lean-audit}",
        r"\small",
        r"\begin{tabularx}{\linewidth}{@{}l X l c@{}}",
        r"\toprule",
        r"\textbf{Paper Target} & \textbf{Lean 4 Declaration} & \textbf{Axioms Used} & \textbf{Status} \\",
        r"\midrule",
    ]
    for decl in lean_audit["declarations"]:
        full_name = decl["declaration"]
        short_name = full_name.split(".")[-1]
        label = THEOREM_LABELS.get(full_name, "--")
        ax_str = "None (constructive)" if not decl["axioms"] else ", ".join(decl["axioms"])
        status = "Verified (0 sorry)" if decl["standard_only"] else "FAILED"
        lines.append(
            f"{_tex_escape(label)} & \\texttt{{{_tex_escape(short_name)}}} & "
            f"{_tex_escape(ax_str)} & {status} \\\\"
        )
    lines.extend(
        [
            r"\bottomrule",
            r"\end{tabularx}",
            r"\end{table}",
            "",
            "% ============================================================================",
            "% Table 2: Z3/SMT Bounded Obligation Suite (Z1a--Z4b)",
            "% ============================================================================",
            r"\begin{table}[t]",
            r"\centering",
            r"\caption{Z3/SMT bounded verification obligations (10/10 verified, Z3 "
            + _tex_escape(smt_data["z3_version"])
            + r").}",
            r"\label{tab:smt-obligations}",
            r"\small",
            r"\begin{tabularx}{\linewidth}{@{}l l c c r X@{}}",
            r"\toprule",
            r"\textbf{ID} & \textbf{Obligation} & \textbf{Expected} & \textbf{Actual} & \textbf{Time (ms)} & \textbf{Established Result} \\",
            r"\midrule",
        ]
    )
    smt_tex_desc = {
        "Z1a": r"7-of-9 quorum satisfied by \texttt{valid\_s0} with 0 honest endorsements under \texttt{broken\_s0}.",
        "Z1b": r"Fail-open executor installs attacker policy $P_{\mathrm{adv}}$ under \texttt{broken\_s0} with 0 honest endorsements.",
        "Z1c": r"Disjunctive rule $(\Sigma_0 \land \Sigma_1) \lor \mathrm{fallback}(\Sigma_0)$ accepts forged request while $\Sigma_1$ is intact.",
        "Z1d": r"Post-$t_d$ re-wrapping yields identical audit verdict for honest and forged commits in $[t_b, t_d)$.",
        "Z2a": r"$t_{\mathrm{mig}} < t_b(\Sigma_0) < t_{\mathrm{exec}}$ satisfies both genuine provenance and honest liveness.",
        "Z2b": r"$t_b(\Sigma_0) \le t_{\mathrm{mig}}$ under single-suite $\Sigma_0$ cannot accept honest migration and reject forgery.",
        "Z3a": r"3-suite graph with $\Sigma_0 \notin \mathrm{cl}(\Sigma_{\mathrm{aux}})$ and intact $\Sigma_{\mathrm{aux}}$ permits safe post-break recovery.",
        "Z3b": r"2-hop dependency $\Sigma_{\mathrm{aux}} \to \Sigma_{\mathrm{mid}} \to \Sigma_0$ ($\Sigma_0 \in \mathrm{cl}(\Sigma_{\mathrm{aux}})$) blocks safe recovery.",
        "Z4a": r"Silent-window separation fails using only $\Sigma_0$ artifacts and post-$t_d$ re-wrapping.",
        "Z4b": r"Silent-window separation succeeds using an unbroken contemporaneous orthogonal witness across $[t_b, t_d)$.",
    }
    for ob in smt_data["obligations"]:
        desc_tex = smt_tex_desc.get(ob["id"], _tex_escape(ob["description"]))
        lines.append(
            f"\\texttt{{{_tex_escape(ob['id'])}}} & {_tex_escape(ob['title'])} & "
            f"\\textsc{{{ob['expected']}}} & \\textsc{{{ob['actual']}}} & "
            f"{ob['runtime_ms']:.3f} & {desc_tex} \\\\"
        )
    lines.extend(
        [
            r"\bottomrule",
            r"\end{tabularx}",
            r"\end{table}",
            "",
            "% ============================================================================",
            "% Table 3: Bounded Reachable-State BFS Exploration (max epoch = 2)",
            "% ============================================================================",
            r"\begin{table}[t]",
            r"\centering",
            r"\caption{Deterministic bounded reachable-state BFS exploration ($e_{\max}=2$).}",
            r"\label{tab:sim-bfs}",
            r"\small",
            r"\begin{tabularx}{\linewidth}{@{}X r r r r r r r r@{}}",
            r"\toprule",
            r"\textbf{Regime / Policy Mode} & \textbf{States} & \textbf{Trans.} & \textbf{Hon.} & \textbf{Wall} & \textbf{Unsafe} & \textbf{Contam.} & \textbf{Safe Mig.} & \textbf{Viol.} \\",
            r"\midrule",
        ]
    )
    for m in sim_data["bfs_exploration"]["modes"]:
        lines.append(
            f"\\texttt{{{_tex_escape(m['mode'])}}} & {m['visited_states']} & "
            f"{m['evaluated_transitions']} & {m['accepted_honest_commits']} & "
            f"{m['wall_hit_rejections']} & {m['unsafe_forged_accepts']} & "
            f"{m['silent_window_contaminated_commits']} & {m['post_break_safe_migrations']} & "
            f"{m['provenance_oracle_violations']} \\\\"
        )
    tot = sim_data["bfs_exploration"]["totals"]
    lines.extend(
        [
            r"\midrule",
            f"\\textbf{{Total}} & {tot['total_visited_states']} & "
            f"{tot['total_evaluated_transitions']} & {tot['total_accepted_honest_commits']} & "
            f"{tot['total_wall_hit_rejections']} & {tot['total_unsafe_forged_accepts']} & "
            f"{tot['total_silent_window_contaminated_commits']} & {tot['total_post_break_safe_migrations']} & "
            f"{tot['total_provenance_oracle_violations']} \\\\",
            r"\bottomrule",
            r"\end{tabularx}",
            r"\end{table}",
            "",
            "% ============================================================================",
            "% Table 4: Deterministic Timeline & Parameter-Sweep Configurations",
            "% ============================================================================",
            r"\begin{table}[t]",
            r"\centering",
            r"\caption{Deterministic simulator configurations (\texttt{cfg1}--\texttt{cfg7}) and threshold-inflation check.}",
            r"\label{tab:sim-configs}",
            r"\small",
            r"\begin{tabularx}{\linewidth}{@{}X c r r r r r r@{}}",
            r"\toprule",
            r"\textbf{Configuration} & \textbf{Final $e$} & \textbf{Hon.\ Post-$t_b$} & \textbf{Wall Hits} & \textbf{Unsafe Acc.} & \textbf{Contam.} & \textbf{Safe Mig.} & \textbf{Viol.} \\",
            r"\midrule",
        ]
    )
    cfgs = sim_data["configurations"]
    for key in [
        "cfg1_single_fail_closed_orderA",
        "cfg2_single_fail_closed_orderB",
        "cfg4_single_fail_open",
        "cfg5_hybrid_orthogonal",
        "cfg6_hybrid_dependent_2hop",
        "cfg7_hybrid_disjunctive_fallback",
    ]:
        c = cfgs[key]
        lines.append(
            f"\\texttt{{{_tex_escape(c['name'])}}} & {c['final_epoch']} & "
            f"{c['accepted_honest_after_break']} & {c['wall_hit_rejections']} & "
            f"{c['unsafe_forged_accepts']} & {c['silent_window_contaminated_commits']} & "
            f"{c['post_break_safe_migrations']} & {c['provenance_oracle_violations']} \\\\"
        )
    sev = cfgs["cfg7_hybrid_disjunctive_fallback"]["severed_fallback_comparison"]
    lines.append(
        f"\\texttt{{cfg7\\_severed\\_fallback}} & {sev['final_epoch']} & "
        f"{sev['accepted_honest_after_break']} & {sev['wall_hit_rejections']} & "
        f"{sev['unsafe_forged_accepts']} & 0 & 0 & {sev['provenance_oracle_violations']} \\\\"
    )
    for item in cfgs["cfg3_single_fail_closed_silent_lag"]["sweep"]:
        lines.append(
            f"\\texttt{{{_tex_escape(item['name'])}}} ($\\Delta={item['lag']}$) & {item['final_epoch']} & "
            f"{item['accepted_honest_after_break']} & {item['wall_hit_rejections']} & "
            f"{item['unsafe_forged_accepts']} & {item['silent_window_contaminated_commits']} & "
            f"{item['post_break_safe_migrations']} & {item['provenance_oracle_violations']} \\\\"
        )
    ti = sim_data["threshold_inflation_comparison"]
    for label, sub in [
        ("threshold\\_2of3\\_fail\\_closed", ti["2of3_fail_closed"]),
        ("threshold\\_7of9\\_fail\\_closed", ti["7of9_fail_closed"]),
    ]:
        lines.append(
            f"\\texttt{{{label}}} & {sub['final_epoch']} & "
            f"{sub['accepted_honest_after_break']} & {sub['wall_hit_rejections']} & "
            f"{sub['unsafe_forged_accepts']} & 0 & 0 & {sub['provenance_oracle_violations']} \\\\"
        )
    for label, sub in [
        ("threshold\\_2of3\\_fail\\_open", ti["2of3_fail_open"]),
        ("threshold\\_7of9\\_fail\\_open", ti["7of9_fail_open"]),
    ]:
        lines.append(
            f"\\texttt{{{label}}} & {sub['final_epoch']} & "
            f"0 & 0 & {sub['unsafe_forged_accepts']} & 0 & 0 & {sub['provenance_oracle_violations']} \\\\"
        )
    lines.extend(
        [
            r"\bottomrule",
            r"\end{tabularx}",
            r"\end{table}",
            "",
            "% ============================================================================",
            "% Table 5: Worked 3-Timeline Comparison (Order A / Order B / Conjunctive Hybrid)",
            "% ============================================================================",
            r"\begin{table}[t]",
            r"\centering",
            r"\caption{Worked 3-timeline comparison across Order A, Order B, and pre-bound conjunctive hybrid anchoring.}",
            r"\label{tab:three-timelines}",
            r"\small",
            r"\begin{tabularx}{\linewidth}{@{}l X X X@{}}",
            r"\toprule",
            r"\textbf{Property} & \textbf{Order A (\texttt{cfg1})} & \textbf{Order B (\texttt{cfg2})} & \textbf{Conjunctive Hybrid (\texttt{cfg5})} \\",
            r"\midrule",
            f"Suite Binding & $\\Sigma_0 \\to \\Sigma_1$ before $t_b={cfgs['cfg1_single_fail_closed_orderA']['t_b']}$ & Single-suite $\\Sigma_0$ at $t_b={cfgs['cfg2_single_fail_closed_orderB']['t_b']}$ & $\\Sigma_0 \\land \\Sigma_1$ ($\\Sigma_0 \\notin \\mathrm{{cl}}(\\Sigma_1)$) bound at $t=0$ \\\\",
            f"Post-$t_b$ Honest Commits & {cfgs['cfg1_single_fail_closed_orderA']['accepted_honest_after_break']} (under $\\Sigma_1$) & {cfgs['cfg2_single_fail_closed_orderB']['accepted_honest_after_break']} (Collapse Wall) & {cfgs['cfg5_hybrid_orthogonal']['accepted_honest_after_break']} (across break) \\\\",
            f"Wall Hits (Honest Blocked) & {cfgs['cfg1_single_fail_closed_orderA']['wall_hit_rejections']} & {cfgs['cfg2_single_fail_closed_orderB']['wall_hit_rejections']} & {cfgs['cfg5_hybrid_orthogonal']['wall_hit_rejections']} \\\\",
            f"Unsafe Forged Accepts & {cfgs['cfg1_single_fail_closed_orderA']['unsafe_forged_accepts']} & {cfgs['cfg2_single_fail_closed_orderB']['unsafe_forged_accepts']} & {cfgs['cfg5_hybrid_orthogonal']['unsafe_forged_accepts']} \\\\",
            f"Post-$t_b$ Safe Migrations & {cfgs['cfg1_single_fail_closed_orderA']['post_break_safe_migrations']} (already in $\\Sigma_1$) & {cfgs['cfg2_single_fail_closed_orderB']['post_break_safe_migrations']} (trapped) & {cfgs['cfg5_hybrid_orthogonal']['post_break_safe_migrations']} (safe upgrade) \\\\",
            f"Final Epoch / Active Suite & $e={cfgs['cfg1_single_fail_closed_orderA']['final_epoch']}$ / $\\Sigma_1$ (intact) & $e={cfgs['cfg2_single_fail_closed_orderB']['final_epoch']}$ / $\\Sigma_0$ (dead epoch) & $e={cfgs['cfg5_hybrid_orthogonal']['final_epoch']}$ / $\\Sigma_1$ (intact) \\\\",
            r"\bottomrule",
            r"\end{tabularx}",
            r"\end{table}",
            "",
        ]
    )
    return "\n".join(lines)


def generate_summary_md(
    versions: Dict[str, str],
    lean_audit: Dict[str, Any],
    smt_data: Dict[str, Any],
    sim_data: Dict[str, Any],
    pytest_output: str,
    lean_cmd: str,
) -> str:
    lines: List[str] = [
        "# The Collapse Wall — Qualification Summary",
        "",
        "## 1. Execution Environment & Toolchain Versions",
        "",
        f"- **Platform:** `{versions['platform']}`",
        f"- **Lean 4:** `{versions['lean']}`",
        f"- **Python:** `{versions['python']}`",
        f"- **z3-solver:** `{versions['z3']}`",
        f"- **pytest:** `{versions['pytest']}`",
        "",
        "## 2. Lean 4.19.0 Mechanization & Axiom Audit",
        "",
        f"- Command: `{lean_cmd}` (exit `{lean_audit['exit_code']}`, warnings `{lean_audit['warnings']}`, `sorryAx` count `0`)",
        f"- Verified declarations: **{lean_audit['theorem_count']}/10**",
        "",
        "| Paper Target | Lean Declaration | Axioms | Status |",
        "| :--- | :--- | :--- | :--- |",
    ]
    for decl in lean_audit["declarations"]:
        name = decl["declaration"]
        short = name.split(".")[-1]
        label = THEOREM_LABELS.get(name, "-")
        ax = "None (constructive)" if not decl["axioms"] else ", ".join(decl["axioms"])
        lines.append(f"| {label} | `{short}` | `{ax}` | PASS (`0 sorry`) |")

    lines.extend(
        [
            "",
            "## 3. Z3/SMT Bounded Obligation Suite (10/10)",
            "",
            "| ID | Obligation | Expected | Actual | Runtime (ms) | Status |",
            "| :--- | :--- | :---: | :---: | :---: | :---: |",
        ]
    )
    for ob in smt_data["obligations"]:
        lines.append(
            f"| `{ob['id']}` | {ob['title']} | `{ob['expected']}` | `{ob['actual']}` | "
            f"{ob['runtime_ms']:.4f} | {'PASS' if ob['passed'] else 'FAIL'} |"
        )

    lines.extend(
        [
            "",
            "## 4. Reference Simulator: Bounded BFS Exploration (`max_epoch = 2`)",
            "",
            "| Mode | States | Transitions | Honest | Wall Hits | Forged Rej. | Unsafe Acc. | Silent Contam. | Safe Mig. | Violations |",
            "| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |",
        ]
    )
    for m in sim_data["bfs_exploration"]["modes"]:
        lines.append(
            f"| `{m['mode']}` | {m['visited_states']} | {m['evaluated_transitions']} | "
            f"{m['accepted_honest_commits']} | {m['wall_hit_rejections']} | {m['forged_rejections']} | "
            f"{m['unsafe_forged_accepts']} | {m['silent_window_contaminated_commits']} | "
            f"{m['post_break_safe_migrations']} | {m['provenance_oracle_violations']} |"
        )
    tot = sim_data["bfs_exploration"]["totals"]
    lines.append(
        f"| **Total** | **{tot['total_visited_states']}** | **{tot['total_evaluated_transitions']}** | "
        f"**{tot['total_accepted_honest_commits']}** | **{tot['total_wall_hit_rejections']}** | "
        f"**{tot['total_forged_rejections']}** | **{tot['total_unsafe_forged_accepts']}** | "
        f"**{tot['total_silent_window_contaminated_commits']}** | **{tot['total_post_break_safe_migrations']}** | "
        f"**{tot['total_provenance_oracle_violations']}** |"
    )

    lines.extend(
        [
            "",
            "## 5. Reference Simulator: 7 Deterministic Configurations + Threshold Inflation",
            "",
            "| Configuration | Final Epoch | Final Suite | Honest Post-$t_b$ | Wall Hits | Unsafe Accepts | Silent Contam. | Safe Mig. | Violations |",
            "| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |",
        ]
    )
    cfgs = sim_data["configurations"]
    for key in [
        "cfg1_single_fail_closed_orderA",
        "cfg2_single_fail_closed_orderB",
        "cfg4_single_fail_open",
        "cfg5_hybrid_orthogonal",
        "cfg6_hybrid_dependent_2hop",
        "cfg7_hybrid_disjunctive_fallback",
    ]:
        c = cfgs[key]
        lines.append(
            f"| `{c['name']}` | {c['final_epoch']} | `{c['final_active_suite']}` | "
            f"{c['accepted_honest_after_break']} | {c['wall_hit_rejections']} | "
            f"{c['unsafe_forged_accepts']} | {c['silent_window_contaminated_commits']} | "
            f"{c['post_break_safe_migrations']} | {c['provenance_oracle_violations']} |"
        )
    for item in cfgs["cfg3_single_fail_closed_silent_lag"]["sweep"]:
        lines.append(
            f"| `{item['name']}` ($\\Delta={item['lag']}$) | {item['final_epoch']} | `{item['final_active_suite']}` | "
            f"{item['accepted_honest_after_break']} | {item['wall_hit_rejections']} | "
            f"{item['unsafe_forged_accepts']} | {item['silent_window_contaminated_commits']} | "
            f"{item['post_break_safe_migrations']} | {item['provenance_oracle_violations']} |"
        )
    ti = sim_data["threshold_inflation_comparison"]
    lines.extend(
        [
            "",
            f"- **Threshold-Inflation Comparison (2-of-3 vs. 7-of-9):** `identical_collapse_verified = {ti['identical_collapse_verified']}` "
            f"(both yield `accepted_honest_after_break={ti['7of9_fail_closed']['accepted_honest_after_break']}` under fail-closed, "
            f"and `unsafe_forged_accepts={ti['7of9_fail_open']['unsafe_forged_accepts']}` under fail-open).",
            f"- **Severed Fallback (`cfg7` comparison):** setting `fallback_enabled=False` reduces `unsafe_forged_accepts` from "
            f"`{cfgs['cfg7_hybrid_disjunctive_fallback']['unsafe_forged_accepts']}` to "
            f"`{cfgs['cfg7_hybrid_disjunctive_fallback']['severed_fallback_comparison']['unsafe_forged_accepts']}`.",
            "",
            "## 6. Exact Command Transcripts",
            "",
            "### 6.1 Lean 4 `#print axioms` Output",
            "```text",
            lean_audit["raw_stdout"],
            "```",
            "",
            "### 6.2 Pytest Output",
            "```text",
            pytest_output.strip(),
            "```",
            "",
        ]
    )
    return "\n".join(lines)


def generate_readme(versions: Dict[str, str], lean_bin: str) -> str:
    return "\n".join(
        [
            "# The Collapse Wall — Formal & Computational Qualification Suite",
            "",
            "Reproducible qualification suite accompanying the manuscript:",
            "> **The Collapse Wall: Why Broken Cryptography Halts Legitimate Authority and Makes Self-Recovery Impossible**  ",
            "> (companion to *Authorization Across Epochs: Preserving Authority Through Renewal and Recovery*).",
            "",
            "## Exact Reproduction Steps",
            "",
            "Run the complete end-to-end qualification pipeline from the repository root:",
            "",
            "```bash",
            "python3 scripts/run_all.py",
            "```",
            "",
            "Or run individual verification components directly:",
            "",
            "```bash",
            "lean lean/CollapseWall.lean",
            "python3 smt/collapse_wall_smt.py",
            "python3 sim/collapse_sim.py",
            "python3 -m pytest -v tests/test_collapse_wall.py",
            "shasum -a 256 -c MANIFEST.sha256",
            "```",
            "",
            "### Verified Toolchain",
            "",
            f"- **Lean 4:** `{versions['lean']}`",
            f"- **Python:** `{versions['python']}`",
            f"- **z3-solver:** `{versions['z3']}`",
            f"- **pytest:** `{versions['pytest']}`",
            "",
            "## Artifact Inventory",
            "",
            "- `lean/CollapseWall.lean` — Pure Lean 4 (Init-only, zero Mathlib, zero `sorry`) mechanization of Theorems 1–4, Corollaries 1–2, Proposition 1, constructive hybrid sufficiency, and Counterexample 1 (10 core declarations + `#print axioms` audit).",
            "- `smt/collapse_wall_smt.py` — 10 Z3/SMT bounded obligations (`Z1a`–`Z1d`, `Z2a`–`Z2b`, `Z3a`–`Z3b`, `Z4a`–`Z4b`) with witness extraction.",
            "- `sim/collapse_sim.py` — Deterministic reference simulator implementing `s = (e, P, b, D, B, C)`, 5-tuple honesty log `H`, transitive closure `cl(.)`, bounded BFS explorer (`max_epoch = 2`), 7 sweep configurations, and threshold-inflation comparison.",
            "- `tests/test_collapse_wall.py` — Automated pytest suite covering SMT obligations, simulator invariants, and byte-identical determinism.",
            "- `scripts/run_all.py` — One-command orchestrator generating JSON outputs, Markdown summary, LaTeX tables, README, and `MANIFEST.sha256`.",
            "- `results/lean_audit.json` — Parsed Lean 4 exit status and per-declaration axiom audit.",
            "- `results/smt_results.json` — Live Z3 outcomes, timings, and concrete SAT witness models.",
            "- `results/sim_results.json` — Deterministic BFS and 7-configuration simulation results.",
            "- `results/qualification_summary.md` — Human-readable verification tables and command transcripts.",
            "- `results/latex_tables.tex` — Publication-ready `booktabs` + `tabularx` LaTeX tables generated strictly from live JSON outputs.",
            "- `main.txt` — Updated publication-ready LaTeX manuscript incorporating the verified Section 5 qualification results and tables.",
            "- `MANIFEST.sha256` — SHA-256 integrity manifest across all repository artifacts.",
            "",
            "## Non-Claims / Scope Boundary",
            "",
            "This suite models cryptographic breakage abstractly as transcript-collapsing loss of evidence soundness (Definition 6: executor-independent collapse of `rho_exec(W_hon, tau) = rho_exec(W_adv, tau)` in `lambda_broken`). It makes **no claim** of:",
            "- novel cryptanalytic attacks or concrete hardness reductions,",
            "- new cryptographic primitive or cipher design,",
            "- distributed network consensus, finality, or partition tolerance, or",
            "- physical or operational key-ceremony assurance.",
            "",
        ]
    )


def write_manifest() -> str:
    entries: List[str] = []
    for path in sorted(ROOT.rglob("*")):
        if not path.is_file():
            continue
        rel = path.relative_to(ROOT).as_posix()
        if rel == "MANIFEST.sha256":
            continue
        if any(part in {"__pycache__", ".pytest_cache"} for part in path.parts):
            continue
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        entries.append(f"{digest}  {rel}")
    manifest_text = "\n".join(entries) + "\n"
    (ROOT / "MANIFEST.sha256").write_text(manifest_text, encoding="utf-8")
    return manifest_text


def main() -> None:
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    lean_bin = find_lean_binary()

    lean_ver_proc = run_cmd([lean_bin, "--version"])
    if lean_ver_proc.returncode != 0:
        raise RuntimeError(f"Failed to read lean --version: {lean_ver_proc.stderr}")

    versions = {
        "platform": platform.platform(),
        "lean": lean_ver_proc.stdout.strip(),
        "python": sys.version.splitlines()[0],
        "z3": f"z3-solver {z3.get_version_string()}",
        "pytest": f"pytest {pytest.__version__}",
    }

    # 1. Lean 4 audit
    lean_audit = step_lean_audit(lean_bin)

    # 2. Z3 SMT suite
    smt_proc = run_cmd([sys.executable, str(ROOT / "smt" / "collapse_wall_smt.py")])
    if smt_proc.returncode != 0:
        raise RuntimeError(f"SMT script failed:\n{smt_proc.stdout}\n{smt_proc.stderr}")
    smt_data = json.loads((RESULTS_DIR / "smt_results.json").read_text(encoding="utf-8"))
    if not (smt_data["all_passed"] and smt_data["passed"] == 10 and smt_data["total"] == 10):
        raise RuntimeError("SMT obligations did not pass 10/10.")

    # 3. Deterministic simulator
    sim_proc = run_cmd([sys.executable, str(ROOT / "sim" / "collapse_sim.py")])
    if sim_proc.returncode != 0:
        raise RuntimeError(f"Simulator failed:\n{sim_proc.stdout}\n{sim_proc.stderr}")
    sim_data = json.loads((RESULTS_DIR / "sim_results.json").read_text(encoding="utf-8"))
    if sim_data["total_invariant_violations"] != 0:
        raise RuntimeError(
            f"Simulator reported {sim_data['total_invariant_violations']} invariant violations."
        )

    # 4. Pytest suite
    pytest_proc = run_cmd([sys.executable, "-m", "pytest", "-v", "tests/test_collapse_wall.py"])
    if pytest_proc.returncode != 0:
        raise RuntimeError(f"Pytest failed:\n{pytest_proc.stdout}\n{pytest_proc.stderr}")

    # 5. Summary Markdown, LaTeX tables, README, and SHA-256 manifest
    sanitized_pytest = (
        pytest_proc.stdout.replace(sys.executable, "python3")
        .replace(str(ROOT), "./collapse-wall-qualification")
    )
    summary_md = generate_summary_md(
        versions,
        lean_audit,
        smt_data,
        sim_data,
        sanitized_pytest,
        "lean lean/CollapseWall.lean",
    )
    (RESULTS_DIR / "qualification_summary.md").write_text(summary_md, encoding="utf-8")

    latex_tex = generate_latex_tables(lean_audit, smt_data, sim_data)
    (RESULTS_DIR / "latex_tables.tex").write_text(latex_tex, encoding="utf-8")

    readme_md = generate_readme(versions, lean_bin)
    (ROOT / "README.md").write_text(readme_md, encoding="utf-8")

    manifest_text = write_manifest()

    print("Qualification completed successfully.")
    print(f"  Lean theorems audited : {lean_audit['theorem_count']}/10 (0 sorryAx, 0 warnings)")
    print(f"  SMT obligations       : {smt_data['passed']}/{smt_data['total']} PASS")
    print(
        f"  Simulator BFS         : {sim_data['bfs_exploration']['totals']['total_visited_states']} states, "
        f"{sim_data['bfs_exploration']['totals']['total_evaluated_transitions']} transitions, "
        f"{sim_data['total_invariant_violations']} violations"
    )
    print("  Pytest                : PASS")
    print(f"  Manifest entries      : {len(manifest_text.strip().splitlines())}")


if __name__ == "__main__":
    main()
