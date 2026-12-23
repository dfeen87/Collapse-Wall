# The Collapse Wall — Formal & Computational Qualification Suite

Reproducible qualification suite accompanying the manuscript:
> **The Collapse Wall: Why Broken Cryptography Halts Legitimate Authority and Makes Self-Recovery Impossible**  
> (companion to *Authorization Across Epochs: Preserving Authority Through Renewal and Recovery*).

## Exact Reproduction Steps

Run the complete end-to-end qualification pipeline from the repository root:

```bash
python3 scripts/run_all.py
```

Or run individual verification components directly:

```bash
lean lean/CollapseWall.lean
python3 smt/collapse_wall_smt.py
python3 sim/collapse_sim.py
python3 -m pytest -v tests/test_collapse_wall.py
shasum -a 256 -c MANIFEST.sha256
```

### Verified Toolchain

- **Lean 4:** `Lean (version 4.19.0, arm64-apple-darwin23.6.0, commit 6caaee842e94, Release)`
- **Python:** `3.13.13 | packaged by conda-forge | (main, Apr  8 2026, 02:29:07) [Clang 19.1.7 ]`
- **z3-solver:** `z3-solver 5.5.0`
- **pytest:** `pytest 9.2.0`

## Artifact Inventory

- `lean/CollapseWall.lean` — Pure Lean 4 (Init-only, zero Mathlib, zero `sorry`) mechanization of Theorems 1–4, Corollaries 1–2, Proposition 1, constructive hybrid sufficiency, and Counterexample 1 (10 core declarations + `#print axioms` audit).
- `smt/collapse_wall_smt.py` — 10 Z3/SMT bounded obligations (`Z1a`–`Z1d`, `Z2a`–`Z2b`, `Z3a`–`Z3b`, `Z4a`–`Z4b`) with witness extraction.
- `sim/collapse_sim.py` — Deterministic reference simulator implementing `s = (e, P, b, D, B, C)`, 5-tuple honesty log `H`, transitive closure `cl(.)`, bounded BFS explorer (`max_epoch = 2`), 7 sweep configurations, and threshold-inflation comparison.
- `tests/test_collapse_wall.py` — Automated pytest suite covering SMT obligations, simulator invariants, and byte-identical determinism.
- `scripts/run_all.py` — One-command orchestrator generating JSON outputs, Markdown summary, LaTeX tables, README, and `MANIFEST.sha256`.
- `results/lean_audit.json` — Parsed Lean 4 exit status and per-declaration axiom audit.
- `results/smt_results.json` — Live Z3 outcomes, timings, and concrete SAT witness models.
- `results/sim_results.json` — Deterministic BFS and 7-configuration simulation results.
- `results/qualification_summary.md` — Human-readable verification tables and command transcripts.
- `results/latex_tables.tex` — Publication-ready `booktabs` + `tabularx` LaTeX tables generated strictly from live JSON outputs.
- `main.txt` — Updated publication-ready LaTeX manuscript incorporating the verified Section 5 qualification results and tables.
- `MANIFEST.sha256` — SHA-256 integrity manifest across all repository artifacts.

## Non-Claims / Scope Boundary

This suite models cryptographic breakage abstractly as transcript-collapsing loss of evidence soundness (Definition 6: executor-independent collapse of `rho_exec(W_hon, tau) = rho_exec(W_adv, tau)` in `lambda_broken`). It makes **no claim** of:
- novel cryptanalytic attacks or concrete hardness reductions,
- new cryptographic primitive or cipher design,
- distributed network consensus, finality, or partition tolerance, or
- physical or operational key-ceremony assurance.
