# The Collapse Wall (Version 3.0) — Formal & Computational Qualification Suite

Self-contained verification, correspondence audit, simulation, and live cryptographic execution bundle accompanying *The Collapse Wall: Preserving Authority and Provenance Under Cryptographic Failure* (Version 3.0).

## Directory Layout

- `CORRESPONDENCE_AUDIT_V3.md` — Adversarial theorem-by-theorem & gap audit mapping the 29-page V3 manuscript (Definitions 7–10, Hypotheses `(H6.1)–(H8.2)`, Theorems 1–8, Corollaries 1–2, Propositions 1–2, Section 4.1, Appendix A) to mechanized artifacts, plus exact recommended patches for `main.tex`.
- `QUALIFICATION_SUMMARY_V3.json` — Complete machine-readable results across V2 baseline and V3 extensions (scrubbed of local paths and timestamps).
- `LATEX_TABLES_V3.tex` — Drop-in `booktabs` + `tabularx` LaTeX tables for Section 7.
- `reproduce_v3.sh` — Single-command clean-room reproduction script.
- `SHA256SUMS` — Relative-path SHA-256 checksums covering all files in the sealed bundle.
- `v2-baseline/` — Preserved & re-verified V2 baseline (`collapse-wall-qualification/` + `section-4.1-check/` including `section-4.1-lean/`).
- `v3-extensions/`
  - `lean/CollapseWallV3.lean` — Pure Lean 4.19.0 (`Init` only, 0 Mathlib, 0 `sorry`, standard axioms only, 20 declarations + `#print axioms`).
  - `smt/collapse_wall_v3_smt.py` — Z3 5.5.0 obligations `Z5a–Z5d`, `Z6a–Z6d` + 4 mutation checks `M1–M4`.
  - `sim/quantitative_frontier.py` — Total-variation / Neyman–Pearson Pareto frontier & threshold vs. suite-break sweeps.
  - `sim/async_fleet_sim.py` — `N=5` and `N=10` asynchronous rolling-cutover, straggler window, split-brain, and 3-phase barrier simulator.
  - `harness/` — Live Rust execution harness on real RFC 8032 Ed25519 (`ring 0.17.14`) and NIST FIPS 204 ML-DSA-65 (`fips204 0.5.1`).
  - `figures/` — Monochrome-friendly publication PDF & PNG figures (`fig_pareto_frontier.{pdf,png}`, `fig_fleet_cutover_timeline.{pdf,png}`).
  - `results/` — Deterministic JSON outputs.
  - `tests/test_collapse_wall_v3.py` — Comprehensive pytest suite including clean-room ZIP manifest and zero-leak checks.

## Exact Reproduction

```bash
./reproduce_v3.sh
```

If `lean` 4.19.0 is not on `PATH`, set `LEAN_BIN=/path/to/lean ./reproduce_v3.sh`.
