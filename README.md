# The Collapse Wall: Preserving Authority and Provenance Under Cryptographic Failure

**Don Michael Feeney, Jr.** · Independent Researcher · Version 3.0 (December 22, 2026)

📄 **[Read the Frozen 32-Page Paper (PDF)](The_Collapse_Wall_v3.0.pdf)** · 📋 **[Post-Audit Resolution](POST_AUDIT_RESOLUTION.md)** · 📦 **[Qualification Bundle](collapse-wall-v3-qualification/README.md)**

[![CI](https://github.com/dfeen87/Collapse-Wall/actions/workflows/ci.yml/badge.svg)](https://github.com/dfeen87/Collapse-Wall/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25547745.svg)](https://doi.org/10.5281/zenodo.25547745)
![Lean 4.19.0](https://img.shields.io/badge/Lean_4.19.0-30%2B23_Declarations_%7C_0_sorry-brightgreen)
![Z3 5.5.0](https://img.shields.io/badge/Z3_5.5.0-18%2B14_Obligations_%7C_4%2F4_Mutations-blue)
![Rust Harness](https://img.shields.io/badge/Rust_Harness-RFC_8032_Ed25519_%2B_NIST_FIPS_204_ML--DSA--65-orange)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0003--1350--4160-A6CE39)](https://orcid.org/0009-0003-1350-4160)
[![License](https://img.shields.io/badge/License-MIT_%2F_CC_BY_4.0-lightgrey)](LICENSE)

> **Version 3.0 Zenodo DOI:** Version 3.0 of the paper is archived at [https://doi.org/10.5281/zenodo.25547745](https://doi.org/10.5281/zenodo.25547745).

---

## The Core Insight

* **Confidentiality loss $\neq$ authority/provenance collapse (Table 1):** Losing passive semantic security (IND-CPA) does not establish disclosure or universal forgery; conversely, when authenticity/signature soundness fails under the strong transcript-collapsing assumption ($\rho_{\mathrm{exec}}(\mathcal{W}_{\mathrm{hon}}, \tau) = \rho_{\mathrm{exec}}(\mathcal{W}_{\mathrm{adv}}, \tau)$), an observation-only deterministic executor cannot both accept honest commits and reject forged ones—forcing a hard safety–liveness **Collapse Wall** (Theorems 1–2), trapping in-band recovery in a **Dead-Epoch Trap** (Corollary 2), and leaving $[t_b, t_d)$ history irreversibly contaminated under single-suite re-wrapping (**Silent-Window Contamination**, Corollary 1).
* **Layer 1 — Exact Symbolic Core ([V2 Baseline](collapse-wall-v3-qualification/v2-baseline/), Sections 2–4):** Separates `Honest` intent from `Valid` transcripts across $(d, s, \mathcal{H}, \lambda)$ worlds; proves impossibility of post-break self-migration, the migrate-before-break timing cliff (Order A vs. Order B, Theorem 4), transitive anchor independence ($\Sigma_0 \notin \mathrm{cl}(\Sigma_{\mathrm{anchor}})$, Theorem 3), disjunctive fallback collapse (Proposition 1), threshold-inflation irrelevance (2-of-3 vs. 7-of-9), and exact observation separation ($S_{\max} = O_H \setminus O_F$, Section 4.1 & Proposition 2).
* **Layer 2 — Quantitative & Probabilistic Frontier ([V3 Section 5](collapse-wall-v3-qualification/v3-extensions/), Theorems 5–6):** Generalizes the Collapse Wall to randomized executors over $(\mathcal{O}, \mathcal{F})$ via total variation distance, $\mathbb{E}_{o \sim P_{\mathrm{hon}}}[E(o)] - \mathbb{E}_{o \sim P_{\mathrm{adv}}}[E(o)] \le \mathrm{TV}(P_{\mathrm{hon}}, P_{\mathrm{adv}})$, collapsing to `(0, 0)` at $\mathrm{TV}=0$; connects to primitive-level forging experiments $(\mathcal{W}, \tau)$ ($D_{\mathrm{adv}}$, $\varepsilon_{\mathrm{forge}}$), contrasting binomial key-compromise scaling $\sum_{j=k}^n \binom{n}{j}p^j(1-p)^{n-j}$ against $k$-invariant global suite forgery, and bounding conjunctive anchoring between the independent product $\varepsilon_0 \cdot \varepsilon_{\mathrm{aux}}$ and the Fréchet/dependent ceiling $\min(\varepsilon_0, \varepsilon_{\mathrm{aux}})$.
* **Layer 3 — Asynchronous Fleet Rolling Cutovers ([V3 Section 6](collapse-wall-v3-qualification/v3-extensions/), Theorems 7–8):** Lifts migration to $N$-executor fleets with heterogeneous retirement and detection lags; characterizes the exact quorum-dependent straggler fallback window $[t_b, T_{\mathrm{win}}(\mathcal{R}))$ where $T_{\mathrm{win}}(\mathcal{R}) = \max_{R \in \mathcal{R}} \min_{i \in R} t_{\mathrm{retire},i}$ (specializing to $\max_i t_{\mathrm{retire},i}$ only under singleton admissibility $\{i\} \in \mathcal{R}$), exhibits heterogeneous-lag split-brain divergence ($t_b < t_{d,i} < t < t_{d,j}$), and proves provenance safety for a three-phase conjunctive cutover barrier (`Pre -> Conj -> Ret`) under explicit non-emptiness ($\emptyset \notin \mathcal{R}$) and intact-$\Sigma_1$ hypotheses.

---

## Visual Highlights (Unmodified Qualification Figures)

### Quantitative Safety–Liveness Pareto Frontier & Threshold Sweep (Section 5)

![Quantitative safety–liveness Pareto frontier and threshold vs. suite-break sweep](collapse-wall-v3-qualification/v3-extensions/figures/fig_pareto_frontier.png)

*Figure 2 (`collapse-wall-v3-qualification/v3-extensions/figures/fig_pareto_frontier.png`): Left (Theorem 5)—the Neyman–Pearson safety–liveness ROC frontier collapses to `(0, 0)` at `TV = 0` (recovering Theorem 1's Collapse Wall) and expands monotonically with separating observation mass outside $O_H \cap O_F$. Right (Theorem 6)—under independent per-key compromise at `p = 0.1`, raising the quorum from 2-of-3 (`0.028`) to 7-of-9 (`2.998e-6`) sharply reduces compromise risk, whereas under global suite forgery ($\varepsilon_{\mathrm{forge}} = 0.1$), both thresholds collapse identically to `0.1`; conjunctive anchoring achieves `0.01` under statistical independence ($\varepsilon_{\mathrm{aux}} = 0.1$) versus the Fréchet upper bound `0.1` under dependency propagation.*

### Asynchronous Fleet Rolling Cutovers vs. Three-Phase Conjunctive Barrier (Section 6)

![Asynchronous fleet rolling-cutover straggler windows, split-brain divergence, and three-phase barrier timelines](collapse-wall-v3-qualification/v3-extensions/figures/fig_fleet_cutover_timeline.png)

*Figure 3 (`collapse-wall-v3-qualification/v3-extensions/figures/fig_fleet_cutover_timeline.png`): Across $N=5$ asynchronous executors with break at $t_b = 10$, naive rolling cutover (`1-of-5`) exposes a straggler fallback window up to $\max_i t_{\mathrm{retire},i} = 22$, incurring `9` unsafe forged accepts and `11` split-brain ticks with hijacked nodes at `(e = 1, P_adv)`. By contrast, enforcing the three-phase conjunctive barrier before $t_b$ (`Order A` and `Mid-Phase 2`) eliminates unsafe accepts (`0`) and split-brain divergence (`0`) without synchronized global clocks and retires `5/5` nodes to $\Sigma_1$; breaking mid-Phase 1 preserves `0` unsafe accepts by failing closed (`Locked Pre` dead-epoch lock) on the `2` un-upgraded stragglers.*

---

## 10-Second Live Cryptographic Demo (RFC 8032 Ed25519 + NIST FIPS 204 ML-DSA-65)

Run the live deterministic Rust execution harness inside `collapse-wall-v3-qualification/v3-extensions/harness/` directly from the repository root:

```bash
(cd collapse-wall-v3-qualification/v3-extensions/harness && cargo test && cargo run -- --out /tmp/live_harness_results.json)
```

*(Omit `-- --out ...` only if you intend to regenerate `v3-extensions/results/live_harness_results.json` in place.)*

**What this executes on concrete wire bytes:**
* **Real Primitives & KATs:** Uses authentic RFC 8032 Ed25519 (`ring 0.17.14`, verified against RFC 8032 Test Vector 1, PK `d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a`) and authentic NIST FIPS 204 ML-DSA-65 (`fips204 0.5.1`, verified against the C2SP CCTV 100-iteration KAT, SHAKE-128 digest `8358a1843220194417cadbc2651295cd8fc65125b5a5c1a239a16dc8b57ca199`).
* **Byte-for-Byte Collapse Witness (`t = 11`, $t_b = 10$, $t_d = 13$):** After injected Ed25519 key recovery, an adversary with **0 honest principal endorsements** emits a **221-byte** canonical length-prefixed wire transcript whose SHA-256 (`56f3cf30f5457f184903909d83908a9f990a2d02df5bfd76870e8a779ea4922f`) is **byte-for-byte identical** to the honest 2-of-3 Ed25519 transcript.
* **5-Node Live Fleet Cutover Trace:** On the same live forged wire transcript at `t = 14`, a naive `1-of-5` rolling straggler accepts fleet-wide, while the Phase 2 conjunctive barrier rejects across all 5 nodes.

| Policy Mode | Post-Break Forged `Ord` (221 B) & `Rec` (222 B) | Honest `Ord` / In-Band `Ren` (231 B) / `Rec` (257 B) | Honest Conjunctive `Ord` (3,534 B) & PQ `Rec` (3,570 B) | Net Governance Outcome |
| :--- | :--- | :--- | :--- | :--- |
| `single_suite_fail_open` | **Accepted** (forged `Ord` & `P_adv` takeover) | — | — | Fails open into `e = 1, P_adv` takeover |
| `disjunctive_fallback` | **Accepted** (even with ML-DSA-65 intact) | — | — | Weakest-route collapse to `e = 1, P_adv` |
| `single_suite_fail_closed` | Rejected (after $t_d$) | **Rejected** (honest `Ord`, `Ren`, `Rec` halted) | — | Collapse Wall & dead-epoch trap (`e = 0, P_0`) |
| `mandatory_conjunctive_registrar` | **Rejected** (forged `Ord` & takeover blocked) | — | **Accepted** (3,309-byte ML-DSA-65 sig) | Provenance preserved; safe recovery to `P_1_MLDSA65` |

---

## Complete Verification & Qualification Scorecard

All counts below are reported verbatim from [`QUALIFICATION_SUMMARY_V3.json`](collapse-wall-v3-qualification/QUALIFICATION_SUMMARY_V3.json) and verified by [`reproduce_v3.sh`](collapse-wall-v3-qualification/reproduce_v3.sh):

| Layer | Artifact | Verified Scorecard |
| :--- | :--- | :--- |
| **V2 Core Lean 4.19.0** | [`CollapseWall.lean`](collapse-wall-v3-qualification/v2-baseline/collapse-wall-qualification/lean/CollapseWall.lean) | **10/10** declarations, **0 `sorryAx`**, Init-only (5 constructive, 5 standard axioms) |
| **V2 Core Z3 5.5.0** | [`collapse_wall_smt.py`](collapse-wall-v3-qualification/v2-baseline/collapse-wall-qualification/smt/collapse_wall_smt.py) | **10/10** bounded symbolic obligations (`Z1a`–`Z4b`) with witness models |
| **V2 Reference Simulator** | [`collapse_sim.py`](collapse-wall-v3-qualification/v2-baseline/collapse-wall-qualification/sim/collapse_sim.py) | **3,432** BFS states, **9,952** transitions, **326** forged rejections, 7 timeline configs + threshold check, **0** oracle violations |
| **Section 4.1 Independent Checks** | [`section-4.1-check/`](collapse-wall-v3-qualification/v2-baseline/section-4.1-check/README.md) | **23** Lean 4 declarations (20 constructive, 3 standard), **11 UNSAT + 3 SAT** Z3 queries, exhaustive Python enumeration (**2,556** structures / **17,591** policies) |
| **V3 Extensions Lean 4.19.0** | [`CollapseWallV3.lean`](collapse-wall-v3-qualification/v3-extensions/lean/CollapseWallV3.lean) | **20/20** declarations, **0 `sorryAx`**, Init-only (6 constructive, 14 standard axioms), including 2 necessity counterexamples (`strict_quorum_closes_before_max_retire`, `empty_quorum_breaks_theorem8`) |
| **V3 Extensions Z3 5.5.0** | [`collapse_wall_v3_smt.py`](collapse-wall-v3-qualification/v3-extensions/smt/collapse_wall_v3_smt.py) | **8/8** obligations (`Z5a`–`Z6d`) + **4/4** negative UNSAT→SAT hypothesis mutations (`M1`–`M4`) |
| **V3 Quantitative & Fleet Sims** | [`quantitative_frontier.py`](collapse-wall-v3-qualification/v3-extensions/sim/quantitative_frontier.py), [`async_fleet_sim.py`](collapse-wall-v3-qualification/v3-extensions/sim/async_fleet_sim.py) | **21 + 21** quantitative sweeps + **10** async fleet runs (`N=5`, `N=10`), **0** oracle violations |
| **V3 Live Crypto Harness** | [`v3-extensions/harness/`](collapse-wall-v3-qualification/v3-extensions/harness/Cargo.toml) | **13** live signed wire-transcript verdicts + 5-node rolling cutover vs. Phase 2 barrier + RFC 8032 & FIPS 204 KATs passing |
| **Automated Test & Hash Integrity** | [`test_collapse_wall.py`](collapse-wall-v3-qualification/v2-baseline/collapse-wall-qualification/tests/test_collapse_wall.py), [`test_collapse_wall_v3.py`](collapse-wall-v3-qualification/v3-extensions/tests/test_collapse_wall_v3.py), [`SHA256SUMS`](collapse-wall-v3-qualification/SHA256SUMS) | **8/8** V2 pytest + **7/7** V3 pytest + **49/49** `SHA256SUMS` clean-room integrity match |

---

## Reproduction & Toolchain

### Full One-Command Verification

From a fresh Git checkout (where `*.zip` build outputs are gitignored), build the clean-room Zenodo archive first and pass its path via `CW_V3_ZIP` so the clean-room ZIP test verifies against it:

```bash
bash scripts/package_zenodo_zip.sh
(cd collapse-wall-v3-qualification && CW_V3_ZIP="$PWD/../dist/collapse-wall-v3-qualification.zip" ./reproduce_v3.sh)
```

*(When verifying an unpacked Zenodo release where `collapse-wall-v3-qualification.zip` sits directly beside `collapse-wall-v3-qualification/`, `cd collapse-wall-v3-qualification && ./reproduce_v3.sh` locates it automatically. If `lean` 4.19.0 is not on `PATH`, set `LEAN_BIN=/path/to/lean`.)*

### Manifest Integrity Check

```bash
cd collapse-wall-v3-qualification && shasum -a 256 -c SHA256SUMS   # macOS
cd collapse-wall-v3-qualification && sha256sum -c SHA256SUMS      # Linux
```

### Individual Layer Commands

```bash
# Lean 4.19.0 kernel verification & #print axioms audits
lean collapse-wall-v3-qualification/v2-baseline/collapse-wall-qualification/lean/CollapseWall.lean
lean collapse-wall-v3-qualification/v2-baseline/section-4.1-check/section-4.1-lean/ObservationSeparation.lean
lean collapse-wall-v3-qualification/v3-extensions/lean/CollapseWallV3.lean

# Z3 5.5.0 SMT obligations & V3 negative mutation checks
(cd collapse-wall-v3-qualification/v2-baseline/collapse-wall-qualification && PYTHONDONTWRITEBYTECODE=1 python3 -c "import sys; sys.path.insert(0, '.'); from smt.collapse_wall_smt import run_all_obligations; r = run_all_obligations(); assert r['all_passed'] and r['passed'] == 10; print(f'V2 Z3 obligations: {r[\"passed\"]}/{r[\"total\"]} PASSED')")
(cd collapse-wall-v3-qualification/v2-baseline/section-4.1-check && PYTHONDONTWRITEBYTECODE=1 python3 proof_smt.py)
PYTHONDONTWRITEBYTECODE=1 python3 collapse-wall-v3-qualification/v3-extensions/smt/collapse_wall_v3_smt.py --verify-only

# Simulators & finite exhaustive checks
(cd collapse-wall-v3-qualification/v2-baseline/collapse-wall-qualification && PYTHONDONTWRITEBYTECODE=1 python3 sim/collapse_sim.py)
(cd collapse-wall-v3-qualification/v2-baseline/section-4.1-check && PYTHONDONTWRITEBYTECODE=1 python3 test_finite.py)
PYTHONDONTWRITEBYTECODE=1 python3 collapse-wall-v3-qualification/v3-extensions/sim/quantitative_frontier.py --out-dir /tmp/cw_quant
PYTHONDONTWRITEBYTECODE=1 python3 collapse-wall-v3-qualification/v3-extensions/sim/async_fleet_sim.py --out-dir /tmp/cw_fleet

# Pytest suites & live Rust harness
(cd collapse-wall-v3-qualification/v2-baseline/collapse-wall-qualification && PYTHONDONTWRITEBYTECODE=1 python3 -m pytest -o cache_dir=/tmp/cw_pytest_v2 -v tests/test_collapse_wall.py)
PYTHONDONTWRITEBYTECODE=1 CW_V3_ZIP="$PWD/dist/collapse-wall-v3-qualification.zip" python3 -m pytest -o cache_dir=/tmp/cw_pytest_v3 -v collapse-wall-v3-qualification/v3-extensions/tests/test_collapse_wall_v3.py
(cd collapse-wall-v3-qualification/v3-extensions/harness && cargo test && cargo run -- --out /tmp/live_harness_results.json)
```

### Reference Qualification Toolchain

Recorded in [`QUALIFICATION_SUMMARY_V3.json`](collapse-wall-v3-qualification/QUALIFICATION_SUMMARY_V3.json):
* **Platform:** `macOS-26.7.4-arm64-arm-64bit-Mach-O`
* **Lean 4:** `Lean (version 4.19.0, arm64-apple-darwin23.6.0, commit 6caaee842e94, Release)`
* **Python:** `3.13.13`
* **Z3 Solver:** `z3-solver 5.5.0`
* **Pytest:** `pytest 9.2.0`
* **Matplotlib:** `matplotlib 3.11.1`
* **Rust:** `rustc 1.93.1` / `cargo 1.93.1`

---

## Adversarial Correspondence Audit & Explicit Non-Claims

Prior to freezing [`The_Collapse_Wall_v3.0.pdf`](The_Collapse_Wall_v3.0.pdf), the V3 manuscript underwent an adversarial formalization correspondence audit recorded verbatim in [`collapse-wall-v3-qualification/CORRESPONDENCE_AUDIT_V3.md`](collapse-wall-v3-qualification/CORRESPONDENCE_AUDIT_V3.md). That audit surfaced and resolved four real formal specification gaps across Sections 5–6 (expectation vs. indicator probability in Theorem 5, ambient world/distribution scoping in Definitions 7–8 and Theorem 6, quorum-dependent straggler window $T_{\mathrm{win}}(\mathcal{R})$ in Theorem 7, and mandatory $\emptyset \notin \mathcal{R}$ and intact-$\Sigma_1$ hypotheses in Theorem 8). See [`POST_AUDIT_RESOLUTION.md`](POST_AUDIT_RESOLUTION.md) for the exact section-by-section mapping into the frozen 32-page PDF.

**Explicit Non-Claims (Section 7.6):**
* All formal proofs, Z3 obligations, simulations, and wire traces verify **abstract models, bounded scenarios, and synthetic canonical wire transcripts** under explicit assumptions.
* This repository makes **no claim** of novel cryptanalytic attacks, new cipher or signature designs, concrete asymptotic hardness reductions, HSM or side-channel security, distributed network consensus or Byzantine finality over physical networks, operational key-ceremony correctness, production deployment assurance, or independent human peer review.

---

## Companion Works & Citation

* **The Collapse Wall (Version 3.0):** Don Michael Feeney, Jr., *The Collapse Wall: Preserving Authority and Provenance Under Cryptographic Failure* (Version 3.0, Dec 22, 2026). DOI: [10.5281/zenodo.25547745](https://doi.org/10.5281/zenodo.25547745)
* **Authorization Across Epochs:** Don Michael Feeney, Jr., *Authorization across epochs: Preserving authority through renewal and recovery* (Preprint v1, Dec 21, 2026). DOI: [10.5281/zenodo.25505922](https://doi.org/10.5281/zenodo.25505922)
* **Two-Strand Ledger–Wallet Pairing:** Don Michael Feeney, Jr., *Two-strand ledger–wallet pairing: Contextual post-quantum authorization, governed recovery, and mechanized SMT qualification without Bitcoin consensus changes* (Manuscript V4.2, Dec 16, 2026). DOI: [10.5281/zenodo.25301291](https://doi.org/10.5281/zenodo.25301291)

```bibtex
@misc{feeney2026collapsewall,
  author       = {Feeney, Don Michael, Jr.},
  title        = {The Collapse Wall: Preserving Authority and Provenance Under Cryptographic Failure},
  year         = {2026},
  month        = dec,
  doi          = {10.5281/zenodo.25547745},
  note         = {Version 3.0, December 22, 2026; ORCID: 0009-0003-1350-4160},
  howpublished = {\url{https://github.com/dfeen87/Collapse-Wall}}
}
```
