# Correspondence Audit — *The Collapse Wall* (Version 3.0)

**Scope:** Adversarial formal-methods, cryptographic, and reproducibility audit of the 29-page Version 3.0 manuscript (*The Collapse Wall: Preserving Authority and Provenance Under Cryptographic Failure*, dated December 22, 2026) against:
1. Preserved V2 Baseline: `v2-baseline/collapse-wall-qualification/` (`CollapseWall.lean`, `collapse_wall_smt.py`, `collapse_sim.py`, `test_collapse_wall.py`) and `v2-baseline/section-4.1-check/` (`proof_smt.py`, `test_finite.py`, `section-4.1-lean/ObservationSeparation.lean`).
2. V3 Mechanization & Qualification Extensions: `v3-extensions/lean/CollapseWallV3.lean` (Lean 4.19.0, Init-only), `v3-extensions/smt/collapse_wall_v3_smt.py` (Z3 5.5.0), `v3-extensions/sim/{quantitative_frontier.py,async_fleet_sim.py}`, and `v3-extensions/harness/` (live RFC 8032 Ed25519 + NIST FIPS 204 ML-DSA-65).

---

## 1. Executive Summary of Audit Findings

The core V1/V2 baseline claims (Sections 3–4, including Section 4.1) match their Lean 4, Z3, and simulator formalizations closely and pass 100% of re-verification checks with zero regressions. By contrast, **Sections 5 and 6 of the V3 manuscript contain concrete formal specification gaps** that prevent direct 1-to-1 mechanization without strengthening or disambiguating hypotheses:

1. **Theorem 5 (Section 5.1, p. 13) — Expectation vs. Indicator Probability Typo & Measurability:**
   The manuscript defines $E : \mathcal{O} \to [0, 1]$ as an acceptance *probability* for a randomized executor, yet states the bound using $\Pr_{o \sim P}[E(o) = 1]$ instead of $\mathbb{E}_{o \sim P}[E(o)]$ (or $\Pr[\mathrm{Accept}(o) = 1]$ where $\Pr[\mathrm{Accept}(o) = 1 \mid o] = E(o)$), while the proof itself invokes $\mathbb{E}_{P_{\mathrm{hon}}}[f] - \mathbb{E}_{P_{\mathrm{adv}}}[f]$ with $f = E$. For any randomized rule with $0 < E(o) < 1$, $\Pr[E(o) = 1] = 0 \neq \mathbb{E}[E(o)]$. Additionally, $\sup_{A \subseteq \mathcal{O}}$ requires measurable subsets $\mathcal{F}$ (or discrete $\mathcal{O}$); Lean mechanizes the finite discrete `Fin n` case.
2. **Definition 7–8 & Theorem 6 (Section 5.2, p. 14) — Implicit Game Distribution, Redundant `(H6.2)`, and Threshold Reduction Scope:**
   - Definition 7 refers to "the corresponding world" of an adversary-output observation $o$, even though observation collapse means $o$ does *not* uniquely determine a world $\mathcal{W}$; the experiment must carry an ambient world/instance alongside $o$.
   - Hypothesis `(H6.2)` ($E(o, x) = 0$ when $\mathsf{Verify}_{\Sigma_0}(o, x) = 0$) is cited in Theorem 6(1)'s proof, yet is mathematically unnecessary for the $\ge \varepsilon_{\mathrm{forge}}$ lower bound (it is needed only for equality $= \varepsilon_{\mathrm{forge}}$ when $E = 1$ on $\mathsf{Verify}_{\Sigma_0}=1$). Meanwhile, `(H6.4)` (anchored mode) directly contradicts the premise of Theorem 6(1) unless explicitly scoped to unanchored mode.
   - Theorem 6(2) relies on external assumptions (zero honest endorsements on the target, uncompromised keys remain unforgeable, and a suite-wide break scales without $k$-dependent decay). Definition 8 / Theorem 6(3) omits an explicit subscript for the induced unauthorized world/experiment distribution.
3. **Theorem 7 (Section 6.1, p. 15) — Singleton Admissibility `{i} ∈ R` vs. General Quorum Window `[t_b, max_{R ∈ R} min_{i ∈ R} t_retire,i)`:**
   - **Critical interval mismatch:** Theorem 7 asserts vulnerability throughout $[t_b, \max_i t_{\mathrm{retire}, i})$, given only `(H7.1)` (an existential witness at a single $t > t_b$) and Definition 10 ($\exists R \in \mathcal{R}, \forall i \in R, E_i = 1$). Under a general quorum family $\mathcal{R}$ without disjunctive post-retirement compatibility, a $\Sigma_0$-only quorum exists at $t$ iff $\exists R \in \mathcal{R}, \forall i \in R, t < t_{\mathrm{retire}, i}$, giving the strictly smaller window **$[t_b, \max_{R \in \mathcal{R}} \min_{i \in R} t_{\mathrm{retire}, i})$**. The bound $[t_b, \max_i t_{\mathrm{retire}, i})$ holds **only** when singleton admissibility $\{i^*\} \in \mathcal{R}$ holds for $i^* = \arg\max_i t_{\mathrm{retire}, i}$ (or an admissible quorum retains disjunctive fallback past retirement). Mechanized explicitly in `strict_quorum_closes_before_max_retire` and demonstrated in `async_fleet_sim.py` (`N5_naive_rolling_majority_3of5`: window closes at $t = 16$ vs. singleton $t = 22$).
   - **Quantifier & boundary gaps:** `(H7.1)` gives only $\exists t > t_b$ (a single time point, excluding $t = t_b$); extending to the interval requires persistent pre-retirement admissibility and $t \ge t_b$. Definition 9 omits $t$ from $E_i(o, x)$'s signature. The split-brain claim assumes $j$ has not retired $\Sigma_0$ ($t < t_{\mathrm{retire}, j}$), $i$ fails closed after $t_{d,i}$, and divergent histories are *per-executor local* (or across disjoint admissible quorums), rather than global fleet commits under a strict majority quorum.
4. **Theorem 8 (Section 6.1, pp. 15–16) — Missing Non-Emptiness `∅ ∉ R` and `Σ_1` Soundness Across `t_b`:**
   - **Critical missing hypothesis (`∅ ∉ R`):** Under Definition 10, if $\emptyset \in \mathcal{R}$, then $\forall i \in \emptyset, E_i(o, x) = 1$ holds **vacuously** (`True`) even when every executor is in `Conj` or `Ret` and rejects! Mechanized explicitly in `empty_quorum_breaks_theorem8`. Theorem 8 *strictly requires* explicit non-emptiness $\emptyset \notin \mathcal{R}$ (`NonEmptyQuorums`).
   - **Missing hypothesis (`Σ_1` soundness across `t_b`):** Neither Theorem 8 nor `(H8.1)–(H8.2)` states that $\Sigma_1$ remains sound for provenance across $t_b$ (or $\Sigma_0 \notin \mathrm{cl}(\Sigma_1)$). `(H8.1)` only forces syntactic verification of $\Sigma_1$; without `Sigma1SoundAcrossBreak`, safety does not follow.
   - **Phase-upgrade obstruction modeling:** Claiming a `Pre` straggler hits Theorem 2 requires explicitly modeling the `Pre -> Conj` transition itself as an observation-only $\Sigma_0$ executor under `StrongBreak` (`mid_phase1_break_partial_lock`).
5. **Section 7 & Upstream V2 Hygiene Note:**
   Section 7 of the V3 PDF still reports only the V2 bundle (`collapse-wall-qualification/`) and characterizes Sections 5–6 as "sketches." Upstream V2 files `README.md`, `scripts/run_all.py`, and `results/qualification_summary.md` also contained hardcoded user-home machine paths; those 3 files were scrubbed in `v2-baseline/collapse-wall-qualification/` with all Lean/SMT/simulator logic and `sim_results.json` preserved identically.

---

## 2. Binding Table: Manuscript Definitions, Hypotheses, and Theorems to Artifacts

### 2.1 V3 Extensions (`v3-extensions/`)

| V3 Manuscript Target | Spec Binding | Lean 4.19.0 Declaration (`CollapseWallV3.lean`) | Axioms Used | Z3 Obligation / Mutation (`collapse_wall_v3_smt.py`) | Simulator / Harness | Audit Status |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Thm 5 (Sec 5.1) | Finite discrete TV & variational bound | `quantitative_frontier_bound`, `tv_equiv_event_bound`, `tv_optimal_event_attains` | `propext`, `Classical.choice`, `Quot.sound` (attains: `propext`, `Quot.sound`) | `Z5a` (UNSAT), `Z5b` (SAT + nested UNSAT), `M1` (UNSAT $\to$ SAT) | `quantitative_frontier.py` (`tv_sweep`, `fig_pareto_frontier`) | **Gap flagged (5.1–5.3):** $\Pr[E=1]$ vs $\mathbb{E}[E]$ typo; finite discrete `Fin n` formalized |
| Thm 5 $\to$ Thm 1 | $\mathrm{TV}=0$ recovers exact Collapse Wall | `tv_zero_recovers_collapse_wall`, `tv_zero_iff_pointwise_eq` | `propext`, `Classical.choice`, `Quot.sound` / `propext`, `Quot.sound` | `Z5a` ($\mathrm{TV}=0$ case) | `quantitative_frontier.py` (`tv=0.0`) | Exact under finite `Fin n` |
| Def 7, Thm 6.1 | `(H6.1)`–`(H6.3)` fail-open $\ge \varepsilon_{\mathrm{forge}}$ | `thm6_fail_open_lower_bound`, `thm6_fail_open_exact_under_H62` | `propext` | `Z5c` (global $\ge 0.9$ component) | `quantitative_frontier.py` (`global_break_*`) | **Gap flagged (6.1–6.2):** `(H6.2)` unused for $\ge$, needed for $=$; ambient world required |
| Thm 6.2 | Indep. keys vs. suite-break threshold invariance | `thm6_threshold_suite_break_invariant` | `propext` | `Z5c` (SAT: 7-of-9 $2.998\times 10^{-6} < 0.028$, global $\ge 0.9$) | `quantitative_frontier.py` (`threshold_and_anchor_sweep`) | **Gap flagged (6.3):** external no-honest-endorsement & scaling assumptions |
| Def 8, Thm 6.3 | `(H6.4)` Fréchet bound, indep. product, dep. collapse | `conjunctive_frechet_bound`, `conjunctive_independent_product`, `subset_break_propagation_destroys_product`, `dependent_anchor_destroys_product` | `propext` / None (constructive) / `propext` / None (constructive) | `Z5d` (`Z5d_frechet` UNSAT + `Z5d_dep` SAT) | `quantitative_frontier.py` (`conj_indep`, `conj_dep_frechet_upper`) | **Gap flagged (6.4):** implicit unauthorized world distribution |
| Def 9–10, Thm 7 (part 1) | `(H7.1)`–`(H7.2)` fleet straggler window | `straggler_window_fallback_collapse`, `singleton_admissibility_recovers_max_retire`, `strict_quorum_closes_before_max_retire` | `propext`, `Classical.choice`, `Quot.sound` / None / `propext` | `Z6a` (SAT: 1 straggler + 3 retired $\Sigma_1$) | `async_fleet_sim.py` (`naive_rolling_disjunctive`: singleton vs. majority), live harness (5-node rolling) | **Critical gap flagged (7.1–7.3):** $[t_b, \max_i t_{\mathrm{retire},i})$ needs $\{i\} \in \mathcal{R}$; general $\mathcal{R}$ closes at $\max_R \min_{i \in R} t_{\mathrm{retire},i}$ |
| Def 9–10, Thm 7 (part 2) | Heterogeneous lag $t_b < t_{d,i} < t < t_{d,j}$ | `asymmetric_detection_split_brain` | None (constructive) | `Z6b` (SAT: $(0, P_0)$ vs $(1, P_{\mathrm{adv}})$) | `async_fleet_sim.py` (`split_brain_ticks > 0`) | **Gap flagged (7.3):** requires $t < t_{\mathrm{retire},j}$ and per-executor local state divergence |
| Def 10, Thm 8 (part 1) | `(H8.1)`–`(H8.2)`, $\emptyset \notin \mathcal{R}$, sound $\Sigma_1$ | `barrier_eliminates_s0_only_route`, `phase2_barrier_eliminates_straggler`, `empty_quorum_breaks_theorem8` | `propext` / `propext` / None (constructive) | `Z6c` (UNSAT), `M2` (UNSAT $\to$ SAT), `M3` (UNSAT $\to$ SAT) | `async_fleet_sim.py` (`three_phase_barrier_orderA`, `three_phase_break_mid_phase2`), live harness (5-node barrier) | **Critical gap flagged (8.1–8.2):** requires $\emptyset \notin \mathcal{R}$ and soundness of $\Sigma_1$ across $t_b$ |
| Thm 8 (part 2) | Break mid-Phase 1 ($\exists i, \phi_i = \mathsf{Pre}$) | `mid_phase1_break_partial_lock` | None (constructive) | `Z6d` (SAT: `Pre` locked, `Conj` safe) | `async_fleet_sim.py` (`three_phase_break_mid_phase1`) | **Gap flagged (8.3):** requires modeling `Pre -> Conj` via $\Sigma_0$-only executor |
| Thm 4 (Order A boundary) | Pre-break migration timing cliff | `CollapseWall.migrate_break_noncommute` (V2) | `propext`, `Quot.sound` | `M4` (mutating $t_{\mathrm{mig}} < t_b$ to $t_b < t_{\mathrm{mig}}$ flips UNSAT $\to$ SAT) | `async_fleet_sim.py` (`OrderA`) | Verified |

### 2.2 Preserved V2 Baseline (`v2-baseline/`)

| V3 Manuscript Target | V2 Lean 4 Declaration (`CollapseWall.lean` / `ObservationSeparation.lean`) | Axioms Used | Z3 Obligation | Simulator / Check | Audit Notes |
| :--- | :--- | :--- | :--- | :--- | :--- |
| Thm 1 (core & dichotomy) | `collapse_wall_provenance_forces_halt`, `collapse_wall_dichotomy` | None / `propext, Classical.choice, Quot.sound` | `Z1a`, `Z2b` | `collapse_sim.py` (BFS + `cfg2`) | 100% match to Sec 3.1 & Table 3 |
| Cor 1 (silent window) | `silent_window_contamination` | None (constructive) | `Z1d`, `Z4a`, `Z4b` | `collapse_sim.py` (`cfg3` $\Delta \in \{0..3\}$) | 100% match to Sec 3.1 & Table 3 |
| Thm 2 (self-migration) | `post_break_self_migration_impossible`, `post_break_self_migration_accept_implies_forged` | None (constructive) | `Z1b` | `collapse_sim.py` (`cfg2`, `cfg4`) | 100% match to Sec 3.2 & Table 3 |
| Cor 2 (dead epoch) | `dead_epoch_absorbing` | `propext` | `Z2b` | `collapse_sim.py` (`cfg2`) | 100% match to Sec 3.2 & Table 3 |
| Thm 3 (necessity & sufficiency) | `orthogonal_anchor_necessary`, `orthogonal_anchor_sufficient` | None / `propext` | `Z3a`, `Z3b` | `collapse_sim.py` (`cfg5`, `cfg6`) | 100% match to Sec 3.3 & Table 3 |
| Thm 4 (timing cliff) | `migrate_break_noncommute` | `propext`, `Quot.sound` | `Z2a`, `Z2b` | `collapse_sim.py` (`cfg1`, `cfg2`) | 100% match to Sec 3.3 & Table 3 |
| Prop 1 (fallback collapse) | `fallback_route_collapses` | `propext` | `Z1c` | `collapse_sim.py` (`cfg7`) | 100% match to Sec 3.3 & Table 3 |
| Counterex 1 (threshold) | `threshold_inflation_ineffective` | None (constructive) | `Z1a` | `collapse_sim.py` (`2of3` vs `7of9`) | 100% match to Sec 4 & Table 3 |
| Sec 3.5 (worked protocol) | Instantiated by `CollapseWall.lean` + live Rust harness | — | `Z1a`–`Z3b` | `v3-extensions/harness/` (real Ed25519 + ML-DSA-65) | Live wire bytes match logical traces |
| Sec 4.1 & Prop 2 | 23 declarations in `ObservationSeparation.lean` | 20 constructive; 3 examples use `propext, Quot.sound` | 11 UNSAT + 3 SAT (`proof_smt.py`) | `test_finite.py` (2,556 structures / 17,591 policies) | Hand-worked restricted-policy example (p. 12) remains prose-only, matching PDF disclosure (p. 13) |
| Sec 5.2 (PPT computational) | *Unformalized* | — | — | — | Prose remark only; no PPT asymptotic Lean/Z3 formalization |
| Appendix A (A.1–A.10, Table 8) | *Non-normative domain readings* | — | — | — | Explicitly interpretive per Scope note (p. 24); not mechanized |

---

## 3. Detailed Gap Analysis and Verification Checks

### 3.1 Theorem 7: Singleton Admissibility `{i} ∈ R` vs. General Quorum Window `[t_b, max_{R ∈ R} min_{i ∈ R} t_retire,i)`
In the V3 PDF (p. 15):
- Definition 9 defines $t_{\mathrm{retire}, i}$ as the time after which executor $i$ never accepts $\Sigma_0$-only evidence.
- Definition 10 defines $E_{\mathrm{fleet}}(o, x) = 1 \iff \exists R \in \mathcal{R} \text{ s.t. } \forall i \in R, E_i(o, x) = 1$.
- Theorem 7 concludes that *"throughout the interval $[t_b, \max_i t_{\mathrm{retire}, i})$, fleet-level provenance safety and fleet-level liveness are constrained by Proposition 1's weakest-route collapse."*

**Why this fails without an extra condition:**
Suppose no post-retirement disjunctive compatibility rule is enabled on node $i$ for $t \ge t_{\mathrm{retire}, i}$. Then an admissible set $R \in \mathcal{R}$ can accept via $\Sigma_0$-only evidence at time $t$ **only if** every member $i \in R$ has $t < t_{\mathrm{retire}, i}$, i.e., $t < \min_{i \in R} t_{\mathrm{retire}, i}$. Taking the union over all $R \in \mathcal{R}$, the fleet-level $\Sigma_0$-only vulnerability window is:
$$\left[t_b,\ \max_{R \in \mathcal{R}} \min_{i \in R} t_{\mathrm{retire}, i}\right).$$
- **Case 1 (Singleton admissibility):** If $\{i\} \in \mathcal{R}$ for all $i$ (or specifically $\{i^*\} \in \mathcal{R}$ where $i^* = \arg\max_i t_{\mathrm{retire}, i}$), then $\max_{R \in \mathcal{R}} \min_{i \in R} t_{\mathrm{retire}, i} = \max_i t_{\mathrm{retire}, i}$, recovering Theorem 7's stated interval.
- **Case 2 (Strict threshold quorum $k \ge 2$):** In `CollapseWallV3.lean` (`strict_quorum_closes_before_max_retire`), with $N = 3$, 2-of-3 quorum $\mathcal{R}$, and $t_{\mathrm{retire}} = (1, 1, 10)$, at $t = 5 < \max_i t_{\mathrm{retire}, i} = 10$, **zero** admissible 2-of-3 quorums exist where every member is pre-retirement. Similarly, in `async_fleet_sim.py`, `N5_naive_rolling_majority_3of5` closes its quorum window at $t = 16$ (`quorum_retire_window_end = 16`), strictly earlier than $\max_i t_{\mathrm{retire}, i} = 22$ (`N5_naive_rolling_singleton`).

### 3.2 Theorem 8: Necessity of Explicit Non-Emptiness `∅ ∉ R` and Soundness of `Σ_1` Across `t_b`
In the V3 PDF (pp. 15–16), Theorem 8 assumes monotone phases $\phi_i \in \{\mathsf{Pre}, \mathsf{Conj}, \mathsf{Ret}\}$, barrier gating for $\mathsf{Ret}$, `(H8.1)` (in $\mathsf{Conj}$ require $\Sigma_0 \land \Sigma_1$; in $\mathsf{Ret}$ require $\Sigma_1$), and `(H8.2)` (once barrier holds, no $R \in \mathcal{R}$ satisfies Def. 10 using a $\Sigma_0$-only route).

**Two critical missing premises identified by mechanization:**
1. **`∅ ∉ R` (Non-empty admissible routing/quorum sets):**
   If $\emptyset \in \mathcal{R}$, Definition 10 evaluates $\exists R \in \mathcal{R}, \forall i \in R, E_i(o, x) = 1$ to `True` vacuously on $R = \emptyset$, regardless of $\phi_i$, `(H8.1)`, or `(H8.2)`. Our Lean theorem `empty_quorum_breaks_theorem8` constructs a 2-node fleet with all nodes in `Phase.Conj` and `E_i = false` everywhere where `fleetAccept` still evaluates to `True`. Explicit `NonEmptyQuorums` ($\forall R \in \mathcal{R}, R \neq \emptyset$, i.e., $\emptyset \notin \mathcal{R}$) is mandatory.
2. **Soundness of `Σ_1` across `t_b` (`Sigma1SoundAcrossBreak` / `Σ_0 ∉ cl(Σ_1)`):**
   `(H8.1)` only forces $E_i$ to check $\Sigma_1$; it never assumes $\Sigma_1$ remains provenance-sound across $t_b$ (nor that $\Sigma_0 \notin \mathrm{cl}(\Sigma_1)$). Theorem 8's proof claims reduction *"to conjunctive anchoring (Theorem 3) applied pointwise"*, which explicitly requires Theorem 3(2)'s assumption that $\Sigma_1$ remains sound in $\lambda_{\mathrm{broken}}(\Sigma_0)$.

---

## 4. Recommended Exact Patches for `main.tex`

The patches below align the prose theorems and definitions 1-to-1 with the kernel-checked Lean 4 and Z3 statements without overclaiming:

### Patch 1 — Section 5.1, Theorem 5 (Fix $\Pr[E(o)=1]$ vs. $\mathbb{E}[E(o)]$)
Replace:
```latex
Let an (even randomized) executor be represented by a measurable acceptance function
$E : \mathcal{O} \to [0, 1]$ giving the probability of accepting on observation $o$.
Write total variation distance as
\[
  \mathrm{TV}(P, Q) := \sup_{A \subseteq \mathcal{O}} |P(A) - Q(A)|.
\]
\begin{theorem}[Quantitative safety--liveness frontier]
Let $P_{\mathrm{hon}}$ and $P_{\mathrm{adv}}$ be observation distributions on $\mathcal{O}$.
For any (possibly randomized) executor $E : \mathcal{O} \to [0, 1]$,
\[
  \Pr_{o \sim P_{\mathrm{hon}}}[E(o) = 1] - \Pr_{o \sim P_{\mathrm{adv}}}[E(o) = 1]
  \le \mathrm{TV}(P_{\mathrm{hon}}, P_{\mathrm{adv}}).
\]
\end{theorem}
```
With:
```latex
Fix a measurable space $(\mathcal{O}, \mathcal{F})$ (discrete $\mathcal{P}(\mathcal{O})$ when $\mathcal{O}$ is finite).
Let a (possibly randomized) executor be represented by a measurable acceptance-probability function
$E : \mathcal{O} \to [0, 1]$, so its unconditional acceptance probability under distribution $P$
(with independent execution coins) is $\mathbb{E}_{o \sim P}[E(o)]$.
Write total variation distance as
\[
  \mathrm{TV}(P, Q) := \sup_{A \in \mathcal{F}} |P(A) - Q(A)|.
\]
\begin{theorem}[Quantitative safety--liveness frontier]
Let $P_{\mathrm{hon}}$ and $P_{\mathrm{adv}}$ be probability distributions on $(\mathcal{O}, \mathcal{F})$.
For any measurable acceptance-probability function $E : \mathcal{O} \to [0, 1]$,
\[
  \mathbb{E}_{o \sim P_{\mathrm{hon}}}[E(o)] - \mathbb{E}_{o \sim P_{\mathrm{adv}}}[E(o)]
  \le \mathrm{TV}(P_{\mathrm{hon}}, P_{\mathrm{adv}}).
\]
\end{theorem}
```

### Patch 2 — Section 5.2, Definitions 7–8 and Theorem 6 (Clarify ambient world, `(H6.2)` scope, and distribution)
In Definition 7, replace `an adversary outputs an observation $o$ such that (i) ... and (ii) the corresponding world has no honest eligible quorum for $x$` with:
```latex
an adversary interacting with the experiment outputs a transcript/world pair $(\mathcal{W}, \tau)$
inducing observation $o = \rho_{\mathrm{exec}}(\mathcal{W}, \tau)$ such that
(i) $\mathsf{Verify}_{\Sigma_0}(o, x) = 1$ and (ii) $\mathcal{W}$ has no honest eligible quorum for $x$.
```
In Theorem 6(1), clarify `(H6.2)` and unanchored scope:
```latex
\item \emph{Fail-open lower bound (unanchored mode).} Against the forging experiment of Definition~7,
any unanchored executor accepting with probability $1$ whenever $\mathsf{Verify}_{\Sigma_0}(o,x)=1$
has unauthorized accept probability at least $\varepsilon_{\mathrm{forge}}$ (with equality under~(H6.2)
when $E(o,x) \in \{0,1\}$ matches $\mathsf{Verify}_{\Sigma_0}(o,x)$).
```
In Definition 8 / Theorem 6(3), explicitly index $\Pr_{\mathcal{D}_{\mathrm{adv}}}[\cdot]$ by the induced unauthorized experiment distribution $\mathcal{D}_{\mathrm{adv}}$.

### Patch 3 — Section 6.1, Definition 9 and Theorem 7 (Quorum window vs. singleton admissibility & split-brain scope)
In Definition 9, index $E_{i,t}(o, x)$ explicitly by time $t$ (or include $t$ in $o$). In Theorem 7, replace `(H7.1)` and the interval claim with:
```latex
\begin{enumerate}
\item[(H7.1)] \emph{(Naive rolling compatibility)} There exists $t \ge t_b$ and an admissible set
$R \in \mathcal{R}$ such that for every $i \in R$, $E_{i,t}$ admits a $\Sigma_0$-only acceptance route
at time $t$ (e.g., because $t < t_{\mathrm{retire},i}$ or because a disjunctive compatibility rule is enabled).
\item[(H7.2)] \emph{(Collapse on $\Sigma_0$ route)} The strong-break/collapse hypothesis (Def.~6) applies
to the $\Sigma_0$-only route for the relevant request/context $x$.
\end{enumerate}
Define $T_{\mathrm{win}}(\mathcal{R}) := \max_{R \in \mathcal{R}} \min_{i \in R} t_{\mathrm{retire},i}$
(assuming each pre-retirement node admits $\Sigma_0$-only evidence for $t \in [t_b, t_{\mathrm{retire},i})$).
Then throughout $[t_b, T_{\mathrm{win}}(\mathcal{R}))$---which specializes to
$[t_b, \max_i t_{\mathrm{retire},i})$ whenever singletons $\{i\} \in \mathcal{R}$ are admissible---fleet-level
provenance safety and fleet-level liveness are constrained by Proposition~1's weakest-route collapse:
either the fleet rejects the $\Sigma_0$-only route (severing it fleet-wide), or there exists an
unauthorized world in which $E_{\mathrm{fleet}}$ accepts.

If, additionally, there exist executors $i \neq j$ with heterogeneous detection lags
($t_b < t_{d,i} < t < t_{d,j}$) where $i$ fails closed after $t_{d,i}$ while $j$ remains pre-retirement
($t < t_{\mathrm{retire},j}$) and accepts $\Sigma_0$-valid migration evidence, then there exists a
two-executor trace yielding divergent per-executor accepted histories (split-brain) unless an
out-of-band coordinating witness or commit-quorum barrier prevents single-executor state divergence.
```

### Patch 4 — Section 6.1, Theorem 8 (Add `∅ ∉ R`, `Σ_1` soundness across `t_b`, and phase-upgrade assumption)
Add explicit hypotheses `(H8.3)` and `(H8.4)` (or incorporate directly into Theorem 8's preamble):
```latex
Assume further that every admissible routing/quorum set is non-empty ($\emptyset \notin \mathcal{R}$),
that $\Sigma_1$ remains provenance-sound across $t_b$ (in particular $\Sigma_0 \notin \mathrm{cl}(\Sigma_1)$),
and that any in-band $\mathsf{Pre} \to \mathsf{Conj}$ transition uses $\Sigma_0$-only observations.
```
And note in the proof that `(H8.1)` together with $\emptyset \notin \mathcal{R}$ and $\forall i,\, \phi_i \neq \mathsf{Pre}$ automatically implies `(H8.2)`, reducing fleet acceptance to soundness of $\Sigma_1$.

---

## 5. Scope of the Live Cryptographic Harness (`v3-extensions/harness/`)

- **What it DOES demonstrate:** Concrete execution on canonical length-prefixed wire transcripts using real RFC 8032 Ed25519 (`ring 0.17.14`, verified against RFC 8032 Test Vector 1) and real NIST FIPS 204 ML-DSA-65 (`fips204 0.5.1`, verified against C2SP CCTV 100-iteration ML-DSA-65 KAT). Under injected classical key recovery ($t_b = 10$), the adversary constructs a **221-byte wire transcript that is SHA-256 byte-for-byte identical** (`56f3cf30...`) to the honest Ed25519 transcript with zero honest principal endorsements, causing `single_suite_fail_open` and `disjunctive_fallback` to fail open and accept forged `P_adv` takeover, `single_suite_fail_closed` to hit the Collapse Wall and dead-epoch trap, and `mandatory_conjunctive_registrar` (with 3,309-byte ML-DSA-65 signature) + Phase 2 barrier to reject all forgeries while safely executing honest requests and PQ recovery.
- **What it DOES NOT claim:** It does not prove concrete asymptotic hardness reductions, side-channel resistance, HSM/key-ceremony security, distributed consensus/Byzantine finality over physical networks, or full production implementation correspondence, nor does it substitute for independent human peer review.
