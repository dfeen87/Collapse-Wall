# Section 4.1: Lean proof and correspondence audit

Scope: the observation-separation set relations and Proposition 2 in the working v1.1 manuscript, not the v1 qualification bundle. The checked source is `ObservationSeparation.lean`; `manuscript-section-4.1.tex` is the corresponding working-source excerpt captured on 2026-12-22, before any later edit. `snapshot-sha256.txt` identifies the full main.tex snapshot. This is a local working artifact, not a published release.

## Reproduce

Run `lean --version` and `lean ObservationSeparation.lean` with Lean 4.19.0 (the supplied `lean-toolchain` pins that version). Only Lean's prelude is used; no mathlib or SMT solver is required. On 2026-12-22 Lean 4.19.0, commit 6caaee842e94, arm64-apple-darwin, exited 0 with no errors or warnings. `lean-results.txt` records the version, printed axiom audits and exit status. The source has no `sorry` or custom `axiom` declaration.

Lean's `#print axioms` reports no axioms for all 18 general declarations listed through `unreachable_irrelevant`, including the core claims. The concrete three-point computations `example_reachable`, `example_smax`, and `cover_counterexample` use the standard Lean axioms `propext` and `Quot.sound` via simplification. The other two examples report no axioms. These are proof dependencies, not assumptions about a deployment. The Lean implementation and kernel remain part of the trusted base.

## Encoding and assumptions

- Paper U and O are arbitrary Lean types `I` and `O`; `p : I → O` is the total observation map π. Either type may be empty. H, F and A are predicates (sets), so H and F may overlap or fail to cover I. No injectivity, surjectivity, finiteness, computability or decidability is assumed.
- `Image p H`, `Image p F`, and `Range p` are O_H, O_F and R. `Safe p F A` means A ∩ O_F is empty; `PolicySafe` means all F instances are rejected. `Star` is O \ O_F; `Served` is A ∩ O_H; `Smax` is O_H \ O_F. `EqSet` is pointwise membership equivalence, i.e. extensional set equality.
- `Bmax` is ∀ j ∈ F, p(j) ≠ p(i). `bmax_preimage` proves equivalence to the paper's empty intersection of F with the preimage of {p(i)}. `Cover` is ∀ i, H i ∨ F i. It is assumed only by `covered_reachable_eq`, not by the other general results.
- A is an arbitrary logical predicate, corresponding to the unrestricted mathematical policy class. This does not supply a computable decision procedure for membership in Star or prove that an executor can implement it.

## Claim-to-theorem map

- Safety iff A ⊆ O \ O_F: `safe_iff_sub_star` and `safe_iff_policy_safe`. The full safe family, greatest set and its safety: `safe_family`, `star_greatest`, `star_safe`.
- Greatest accepted-instance set: `star_instance_iff`, `bmax_preimage`, `safe_instances_bounded`. Reachable part: `reachable_part`. Under U = H ∪ F, R \ O_F = Smax: `covered_reachable_eq`.
- Honest-service bound and attainability by Star: `served_bound`, `star_served`. Total collision: `total_collision`. Partial separation and rejection of colliding observations: `partial_separation`, `collision_rejected`. The empty safe policy demonstrates that the bound need not be attained by every safe policy.
- The exact three-point non-cover example and its inequality: `example_not_cover`, `example_reachable`, `example_smax`, `cover_counterexample`. Disjoint classes with colliding images: `disjoint_collision`. `unreachable_irrelevant` captures the claim that policy differences outside R do not change accepted instances.

## Limits and remaining review

This checks formal statements for arbitrary cardinalities; it is not a conversion of the earlier Z3 UNSAT answers into a proof certificate. The separate `section-4.1-check` Z3 refutations and bounded finite enumeration remain complementary checks with their own limitations. This proof does not establish that the observation map contains every real executor input, that the chosen H/F predicates model real quorums, or that a deployment satisfies safety, timing, availability or continuity. It does not quantify evidence degradation. The prose observation about restricted policy classes having a smaller greatest safe set or no greatest element is not separately formalized here.

Correspondence to the manuscript has been manually audited using the excerpt and theorem map above; it is not itself a machine-checked semantic link to prose. Independent Lean and domain-expert review of the definitions, statement mapping, assumptions and scope remains advisable. If the manuscript changes, recheck the mapping and regenerate the artifact manifest. No v1 archive or released bundle is modified by this local proof.
