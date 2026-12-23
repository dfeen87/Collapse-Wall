# Section 4.1: SMT mechanization and finite tests

Scope: the observation-separation statements and Proposition 2 in the working v1.1 manuscript. This is a new local check, not the v1 qualification bundle. The manuscript and v1 archive were not changed.

## Model and correspondence
`proof_smt.py` uses first-order uninterpreted instance and observation sorts. Predicates U and O select the actual sets (so either may be empty); the sole range axiom is U(u) implies O(pi(u)). H and F are interpreted within U. No disjointness, surjectivity, finiteness, or computability is assumed. Q is an arbitrary observation predicate; A(o) is O(o) and Q(o), representing an arbitrary subset of O.

The images OF, OH and R are defined by existential preimages in U. STAR is O minus OF. Safety is the rejection of pi(u) for every u in F. Bmax is represented pointwise by U(u) and not OF(pi(u)), equivalent to the manuscript's empty-intersection preimage condition.

Each validity check asks Z3 whether the assumptions together with the negation of the claim are satisfiable. All 11 negations returned `unsat`. They cover safety iff A is a subset of STAR, STAR's safety and greatestness, the reachable maximum and its realization, Bmax and maximality of accepted instances, honest-service bound and realization, the covered-universe equality, and total and partial separation. The U = H union F cover condition is used only for the claimed equality of R minus OF and OH minus OF.

Three sanity checks returned `sat`: the range and cover assumptions admit a nonempty F; dropping cover permits the reachable equality to fail; and a safe policy need not maximize honest service. These check non-vacuity and two deliberately false variants.

## Independent finite tests
`test_finite.py` uses Python sets rather than the SMT encoding. It exhausts sizes 0 through 3 for U and O, every total pi when one exists, every H and F subset of U, and every A subset of O. This includes overlapping H and F, non-injective and non-surjective maps, empty sets, and cover and non-cover cases. It checked 2,556 structures and 17,591 policies, with all assertions passing. It also checks explicit partial and total-collision examples.

A minimal cover counterexample is U={0}, O={0}, pi(0)=0, H=F=empty: R minus OF={0} but OH minus OF=empty. Thus the cover hypothesis cannot simply be dropped. Separately, disjoint H and F can still have coinciding images.

## Reproduction and limits
Run from this directory with Python and the `z3` Python package available:

    python3 proof_smt.py
    python3 test_finite.py

Observed on 2026-12-22: Python 3.13.13, Z3 5.5.0; both commands exited 0. `smt-results.txt` and `finite-results.txt` record their output. Do not run Python with `-O`, which disables the finite assertions.

This is a solver-checked first-order encoding plus bounded exhaustive testing, not a Lean/kernel-checked proof or an independently checked proof certificate. Validity depends on the encoding and the solver. Finite tests are not a proof for arbitrary cardinalities. These checks establish the abstract set relations under the specified model; they do not establish an actual executor's decision rule, implementability of STAR, evidence degradation rates, availability, or continuity.

Suggested scoped wording, if the artifacts are made available with the paper: "The set-theoretic claims in Section 4.1 were checked by Z3 refutation over the stated first-order model and by exhaustive finite tests up to three instances and three observations. This is not a kernel-checked proof and does not establish implementability or operational continuity."
