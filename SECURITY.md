# Security & Scope Policy

## Scope Boundary

This repository contains **formal models, mechanized theorems, bounded deterministic simulations, and a synthetic cryptographic demonstration harness** accompanying *The Collapse Wall: Preserving Authority and Provenance Under Cryptographic Failure* (Version 3.0).

Specifically:
* **Not production security middleware:** Nothing in `collapse-wall-v3-qualification/` is hardened key-management infrastructure, production authorization middleware, or a drop-in PKI/consensus library.
* **Synthetic harness scope:** `collapse-wall-v3-qualification/v3-extensions/harness/` exercises real RFC 8032 Ed25519 (`ring`) and NIST FIPS 204 ML-DSA-65 (`fips204`) primitives on synthetic canonical wire transcripts with deterministic test keys to instantiate Section 3.5's protocol verdicts. It does **not** establish side-channel resistance, HSM security, operational key-ceremony correctness, or distributed Byzantine consensus over physical networks.
* **Upstream dependencies:** Cryptographic crates (`ring`, `fips204`, `sha2`, `sha3`) are pinned in `Cargo.lock` strictly for deterministic reproduction of the qualification suite.

## Reporting Proof Bugs, Correspondence Gaps, or Reproducibility Issues

Because this repository models abstract governance boundaries rather than a live production service, please report:
* Formal proof discrepancies, nonstandard axiom regressions, or counterexamples to stated theorems;
* Manuscript-to-artifact correspondence issues relative to [`POST_AUDIT_RESOLUTION.md`](POST_AUDIT_RESOLUTION.md) and [`collapse-wall-v3-qualification/CORRESPONDENCE_AUDIT_V3.md`](collapse-wall-v3-qualification/CORRESPONDENCE_AUDIT_V3.md);
* Clean-room build, toolchain, or checksum reproduction failures;

by opening a public issue in the repository tracker:
https://github.com/dfeen87/Collapse-Wall/issues

If you ever discover a sensitive concern involving repository infrastructure or published artifacts that should not be disclosed publicly first, please contact the maintainer via GitHub security advisories (`https://github.com/dfeen87/Collapse-Wall/security/advisories/new`).
