# Contributing to `Collapse-Wall`

Thank you for your interest in reproducing, auditing, or extending the formal models and computational experiments for *The Collapse Wall*.

## 1. Preserving the Sealed V3 Qualification Bundle

**Do NOT mutate files inside `collapse-wall-v3-qualification/` in routine PRs.**

The `collapse-wall-v3-qualification/` directory is an exact 1-to-1 mirror of the archived Zenodo Version 3.0 qualification bundle (`collapse-wall-v3-qualification.zip`). Every file inside it is covered by:
* `collapse-wall-v3-qualification/SHA256SUMS` (49 files),
* `collapse-wall-v3-qualification/v2-baseline/collapse-wall-qualification/MANIFEST.sha256`,
* `collapse-wall-v3-qualification/v2-baseline/section-4.1-check/SHA256SUMS`, and
* `collapse-wall-v3-qualification/v2-baseline/section-4.1-check/section-4.1-lean/SHA256SUMS`.

Automated CI and `v3-extensions/tests/test_collapse_wall_v3.py` enforce 100% checksum parity and zero unhashed/extra files in the sealed bundle. Any future modification to the qualification suite requires an intentional, versioned release re-seal (e.g., V3.1/V4.0) updating all manifests and archival metadata together.

## 2. Reproducing the Full Suite Locally

Ensure Lean `4.19.0`, Python `3.13` (`z3-solver==5.5.0`, `pytest==9.2.0`, `matplotlib==3.11.1`), and Rust (`rustc`/`cargo`) are installed, then run from the repository root:

```bash
bash scripts/package_zenodo_zip.sh
(cd collapse-wall-v3-qualification && CW_V3_ZIP="$PWD/../dist/collapse-wall-v3-qualification.zip" ./reproduce_v3.sh)
```

Verify checksums directly:

```bash
cd collapse-wall-v3-qualification && shasum -a 256 -c SHA256SUMS
```

## 3. Contributing New Extensions, Lemmas, or Fleet Schedules

New work (such as additional Lean 4 lemmas, SMT obligations, fleet scheduling experiments, or documentation improvements) should be placed in new top-level directories or root documentation files—leaving `collapse-wall-v3-qualification/` and `The_Collapse_Wall_v3.0.pdf` untouched—and must:
1. Compile with zero `sorry` / `sorryAx` and standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
2. Contain zero hardcoded user-specific home directories or local workstation paths.
3. Pass all existing checks in `.github/workflows/ci.yml` (`verify-qualification-suite` and `repo-hygiene-and-metadata`).
4. Never commit build artifacts (`target/`, `.lake/`, `__pycache__/`, `.pytest_cache/`) or binary `.zip` archives (`dist/`, `*.zip`).
