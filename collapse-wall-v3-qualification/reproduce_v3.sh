#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT_DIR"

export PYTHONDONTWRITEBYTECODE=1
WORK_TMP="$(mktemp -d "${TMPDIR:-/tmp}/collapse_wall_v3_repro.XXXXXX")"
trap 'rm -rf "$WORK_TMP"' EXIT
export CARGO_TARGET_DIR="$WORK_TMP/cargo_target"

find_lean() {
  if [[ -n "${LEAN_BIN:-}" && -x "${LEAN_BIN}" ]]; then
    echo "$LEAN_BIN"
    return 0
  fi
  if command -v lean >/dev/null 2>&1; then
    command -v lean
    return 0
  fi
  local dir="$ROOT_DIR"
  while [[ "$dir" != "/" ]]; do
    local cand="$dir/.lean-4.19.0/lean-4.19.0-darwin_aarch64/bin/lean"
    if [[ -x "$cand" ]]; then
      echo "$cand"
      return 0
    fi
    dir="$(dirname "$dir")"
  done
  echo "ERROR: Lean 4.19.0 binary not found. Set LEAN_BIN or add lean to PATH." >&2
  return 1
}

LEAN_EXEC="$(find_lean)"
export LEAN_BIN="$LEAN_EXEC"

echo "=== Toolchain ==="
"$LEAN_EXEC" --version
python3 --version
python3 -c "import z3, pytest, matplotlib; print(f'z3-solver {z3.get_version_string()}, pytest {pytest.__version__}, matplotlib {matplotlib.__version__}')"
rustc --version
cargo --version

echo "=== 1. Verify Sealed Checksums (if present) ==="
if [[ -f "$ROOT_DIR/SHA256SUMS" ]]; then
  shasum -a 256 -c SHA256SUMS
fi

echo "=== 2. V2 Baseline Re-Verification ==="
(
  cd "$ROOT_DIR/v2-baseline/collapse-wall-qualification"
  shasum -a 256 -c MANIFEST.sha256
  "$LEAN_EXEC" lean/CollapseWall.lean
  python3 -c "import sys; sys.path.insert(0, '.'); from smt.collapse_wall_smt import run_all_obligations; r = run_all_obligations(); assert r['all_passed'] and r['passed'] == 10"
  python3 sim/collapse_sim.py >/dev/null
  python3 -m pytest -o "cache_dir=$WORK_TMP/pytest_v2" -v tests/test_collapse_wall.py
)
(
  cd "$ROOT_DIR/v2-baseline/section-4.1-check"
  shasum -a 256 -c SHA256SUMS
  python3 proof_smt.py
  python3 test_finite.py
)
(
  cd "$ROOT_DIR/v2-baseline/section-4.1-check/section-4.1-lean"
  shasum -a 256 -c SHA256SUMS
  "$LEAN_EXEC" ObservationSeparation.lean
)

echo "=== 3. V3 Lean 4.19.0 Formalization ==="
"$LEAN_EXEC" "$ROOT_DIR/v3-extensions/lean/CollapseWallV3.lean"

echo "=== 4. V3 Z3 5.5.0 Obligations & Mutation Checks ==="
python3 "$ROOT_DIR/v3-extensions/smt/collapse_wall_v3_smt.py" --verify-only

echo "=== 5. V3 Quantitative & Asynchronous Fleet Simulators ==="
python3 "$ROOT_DIR/v3-extensions/sim/quantitative_frontier.py"
python3 "$ROOT_DIR/v3-extensions/sim/async_fleet_sim.py"

echo "=== 6. V3 Live Cryptographic Execution Harness (Ed25519 + ML-DSA-65) ==="
(
  cd "$ROOT_DIR/v3-extensions/harness"
  if ! cargo test --offline; then
    cargo test
  fi
  if ! cargo run --offline; then
    cargo run
  fi
)

echo "=== 7. V3 Comprehensive Pytest & Clean-Room ZIP Integrity Suite ==="
python3 -m pytest -o "cache_dir=$WORK_TMP/pytest_v3" -v "$ROOT_DIR/v3-extensions/tests/test_collapse_wall_v3.py"

echo "=== 8. Post-Run SHA256SUMS Verification ==="
if [[ -f "$ROOT_DIR/SHA256SUMS" ]]; then
  shasum -a 256 -c SHA256SUMS
fi

echo "ALL V2 + V3 QUALIFICATION CHECKS PASSED SUCCESSFULLY."
