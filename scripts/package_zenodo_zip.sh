#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BUNDLE_DIR="collapse-wall-v3-qualification"
DIST_DIR="$REPO_ROOT/dist"
OUT_ZIP="$DIST_DIR/collapse-wall-v3-qualification.zip"

sha256_check() {
  if command -v shasum >/dev/null 2>&1; then
    shasum -a 256 -c "$1"
  elif command -v sha256sum >/dev/null 2>&1; then
    sha256sum -c "$1"
  else
    echo "ERROR: Neither shasum nor sha256sum found." >&2
    exit 1
  fi
}

sha256_file() {
  if command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "$1"
  elif command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1"
  else
    echo "ERROR: Neither shasum nor sha256sum found." >&2
    exit 1
  fi
}

if [[ ! -d "$REPO_ROOT/$BUNDLE_DIR" || ! -f "$REPO_ROOT/$BUNDLE_DIR/SHA256SUMS" ]]; then
  echo "ERROR: Expected sealed bundle at $REPO_ROOT/$BUNDLE_DIR" >&2
  exit 1
fi

echo "=== 1. Pre-packaging SHA256SUMS verification ==="
(
  cd "$REPO_ROOT/$BUNDLE_DIR"
  sha256_check SHA256SUMS >/dev/null
)
echo "Pre-packaging manifest check passed."

echo "=== 2. Building $OUT_ZIP ==="
mkdir -p "$DIST_DIR"
rm -f "$OUT_ZIP"

(
  cd "$REPO_ROOT"
  zip -r -X -q "$OUT_ZIP" "$BUNDLE_DIR" \
    -x "*.DS_Store" \
    -x "*__MACOSX*" \
    -x "*/.lake/*" \
    -x "*/.lake" \
    -x "*/.lake/build/*" \
    -x "*/target/*" \
    -x "*/target" \
    -x "*/__pycache__/*" \
    -x "*/__pycache__" \
    -x "*/.pytest_cache/*" \
    -x "*/.pytest_cache" \
    -x "*.pyc"
)

echo "=== 3. Clean-room extraction & SHA256SUMS parity verification ==="
CLEAN_DIR="$(mktemp -d "${TMPDIR:-/tmp}/cw_zenodo_clean.XXXXXX")"
trap 'rm -rf "$CLEAN_DIR"' EXIT

unzip -q "$OUT_ZIP" -d "$CLEAN_DIR"

python3 - "$CLEAN_DIR/$BUNDLE_DIR" <<'PYEOF'
import hashlib
import sys
from pathlib import Path

root = Path(sys.argv[1])
manifest = root / "SHA256SUMS"
if not manifest.is_file():
    raise SystemExit("ERROR: SHA256SUMS missing in extracted archive")

expected = {}
for line in manifest.read_text(encoding="utf-8").splitlines():
    stripped = line.strip()
    if not stripped:
        continue
    digest, rel = stripped.split("  ", 1)
    expected[rel] = digest

actual = {}
for p in sorted(root.rglob("*")):
    if not p.is_file():
        continue
    rel = p.relative_to(root).as_posix()
    if rel == "SHA256SUMS":
        continue
    actual[rel] = hashlib.sha256(p.read_bytes()).hexdigest()

missing = sorted(set(expected) - set(actual))
extra = sorted(set(actual) - set(expected))
mismatched = sorted(k for k in expected if actual.get(k) != expected[k])

if missing or extra or mismatched:
    print(f"Missing: {missing}", file=sys.stderr)
    print(f"Extra: {extra}", file=sys.stderr)
    print(f"Mismatched: {mismatched}", file=sys.stderr)
    raise SystemExit(1)

print(f"Clean-room verification PASSED: {len(actual)}/{len(expected)} files matched, 0 missing, 0 extra.")
PYEOF

echo "=== Ready for Zenodo upload ==="
echo "Archive: $OUT_ZIP"
sha256_file "$OUT_ZIP"
