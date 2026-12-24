#!/usr/bin/env bash
# Clean-room end-to-end verification script for SIMAX v4.1.0 Public Companion Archive.
# Executes strictly inside the extracted public archive (full release mode: requires SymPy/mpmath).
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export PATH="${HOME}/.elan/bin:${PATH}"
export LEAN_NUM_THREADS=1
export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1
export NUMEXPR_NUM_THREADS=1
export MPLCONFIGDIR="${TMPDIR:-/tmp}/mpl_simax_v4_1_verify"

echo "================================================================="
echo "SIMAX v4.1.0 Companion Archive — End-to-End Verification"
echo "Root: ${ROOT}"
echo "================================================================="

echo "[1/6] Verifying SHA256SUMS integrity..."
(cd "${ROOT}" && sha256sum -c SHA256SUMS)

echo "[2/6] Building Core Lean 4 formalizations from scratch & running leanchecker --fresh on all 4 modules..."
(
  cd "${ROOT}/lean"
  rm -rf .lake
  lake build SharedAxis SharedAxisGeneral SharedAxisAllU SharedAxisDepthFive
  lake env leanchecker --fresh SharedAxis
  lake env leanchecker --fresh SharedAxisGeneral
  lake env leanchecker --fresh SharedAxisAllU
  lake env leanchecker --fresh SharedAxisDepthFive
)

echo "[3/6] Running standalone Python verification & smoke-test suite (4 pure-stdlib -I/-IO verifiers, independent NumPy-assisted verifier, required symbolic/65-digit checks, op counts, 2-process PYTHONHASHSEED determinism, 14-table parity, Jacobians, Gaussian/fixed-time smoke tests, figure regeneration)..."
(
  cd "${ROOT}/python"
  for script in verify_all_u_k5.py verify_depth_five_v4.py verify_positive_singular_fibers.py verify_hankel_rank_all_u.py; do
    out_i="$(python3 -I "${script}")"
    out_io="$(python3 -IO "${script}")"
    if [ "${out_i}" != "${out_io}" ]; then
      echo "ERROR: ${script} output differed between -I and -IO!" >&2
      exit 1
    fi
    echo "[PASS] ${script} byte-identical under python3 -I and python3 -IO."
  done
  python3 -IO independent_verifier.py >/dev/null
  echo "[PASS] independent_verifier.py passed under python3 -IO (non-strippable checks)."
  PYTHONPATH="${ROOT}/python" python3 reproduce_verification.py
)

echo "[4/6] Compiling SIMAX manuscript and supplementary materials from LaTeX/BibTeX source (enforcing 0 LaTeX/BibTeX warnings & 0 overfull boxes)..."
(
  cd "${ROOT}/paper"
  make clean >/dev/null 2>&1 || true
  make pdf
  test -s manuscript.pdf
  test -s supplement.pdf
  if grep -E "LaTeX Warning:|There were undefined references|Overfull|Underfull" manuscript.log supplement.log; then
    echo "ERROR: LaTeX warning or overfull/underfull box detected!" >&2
    exit 1
  fi
  if grep -E "Warning--|error message" manuscript.blg supplement.blg; then
    echo "ERROR: BibTeX warning or error detected!" >&2
    exit 1
  fi
)

echo "[5/6] Checking built PDFs, auto-generated tables, and archive consistency..."
python3 - "${ROOT}" <<'PYEOF'
import json, pathlib, re, sys

root = pathlib.Path(sys.argv[1])
paper = root / "paper"
for fn, max_pages in (("manuscript.log", 31), ("supplement.log", 14)):
    txt = (paper / fn).read_text(encoding="utf-8", errors="ignore")
    m = re.findall(r"Output written on .*?\((\d+) pages", txt)
    if not m:
        raise RuntimeError(f"Could not parse page count from {fn}")
    pgs = int(m[-1])
    if pgs > max_pages:
        raise RuntimeError(f"{fn} exceeded page target: {pgs} > {max_pages}")
    print(f"[PASS] {fn}: {pgs} pages (<= {max_pages}), 0 warnings/overfulls.")

tbls = sorted((paper / "tables").glob("*.tex"))
if len(tbls) != 14:
    raise RuntimeError(f"Expected 14 auto-generated LaTeX tables, found {len(tbls)}")
for tbl in tbls:
    if tbl.stat().st_size == 0:
        raise RuntimeError(f"Empty LaTeX table: {tbl}")
print(f"[PASS] All {len(tbls)} auto-generated LaTeX tables verified non-empty.")

for jf in sorted((root / "data").glob("*.json")):
    json.loads(jf.read_text(encoding="utf-8"))
print("[PASS] All bundled JSON artifacts parse cleanly.")
PYEOF

echo "[6/6] All clean-room verification gates PASSED."
