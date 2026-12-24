# Exact Exponential Ambiguity and Optimal Depth-Six Recovery from Boundary Matrix Moments in Balanced Coupled Chains (v4.1.0 SIMAX Submission Package)

**Author:** Dustin Reed (Omniforge Labs, `research@omniforge.biz`, ORCID: [`0009-0001-3463-3143`](https://orcid.org/0009-0001-3463-3143))<br>
**Target Venue:** *SIAM Journal on Matrix Analysis and Applications* (SIMAX) *(revised submission manuscript; not yet externally peer reviewed)*<br>
**Version 4.1.0 DOI:** [`10.5281/zenodo.25582932`](https://doi.org/10.5281/zenodo.25582932) | **Zenodo Concept DOI:** [`10.5281/zenodo.25518880`](https://doi.org/10.5281/zenodo.25518880) (refines archived Version 4.0.0: [`10.5281/zenodo.25567263`](https://doi.org/10.5281/zenodo.25567263); earlier archival versions: Version 3.0.0 [`10.5281/zenodo.25558672`](https://doi.org/10.5281/zenodo.25558672), Version 2.1.2 [`10.5281/zenodo.25552854`](https://doi.org/10.5281/zenodo.25552854), Version 1.0.0 [`10.5281/zenodo.25518881`](https://doi.org/10.5281/zenodo.25518881))

This clean-room companion archive contains everything required to independently verify every theorem (including exact complex generic degree $\deg_{\mathbb{C}}(F_5) = 4^u$, exponential strictly positive regular ambiguity $2^{2u-1}$ alongside a $\le 4$ variation region in $U_{\mathrm{good}}$, rank-one $(u-1)$-dimensional strictly positive singular fibers, $L_6$-free rational recovery for all $u$ from $(R_0,\dots,R_5, m_6)$ at $O(u^3)$ field arithmetic cost, single-scalar generic recovery from $(F_5, \ell m_6)$, unified strictly positive integer Householder obstructions for all $u \ge 2$, and the constructive unimodular Hankel-rank separation from unstructured realization over every field for all $u$), counterexample (CE-1–CE-8), pure-stdlib exact rational/integer certificate, symbolic Gröbner and 65-digit numerical cross-check, archived v2/v3 standardized Bareiss certificate ($u = 2,\dots,6$), exact-rational operation count, deterministic floating-point and simulated continuous-time/fixed-time benchmark, auto-generated LaTeX table, vector PDF figure, Core Lean 4 formal proof, and SIMAX-formatted manuscript + companion supplementary materials—with zero private dependencies.

---

## Archive Structure

- **`paper/`**: Official SIAM LaTeX2e submission package (`siamart/siamart251216.cls`, `siamart/siamplain.bst`, optional LPPL CTAN minimal-TeX-Live fallback `.sty` files in `texfallback/`):
  - `manuscript.tex` $\to$ `manuscript.pdf` (31 pages in SIAM review layout; all core theorem proofs appear in full; readable full-width vector figures with 7.4–8.6 pt minimum rendered non-subscript labels; 0 warnings/overfulls).
  - `supplement.tex` $\to$ `supplement.pdf` (13 pages; Index of Supplementary Materials, Algorithms SM1.1–SM1.2, generator selection bounds, exact op-count table & Figure SM1, exact Bareiss determinants & 64-digit continuations, Householder/Gröbner/65-digit/v4.1.0 exact certificates for all $u$, archived v2/v3 Householder pairs & Bareiss determinants, CE-1–CE-8 catalog, v3.0.0 $\to$ v4.0.0 $\to$ v4.1.0 theorem numbering map, complete 76-theorem Core Lean 4 inventory, Hann-FFT vs. Block-Hankel ESPRIT audit, fixed-time/fixed-damping results, and Chebyshev/QSP scaling).
  - `tables/*.tex` — all **13** numbered manuscript and supplement tables plus the archived matrix catalog (**14** auto-generated `.tex` files total), generated directly from verified JSON artifacts by `python/generate_tables.py`.
  - `figures/*.pdf` — publication-grade vector PDF figures (`fig1..fig4`), regenerated cleanly by `python/shared_axis_companion/generate_figures.py`.
  - `references.bib` — primary-source verified BibTeX (42 references, all cited, 0 BibTeX warnings).
- **`lean/`**: Standalone **zero-Mathlib** Core Lean 4 formalization (`leanprover/lean4:v4.36.0`, `lakefile.toml` v0.4.1, zero `sorry`, zero `native_decide`, zero custom axioms; **76 principal audited theorems**, **328 `theorem` declarations**, **9,026 lines** total):
  - `SharedAxis.lean` (1,006 lines, 31 theorems, 12 principal — preserved byte-for-byte from v3.0.0/v4.0.0),
  - `SharedAxisGeneral.lean` (2,811 lines, 148 theorems, 16 principal — preserved byte-for-byte from v3.0.0/v4.0.0),
  - `SharedAxisAllU.lean` (1,473 lines, 54 theorems, 18 principal — preserved byte-for-byte from v3.0.0/v4.0.0), and
  - `SharedAxisDepthFive.lean` (3,736 lines, 95 theorems, 30 principal — certifying $\alpha_6$ redundancy, quadric-pencil isotropy & witness block-diagonalization, $L_X^{-1} N L_X$ block conjugation, Krylov intertwining & recovery, $\mathrm{GL}_u$ equivariance, the complete algebraic core of the unified positive integer Householder family for all $u \ge 2$, plus v4.1.0 Parts 6–7: rank-one positive-fiber reduction & positive integer pair for all $u$, and the unimodular Hankel-rank witness $D_u^{-1}$ and $(D_u^T D_u)^{-1}$ over every commutative ring for all $u$).
- **`python/`**: Clean-room Python verification, table-generation, op-count, determinism, and benchmark suite (see `python/requirements.txt` for exact dependency versions):
  - **Pure-stdlib exact verifiers** (zero third-party imports, zero `float`, zero `assert` AST-verified, byte-identical under `python3 -I` and `python3 -IO`, with live tamper rejections):
    - `verify_all_u_k5.py` $\to$ `data/all_u_k5_verification_v3.json` (Theorem 6.1, 5/5 tamper tests),
    - `verify_depth_five_v4.py` $\to$ `data/depth_five_v4_verification.json` (Theorems 6.6–6.9, 6/6 tamper tests),
    - `verify_positive_singular_fibers.py` $\to$ `data/positive_singular_fibers_v4_1.json` (Proposition 6.5 rank-1 positive fibers for $u \in \{2,3,4,5,6,8\}$ + exact rational fat-tail $DF_6$ full-column-rank witnesses for $(2,7),(2,8),(3,8),(3,9)$, 4/4 tamper tests),
    - `verify_hankel_rank_all_u.py` $\to$ `data/hankel_rank_all_u_v4_1.json` (Remark 7.1 Bareiss $\det D_u = -1$ and $`\det((\mathcal{H}_0)_{J_u,J_u}) = +1`$ for $u = 2,\dots,16$, $\mathbb{F}_{2,3,5,101}$ full rank for $u = 2,\dots,12$, exact trailing $2\times 2$ block-Lanczos invisibility through $R_6$ / visibility at $R_7$ for $u = 2,3,4$, and Remark 5.2 for $u = 2,\dots,10$, 4/4 tamper tests).
  - **Independent NumPy-assisted reference verifier:** `independent_verifier.py` (imports NumPy for its float64 conditioning sanity check; zero imports from `shared_axis_companion`; non-strippable `RuntimeError` checks passing under `python3 -IO`) checking exact witnesses, genericity across all $(u, L)$, archived v2/v3 Bareiss determinants (`data/theorem63_certificates_v2.json`), broken-chain $V_4$, and **CE-1–CE-8**.
  - **Symbolic Gröbner & high-precision cross-checks:** `verify_depth_five_symbolic_v4.py` (requires `sympy==1.14.0`, `mpmath==1.3.0`; fail-closed under `--require-deps` in full release verification; zero `assert`) verifying exact $\mathbb{Q}/\mathbb{F}_p$ Gröbner counts ($4, 16$), degree-16 minimal polynomials including $(1, i)$, and 65-digit `mpmath` high-precision numerical cross-checks (`data/depth_five_v4_symbolic.json`).
  - **Build & benchmark scripts:** `verify_op_counts.py`, `test_determinism.py`, `generate_tables.py` (14 auto-generated `.tex` files: 13 numbered tables plus the archived matrix catalog, `--check` parity), `reproduce_verification.py` (full release verification by default; optional `--minimal` skips SymPy/`mpmath`), and `shared_axis_companion/{numerical_stability,time_domain_tomography,generate_figures}.py`.
- **`data/`**: Verified JSON artifacts plus untouched archival v1.0.0 datasets in `data/v1_archived/`.
- **`viz/`**: Offline HTML5 explorer (`index.html`, `shared_axis_bundle.json`).
- **`verify_all.sh`** & **`SHA256SUMS`**: One-command clean-room full release verification pipeline and cryptographic checksum manifest.

---

## Quick-Start Verification

### 1. One-Command Clean-Room Full Release Verification (~5 min single-threaded)

```bash
LEAN_NUM_THREADS=1 bash verify_all.sh
```

Requires `leanprover/lean4:v4.36.0`, `pdflatex`/`bibtex`, and the Python packages in `python/requirements.txt` (`numpy`, `scipy`, `matplotlib`, `sympy==1.14.0`, `mpmath==1.3.0`). Runs: (1) `sha256sum -c SHA256SUMS`, (2) from-scratch `lake build` + `lake env leanchecker --fresh` on all four Lean 4 modules, (3) all four pure-stdlib `-I`/`-IO` verifiers, `independent_verifier.py` under `-IO`, and `reproduce_verification.py` (with `--require-deps` enforced on `verify_depth_five_symbolic_v4.py`), (4) `make pdf` enforcing 0 LaTeX/BibTeX warnings and 0 overfull/underfull boxes, and (5) PDF, 14-table, and JSON consistency checks.

### 2. Minimal Verification (Without SymPy/mpmath)

```bash
cd python && PYTHONPATH=. python3 reproduce_verification.py --minimal
```

### 3. Full Deterministic Benchmark Regeneration (~6–7 min single-threaded)

```bash
cd python
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONPATH=. \
  python3 -c "from shared_axis_companion.numerical_stability import main; main()"
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONPATH=. \
  python3 -c "from shared_axis_companion.time_domain_tomography import main; main()"
python3 generate_tables.py
python3 shared_axis_companion/generate_figures.py
cd ../paper && make clean && make pdf
```

---

## Licensing

Component-specific open licenses apply (see `LICENSE`):
- **Manuscript, supplement, figures, documentation, metadata, datasets, and visualizer (`paper/manuscript.*`, `paper/supplement.*`, `paper/shared_header.tex`, `paper/references.bib`, `paper/tables/*`, `paper/figures/*`, `data/*`, `viz/*`, `README.md`, `CITATION.cff`, `SHA256SUMS`):** Creative Commons Attribution 4.0 International (`LICENSE-CC-BY-4.0`).
- **Standalone Lean 4 proofs and Python/shell/build verification code (`lean/*`, `python/*`, `paper/Makefile`, `verify_all.sh`):** MIT License (`LICENSE-MIT`).
- **Bundled third-party LaTeX classes & CTAN fallbacks (`paper/siamart/*`, `paper/texfallback/*`):** Unmodified SIAM `siamart251216` distribution and LPPL 1.3c CTAN packages under their respective upstream licenses.
