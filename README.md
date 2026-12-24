# Exact Exponential Ambiguity and Optimal Depth-Six Recovery from Boundary Matrix Moments in Balanced Coupled Chains

<p align="left">
  <a href="https://doi.org/10.5281/zenodo.25582932"><img alt="Zenodo DOI v4.1.0" src="https://img.shields.io/badge/Zenodo_v4.1.0-10.5281%2Fzenodo.25582932-1682d4?style=flat-square"></a>
  <a href="https://doi.org/10.5281/zenodo.25518880"><img alt="Zenodo Concept DOI" src="https://img.shields.io/badge/Concept_DOI-10.5281%2Fzenodo.25518880-0f766e?style=flat-square"></a>
  <img alt="Core Lean 4" src="https://img.shields.io/badge/Core_Lean_4-v4.36.0_%E2%80%A2_76_Theorems-6d28d9?style=flat-square">
  <img alt="Zero Mathlib" src="https://img.shields.io/badge/Dependencies-Zero_Mathlib_%E2%80%A2_Pure_Stdlib-1f2937?style=flat-square">
  <a href="LICENSE"><img alt="License" src="https://img.shields.io/badge/License-MIT_(code)_%2F_CC--BY--4.0_(paper)-4b5563?style=flat-square"></a>
</p>

**Author:** Dustin Reed (OmniForge Labs, `research@omniforge.biz`, ORCID: [`0009-0001-3463-3143`](https://orcid.org/0009-0001-3463-3143))<br>
**Target Venue:** *SIAM Journal on Matrix Analysis and Applications* (SIMAX) *(submitted manuscript; not yet externally peer reviewed)*<br>
**Archival Release:** Version 4.1.0 [`10.5281/zenodo.25582932`](https://doi.org/10.5281/zenodo.25582932) | Concept DOI [`10.5281/zenodo.25518880`](https://doi.org/10.5281/zenodo.25518880) *(earlier versions: [v4.0.0](https://doi.org/10.5281/zenodo.25567263), [v3.0.0](https://doi.org/10.5281/zenodo.25558672), [v2.1.2](https://doi.org/10.5281/zenodo.25552854), [v1.0.0](https://doi.org/10.5281/zenodo.25518881))*

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/overview-dark.png">
    <source media="(prefers-color-scheme: light)" srcset="assets/overview-light.png">
    <img alt="Sharp Phase Transition: Depth-5 Exponential Ambiguity to Depth-6 Unique Recovery in Balanced Coupled Chains" src="assets/overview-light.png" width="100%">
  </picture>
</p>

---

## Overview

This clean-room companion repository mirrors the immutable **Zenodo v4.1.0** verification archive for our SIMAX manuscript on recovering an unknown $u \times L$ coupling block $H$ inside a structured symmetric coupled-chain matrix $M(H)$ solely from leading boundary matrix moments $R_0, \dots, R_K$ (with $R_k = P M(H)^k P^\top$).

While unconditional division-free Krylov peeling requires sharp worst-case depth $K_{\mathrm{worst}} = L + 2$, exploiting the known unit chain reduces generic rational recovery to order $L - u + 2$ for every $u \ge 2$ and $L \ge u + 4$. Along the balanced family **$L = u + 4$**, this creates a sharp algebraic and geometric phase transition between depth **5** and depth **6**.

### Main Results at a Glance

| Regime / Question | Main Theorem | Verification Artifacts |
|---|---|---|
| **Depth $K = 5$ (Complex)** | Exact generic complex fiber degree $\deg_{\mathbb{C}}(F_5) = 4^u$ via a regular pencil of two quadrics | Core Lean 4 (`SharedAxisDepthFive.lean`), exact $\mathbb{Q}/\mathbb{F}_p$ Gröbner & 65-digit `mpmath` checks |
| **Depth $K = 5$ (Positive Real)** | $2^{2u-1}$ strictly positive regular preimages on one open region vs. $\le 4$ on another in $U_{\mathrm{good}}$ | Core Lean 4 (`SharedAxisDepthFive.lean`), `verify_depth_five_v4.py` |
| **Depth $K = 5$ (Singular)** | Smooth $(u-1)$-dimensional strictly positive rank-one singular fibers sharing $R_0,\dots,R_5$ | Core Lean 4 (Part 6), `verify_positive_singular_fibers.py` |
| **Depth $K = 6$ (Rational Recovery)** | Constant-depth $O(u^3)$ exact rational recovery from $(R_0,\dots,R_5,m_6)$ ($L_6$-free) and full $R_6$ | Core Lean 4 (`SharedAxis*.lean`), `verify_all_u_k5.py`, `verify_op_counts.py` |
| **Depth $K = 6$ (Single Scalar)** | Over any infinite field ($\mathrm{char} \ne 2$), any fixed nonzero scalar $\ell m_6$ generically recovers $H$ | Core Lean 4 (`SharedAxisDepthFive.lean`), `verify_depth_five_v4.py` |
| **Obstructions & Hankel Rank** | Unified positive integer Householder pairs for all $u \ge 2$; unimodular $\det D_u = -1$ and $`\det((\mathcal{H}_0)_{J_u,J_u}) = +1`$ over every field | Core Lean 4 (Part 7), `verify_hankel_rank_all_u.py`, archived Bareiss certs (`CE-1–CE-8`) |
| **Noisy & Continuous-Time Probing** | Stabilized constant-depth recovery vs. local linearized Gaussian Cramér–Rao references & fixed-time probing | `numerical_stability.py`, `time_domain_tomography.py`, auto-generated tables & vector figures |

---

## Quick-Start Verification

### 1. One-Command Clean-Room Full Verification (~5 min single-threaded)

```bash
LEAN_NUM_THREADS=1 bash verify_all.sh
```

Requires `leanprover/lean4:v4.36.0`, `pdflatex`/`bibtex`, and the packages in [`python/requirements.txt`](python/requirements.txt) (`numpy`, `scipy`, `matplotlib`, `sympy==1.14.0`, `mpmath==1.3.0`). Runs:

1. Cryptographic checksum verification (`sha256sum -c SHA256SUMS`),
2. From-scratch `lake build` + `lake env leanchecker --fresh` on all four zero-Mathlib Core Lean 4 modules,
3. All four pure-stdlib exact verifiers under both `python3 -I` and `python3 -IO` (with live tamper rejections), `independent_verifier.py` under `-IO`, and `reproduce_verification.py` (with `--require-deps` enforced on symbolic/65-digit cross-checks),
4. Full `make pdf` LaTeX/BibTeX build enforcing zero warnings and zero overfull/underfull boxes, and
5. PDF, 14-table parity, and JSON consistency checks.

### 2. Minimal Verification (Without SymPy / mpmath)

```bash
cd python && PYTHONPATH=. python3 reproduce_verification.py --minimal
```

### 3. Full Deterministic Benchmark & Figure Regeneration (~6–7 min single-threaded)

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

## Repository Structure

- **[`lean/`](lean/)** — Standalone **zero-Mathlib** Core Lean 4 formalization (`leanprover/lean4:v4.36.0`, zero `sorry`, zero `native_decide`, zero custom axioms; **76 principal audited theorems**, **328 declarations**, **9,026 lines**):
  - `SharedAxis.lean` (1,006 lines, 12 principal theorems)
  - `SharedAxisGeneral.lean` (2,811 lines, 16 principal theorems)
  - `SharedAxisAllU.lean` (1,473 lines, 18 principal theorems)
  - `SharedAxisDepthFive.lean` (3,736 lines, 30 principal theorems: $\alpha_6$ redundancy, quadric-pencil isotropy, $L_X^{-1} N L_X$ block conjugation, Krylov recovery, $\mathrm{GL}_u$ equivariance, unified positive Householder family, rank-one positive singular fibers, and unimodular Hankel-rank witnesses $D_u^{-1}$ and $(D_u^\top D_u)^{-1}$ over every commutative ring)
- **[`python/`](python/)** — Clean-room verification, table-generation, and benchmark suite:
  - **Pure-stdlib exact verifiers** (zero third-party imports, zero `float`, zero `assert`, byte-identical under `-I` and `-IO`, live tamper checks): `verify_all_u_k5.py`, `verify_depth_five_v4.py`, `verify_positive_singular_fibers.py`, `verify_hankel_rank_all_u.py`
  - **Independent reference verifier:** `independent_verifier.py` (zero imports from `shared_axis_companion`; checks exact witnesses, genericity across all $(u, L)$, archived v2/v3 Bareiss determinants for $u = 2,\dots,6$, broken-chain $V_4$, and **CE-1–CE-8**)
  - **Symbolic & high-precision cross-checks:** `verify_depth_five_symbolic_v4.py` (`sympy==1.14.0`, `mpmath==1.3.0`; exact $\mathbb{Q}/\mathbb{F}_p$ Gröbner counts $4, 16$, degree-16 minimal polynomials including $(1, i)$, and 65-digit checks)
  - **Build & benchmarks:** `verify_op_counts.py`, `test_determinism.py`, `generate_tables.py` (14 auto-generated `.tex` files with `--check` parity), `reproduce_verification.py`, and `shared_axis_companion/{numerical_stability,time_domain_tomography,generate_figures}.py`
- **[`paper/`](paper/)** — Official SIAM LaTeX2e sources (`siamart/siamart251216.cls`, `siamart/siamplain.bst`, LPPL fallbacks in `texfallback/`), `manuscript.tex` / `manuscript.pdf`, `supplement.tex` / `supplement.pdf`, 14 auto-generated `tables/*.tex`, 4 vector `figures/*.pdf`, and primary-source verified `references.bib` (42 references, 0 warnings).
- **[`data/`](data/)** — Verified JSON artifacts plus untouched archival v1.0.0 datasets in `data/v1_archived/`.
- **[`viz/`](viz/)** — Offline HTML5 explorer (`index.html`, `shared_axis_bundle.json`).
- **[`assets/`](assets/)** — Light and dark README overview diagrams (`overview-light.png`, `overview-dark.png`).
- **[`verify_all.sh`](verify_all.sh)** & **[`SHA256SUMS`](SHA256SUMS)** — One-command clean-room verification pipeline and checksum manifest.

---

## Archival Parity & Citation

- **Frozen archival tag [`v4.1.0`](https://github.com/OmniForge-Labs/shared-axis-moment-recovery/releases/tag/v4.1.0)** is byte-for-byte identical (`78/78` `SHA256SUMS`) to published Zenodo Version 4.1.0 ([`10.5281/zenodo.25582932`](https://doi.org/10.5281/zenodo.25582932)).
- **`main`** preserves every code, Lean 4, data, table, figure, and paper file byte-identically to `v4.1.0` and only improves GitHub README formatting and overview graphics (with `README.md`'s checksum updated in `SHA256SUMS`).

```bibtex
@misc{Reed2026v41,
  author       = {Dustin Reed},
  title        = {Exact Exponential Ambiguity and Optimal Depth-Six Recovery from Boundary Matrix Moments in Balanced Coupled Chains (Version 4.1.0)},
  howpublished = {Zenodo},
  year         = {2026},
  doi          = {10.5281/zenodo.25582932},
  note         = {Concept DOI: 10.5281/zenodo.25518880}
}
```

---

## Licensing

Component-specific open licenses apply (see [`LICENSE`](LICENSE)):

- **Manuscript, supplement, figures, documentation, metadata, datasets, and visualizer (`paper/manuscript.*`, `paper/supplement.*`, `paper/shared_header.tex`, `paper/references.bib`, `paper/tables/*`, `paper/figures/*`, `data/*`, `viz/*`, `assets/*`, `README.md`, `CITATION.cff`, `SHA256SUMS`):** Creative Commons Attribution 4.0 International ([`LICENSE-CC-BY-4.0`](LICENSE-CC-BY-4.0)).
- **Standalone Lean 4 proofs and Python/shell/build verification code (`lean/*`, `python/*`, `paper/Makefile`, `verify_all.sh`):** MIT License ([`LICENSE-MIT`](LICENSE-MIT)).
- **Bundled third-party LaTeX classes & CTAN fallbacks (`paper/siamart/*`, `paper/texfallback/*`):** Unmodified SIAM `siamart251216` distribution and LPPL 1.3c CTAN packages under their respective upstream licenses.
