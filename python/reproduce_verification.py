#!/usr/bin/env python3
"""Master standalone clean-room verification & smoke-test script (v4.1.0).

Fast verification suite (distinct from full multi-minute benchmark regeneration
scripts `numerical_stability.py` and `time_domain_tomography.py`).
Pass `--minimal` to allow skipping optional SymPy/mpmath symbolic checks; default
(full release mode) requires SymPy/mpmath and fails closed if missing.
Independently verifies:
  1. Independent reference verifier (`independent_verifier.py` — zero shared imports
     from `shared_axis_companion`, imports NumPy for float64 forward-model cross-check,
     non-strippable RuntimeError checks; standardized Householder U_reg membership and
     Bareiss integer determinants for u=2..6, plus all 8 counterexamples CE-1..CE-8).
  2. Pure-stdlib all-u depth-5 non-identifiability verifier (`verify_all_u_k5.py` under
     both `python3 -I` and `python3 -IO`).
  3. Pure-stdlib v4 depth-5 & partial depth-6 exact verifier (`verify_depth_five_v4.py` under
     both `python3 -I` and `python3 -IO`).
  4. Pure-stdlib v4.1 positive-dimensional rank-1 singular fiber & unbalanced K=6 local-ID
     verifier (`verify_positive_singular_fibers.py` under `-I` and `-IO`).
  5. Pure-stdlib v4.1 all-u unimodular Hankel-rank & block-Lanczos / Remark 5.2 verifier
     (`verify_hankel_rank_all_u.py` under `-I` and `-IO`).
  6. Separate symbolic/65-digit verifier (`verify_depth_five_symbolic_v4.py` under `-O`,
     with `--require-deps` unless `--minimal` is passed).
  7. Standalone exact-rational operation-count verifier (`verify_op_counts.py`).
  8. Two-fresh-process PYTHONHASHSEED cross-process determinism test (`test_determinism.py`).
  9. Byte-for-byte parity check of all 14 auto-generated LaTeX tables (`generate_tables.py --check`).
 10. Analytical moment Jacobian & Daleckii-Krein spectral Jacobian vs. finite differences.
 11. Fast Gaussian smoke tests & vector PDF figure regeneration from bundled v2 JSON data.
"""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import tempfile

import numpy as np

from shared_axis_companion.numerical_stability import (
    MIXED_EXAMPLE,
    build_M_float64,
    evaluate_ensemble,
    gen_near_vanishing_beta_family,
    gen_rank2_singular_tail_family,
    gen_well_conditioned_family,
    observe_and_jacobian_float64,
)
from shared_axis_companion.time_domain_tomography import (
    add_time_domain_noise,
    classical_time_domain_crlb,
    decode_time_domain_methods,
    estimate_rho_from_G,
    evaluate_chebyshev_qsp_ensemble,
    simulate_and_jacobian_time_domain,
    simulate_time_domain,
)
from shared_axis_companion import generate_figures as gf


def run_standalone_subchecks(minimal: bool = False) -> None:
    py_dir = Path(__file__).resolve().parent
    sym_cmd = [sys.executable, "-O", str(py_dir / "verify_depth_five_symbolic_v4.py")]
    if not minimal:
        sym_cmd.append("--require-deps")
    for cmd in (
        [sys.executable, "-IO", str(py_dir / "independent_verifier.py")],
        [sys.executable, "-I", str(py_dir / "verify_all_u_k5.py")],
        [sys.executable, "-IO", str(py_dir / "verify_all_u_k5.py")],
        [sys.executable, "-I", str(py_dir / "verify_depth_five_v4.py")],
        [sys.executable, "-IO", str(py_dir / "verify_depth_five_v4.py")],
        [sys.executable, "-I", str(py_dir / "verify_positive_singular_fibers.py")],
        [sys.executable, "-IO", str(py_dir / "verify_positive_singular_fibers.py")],
        [sys.executable, "-I", str(py_dir / "verify_hankel_rank_all_u.py")],
        [sys.executable, "-IO", str(py_dir / "verify_hankel_rank_all_u.py")],
        sym_cmd,
        [sys.executable, str(py_dir / "verify_op_counts.py")],
        [sys.executable, str(py_dir / "test_determinism.py")],
        [sys.executable, str(py_dir / "generate_tables.py"), "--check"],
    ):
        proc = subprocess.run(cmd, check=True, capture_output=True, text=True)
        out = proc.stdout.strip()
        if not minimal and "[SKIP]" in out:
            raise RuntimeError(f"Full release verification refused skipped subcheck: {cmd} -> {out}")
        print(out)


def check_jacobians() -> None:
    rng = np.random.default_rng(2026)
    H = rng.uniform(-1.5, 1.5, size=(3, 7))
    w = np.linspace(1.0, 0.3, 7)
    _, _, Jm = observe_and_jacobian_float64(H, 6, block_weights=w)
    eps = 1e-6
    Jm_fd = np.zeros_like(Jm)
    for idx in range(21):
        i, j = divmod(idx, 7)
        Hp, Hm = H.copy(), H.copy()
        Hp[i, j] += eps
        Hm[i, j] -= eps
        Jm_fd[:, idx] = (observe_and_jacobian_float64(Hp, 6, w)[1] - observe_and_jacobian_float64(Hm, 6, w)[1]) / (2 * eps)
    assert np.linalg.norm(Jm - Jm_fd) / np.linalg.norm(Jm_fd) < 1e-8

    op_norm = float(np.linalg.norm(build_M_float64(H), 2))
    times = np.linspace(0.2 / op_norm, 6.0 / op_norm, 12)
    gamma = 0.08 * op_norm
    _, _, Jt = simulate_and_jacobian_time_domain(H, times, gamma=gamma)
    eps_t = 3e-6
    Jt_fd = np.zeros_like(Jt)
    for idx in range(21):
        i, j = divmod(idx, 7)
        Hp, Hm = H.copy(), H.copy()
        Hp[i, j] += eps_t
        Hm[i, j] -= eps_t
        Jt_fd[:, idx] = (simulate_and_jacobian_time_domain(Hp, times, gamma)[1] - simulate_and_jacobian_time_domain(Hm, times, gamma)[1]) / (2 * eps_t)
    assert np.linalg.norm(Jt - Jt_fd) / np.linalg.norm(Jt_fd) < 1e-8
    print("[PASS] Analytical moment & Daleckii-Krein spectral Jacobians verified vs. finite differences (< 1e-8)")


def check_remediated_gaussian_benchmarks() -> None:
    rng = np.random.default_rng(2026)
    vb = gen_near_vanishing_beta_family(8, rng)
    r2 = gen_rank2_singular_tail_family(8, rng)
    ev_vb = evaluate_ensemble(vb, 1e-8, noise_model="relative_per_moment", trials_per_matrix=2, seed=11)
    ev_r2 = evaluate_ensemble(r2, 1e-8, noise_model="relative_per_moment", trials_per_matrix=2, seed=12)
    assert ev_vb["methods"]["k6_spectral_lm"]["pass_1e3_rate"] >= 0.95
    assert ev_r2["methods"]["k6_spectral_lm"]["pass_1e3_rate"] >= 0.95
    assert ev_r2["methods"]["k6_ref_float"]["pass_1e3_rate"] == 0.0

    mats60 = gen_well_conditioned_family(6, 10, 4, rng)
    ev_60 = evaluate_ensemble(
        mats60, 1e-8, noise_model="physical_normalized_additive", trials_per_matrix=2, seed=13,
        include_k8=False, estimator_rho_mode="observable_R4",
    )
    assert ev_60["methods"]["k6_spectral_lm"]["pass_1e3_rate"] == 1.0
    assert ev_60["methods"]["col_by_col_kL2"]["median_rel_err"] > 1e-1

    # Continuous-time 60-link check with true i.i.d. complex symmetric Gaussian noise & observable ESPRIT rho
    H60 = mats60[0]
    op_norm = float(np.linalg.norm(build_M_float64(H60), 2))
    times = np.linspace((12.0 / op_norm) / 64, 12.0 / op_norm, 64)
    gamma = 0.05 * op_norm
    G_noisy = add_time_domain_noise(simulate_time_domain(H60, times, gamma=gamma), 1e-5, rng)
    rho_esp = estimate_rho_from_G(G_noisy, times, gamma=gamma)
    cr = classical_time_domain_crlb(H60, times, gamma, 1e-5)
    res = decode_time_domain_methods(G_noisy, times, 6, 10, rho_esp, gamma=gamma, ridge=1e-5, rng=rng, n_random_restarts=3)
    err_k6 = float(np.linalg.norm(res["K6_JA_dkLM"].H - H60, "fro") / np.linalg.norm(H60, "fro"))
    err_r = float(np.linalg.norm(res["Rand3_dkLM"].H - H60, "fro") / np.linalg.norm(H60, "fro"))
    assert err_k6 < 1e-4 and err_r > 1e-1

    # Genuinely fixed-time (T=2.0), fixed-damping (Gamma=0.08) smoke test (zero ground-truth ||M||_2 anywhere)
    times_fix = np.linspace(2.0 / 64, 2.0, 64)
    G_fix = add_time_domain_noise(simulate_time_domain(H60, times_fix, gamma=0.08), 1e-5, rng)
    rho_fix = estimate_rho_from_G(G_fix, times_fix, gamma=0.08)
    res_fix = decode_time_domain_methods(G_fix, times_fix, 6, 10, rho_fix, gamma=0.08, ridge=1e-5, rng=rng, n_random_restarts=3)
    err_fix = float(np.linalg.norm(res_fix["K6_JA_dkLM"].H - H60, "fro") / np.linalg.norm(H60, "fro"))
    assert err_fix < 1e-4

    # Chebyshev QSP 60-link check (true i.i.d. symmetric Gaussian noise)
    ev_qsp = evaluate_chebyshev_qsp_ensemble(mats60, sigma_noise=1e-6, trials_per_matrix=2, seed=14)
    assert ev_qsp["methods"]["qsp_K6_LM"]["pass_1e3_rate"] == 1.0
    assert ev_qsp["methods"]["qsp_Kw_LM"]["median_rel_err"] > 1e-1
    print(
        f"[PASS] Remediated Gaussian smoke tests: 60-link G(t) with observable ESPRIT rho={rho_esp:.2f} "
        f"(err={err_k6:.2e}, CRLB RMS={cr['classical_crlb_rms_rel_err']:.2e}), fixed-T=2/G=0.08 (err={err_fix:.2e}), & QSP checks"
    )


def check_figure_regeneration() -> None:
    root = Path(__file__).resolve().parents[1]
    data_dir = root / "data"
    num_data = json.loads((data_dir / "numerical_stability_results_v2.json").read_text(encoding="utf-8"))
    time_data = json.loads((data_dir / "time_domain_tomography_results_v2.json").read_text(encoding="utf-8"))
    op_data = json.loads((data_dir / "op_count_audit_v2.json").read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory() as tmp:
        td = Path(tmp)
        gf.make_fig1_topology_v4(td / "fig1.pdf")
        gf.make_fig2_scaling_conditioning(num_data, td / "fig2.pdf")
        gf.make_fig3_continuous_time_crlb(time_data, td / "fig3.pdf")
        gf.make_fig4_exact_op_counts(op_data, td / "fig4.pdf")
        for fn in ("fig1.pdf", "fig2.pdf", "fig3.pdf", "fig4.pdf"):
            assert (td / fn).stat().st_size > 10_000
    print("[PASS] All 4 publication vector PDF figures regenerated cleanly from deterministic v2 JSON data")


def main() -> None:
    minimal = "--minimal" in sys.argv
    run_standalone_subchecks(minimal=minimal)
    check_jacobians()
    check_remediated_gaussian_benchmarks()
    check_figure_regeneration()
    print("\nALL STANDALONE V4.1.0 COMPANION VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
