#!/usr/bin/env python3
"""Two-fresh-process PYTHONHASHSEED cross-process determinism regression test.

Spawns two completely fresh Python subprocesses with distinct PYTHONHASHSEED values
(1 vs. 9999) and single-threaded BLAS, runs deterministic evaluations covering:
  - all 4 adversarial 14D families via SHA-256 `stable_seed_offset`,
  - balanced (6,10) physical-attenuation & observable-R4 rho evaluations,
  - continuous-time G(t) & observable_esprit rho evaluations,
  - Chebyshev QSP evaluations,
and asserts exact equality on EVERY non-timing numerical field!
"""

from __future__ import annotations

import ast
import json
import os
from pathlib import Path
import subprocess
import sys
from typing import Any

WORKER_CODE = r"""
import json, numpy as np
from shared_axis_companion.numerical_stability import (
    MIXED_EXAMPLE, evaluate_ensemble, gen_well_conditioned_family,
    gen_near_vanishing_beta_family, gen_ill_conditioned_tail_family,
    gen_rank2_singular_tail_family, stable_seed_offset, stable_tag_seed,
)
from shared_axis_companion.time_domain_tomography import (
    evaluate_time_ensemble, evaluate_chebyshev_qsp_ensemble,
)

seed = 20261219
rng = np.random.default_rng(seed)
fams = {
    "well_conditioned_dense": gen_well_conditioned_family(3, 7, 4, rng),
    "near_vanishing_beta": gen_near_vanishing_beta_family(4, rng),
    "ill_conditioned_tail": gen_ill_conditioned_tail_family(4, rng),
    "rank2_singular_tail": gen_rank2_singular_tail_family(4, rng),
}
out = {"families": {}, "dim60": {}, "time": {}, "qsp": {}}
for fname, mats in fams.items():
    for nm in ("relative_per_moment", "physical_normalized_additive"):
        out["families"][f"{fname}|{nm}"] = evaluate_ensemble(
            mats, 1e-8, noise_model=nm, trials_per_matrix=2,
            seed=seed + stable_seed_offset(fname, nm, 1e-8),
            include_k8=False,
        )
mats60 = gen_well_conditioned_family(6, 10, 3, rng)
out["dim60"]["obs_r4"] = evaluate_ensemble(
    mats60, 1e-8, noise_model="physical_normalized_additive", trials_per_matrix=2,
    seed=stable_tag_seed(seed, "det_60"), include_k8=False, estimator_rho_mode="observable_R4",
)
out["time"]["esprit_37"] = evaluate_time_ensemble(
    [MIXED_EXAMPLE], T_norm=12.0, gamma_ratio=0.05, sigma_noise=1e-5,
    rho_mode="observable_esprit", n_times=64, trials_per_matrix=2,
    seed=stable_tag_seed(seed, "det_time"), n_random_restarts=3,
)
out["time"]["fixed_T_37"] = evaluate_time_ensemble(
    [MIXED_EXAMPLE], T_norm=None, gamma_ratio=None, T_fixed=2.0, gamma_fixed=0.08,
    sigma_noise=1e-5, rho_mode="observable_esprit", n_times=64, trials_per_matrix=2,
    seed=stable_tag_seed(seed, "det_fixed_time"), n_random_restarts=1,
)
out["qsp"]["u3_L7"] = evaluate_chebyshev_qsp_ensemble(
    [MIXED_EXAMPLE], sigma_noise=1e-6, trials_per_matrix=2,
    seed=stable_tag_seed(seed, "det_qsp"),
)
print(json.dumps(out, sort_keys=True))
"""


def strip_timings(obj: Any) -> Any:
    if isinstance(obj, dict):
        return {
            k: strip_timings(v)
            for k, v in obj.items()
            if "wall_ms" not in k and "elapsed" not in k
        }
    if isinstance(obj, list):
        return [strip_timings(x) for x in obj]
    return obj


def run_worker(hash_seed: str, python_dir: Path) -> dict:
    env = os.environ.copy()
    env["PYTHONHASHSEED"] = hash_seed
    env["PYTHONPATH"] = str(python_dir)
    env["OMP_NUM_THREADS"] = "1"
    env["OPENBLAS_NUM_THREADS"] = "1"
    env["MKL_NUM_THREADS"] = "1"
    env["NUMEXPR_NUM_THREADS"] = "1"
    proc = subprocess.run(
        [sys.executable, "-c", WORKER_CODE],
        env=env,
        capture_output=True,
        text=True,
        check=True,
    )
    return strip_timings(json.loads(proc.stdout))


def main() -> None:
    python_dir = Path(__file__).resolve().parent
    res_1 = run_worker("1", python_dir)
    res_9999 = run_worker("9999", python_dir)
    assert res_1 == res_9999, "Determinism failure: outputs differed between PYTHONHASHSEED=1 and PYTHONHASHSEED=9999!"
    # Also AST-audit all Python source files in public_release/python for bare hash() calls
    bad_hits = []
    for pyf in sorted(python_dir.rglob("*.py")):
        tree = ast.parse(pyf.read_text(encoding="utf-8"), filename=str(pyf))
        for node in ast.walk(tree):
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "hash":
                bad_hits.append(f"{pyf.name}:{node.lineno}")
    assert not bad_hits, f"Found bare Python hash() calls: {bad_hits}"
    print("[PASS] Two-fresh-process PYTHONHASHSEED=1 vs PYTHONHASHSEED=9999 exact-match determinism test passed (0 diffs, 0 bare hash() calls).")


if __name__ == "__main__":
    main()
