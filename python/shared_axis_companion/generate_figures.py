#!/usr/bin/env python3
"""Generate publication-quality vector PDF figures from deterministic v2 JSON datasets.

Strictly clean-room: reads ONLY saved v2 JSON files in `data/`:
  - numerical_stability_results_v2.json
  - time_domain_tomography_results_v2.json
  - op_count_audit_v2.json
and produces four colorblind-safe, grayscale-legible vector PDFs sized for SIAM
`\textwidth = 5.125 in` so that every rendered label is >= 8.0 pt at full text width:
  - fig1_topology_v4.pdf
  - fig2_scaling_conditioning.pdf
  - fig3_continuous_time_crlb.pdf
  - fig4_exact_op_counts.pdf
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import sys

os.environ.setdefault("MPLCONFIGDIR", "/tmp/mpl_simax_v41")

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch
import numpy as np

# Okabe-Ito colorblind-safe publication palette (distinct markers + linestyles for grayscale legibility)
C_BLUE = "#0072B2"
C_ORANGE = "#E69F00"
C_VERM = "#D55E00"
C_GREEN = "#009E73"
C_PURPLE = "#CC79A7"
C_SKY = "#56B4E9"
C_DARK = "#222222"
C_GRAY = "#555555"

# Sized around 6.0-6.2 in canvas width -> rendered at 5.125 in SIAM \textwidth (~0.83x-0.85x),
# keeping every rendered text element >= 8.0 pt (mpl >= 9.6-10.0 pt).
plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10.2,
    "axes.titlesize": 10.8,
    "axes.labelsize": 10.2,
    "legend.fontsize": 10.0,
    "xtick.labelsize": 10.0,
    "ytick.labelsize": 10.0,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "axes.spines.top": False,
    "axes.spines.right": False,
})


def make_fig1_topology_v4(out_path: Path) -> None:
    """Two stacked full-width panels so every node and mathematical note renders >= 8.2 pt."""
    fig, (ax1, ax2) = plt.subplots(2, 1, figsize=(6.0, 4.55))

    def draw_network(ax, broken: bool, title: str) -> None:
        ax.set_xlim(-0.55, 8.35)
        ax.set_ylim(-0.78, 3.55)
        ax.axis("off")
        ax.set_title(title, fontweight="bold", pad=4, fontsize=10.4)

        S_pos = [(1.35, 3.05), (3.15, 3.05), (4.95, 3.05)]
        U_pos = [(1.35, 2.02), (3.15, 2.02), (4.95, 2.02)]
        S4_pos = (0.0, 0.58)
        W_pos = [(1.0 + j * 1.0, 0.58) for j in range(7)]

        # Unknown couplings H between U and W
        for i, (ux, uy) in enumerate(U_pos):
            for j, (wx, wy) in enumerate(W_pos):
                if not broken and i == 0 and j == 6:
                    # Sparse worst-case witness edge (U_1, W_7): curved cleanly above W_2..W_6 and below right legend
                    ts = np.linspace(0.0, 1.0, 48)
                    cx, cy = 4.20, 1.72
                    px = (1 - ts) ** 2 * ux + 2 * (1 - ts) * ts * cx + ts ** 2 * wx
                    py = (1 - ts) ** 2 * uy + 2 * (1 - ts) * ts * cy + ts ** 2 * wy
                    ax.plot(px, py, color=C_VERM, lw=2.1, ls="-", alpha=0.95, zorder=2)
                elif not broken and i == 0 and j == 0:
                    # Dense shortcut edge (U_1, W_1): length-3 walk S_4 - W_1 - U_1 - S_1
                    ax.plot([ux, wx], [uy, wy], color=C_BLUE, lw=1.6, ls="-.", alpha=0.90, zorder=2)
                else:
                    ax.plot([ux, wx], [uy, wy], color="#B0B0B0", lw=0.65, ls="--", alpha=0.55, zorder=1)

        # Calibrated boundary attachments S_i -- U_i
        for i in range(3):
            col = C_VERM if (not broken and i == 0) else C_DARK
            lw = 2.2 if (not broken and i == 0) else 1.6
            ax.plot([S_pos[i][0], U_pos[i][0]], [S_pos[i][1], U_pos[i][1]], color=col, lw=lw, zorder=3)

        # S_4 -- W_1
        ax.plot([S4_pos[0], W_pos[0][0]], [S4_pos[1], W_pos[0][1]],
                color=(C_DARK if broken else C_VERM), lw=(1.6 if broken else 2.2), zorder=3)

        # Chain edges W_j -- W_{j+1}
        for j in range(6):
            if broken and j == 4:
                mx = 0.5 * (W_pos[4][0] + W_pos[5][0])
                my = W_pos[4][1]
                ax.plot([mx - 0.14, mx + 0.14], [my - 0.22, my + 0.22], color=C_VERM, lw=2.4, zorder=6)
                ax.plot([mx - 0.14, mx + 0.14], [my + 0.22, my - 0.22], color=C_VERM, lw=2.4, zorder=6)
                ax.text(mx - 0.05, my + 0.34, "cut", color=C_VERM, ha="center", va="bottom", fontsize=9.8, fontweight="bold")
                continue
            col = C_DARK if broken else C_VERM
            lw = 1.6 if broken else 2.2
            ax.plot([W_pos[j][0], W_pos[j + 1][0]], [W_pos[j][1], W_pos[j + 1][1]], color=col, lw=lw, zorder=3)

        if broken:
            box = FancyBboxPatch(
                (5.55, 0.06), 1.92, 1.04,
                boxstyle="round,pad=0.06,rounding_size=0.14",
                linewidth=1.5, edgecolor=C_PURPLE, facecolor="#F9EEF4", linestyle="--", zorder=0,
            )
            ax.add_patch(box)
            ax.annotate("", xy=(6.85, 0.92), xytext=(6.15, 0.92),
                        arrowprops=dict(arrowstyle="<->", color=C_PURPLE, lw=1.6, connectionstyle="arc3,rad=-0.26"), zorder=6)
            ax.text(3.65, -0.14,
                    r"Path subgraph $T_L$ isolates $\{W_6, W_7\}$ (still linked to $U$ via $H$): $V_4 = \{\pm I_2, \pm T_2\}$",
                    color="#7B2C5D", ha="center", va="top", fontsize=10.1, fontweight="bold")
            ax.text(3.65, -0.52,
                    r"Action on $[h_6, h_7]$ leaves $R_k(H)$ invariant for every $k \geq 0$ (Sec. 6.5)",
                    color=C_GRAY, ha="center", va="top", fontsize=10.0)
        else:
            ax.text(3.65, -0.14,
                    r"Sparse witness $H = \pm E_{1,7}$: orange length-9 geodesic $S_4$–$W_1$–$\cdots$–$W_7$–$U_1$–$S_1$ ($K_{\mathrm{worst}} = 9$)",
                    color=C_VERM, ha="center", va="top", fontsize=10.2, fontweight="bold")
            ax.text(3.65, -0.52,
                    r"Dense $H$ ($H_{11}\neq 0$): blue link $(U_1, W_1)$ gives length-3 walk $S_4$–$W_1$–$U_1$–$S_1$; tail couples at $K_{\mathrm{sq}} = 6$",
                    color=C_BLUE, ha="center", va="top", fontsize=10.2)

        def node(x, y, label, fc):
            ax.scatter([x], [y], s=420, facecolor=fc, edgecolor="white", linewidth=1.3, zorder=4)
            ax.text(x, y, label, color="white", ha="center", va="center", fontsize=10.2, fontweight="bold", zorder=5)

        for i, (x, y) in enumerate(S_pos):
            node(x, y, f"$S_{i+1}$", C_BLUE)
        node(S4_pos[0], S4_pos[1], "$S_4$", C_BLUE)
        for i, (x, y) in enumerate(U_pos):
            node(x, y, f"$U_{i+1}$", C_ORANGE)
        for j, (x, y) in enumerate(W_pos):
            fc = C_PURPLE if (broken and j >= 5) else C_GREEN
            node(x, y, f"$W_{j+1}$", fc)

        # Right-hand legend labels (placed cleanly above the curved (U_1, W_7) link)
        ax.text(5.85, 3.08, "Probed ports $S$", color=C_BLUE, fontsize=10.4, va="center", fontweight="bold")
        ax.text(5.85, 2.54, "Hidden hubs $U$", color=C_ORANGE, fontsize=10.4, va="center", fontweight="bold")
        if not broken:
            ax.text(5.85, 2.00, "Chain $W$ (green)", color=C_GREEN, fontsize=10.4, va="center", fontweight="bold")
            ax.text(5.85, 1.48, "Block $H$ (dashed)", color=C_GRAY, fontsize=10.4, va="center", fontweight="bold")
        else:
            ax.text(5.85, 1.92, "Cut $T_2$ block", color=C_PURPLE, fontsize=10.4, va="center", fontweight="bold")

    draw_network(ax1, False, "(a) Intact Coupled Chain ($u=3, L=7, d=14$): Sparse Witness vs. Dense $H$")
    draw_network(ax2, True, "(b) Cut Chain ($W_5$–$W_6$ Removed in $T_L$): Infinite-Depth Klein $V_4$ Orbit")

    fig.tight_layout(h_pad=1.0)
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def make_fig2_scaling_conditioning(num_data: dict, out_path: Path) -> None:
    """2x2 layout sized for full SIAM \textwidth with every rendered label >= 8.0 pt."""
    fig, ((ax1, ax2), (ax3, ax4)) = plt.subplots(2, 2, figsize=(6.15, 4.95))

    # (a) Multi-dimension balanced scaling L = u + 4
    bal_dims = [k for k in ("u2_L6", "u3_L7", "u4_L8", "u5_L9", "u6_L10", "u8_L12", "u10_L14", "u12_L16", "u16_L20")
                if k in num_data["dim_scaling"]]
    xs = np.arange(len(bal_dims))
    xlabels = [str(num_data["dim_scaling"][d]["physical_normalized_additive"]["u"]) for d in bal_dims]

    def gser(method: str, stat: str = "median_rel_err"):
        vals = []
        for d in bal_dims:
            m = num_data["dim_scaling"][d]["physical_normalized_additive"]["methods"].get(method)
            vals.append(m[stat] if (m and m[stat] is not None) else np.nan)
        return np.array(vals, dtype=float)

    peel_med = gser("col_by_col_kL2")
    kwlm_med = gser("col_by_col_kL2_lm")
    spj_med = gser("k6_spectral_j")
    k6lm_med = gser("k6_spectral_lm")
    k6lm_p25 = np.array([num_data["dim_scaling"][d]["physical_normalized_additive"]["methods"]["k6_spectral_lm"]["iqr_rel_err"][0] for d in bal_dims])
    k6lm_p75 = np.array([num_data["dim_scaling"][d]["physical_normalized_additive"]["methods"]["k6_spectral_lm"]["iqr_rel_err"][1] for d in bal_dims])
    k6lm_pass = [num_data["dim_scaling"][d]["physical_normalized_additive"]["methods"]["k6_spectral_lm"]["pass_1e3_rate"] * 100.0 for d in bal_dims]
    cr_med = np.array([num_data["dim_scaling"][d]["physical_normalized_additive"]["classical_crlb_median_rel_err"]["K_sq"] for d in bal_dims])

    ax1.semilogy(xs, peel_med, "o-", color=C_VERM, lw=1.6, ms=4.2, label=r"$K_w$ peel")
    ax1.semilogy(xs, kwlm_med, "s--", color=C_ORANGE, lw=1.4, ms=4.2, label=r"$K_w$+LM")
    ax1.semilogy(xs, spj_med, "^-.", color=C_SKY, lw=1.5, ms=4.2, label="SpecJ")
    ax1.fill_between(xs, k6lm_p25, k6lm_p75, color=C_BLUE, alpha=0.18)
    ax1.semilogy(xs, k6lm_med, "D-", color=C_BLUE, lw=1.9, ms=4.6, label="SpecJ+LM")
    ax1.semilogy(xs, cr_med, "k:", lw=1.5, label="MC med ref")

    for idx_d, p_rate in enumerate(k6lm_pass):
        if p_rate < 99.9:
            if idx_d == len(k6lm_pass) - 2:
                ax1.text(xs[idx_d] - 0.10, k6lm_p25[idx_d] * 0.25, f"{p_rate:.0f}%",
                         ha="center", va="top", fontsize=10.0, color=C_BLUE, fontweight="bold")
            else:
                ax1.text(xs[idx_d] - 0.05, k6lm_p75[idx_d] * 3.5, f"{p_rate:.0f}%",
                         ha="center", va="bottom", fontsize=10.0, color=C_BLUE, fontweight="bold")
    ax1.set_xticks(xs)
    ax1.set_xticklabels(xlabels, fontsize=10.0)
    ax1.set_xlabel(r"Hub count $u$ ($L = u + 4$)", fontsize=10.0)
    ax1.set_ylabel("Rel. Frobenius error", fontsize=10.0)
    ax1.set_title(r"(a) Scaling ($\sigma=10^{-8}$)", fontweight="bold", fontsize=10.5)
    ax1.set_ylim(2e-7, 1e16)
    ax1.grid(True, which="major", alpha=0.25)
    ax1.legend(loc="upper left", ncol=2, frameon=True, framealpha=0.95, fontsize=9.8,
               handlelength=1.3, columnspacing=0.6, handletextpad=0.35, borderpad=0.25)

    # (b) Raw vs. refined wall-clock runtime comparison (ms)
    rt_dims = [d for d in ("u2_L6", "u3_L7", "u4_L8", "u5_L9", "u6_L10", "u8_L12", "u10_L14") if d in num_data["dim_scaling"]]
    rxs = np.arange(len(rt_dims))
    rlabels = [str(num_data["dim_scaling"][d]["physical_normalized_additive"]["u"]) for d in rt_dims]

    def gwall(method: str):
        return [num_data["dim_scaling"][d]["physical_normalized_additive"]["methods"][method]["median_wall_ms"] for d in rt_dims]

    ax2.semilogy(rxs, gwall("col_by_col_kL2"), "o-", color=C_VERM, lw=1.6, ms=4.4, label=r"$K_w$ peel")
    ax2.semilogy(rxs, gwall("k6_spectral_j"), "^-.", color=C_SKY, lw=1.5, ms=4.4, label="SpecJ")
    ax2.semilogy(rxs, gwall("k6_spectral_lm"), "D-", color=C_BLUE, lw=1.9, ms=4.6, label="SpecJ+LM")
    ax2.semilogy(rxs, gwall("col_by_col_kL2_lm"), "s--", color=C_ORANGE, lw=1.6, ms=4.4, label=r"$K_w$+LM")
    ax2.set_xticks(rxs)
    ax2.set_xticklabels(rlabels, fontsize=10.0)
    ax2.set_xlabel(r"Hub count $u$ ($L = u + 4$)", fontsize=10.0)
    ax2.set_ylabel("Median runtime (ms)", fontsize=10.0)
    ax2.set_title("(b) Solver Runtime", fontweight="bold", fontsize=10.5)
    ax2.set_ylim(4e-2, 2.5e2)
    ax2.grid(True, which="major", alpha=0.25)
    ax2.legend(loc="upper left", ncol=2, frameon=True, framealpha=0.92, fontsize=10.0,
               handlelength=1.4, columnspacing=0.7, handletextpad=0.4, borderpad=0.3)

    # (c) (3,7) Adversarial stress families
    fams = ["well_conditioned_dense", "near_vanishing_beta", "ill_conditioned_tail", "rank2_singular_tail"]
    flabels = ["Dense", r"$\beta\approx 0$", "Ill-c.", "Rank-2"]
    key = "physical_normalized_additive__sigma_1e-08"
    bx = np.arange(len(fams))
    w = 0.16
    m_specs = [
        ("col_by_col_kL2", r"$K_w$", C_VERM),
        ("k6_ref_float", r"$1/\beta$", C_ORANGE),
        ("cold_multistart_k6_lm", "Cold-5", C_PURPLE),
        ("k6_spectral_j", "SpecJ", C_SKY),
        ("k6_spectral_lm", "SpecJ+LM", C_BLUE),
    ]
    for idx_m, (mkey, mlbl, col) in enumerate(m_specs):
        vals = [num_data["family_sweeps"][f][key]["methods"][mkey]["median_rel_err"] for f in fams]
        ax3.bar(bx + (idx_m - 2.0) * w, vals, width=w, color=col, label=mlbl, edgecolor="white", linewidth=0.4)
    cr_fams = [num_data["family_sweeps"][f][key]["classical_crlb_median_rel_err"]["K_sq"] for f in fams]
    ax3.plot(bx, cr_fams, "k_", ms=13, mew=1.8, label="MC ref")
    ax3.axhline(1e-3, color=C_GREEN, ls="--", lw=1.2)
    ax3.set_yscale("log")
    ax3.set_ylim(2e-6, 1e12)
    ax3.set_xticks(bx)
    ax3.set_xticklabels(flabels, fontsize=10.0)
    ax3.set_ylabel("Median rel. error", fontsize=10.0)
    ax3.set_title(r"(c) $(3,7)$ Stress Families", fontweight="bold", fontsize=10.5)
    ax3.grid(True, axis="y", alpha=0.25)
    ax3.legend(loc="upper left", ncol=3, frameon=True, framealpha=0.95, fontsize=9.6,
               handlelength=0.9, columnspacing=0.45, handletextpad=0.3, borderpad=0.22)

    # (d) Independent spectral-scale rho robustness at 60 links
    rho_keys = ["est_rho_0.90x", "est_rho_1.00x", "true_1.25x_ref", "est_rho_1.50x", "est_rho_2.00x", "observable_R4_no_truth"]
    rho_lbls = ["0.9", "1.0", "1.25", "1.5", "2.0", r"$\hat{\rho}_{R_4}$"]
    rx = np.arange(len(rho_keys))
    r_k6lm = [num_data["rho_robustness_60links"][k]["methods"]["k6_spectral_lm"]["median_rel_err"] for k in rho_keys]
    r_k6rms = [num_data["rho_robustness_60links"][k]["methods"]["k6_spectral_lm"]["rms_rel_err"] for k in rho_keys]
    r_spj = [num_data["rho_robustness_60links"][k]["methods"]["k6_spectral_j"]["median_rel_err"] for k in rho_keys]
    r_peel = [num_data["rho_robustness_60links"][k]["methods"]["col_by_col_kL2"]["median_rel_err"] for k in rho_keys]
    r_cr = [num_data["rho_robustness_60links"][k]["classical_crlb_rms_rel_err"]["K_sq"] for k in rho_keys]

    ax4.semilogy(rx, r_peel, "o-", color=C_VERM, lw=1.6, ms=4.4, label=r"$K_{12}$ peel")
    ax4.semilogy(rx, r_spj, "^-.", color=C_SKY, lw=1.5, ms=4.4, label="SpecJ")
    ax4.semilogy(rx, r_k6rms, "s--", color=C_ORANGE, lw=1.5, ms=4.4, label="LM RMS")
    ax4.semilogy(rx, r_k6lm, "D-", color=C_BLUE, lw=1.9, ms=4.6, label="LM med")
    ax4.semilogy(rx, r_cr, "k:", lw=1.5, label="CRLB")
    ax4.set_xticks(rx)
    ax4.set_xticklabels(rho_lbls, fontsize=10.0)
    ax4.set_xlabel(r"Weight scale $\rho / \|M\|_2$", fontsize=10.0)
    ax4.set_ylabel("Rel. Frobenius error", fontsize=10.0)
    ax4.set_title(r"(d) $\rho$-Robustness (60 Links)", fontweight="bold", fontsize=10.5)
    ax4.set_ylim(3e-6, 2e4)
    ax4.grid(True, which="major", alpha=0.25)
    ax4.legend(loc="upper left", ncol=2, frameon=True, framealpha=0.94, fontsize=10.0,
               handlelength=1.2, columnspacing=0.6, handletextpad=0.35, borderpad=0.25)

    fig.tight_layout(h_pad=1.2, w_pad=1.2)
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def make_fig3_continuous_time_crlb(time_data: dict, out_path: Path) -> None:
    """2x2 layout sized for full SIAM \textwidth with every rendered label >= 8.0 pt."""
    fig, ((ax1, ax2), (ax3, ax4)) = plt.subplots(2, 2, figsize=(6.15, 4.95))

    fkeys = [k for k in (
        "sim_u2_L6_12links",
        "well_conditioned_3x7",
        "sim_u4_L8_32links",
        "sim_u5_L9_45links",
        "sim_u6_L10_60links",
        "sim_u8_L12_96links",
    ) if k in time_data["family_and_dim"]]
    xlabels = [str(time_data["family_and_dim"][k]["u"]) for k in fkeys]
    xs = np.arange(len(fkeys))

    cr_rms = [time_data["family_and_dim"][k]["classical_crlb_rms_rel_err"] for k in fkeys]
    k6_med = [time_data["family_and_dim"][k]["methods"]["K6_JA_dkLM"]["median_rel_err"] for k in fkeys]
    k6_p25 = [time_data["family_and_dim"][k]["methods"]["K6_JA_dkLM"]["iqr_rel_err"][0] for k in fkeys]
    k6_p75 = [time_data["family_and_dim"][k]["methods"]["K6_JA_dkLM"]["iqr_rel_err"][1] for k in fkeys]
    k6_rms = [time_data["family_and_dim"][k]["methods"]["K6_JA_dkLM"]["rms_rel_err"] or np.nan for k in fkeys]
    kw_med = [
        (
            time_data["family_and_dim"][k]["methods"]["Kw_JA_dkLM"]["median_rel_err"]
            if time_data["family_and_dim"][k]["methods"]["Kw_JA_dkLM"].get("finite_rate", 1.0) == 1.0
            else (time_data["family_and_dim"][k]["methods"]["Kw_JA_dkLM"].get("unconditional_median_rel_err") or np.nan)
        )
        for k in fkeys
    ]
    r3_med = [time_data["family_and_dim"][k]["methods"]["Rand3_dkLM"]["median_rel_err"] or np.nan for k in fkeys]
    k6_mlm = [time_data["family_and_dim"][k]["methods"]["K6_JA_mLM"]["median_rel_err"] or np.nan for k in fkeys]

    ax1.semilogy(xs, kw_med, "o-", color=C_VERM, lw=1.6, ms=4.2, label="JA-Peel")
    ax1.semilogy(xs, r3_med, "s--", color=C_PURPLE, lw=1.5, ms=4.2, label="Rand-3")
    ax1.semilogy(xs, k6_mlm, "^-.", color=C_SKY, lw=1.4, ms=4.2, label="mLM")
    ax1.fill_between(xs, k6_p25, k6_p75, color=C_BLUE, alpha=0.18)
    ax1.semilogy(xs, k6_med, "D-", color=C_BLUE, lw=1.9, ms=4.6, label="JA-SpecJ")
    ax1.semilogy(xs, k6_rms, "P:", color=C_ORANGE, lw=1.4, ms=4.5, label="Emp. RMS")
    ax1.semilogy(xs, cr_rms, "k-", lw=1.3, alpha=0.85, label="CRLB RMS")
    ax1.set_xticks(xs)
    ax1.set_xticklabels(xlabels, fontsize=10.0)
    ax1.set_xlabel(r"Hub count $u$ ($L=u+4$)", fontsize=10.0)
    ax1.set_ylabel("Rel. Frobenius error", fontsize=10.0)
    ax1.set_title(r"(a) Continuous $G(t)$ ($\sigma=10^{-5}$)", fontweight="bold", fontsize=10.5)
    ax1.set_ylim(2e-6, 1e12)
    ax1.grid(True, which="major", alpha=0.25)
    ax1.legend(loc="upper left", ncol=2, frameon=True, framealpha=0.95, fontsize=9.7,
               handlelength=1.2, columnspacing=0.5, handletextpad=0.3, borderpad=0.22)

    # (b) Empirical success rates
    bw = 0.26
    p_k6 = [time_data["family_and_dim"][k]["methods"]["K6_JA_dkLM"]["pass_1e3_rate"] * 100.0 for k in fkeys]
    p_kw = [time_data["family_and_dim"][k]["methods"]["Kw_JA_dkLM"]["pass_1e3_rate"] * 100.0 for k in fkeys]
    p_r3 = [time_data["family_and_dim"][k]["methods"]["Rand3_dkLM"]["pass_1e3_rate"] * 100.0 for k in fkeys]
    ax2.bar(xs - bw, p_k6, width=bw, color=C_BLUE, label="JA-SpecJ")
    ax2.bar(xs, p_kw, width=bw, color=C_VERM, label="JA-Peel")
    ax2.bar(xs + bw, p_r3, width=bw, color=C_PURPLE, label="Rand-3")
    for idx_k, pk in enumerate(p_k6):
        ax2.text(xs[idx_k] - bw, pk + 2.5, f"{pk:.0f}", ha="center", va="bottom",
                 fontsize=10.1, color=C_BLUE, fontweight="bold")
    ax2.set_xticks(xs)
    ax2.set_xticklabels(xlabels, fontsize=10.0)
    ax2.set_xlabel(r"Hub count $u$ ($L=u+4$)", fontsize=10.0)
    ax2.set_ylabel(r"Success ($\leq 10^{-3}$, %)", fontsize=10.0)
    ax2.set_ylim(0, 152)
    ax2.set_title("(b) Empirical Success (%)", fontweight="bold", fontsize=10.5)
    ax2.grid(True, axis="y", alpha=0.25)
    ax2.legend(loc="upper center", ncol=3, frameon=True, framealpha=0.95, fontsize=9.6,
               handlelength=0.85, columnspacing=0.45, handletextpad=0.25, borderpad=0.20)

    # (c) Spectral-scale rho robustness (subsampled clean labels)
    r37 = [row for row in time_data["rho_robustness_3x7"] if row.get("rho_mode") != "legacy_hann_fft"]
    r60 = [row for row in time_data["rho_robustness_6x10"] if row.get("rho_mode") != "legacy_hann_fft"]
    keep_idx = [0, 2, 4, 5, 6, 7, 8]  # 0.90, 1.00, 1.10, 1.25, 1.50, 2.00, Obs. ESPRIT
    rx = np.arange(len(keep_idx))
    short_lbls = [".9", "1.0", "1.1", "1.25", "1.5", "2.0", "ESP"]
    e37 = [r37[i]["methods"]["K6_JA_dkLM"]["median_rel_err"] or np.nan for i in keep_idx]
    e60 = [r60[i]["methods"]["K6_JA_dkLM"]["median_rel_err"] or np.nan for i in keep_idx]
    p60 = [r60[i]["methods"]["K6_JA_dkLM"]["pass_1e3_rate"] * 100.0 for i in keep_idx]

    ax3.semilogy(rx, e37, "o-", color=C_BLUE, lw=1.8, ms=4.8, label="(3,7)")
    ax3.semilogy(rx, e60, "D--", color=C_VERM, lw=1.8, ms=4.6, label="(6,10)")
    ax3.axhline(1e-3, color=C_GREEN, ls=":", lw=1.2)
    ax3.axvspan(4.6, 5.4, color=C_VERM, alpha=0.10)
    ax3.text(5.0, 2.5, f"{p60[5]:.0f}%", ha="center", va="bottom", fontsize=10.0, color=C_VERM, fontweight="bold")
    ax3.text(6.15, 2.8e-5, f"{p60[6]:.0f}%", ha="center", va="bottom", fontsize=10.0, color=C_VERM, fontweight="bold")
    ax3.set_xticks(rx)
    ax3.set_xticklabels(short_lbls, fontsize=10.0)
    ax3.set_xlim(-0.45, 6.85)
    ax3.set_xlabel(r"Scale $\rho/\|M\|_2$ / ESPRIT", fontsize=10.0)
    ax3.set_ylabel("Median rel. error", fontsize=10.0)
    ax3.set_title(r"(c) $\rho$ Sweep & ESPRIT", fontweight="bold", fontsize=10.5)
    ax3.set_ylim(1.5e-6, 4e1)
    ax3.grid(True, which="major", alpha=0.25)
    ax3.legend(loc="upper left", frameon=True, framealpha=0.94, fontsize=10.1,
               handlelength=1.4, handletextpad=0.4, borderpad=0.25)

    # (d) Direct Chebyshev QSP scaling
    qdims = [k for k in ("u2_L6", "u3_L7", "u4_L8", "u5_L9", "u6_L10", "u8_L12") if k in time_data["qsp_scaling"]]
    qlabels = [str(time_data["qsp_scaling"][d]["sigma_1e-6"]["u"]) for d in qdims]
    qx = np.arange(len(qdims))

    def qser(m: str):
        return [time_data["qsp_scaling"][d]["sigma_1e-6"]["methods"][m]["median_rel_err"] or np.nan for d in qdims]

    qk6_p25 = [time_data["qsp_scaling"][d]["sigma_1e-6"]["methods"]["qsp_K6_LM"]["iqr_rel_err"][0] for d in qdims]
    qk6_p75 = [time_data["qsp_scaling"][d]["sigma_1e-6"]["methods"]["qsp_K6_LM"]["iqr_rel_err"][1] for d in qdims]
    ax4.semilogy(qx, qser("qsp_Kw_peel"), "o-", color=C_VERM, lw=1.6, ms=4.4, label=r"$K_w$ peel")
    ax4.semilogy(qx, qser("qsp_Kw_LM"), "s--", color=C_ORANGE, lw=1.5, ms=4.4, label=r"$K_w$+LM")
    ax4.semilogy(qx, qser("qsp_K6_specJ"), "^-.", color=C_SKY, lw=1.5, ms=4.4, label=r"$K=6$ SpecJ")
    ax4.fill_between(qx, qk6_p25, qk6_p75, color=C_BLUE, alpha=0.18)
    ax4.semilogy(qx, qser("qsp_K6_LM"), "D-", color=C_BLUE, lw=1.9, ms=4.6, label=r"$K=6$ LM")
    ax4.axhline(1e-3, color=C_GREEN, ls=":", lw=1.2)
    ax4.set_xticks(qx)
    ax4.set_xticklabels(qlabels, fontsize=10.0)
    ax4.set_xlabel(r"Hub count $u$ ($L=u+4$)", fontsize=10.0)
    ax4.set_ylabel("Median rel. error", fontsize=10.0)
    ax4.set_title(r"(d) Chebyshev QSP ($\sigma=10^{-6}$)", fontweight="bold", fontsize=10.5)
    ax4.set_ylim(1e-5, 2e6)
    ax4.grid(True, which="major", alpha=0.25)
    ax4.legend(loc="upper left", ncol=2, frameon=True, framealpha=0.95, fontsize=9.8,
               handlelength=1.2, columnspacing=0.55, handletextpad=0.3, borderpad=0.22)

    fig.tight_layout(h_pad=1.2, w_pad=1.2)
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def make_fig4_exact_op_counts(op_data: dict, out_path: Path) -> None:
    """Two clean panels sized for full SIAM \textwidth with every rendered label >= 8.0 pt."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.05, 3.00))

    m = op_data["mixed_3x7"]
    keys = ["adjugate_hoisted_rank6_k6", "general_hoisted_k6", "unhoisted_k6", "baseline_k9"]
    short_names = ["Adj.+R6", "Hoist.", "Direct", "Peel $K_9$"]
    lbls = [f"{nm}\n({m[k]['decoder']['max_den_bits']}b)" for nm, k in zip(short_names, keys)]
    dec_ops = [m[k]["decoder"]["total_ops"] for k in keys]
    rep_ops = [m[k]["replay"]["total_ops"] for k in keys]
    xs = np.arange(len(keys))
    ax1.bar(xs, dec_ops, width=0.55, color=C_BLUE, label="Decoder")
    ax1.bar(xs, rep_ops, width=0.55, bottom=dec_ops, color=C_SKY, label="Replay")
    for idx_k in range(len(keys)):
        tot = dec_ops[idx_k] + rep_ops[idx_k]
        ax1.text(xs[idx_k], tot + 60, f"{tot:,}", ha="center", va="bottom", fontsize=10.1, fontweight="bold")
    ax1.set_xticks(xs)
    ax1.set_xticklabels(lbls, fontsize=10.0)
    ax1.set_ylabel("Exact rational ops", fontsize=10.0)
    ax1.set_ylim(0, 3150)
    ax1.set_title("(a) $(3,7)$ Exact Op Audit", fontweight="bold", fontsize=10.5)
    ax1.grid(True, axis="y", alpha=0.25)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=10.0, borderpad=0.25)

    rows = op_data["balanced_scaling"]
    bx = np.arange(len(rows))
    blbls = [f"u={r['u']}" for r in rows]
    sq_tot = [r["sq_total"] for r in rows]
    bl_tot = [r["baseline_total"] for r in rows]
    w = 0.36
    ax2.bar(bx - w / 2, sq_tot, width=w, color=C_BLUE, label=r"$K=6$ hoist")
    ax2.bar(bx + w / 2, bl_tot, width=w, color=C_VERM, label=r"$K_w$ peel")
    for idx_r, r in enumerate(rows):
        ax2.text(bx[idx_r], max(sq_tot[idx_r], bl_tot[idx_r]) * 1.05, f"{r['speedup_ratio']:.1f}×",
                 ha="center", va="bottom", fontsize=10.1, fontweight="bold", color=C_DARK)
    ax2.set_xticks(bx)
    ax2.set_xticklabels(blbls, fontsize=10.0)
    ax2.set_ylabel("Exact rational ops", fontsize=10.0)
    ax2.set_ylim(0, max(bl_tot) * 1.28)
    ax2.set_title(r"(b) $L=u+4$ Scaling", fontweight="bold", fontsize=10.5)
    ax2.grid(True, axis="y", alpha=0.25)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=10.0, borderpad=0.25)

    fig.tight_layout(w_pad=1.2)
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    root = Path(__file__).resolve().parents[2]
    data_dir = Path(sys.argv[1]) if len(sys.argv) > 1 else (root / "data")
    fig_dir = Path(sys.argv[2]) if len(sys.argv) > 2 else (root / "paper" / "figures")
    fig_dir.mkdir(parents=True, exist_ok=True)

    num_data = json.loads((data_dir / "numerical_stability_results_v2.json").read_text(encoding="utf-8"))
    time_data = json.loads((data_dir / "time_domain_tomography_results_v2.json").read_text(encoding="utf-8"))
    op_data = json.loads((data_dir / "op_count_audit_v2.json").read_text(encoding="utf-8"))

    make_fig1_topology_v4(fig_dir / "fig1_topology_v4.pdf")
    make_fig2_scaling_conditioning(num_data, fig_dir / "fig2_scaling_conditioning.pdf")
    make_fig3_continuous_time_crlb(time_data, fig_dir / "fig3_continuous_time_crlb.pdf")
    make_fig4_exact_op_counts(op_data, fig_dir / "fig4_exact_op_counts.pdf")
    for fn in (
        "fig1_topology_v4.pdf",
        "fig2_scaling_conditioning.pdf",
        "fig3_continuous_time_crlb.pdf",
        "fig4_exact_op_counts.pdf",
    ):
        p = fig_dir / fn
        print(f"Generated {p.name}: {p.stat().st_size:,} bytes")


if __name__ == "__main__":
    main()
