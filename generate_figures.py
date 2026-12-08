#!/usr/bin/env python3
"""
Generate publication-quality 3-panel figure `fig_c57_frontier.pdf` and `.png`
(300 DPI, Computer Modern typography) for Cycle 57.
"""

from fractions import Fraction
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def main() -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "mathtext.fontset": "cm",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "legend.fontsize": 8.0,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })

    fig, axes = plt.subplots(1, 3, figsize=(13.6, 4.1), dpi=300)
    plt.subplots_adjust(left=0.055, right=0.985, top=0.86, bottom=0.17, wspace=0.31)

    # ------------------------------------------------------------------
    # Panel (a): Gap closure to c_q(d, 0) across the 5 open regimes
    # ------------------------------------------------------------------
    ax = axes[0]
    labels = [r"$(3, 2)$", r"$(3, d \geq 3)$", r"$(4, 2)$", r"$(4, d \geq 3)$", r"$(5, d \geq 3)$"]
    # Exact gap closed = ((q-1)/q - lam_cXX) / ((q-1)/q - c_q(d,0))
    # Asymptotic c_q(d, 0) at d=2: 16/27, 45/64; at d=3 (tightest ceiling for inf): 416/729, 2835/4096, 11904/15625
    # Using exact finite-d0 gap denominator:
    c0_vals = [16/27, 416/729, 45/64, 2835/4096, 11904/15625]
    ceil_vals = [2/3, 2/3, 3/4, 3/4, 4/5]
    drop_c56 = [3/(7*9), 11/(40*9), 13/(48*16), 9/(26*16), 31/(40*25)]
    drop_c57 = [7/(16*9), 13/(32*9), 11/(36*16), 11/(28*16), 13/(14*25)]

    closed_56 = [100.0 * dc / (cl - c0) for dc, cl, c0 in zip(drop_c56, ceil_vals, c0_vals)]
    closed_57 = [100.0 * dc / (cl - c0) for dc, cl, c0 in zip(drop_c57, ceil_vals, c0_vals)]

    y = np.arange(len(labels))
    h = 0.34
    ax.barh(y - h / 2, closed_56, height=h, color="#9ab8d3", edgecolor="#2b4c7e", linewidth=0.7, label="Cycle 56")
    ax.barh(y + h / 2, closed_57, height=h, color="#1f639b", edgecolor="#0f3557", linewidth=0.7, label="Cycle 57")

    for i, (v56, v57) in enumerate(zip(closed_56, closed_57)):
        ax.text(v56 + 1.2, y[i] - h / 2, f"{v56:.1f}%", va="center", ha="left", fontsize=7.5, color="#2b4c7e")
        ax.text(v57 + 1.2, y[i] + h / 2, f"{v57:.1f}%", va="center", ha="left", fontsize=7.5, fontweight="bold", color="#0f3557")

    ax.set_yticks(y)
    ax.set_yticklabels(labels)
    ax.set_xlim(0, 116)
    ax.set_xlabel(r"Gap Closed to $c_q(d_0, 0)$ (%)")
    ax.set_title("(a) Frontier Gap Closure ($d_0 = 2, 3$)")
    ax.legend(loc="lower right", frameon=True, framealpha=0.92, edgecolor="#cccccc")
    ax.grid(axis="x", linestyle=":", alpha=0.45)

    # ------------------------------------------------------------------
    # Panel (b): q^2 * drop across q and universal milestone staircase
    # ------------------------------------------------------------------
    ax = axes[1]
    qs = [3, 4, 5, 7, 8, 9]
    x_pos = np.arange(len(qs))
    q2_d2 = [7/16, 11/36, 4*25/125, 6/7, 7/8, 8/9]
    q2_d3 = [
        13/32,
        11/28,
        13/14,
        *[float(q**2 * (Fraction(q - 1, q) - Fraction(q - 1, q) * Fraction(q**2 - 1, q**2) * Fraction(q**3 - 1, q**3))) for q in (7, 8, 9)],
    ]

    w = 0.34
    ax.bar(x_pos - w / 2, q2_d2, width=w, color="#d97724", edgecolor="#7c3d0a", linewidth=0.7, label=r"$d = 2$ (Cycle 57)")
    ax.bar(x_pos + w / 2, q2_d3, width=w, color="#198276", edgecolor="#0c463f", linewidth=0.7, label=r"$d \geq 3$ (Cycle 57)")

    ax.axhline(11/36, color="#b84a14", linestyle="--", linewidth=1.2, label=r"Univ. $d \geq 2$: $11/36 \approx 0.306$")
    ax.axhline(11/28, color="#0c5e54", linestyle="-.", linewidth=1.2, label=r"Univ. $d \geq 3$: $11/28 \approx 0.393$")
    ax.axhline(13/48, color="#888888", linestyle=":", linewidth=1.0, label=r"C56 Univ.: $13/48 \approx 0.271$")

    for i, (v2, v3) in enumerate(zip(q2_d2, q2_d3)):
        ax.text(x_pos[i] - w / 2, v2 + 0.018, f"{v2:.3f}", ha="center", va="bottom", fontsize=6.5, rotation=90)
        ax.text(x_pos[i] + w / 2, v3 + 0.018, f"{v3:.3f}", ha="center", va="bottom", fontsize=6.5, rotation=90)

    ax.set_xticks(x_pos)
    ax.set_xticklabels([str(q) for q in qs])
    ax.set_xlabel("Field Size $q$")
    ax.set_ylabel(r"Normalized Drop $q^2(\frac{q-1}{q} - \lambda_q^*(d,1))$")
    ax.set_ylim(0, 1.46)
    ax.set_title("(b) Normalized Universal Thresholds")
    ax.legend(loc="upper center", ncol=2, frameon=True, framealpha=0.95, edgecolor="#cccccc", fontsize=6.9, columnspacing=0.8)
    ax.grid(axis="y", linestyle=":", alpha=0.45)

    # ------------------------------------------------------------------
    # Panel (c): 2D Fiber Duality impact in AG(3,4) & F_5^(d>=3) JBS valley
    # ------------------------------------------------------------------
    ax = axes[2]
    ks4 = np.arange(8, 21)
    # Exact drop for (4, 2) free k=9..20 with vs without 2D fiber duals
    # Without 2D fiber (min of partition dual + int JBS) vs With 2D fiber:
    part42_vals = {
        9: 5/12, 10: 11/28, 11: 13/42, 12: 2/7, 13: 11/42, 14: 19/84,
        15: 4/21, 16: 4/21, 17: 13/84, 18: 11/84, 19: 11/84, 20: 5/42
    }
    fiber42_vals = {9: 32/84, 10: 29/84, 11: 23/84, 12: 21/84, 13: 19/84, 14: 17/84}
    # k=8 exact AG(3,4) free = 35/84; with C56 drop_jp/part:
    p1_old_42 = []
    p1_new_42 = []
    for k in ks4:
        if k == 8:
            p1_old_42.append(35 / 84)
            p1_new_42.append(35 / 84)
        else:
            p_old = part42_vals[k]
            p_new = min(p_old, fiber42_vals.get(k, 1.0))
            p1_old_42.append(p_old)
            p1_new_42.append(p_new)

    drop_old_42 = [0.75 - x for x in p1_old_42]
    drop_new_42 = [0.75 - x for x in p1_new_42]
    drop_jp_4 = [(3 * (k - 4) ** 2) / (4 * (3 * k + (k - 4) ** 2)) for k in ks4]

    ax.plot(ks4, drop_jp_4, "--", color="#666666", linewidth=1.2, label=r"Jensen--JBS $\Delta_{\mathrm{JP}}(4, k)$")
    ax.plot(ks4, drop_old_42, "o-", color="#9ab8d3", markersize=4.5, linewidth=1.3, label="Baseline (1D Dual / Exact / JBS)")
    ax.plot(ks4, drop_new_42, "s-", color="#c02e1d", markersize=4.8, linewidth=1.6, label="2D Fiber Dual ($K=9..14$)")
    ax.fill_between(ks4, drop_old_42, drop_new_42, color="#f4b8ae", alpha=0.45, label="Valley Gain")

    ax.set_xlabel(r"Projection Weight $k$ in $\mathrm{AG}(3, 4)$")
    ax.set_ylabel(r"Shortfall Lower Bound $\frac{3}{4} - p_1$")
    ax.set_xlim(7.6, 20.4)
    ax.set_ylim(0.28, 0.70)
    ax.set_title("(c) Closing the $(4,2)$ JBS Valley via 2D Fibers")
    ax.legend(loc="lower right", frameon=True, framealpha=0.92, edgecolor="#cccccc")
    ax.grid(True, linestyle=":", alpha=0.45)

    fig.savefig("fig_c57_frontier.pdf")
    fig.savefig("fig_c57_frontier.png", dpi=300)
    print("Saved fig_c57_frontier.pdf and fig_c57_frontier.png cleanly.")


if __name__ == "__main__":
    main()
