#!/usr/bin/env python3
"""Generate Page-1 wide-banner Hero Graphic for c04-loops-of-every-even-length.

Designed at 1:1 print scale (6.50 in x 1.62 in at 300 DPI, aspect ratio 4.01:1)
for placement at width=0.96\\linewidth inside hughes-article.cls.
Zero duplicate claim counts; crisp >= 8.0pt-equivalent print typography.
"""

import math
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#D49B1A"
AMBER_BG = "#FDF6E7"
TEAL = "#2E86AB"
LIGHT_BLUE = "#8AB8D7"
CORAL = "#A62626"
MUTED = "#4A5568"
RULE = "#C5D4DF"
TINT = "#EDF3F7"

# Smallest 12-cycle terms & halving powers (entering step k_i making term i)
TERMS_12 = [
    768247, 3121313, 3505437, 2533047, 2142883, 3409407,
    4480849, 6185553, 4212989, 3652883, 2879689, 4706131,
]
KS_12 = [1, 2, 2, 1, 1, 1, 2, 2, 2, 1, 4, 1]
# Step i (0-indexed) takes (TERMS[i], TERMS[i+1]) -> TERMS[i+2] with exponent KS_12[i].
# So TERMS[j] is produced by exponent KS_12[(j - 2) % 12]:
# j=0 (768,247) is made by KS_12[10] = 4 (div 16); j=1 (3,121,313) by KS_12[11] = 1 (div 2).
NODE_K = [KS_12[(j - 2) % 12] for j in range(12)]

# Exact 322 independent-set exponent distribution for k12
IS_EXPS = [8, 9, 10, 11, 12, 13, 14]
IS_CNTS = [6, 47, 97, 71, 42, 44, 15]

# Verified even-length counts L = 12..36
LS = [12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]
COUNTS = [2, 6, 30, 52, 46, 172, 4, 3, 2, 1, 10, 4, 1]


def main():
    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 8.0,
        "axes.edgecolor": RULE,
        "axes.linewidth": 0.75,
    })

    fig = plt.figure(figsize=(6.50, 1.62), dpi=300, facecolor="white")
    gs = fig.add_gridspec(
        1, 3, width_ratios=[0.92, 1.02, 1.25], wspace=0.30,
        left=0.025, right=0.988, top=0.83, bottom=0.26
    )

    # ------------------------------------------------------------------
    # Panel A: Smallest 12-cycle ring diagram
    # ------------------------------------------------------------------
    ax1 = fig.add_subplot(gs[0, 0])
    ax1.set_facecolor("white")
    ax1.set_aspect("equal")
    ax1.axis("off")

    R = 1.0
    angles = [math.pi / 2 - 2 * math.pi * i / 12 for i in range(12)]
    xs = [R * math.cos(a) for a in angles]
    ys = [R * math.sin(a) for a in angles]

    # Ring polygon
    ring_x = xs + [xs[0]]
    ring_y = ys + [ys[0]]
    ax1.plot(ring_x, ring_y, color=RULE, linewidth=1.1, zorder=1)

    # Nodes colored by incoming halving exponent
    color_map = {1: LIGHT_BLUE, 2: TEAL, 4: DARK_NAVY}
    for i in range(12):
        c = color_map[NODE_K[i]]
        ec = GOLD if i == 0 else DARK_NAVY
        lw = 1.3 if i == 0 else 0.65
        sz = 56 if i == 0 else 42
        ax1.scatter([xs[i]], [ys[i]], s=sz, color=c, edgecolor=ec, linewidth=lw, zorder=3)

    # Label key node (least term) and clean center text inside the ring
    ax1.text(xs[0], ys[0] + 0.20, "768,247 (÷16)", ha="center", va="bottom",
             fontsize=6.9, fontweight="bold", color=DARK_NAVY)
    ax1.text(0.0, 0.14, "L = 12", ha="center", va="center",
             fontsize=7.8, fontweight="bold", color=DARK_NAVY)
    ax1.text(0.0, -0.18, "S = 20", ha="center", va="center",
             fontsize=6.9, color=MUTED)

    # Compact legend dots cleanly below the ring
    ax1.scatter([-0.92, -0.20, 0.50], [-1.42, -1.42, -1.42],
                s=[18, 18, 22], color=[LIGHT_BLUE, TEAL, DARK_NAVY],
                edgecolor=DARK_NAVY, linewidth=0.5, clip_on=False)
    ax1.text(-0.78, -1.42, "÷2", va="center", ha="left", fontsize=6.5, color=MUTED)
    ax1.text(-0.06, -1.42, "÷4", va="center", ha="left", fontsize=6.5, color=MUTED)
    ax1.text(0.65, -1.42, "÷16", va="center", ha="left", fontsize=6.5, color=MUTED)

    ax1.set_xlim(-1.42, 1.42)
    ax1.set_ylim(-1.48, 1.42)
    ax1.set_title("Smallest unimodular 12-cycle", fontsize=7.6, fontweight="bold",
                  color=DARK_NAVY, pad=5, loc="center")

    # ------------------------------------------------------------------
    # Panel B: Ring independent-set criterion (322 terms = 2^20)
    # ------------------------------------------------------------------
    ax2 = fig.add_subplot(gs[0, 1])
    ax2.set_facecolor("white")
    ax2.grid(axis="y", color="#E6EDF2", linewidth=0.55, zorder=0)

    bx = np.arange(len(IS_EXPS))
    bars = ax2.bar(bx, IS_CNTS, width=0.68, color=NAVY, edgecolor=DARK_NAVY, linewidth=0.5, zorder=3)
    bars[2].set_facecolor(GOLD)
    bars[2].set_edgecolor(DARK_NAVY)

    ax2.set_xticks(bx)
    ax2.set_xticklabels([f"$2^{{{e}}}$" for e in IS_EXPS], fontsize=6.9)
    ax2.set_yticks([0, 50, 100])
    ax2.set_ylim(0, 118)
    ax2.tick_params(axis="y", labelsize=7.1, colors=MUTED, length=2.2, pad=2)
    ax2.tick_params(axis="x", colors=MUTED, length=2.0, pad=1.5)
    ax2.set_xlabel("Term $2^{L-2|I|+\\sum_{j \\in I} k_j}$", fontsize=7.2, color=DARK_NAVY, labelpad=1.5)
    ax2.set_ylabel("Indep. sets", fontsize=7.4, color=DARK_NAVY, labelpad=2)
    ax2.set_title("Criterion $I_{12}(\\mathbf{k}) = 2^{20}$", fontsize=8.1, fontweight="bold",
                  color=DARK_NAVY, pad=5, loc="left")
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    ax2.text(0.97, 0.94, "322 sets on $C_{12}$\nsum $= 2^{20}$ ($D=1$)",
             transform=ax2.transAxes, ha="right", va="top",
             fontsize=6.8, color=DARK_NAVY,
             bbox=dict(boxstyle="round,pad=0.22", facecolor=TINT, edgecolor=RULE, linewidth=0.55))

    # ------------------------------------------------------------------
    # Panel C: Verified even-length loops L = 12..36 (333 loops)
    # ------------------------------------------------------------------
    ax3 = fig.add_subplot(gs[0, 2])
    ax3.set_facecolor("white")
    ax3.grid(axis="y", color="#E6EDF2", linewidth=0.55, zorder=0)

    cx = np.arange(len(LS))
    bar_colors = [NAVY if L <= 22 else LIGHT_BLUE for L in LS]
    ax3.bar(cx, COUNTS, width=0.72, color=bar_colors, edgecolor=DARK_NAVY, linewidth=0.45, zorder=3)
    ax3.set_yscale("log")
    ax3.set_ylim(0.65, 580)
    ax3.set_xticks(cx[::2])
    ax3.set_xticklabels([str(L) for L in LS[::2]], fontsize=7.0)
    ax3.set_yticks([1, 10, 100])
    ax3.set_yticklabels(["1", "10", "100"], fontsize=7.1)
    ax3.tick_params(axis="y", colors=MUTED, length=2.2, pad=2)
    ax3.tick_params(axis="x", colors=MUTED, length=2.0, pad=1.5)
    ax3.set_xlabel("Even cycle length $L$", fontsize=7.4, color=DARK_NAVY, labelpad=1.5)
    ax3.set_ylabel("Loops", fontsize=7.4, color=DARK_NAVY, labelpad=2)
    ax3.set_title("333 verified loops ($12 \\leq L \\leq 36$)", fontsize=8.1, fontweight="bold",
                  color=DARK_NAVY, pad=5, loc="left")
    ax3.spines["top"].set_visible(False)
    ax3.spines["right"].set_visible(False)

    # Annotate exact peak 172 and L=36 witness cleanly separated from legend
    ax3.text(5, 200, "172", ha="center", va="bottom", fontsize=6.8, fontweight="bold", color=DARK_NAVY)
    ax3.annotate("L=36 witness\nmin $1.46\\times 10^{18}$", xy=(12, 1.08), xytext=(10.2, 24),
                 fontsize=6.0, color=DARK_NAVY, ha="center", va="bottom",
                 arrowprops=dict(arrowstyle="-", color=MUTED, lw=0.6, shrinkA=1, shrinkB=2))

    # Compact two-row legend in upper-right clear space
    ax3.scatter([6.2, 6.2], [385, 165], marker="s", s=15, color=[NAVY, LIGHT_BLUE],
                edgecolor=DARK_NAVY, linewidth=0.45, zorder=4)
    ax3.text(6.75, 385, "external $S$-cap", va="center", ha="left", fontsize=5.8, color=DARK_NAVY)
    ax3.text(6.75, 165, "verified subset", va="center", ha="left", fontsize=6.0, color=MUTED)

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "hero_c04_loops.png")
    fig.savefig(out_path, dpi=300, facecolor="white")
    plt.close(fig)
    print("Wrote hero_c04_loops.png (6.50in x 1.62in @ 300 DPI; 12-cycle ring, 322-term I_12=2^20, 333 verified loops L=12..36)")


if __name__ == "__main__":
    main()
