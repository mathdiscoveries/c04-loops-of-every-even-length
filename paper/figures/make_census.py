#!/usr/bin/env python3
"""Generate Figure 3: Even-Length Cycle Census (L = 2..36) & Minimum-Element Growth."""

import math
import os
from collections import defaultdict
from pathlib import Path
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

PATTERNS_PATH = Path(__file__).resolve().parent.parent / "data" / "patterns.txt"


def main():
    by_L = defaultdict(list)
    for line in PATTERNS_PATH.read_text().splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        L_s, S_s, _ks, pair_s, _src = line.split()
        a, _b = map(int, pair_s.split(","))
        by_L[int(L_s)].append((int(S_s), a))

    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 8.0,
        "axes.edgecolor": RULE,
        "axes.linewidth": 0.75,
    })

    fig = plt.figure(figsize=(7.4, 2.72), dpi=300, facecolor="white")
    gs = fig.add_gridspec(
        1, 2, width_ratios=[1.12, 1.0], wspace=0.25,
        left=0.072, right=0.982, top=0.86, bottom=0.19
    )

    # ------------------------------------------------------------------
    # Panel A: Even-length cycle counts L = 2..36
    # ------------------------------------------------------------------
    ax1 = fig.add_subplot(gs[0, 0])
    ax1.set_facecolor("white")
    ax1.grid(axis="y", color="#E6EDF2", linewidth=0.6, zorder=0)

    all_even = list(range(2, 37, 2))
    x = np.arange(len(all_even))

    for i, L in enumerate(all_even):
        cnt = len(by_L.get(L, []))
        if L == 2:
            ax1.bar(i, cnt, width=0.68, facecolor="#DCEAF5", edgecolor=NAVY,
                    hatch="///", linewidth=0.75, zorder=3)
            ax1.text(i, cnt * 1.18, "1", ha="center", va="bottom", fontsize=6.7, color=MUTED)
        elif L in (4, 6, 8, 10):
            ax1.scatter([i], [0.78], marker="x", s=26, color=CORAL, linewidths=1.2, zorder=4)
        elif L <= 22:
            ax1.bar(i, cnt, width=0.68, color=NAVY, edgecolor=DARK_NAVY, linewidth=0.6, zorder=3)
            ax1.text(i, cnt * 1.15, str(cnt), ha="center", va="bottom",
                     fontsize=6.7, fontweight="bold", color=DARK_NAVY)
        else:
            ax1.bar(i, cnt, width=0.68, color=LIGHT_BLUE, edgecolor=DARK_NAVY, linewidth=0.55, zorder=3)
            ax1.text(i, cnt * 1.18, f"≥{cnt}", ha="center", va="bottom", fontsize=6.4, color=MUTED)

    ax1.set_yscale("log")
    ax1.set_ylim(0.55, 1300)
    ax1.set_xticks(x)
    ax1.set_xticklabels([str(L) for L in all_even], fontsize=6.7)
    ax1.set_yticks([1, 10, 100])
    ax1.set_yticklabels(["1", "10", "100"], fontsize=7.4)
    ax1.set_xlabel("Even cycle length $L$", fontsize=8.0, color=DARK_NAVY, labelpad=3)
    ax1.set_ylabel("Archived primitive $T_{+1}$ orbits", fontsize=7.6, color=DARK_NAVY, labelpad=3)
    ax1.set_title("A. Cycle counts across even lengths ($L = 2$–$36$)",
                  fontsize=8.5, fontweight="bold", color=DARK_NAVY, loc="left", pad=7)
    ax1.tick_params(colors=MUTED)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)

    # Annotate non-monotonic 52 -> 46 caution cleanly in open upper-right space
    ax1.annotate("Non-monotonic\ndrop (52 → 46)",
                 xy=(9.0, 74), xytext=(14.2, 240),
                 fontsize=6.5, color=CORAL, fontweight="bold", ha="center",
                 arrowprops=dict(arrowstyle="->", color=CORAL, lw=0.75, shrinkA=2, shrinkB=2))

    # Legend strip at top-left clearly above bars L=2..20
    ax1.scatter([0.35], [880], marker="s", s=19, color=NAVY, edgecolor=DARK_NAVY, lw=0.5)
    ax1.text(0.88, 880, "All-$D$ exact in external $S$-cap", va="center", ha="left", fontsize=5.9, color=DARK_NAVY)
    ax1.scatter([0.35], [470], marker="s", s=19, color=LIGHT_BLUE, edgecolor=DARK_NAVY, lw=0.5)
    ax1.text(0.88, 470, "Verified lower bound (targeted)", va="center", ha="left", fontsize=5.9, color=MUTED)
    ax1.scatter([0.35], [250], marker="s", s=19, facecolor="#DCEAF5", edgecolor=NAVY, lw=0.75, hatch="///")
    ax1.text(0.88, 250, "Small $D=3$ cycle at $L=2$", va="center", ha="left", fontsize=5.9, color=NAVY)
    ax1.scatter([0.35], [132], marker="x", s=19, color=CORAL, lw=1.1)
    ax1.text(0.88, 132, "0 unimodular (complete in Lean)", va="center", ha="left", fontsize=5.9, color=CORAL)
    ax1.text(0.35, 24, "At $L=12$: Lean proves\n2 unimodular orbits", va="center", ha="left",
             fontsize=5.6, style="italic", color=DARK_NAVY,
             bbox=dict(boxstyle="round,pad=0.20", facecolor=TINT, edgecolor=RULE, linewidth=0.5))

    # ------------------------------------------------------------------
    # Panel B: Minimum element growth across L = 12..36 vs small-start ceiling
    # ------------------------------------------------------------------
    ax2 = fig.add_subplot(gs[0, 1])
    ax2.set_facecolor("white")
    ax2.grid(axis="y", color="#E6EDF2", linewidth=0.6, zorder=0)

    ls_uni = list(range(12, 37, 2))
    min_terms = []
    for L in ls_uni:
        vals = [a for _s, a in by_L[L]]
        ax2.scatter([L] * len(vals), [math.log10(v) for v in vals],
                    s=9, color=TEAL, alpha=0.35, edgecolor="none", zorder=2)
        min_terms.append(min(vals))

    log_mins = [math.log10(v) for v in min_terms]
    ax2.plot(ls_uni, log_mins, color=NAVY, linewidth=1.45, zorder=3, label="Min among archived witnesses")
    ax2.scatter(ls_uni, log_mins, s=22, color=GOLD, edgecolor=DARK_NAVY, linewidth=0.65, zorder=4)

    # Historical external small-start census ceiling 200,001
    ceil_y = math.log10(200001)
    ax2.axhline(ceil_y, color=CORAL, linestyle="--", linewidth=0.95, zorder=2)
    ax2.axhspan(4.0, ceil_y, color="#FCEAEA", alpha=0.45, zorder=1)
    ax2.text(36.2, ceil_y - 0.35, "External odd-pair census (200,001)",
             ha="right", va="top", fontsize=6.3, color=CORAL, fontweight="bold")

    ax2.annotate("L=12: 768,247", xy=(12, log_mins[0]), xytext=(14.5, 6.2),
                 fontsize=6.7, fontweight="bold", color=DARK_NAVY,
                 arrowprops=dict(arrowstyle="-", color=MUTED, lw=0.6))
    ax2.annotate("L=36: $1.46 \\times 10^{18}$", xy=(36, log_mins[-1]), xytext=(26.0, 18.2),
                 fontsize=6.7, fontweight="bold", color=DARK_NAVY,
                 arrowprops=dict(arrowstyle="-", color=MUTED, lw=0.6))

    ax2.set_xlim(10.8, 37.2)
    ax2.set_ylim(4.2, 19.6)
    ax2.set_xticks(ls_uni[::2])
    ax2.set_yticks([6, 9, 12, 15, 18])
    ax2.set_yticklabels(["$10^6$", "$10^9$", "$10^{12}$", "$10^{15}$", "$10^{18}$"], fontsize=7.4)
    ax2.set_xlabel("Even cycle length $L$", fontsize=8.0, color=DARK_NAVY, labelpad=3)
    ax2.set_ylabel("Archived witness min $x_i$", fontsize=8.0, color=DARK_NAVY, labelpad=3)
    ax2.set_title("B. Scale of 333 archived unimodular cycles",
                  fontsize=8.5, fontweight="bold", color=DARK_NAVY, loc="left", pad=7)
    ax2.tick_params(colors=MUTED)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "even_length_census.png")
    fig.savefig(out_path, dpi=300, facecolor="white")
    plt.close(fig)
    print(f"Wrote even_length_census.png (7.4in x 2.72in @ 300 DPI; 333 unimodular loops L=12..36, min {min_terms[0]:,} to {min_terms[-1]:,})")


if __name__ == "__main__":
    main()
