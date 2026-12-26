#!/usr/bin/env python3
"""Generate Figure 2: 12-Step Binary Halving Cascade & 322-Term Independent-Set Decomposition."""

import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches
import numpy as np

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#D49B1A"
AMBER_BG = "#FDF6E7"
TEAL = "#2E86AB"
LIGHT_BLUE = "#DCEAF5"
MUTED = "#4A5568"
RULE = "#C5D4DF"
TINT = "#EDF3F7"
INK = "#1A1A1A"

TERMS_12 = [
    768247, 3121313, 3505437, 2533047, 2142883, 3409407,
    4480849, 6185553, 4212989, 3652883, 2879689, 4706131,
]
KS_12 = [1, 2, 2, 1, 1, 1, 2, 2, 2, 1, 4, 1]

IS_EXPS = [8, 9, 10, 11, 12, 13, 14]
IS_CNTS = [6, 47, 97, 71, 42, 44, 15]
IS_CONTRIB = [c * (1 << e) for e, c in zip(IS_EXPS, IS_CNTS)]


def main():
    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 8.0,
        "axes.edgecolor": RULE,
        "axes.linewidth": 0.75,
    })

    fig = plt.figure(figsize=(7.4, 3.22), dpi=300, facecolor="white")
    gs = fig.add_gridspec(
        1, 2, width_ratios=[1.52, 1.0], wspace=0.22,
        left=0.045, right=0.985, top=0.89, bottom=0.15
    )

    # ------------------------------------------------------------------
    # Panel A: Aligned 12-step binary halving cascade
    # ------------------------------------------------------------------
    ax1 = fig.add_subplot(gs[0, 0])
    ax1.set_facecolor("white")
    ax1.axis("off")
    ax1.set_xlim(0, 1.0)
    ax1.set_ylim(-0.7, 12.7)

    ax1.set_title("A. 12-step binary halving cascade from (768,247, 3,121,313)",
                  fontsize=8.6, fontweight="bold", color=DARK_NAVY, loc="left", pad=8)

    # Column headers cleanly spaced without overlap
    ax1.text(0.00, 12.25, "Step", fontsize=6.9, fontweight="bold", color=MUTED, ha="left", va="center")
    ax1.text(0.295, 12.25, "$2x_n + x_{n-1} + 1$", fontsize=6.8, fontweight="bold", color=MUTED, ha="right", va="center")
    ax1.text(0.550, 12.25, "Binary (shaded = trailing 0s)", fontsize=6.8, fontweight="bold", color=MUTED, ha="center", va="center")
    ax1.text(0.840, 12.25, "÷ $2^k$", fontsize=6.8, fontweight="bold", color=MUTED, ha="right", va="center")
    ax1.text(0.990, 12.25, "Next $x_{n+1}$", fontsize=6.8, fontweight="bold", color=MUTED, ha="right", va="center")
    ax1.plot([0.0, 0.995], [11.92, 11.92], color=RULE, linewidth=0.8)

    # Build 12 rows
    max_bits = 25  # max sum 16,851,956 has 25 bits
    bit_x0 = 0.335
    bit_w = 0.0172  # 25 * 0.0172 = 0.430 -> ends at 0.765

    for idx in range(12):
        y = 11.2 - idx * 0.94
        x_prev = TERMS_12[idx]
        x_cur = TERMS_12[(idx + 1) % 12]
        x_nxt = TERMS_12[(idx + 2) % 12]
        s_val = 2 * x_cur + x_prev + 1
        k = KS_12[idx]
        bstr = format(s_val, "b")
        assert s_val == (x_nxt << k)

        # Subtle zebra background
        if idx % 2 == 1:
            ax1.add_patch(patches.Rectangle(
                (0.0, y - 0.41), 0.995, 0.82,
                facecolor="#F7F9FB", edgecolor="none", zorder=0
            ))

        # Highlight step 11 (div 16 -> least term 768,247)
        if idx == 10:
            ax1.add_patch(patches.Rectangle(
                (0.0, y - 0.41), 0.995, 0.82,
                facecolor=AMBER_BG, edgecolor="none", zorder=0
            ))

        ax1.text(0.01, y, f"{idx + 1:2d}", fontsize=7.0, family="DejaVu Sans Mono",
                 color=MUTED, ha="left", va="center")
        ax1.text(0.295, y, f"{s_val:,}", fontsize=6.9, family="DejaVu Sans Mono",
                 color=INK, ha="right", va="center")

        # Draw bits right-aligned at max_bits
        pad = max_bits - len(bstr)
        for bi, ch in enumerate(bstr):
            col = pad + bi
            bx = bit_x0 + col * bit_w
            is_trail = (bi >= len(bstr) - k)
            if is_trail:
                ax1.add_patch(patches.Rectangle(
                    (bx - 0.001, y - 0.32), bit_w - 0.001, 0.64,
                    facecolor=GOLD, alpha=0.35, edgecolor=GOLD, linewidth=0.45, zorder=1
                ))
                txt_col = DARK_NAVY
                fw = "bold"
            else:
                txt_col = NAVY if ch == "1" else "#9AA7B4"
                fw = "normal"
            ax1.text(bx + bit_w * 0.44, y, ch, fontsize=6.2, family="DejaVu Sans Mono",
                     color=txt_col, fontweight=fw, ha="center", va="center", zorder=2)

        ax1.text(0.84, y, f"÷{1 << k}", fontsize=7.0, family="DejaVu Sans Mono",
                 fontweight="bold" if k == 4 else "normal",
                 color=DARK_NAVY if k == 4 else TEAL if k == 2 else MUTED,
                 ha="right", va="center")
        ax1.text(0.99, y, f"{x_nxt:,}", fontsize=6.9, family="DejaVu Sans Mono",
                 fontweight="bold" if idx in (10, 11) else "normal",
                 color=DARK_NAVY if idx in (10, 11) else INK,
                 ha="right", va="center")

    ax1.plot([0.0, 0.995], [0.22, 0.22], color=RULE, linewidth=0.8)
    ax1.text(0.01, -0.25, "Closure: steps 11–12 return (768,247, 3,121,313); total S = 20.",
             fontsize=6.5, color=DARK_NAVY, fontweight="bold", ha="left", va="center")

    # ------------------------------------------------------------------
    # Panel B: 322-term independent-set power-of-2 decomposition
    # ------------------------------------------------------------------
    ax2 = fig.add_subplot(gs[0, 1])
    ax2.set_facecolor("white")
    ax2.grid(axis="x", color="#E6EDF2", linewidth=0.6, zorder=0)

    y_pos = np.arange(len(IS_EXPS))
    pct = [100.0 * c / (1 << 20) for c in IS_CONTRIB]
    bars = ax2.barh(y_pos, pct, height=0.62, color=NAVY, edgecolor=DARK_NAVY, linewidth=0.55, zorder=3)
    bars[5].set_facecolor(GOLD)  # 44 * 2^13 = 360,448 (largest weight share: 34.4%)

    for i, (e, cnt, val, p) in enumerate(zip(IS_EXPS, IS_CNTS, IS_CONTRIB, pct)):
        ax2.text(p + 0.8, i, f"{cnt} sets ({p:.1f}%)",
                 va="center", ha="left", fontsize=6.8, color=DARK_NAVY)

    ax2.set_yticks(y_pos)
    ax2.set_yticklabels([f"$2^{{{e}}}$" for e in IS_EXPS], fontsize=7.6)
    ax2.set_xlim(0, 52)
    ax2.set_xlabel("Share of $I_{12}(\\mathbf{k}) = 2^{20}$ (%)", fontsize=7.8, color=DARK_NAVY, labelpad=3)
    ax2.set_title("B. Weight of 322 independent sets",
                  fontsize=8.6, fontweight="bold", color=DARK_NAVY, loc="left", pad=8)
    ax2.tick_params(labelsize=7.3, colors=MUTED)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    ax2.text(
        0.97, 0.06,
        "$\\sum_{I \\in \\mathcal{I}(C_{12})} 2^{12-2|I|+\\sum_{j \\in I} k_j}$\n"
        "$= 1{,}048{,}576 = 2^{20}$\n"
        "Admissible $k_j \\pm 1$:\n"
        "18/18 break $D = 1$",
        transform=ax2.transAxes, ha="right", va="bottom",
        fontsize=6.7, color=DARK_NAVY,
        bbox=dict(boxstyle="round,pad=0.30", facecolor=TINT, edgecolor=RULE, linewidth=0.6)
    )

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "steps12_binary.png")
    fig.savefig(out_path, dpi=300, facecolor="white")
    plt.close(fig)
    print("Wrote steps12_binary.png (7.4in x 3.22in @ 300 DPI; 12 binary steps, S=20, 322 independent sets summing to 2^20)")


if __name__ == "__main__":
    main()
