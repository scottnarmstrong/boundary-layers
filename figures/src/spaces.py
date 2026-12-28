"""The Sobolev spaces W^{s,p} which contain the homogenized boundary data in dimension three: a diagram of the exponents."""
import sys
import numpy as np
from style import BLUE, INK, ORANGE, SOFT, bare, plt, save

D = 2                                       # the dimension of the boundary

if __name__ == "__main__":
    fig, ax = plt.subplots(figsize=(8.4, 5.4))
    bare(ax)
    ax.fill([0, 1, 1, 0], [1, 1, 1 + D, 1], color="#cfe2f9", lw=0)
    ax.fill([0, 1, 1, 0], [0, 0, 1, 1], color="#eef5fd", lw=0)
    ax.plot([0, 1], [1, 1 + D], color=ORANGE, lw=3)
    ax.plot([0, 1], [1, 1], color=BLUE, lw=3)
    ax.plot([0], [1], "o", ms=12, color=BLUE, mec="white", mew=1.8, clip_on=False, zorder=5)
    ax.set(xlim=(0, 1), ylim=(0, 3.2), xticks=[0, .25, .5, .75, 1], yticks=[0, 1, 2, 3])
    ax.set_xticklabels(["$p=\\infty$", "$p=4$", "$p=2$", r"$p=\frac{4}{3}$", "$p=1$"], fontsize=15, color=INK)
    ax.set_yticklabels(["0", "1", "2", "3"], fontsize=13)
    ax.set_xlabel(r"$1/p$", fontsize=16)
    ax.set_ylabel(r"$s$", fontsize=18, rotation=0, labelpad=14)
    fig.tight_layout()
    fig.canvas.draw()
    a, b = ax.transData.transform([(0, 1), (1, 1 + D)])
    slope = np.degrees(np.arctan2(*(b - a)[::-1]))
    ax.text(.56, 1 + D * .56 + .07, r"$s=1+\frac{2}{p}$", rotation=slope, rotation_mode="anchor", ha="center", va="bottom", fontsize=19)
    ax.text(.21, 2.62, "All functions in these\nspaces are $C^1$.", ha="center", va="center", color=SOFT, fontsize=14, linespacing=1.5)
    ax.text(.70, 1.68, r"$\bar g\in W^{s,p}(\partial\Omega)$", ha="center", va="center", fontsize=19)
    ax.text(.98, .93, "Shen and Zhuge 2020: one derivative", ha="right", va="top", fontsize=14)
    ax.text(.03, .90, "Lipschitz", va="top", fontsize=14)
    save(fig, sys.argv[1])
