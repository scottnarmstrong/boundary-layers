"""The size of the gradient of a layer at the distance t, for normals which approach a rational direction."""
import sys
import numpy as np
from layers import Layer, direction
from model import OFFSET, ghat, medium
from style import BLUE, ORANGE, bare, plt, save

SLOPES = (1 / 4, 1 / 16, 1 / 64, 1 / 256)

if __name__ == "__main__":
    t = np.geomspace(.01, 3000, 500)
    fig, ax = plt.subplots(figsize=(9.2, 4.1))
    bare(ax)
    for s, c in zip(SLOPES, ("#0b2f5c", BLUE, "#f4a37a", ORANGE)):
        e = Layer(medium, direction(np.arctan(s) + OFFSET)).solve(ghat).gradient_norm(t)
        ax.plot(t, t * e, color=c, lw=2.2, label=f"slope 1/{round(1 / s)}")
        print(s, (t * e).max())
    ax.set_xscale("log")
    ax.set(xlim=(t[0], t[-1]), ylim=(0, None), yticks=[0, .5, 1])
    ax.set_xlabel("distance $t$ to the boundary, logarithmic scale")
    ax.set_ylabel(r"$t\,\Vert D_nV(\cdot,t)\Vert$", fontsize=14)
    ax.legend(frameon=False, loc="upper center", ncols=4, fontsize=11, columnspacing=2.4)
    ax.set_ylim(0, 1.45)
    fig.tight_layout()
    save(fig, sys.argv[1])
