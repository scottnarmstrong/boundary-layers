"""Two half-planes in the same medium."""
import sys
import numpy as np
from layers import direction
from model import a
from style import BLUE, ORANGE, plt, save

if __name__ == "__main__":
    fig, ax = plt.subplots(figsize=(7.6, 4.2))
    x, y = np.meshgrid(np.linspace(-5.2, 5.2, 1040), np.linspace(-4.2, 1.6, 580))
    ax.imshow(np.log(a(x, y)), extent=(-5.2, 5.2, -4.2, 1.6), origin="lower", cmap="Greys", vmin=-2.4, vmax=13, interpolation="bilinear")
    s = np.array([-7, 7])
    for deg, c in ((90, BLUE), (78, ORANGE)):
        n = direction(np.radians(deg))
        t = np.array([-n[1], n[0]])
        ax.plot(s * t[0], s * t[1], color=c, lw=2.6)
        corners = np.array([s[0] * t, s[1] * t, s[1] * t - 9 * n, s[0] * t - 9 * n])
        ax.fill(*corners.T, color=c, alpha=.2, lw=0)
        ax.annotate("", xy=1.3 * n, xytext=(0, 0), arrowprops=dict(arrowstyle="-|>", color=c, lw=2.2, shrinkA=0, shrinkB=0, mutation_scale=16))
    ax.text(-.38, 1.12, "$n$", color=BLUE, fontsize=17)
    ax.text(.42, 1.12, "$n'$", color=ORANGE, fontsize=17)
    ax.set(xlim=(-5.2, 5.2), ylim=(-4.2, 1.6))
    ax.axis("off")
    fig.subplots_adjust(0, 0, 1, 1)
    save(fig, sys.argv[1])
