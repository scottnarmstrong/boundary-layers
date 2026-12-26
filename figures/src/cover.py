"""A cover of the boundary like the one in the proof of the convergence rates. The radius of a disk is

    a(x) = inf over good points z of  h / kappa(n(z)) + |x - z| ,
    kappa(n) = inf over lattice vectors k, not zero, of |P_n k| |k|^2 ,

the scale on which the oscillations at x average out. Here the distance is measured along the circle, the lattice vectors have
components of absolute value at most 40, and the disks are chosen one after the other, the largest first."""
import sys
import numpy as np
from matplotlib.collections import EllipseCollection
from style import BLUE, INK, ORANGE, plt, save
from matplotlib.colors import LinearSegmentedColormap

H, SIZE = 1 / 300, 40
NAMES = {(1, 0): "$e_1$", (0, 1): "$e_2$", (1, 1): "$(1,1)$", (2, 1): "$(2,1)$", (1, 2): "$(1,2)$", (-1, 1): "$(-1,1)$", (-1, 2): "$(-1,2)$", (-2, 1): "$(-2,1)$"}


def scale(t):
    r = np.arange(-SIZE, SIZE + 1)
    k = np.array([(i, j) for i in r for j in r if (i, j) > (0, 0) and np.gcd(i, j) == 1])
    size = np.hypot(*k.T)
    kappa = np.full(len(t), np.inf)
    for (i, j), s in zip(k, size):
        kappa = np.minimum(kappa, np.abs(i * np.sin(t) - j * np.cos(t)) * s * s)
    f = H / np.maximum(kappa, 1e-12)
    step = t[1] - t[0]
    for _ in range(2):                                             # the infimum with the distance along the circle
        for order in (range(1, len(t)), range(len(t) - 2, -1, -1)):
            for i in order:
                f[i] = min(f[i], f[i - 1 if order.step > 0 else i + 1] + step)
        f[0] = f[-1] = min(f[0], f[-1])
    return f


if __name__ == "__main__":
    t = np.linspace(0, 2 * np.pi, 40001)
    f = scale(t)
    free, disks = np.ones(len(t), bool), []
    while free.any():                                               # the largest remaining disk first
        i = int(np.argmax(np.where(free, f, 0)))
        disks.append((t[i], f[i]))
        d = np.abs(np.mod(t - t[i] + np.pi, 2 * np.pi) - np.pi)
        free &= d > .8 * (f + f[i]) / 1.6
    disks = np.array(disks)
    print(len(disks), "disks, radii", disks[:, 1].min(), disks[:, 1].max(), "2 sqrt(h) =", 2 * np.sqrt(H))
    cmap = LinearSegmentedColormap.from_list("size", [BLUE, "#a9cdf5", "#fbc6a6", ORANGE])
    fig, ax = plt.subplots(figsize=(7.4, 7.0))
    ax.add_patch(plt.Circle((0, 0), 1, fill=False, color=INK, lw=1))
    d = 2 * disks[:, 1]
    c = np.log(d / d.min()) / np.log(d.max() / d.min())
    ax.add_collection(EllipseCollection(d, d, 0, units="xy", offsets=np.c_[np.cos(disks[:, 0]), np.sin(disks[:, 0])], transOffset=ax.transData,
                                        facecolors=cmap(c), edgecolors="white", lw=.4, alpha=.9, zorder=3))
    for k, name in NAMES.items():
        for sign in (1, -1):
            v = sign * np.array(k) / np.hypot(*k)
            if sign == 1:
                ax.text(*(1.2 * v), name, ha="center", va="center", fontsize=13, color=INK)
    ax.set(xlim=(-1.32, 1.32), ylim=(-1.16, 1.32), aspect="equal")
    ax.axis("off")
    fig.subplots_adjust(0, 0, 1, 1)
    save(fig, sys.argv[1])
