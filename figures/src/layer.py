"""The gradient of the solution near the boundary of the unit disk, and the error of the expansion."""
import sys
from multiprocessing import Pool
import numpy as np
from matplotlib.colors import LinearSegmentedColormap, LogNorm
from expansion import TP, Harmonic, amp, errors
from model import cached, workers
from style import BLUE, INK, LINE, ORANGE, SOFT, bare, plt, save

EPS = .02 * 10. ** (-np.arange(13) / 4)
DEPTH = LinearSegmentedColormap.from_list("depth", ["#fbfaf8", "#cde2fb", "#7fb2f0", BLUE, "#1a4f94", "#0b2f5c"])


def gradient(eps, d, n=2**14):
    """eps |grad u| at the depths d and at the angles between -pi and pi."""
    ph = np.arange(2**17) * TP / 2**17
    u = Harmonic(amp(ph) * np.exp(2j * np.pi * np.cos(ph) / eps), n)
    G = np.array([eps * np.hypot(*map(abs, u.eval(x)[1:])) for x in d])
    return (np.arange(n) - n // 2) * TP / n, np.roll(G, n // 2, 1)


if __name__ == "__main__":
    fig, (ax, bx) = plt.subplots(1, 2, figsize=(11.6, 4.7), gridspec_kw={"width_ratios": (1.15, 1)})
    eps = 1 / 300
    d = np.geomspace(eps / 30, .5, 300)
    angle, G = gradient(eps, d)
    m = abs(angle) <= np.pi / 2
    im = ax.pcolormesh(angle[m], d, np.maximum(G[:, m], 1e-30), norm=LogNorm(1e-3, 10), cmap=DEPTH, shading="gouraud")
    for side in (angle[m & (angle < -.02)], angle[m & (angle > .02)]):
        ax.plot(side, eps / (TP * abs(np.sin(side))), color=ORANGE, lw=2)
    ax.set(yscale="log", ylim=(d[0], d[-1]), xticks=np.pi * np.arange(-2, 3) / 4)
    ax.set_xticklabels(["−90°", "−45°", "0", "45°", "90°"])
    ax.set_xlabel("angle between $n$ and $e_1$")
    ax.set_ylabel(r"distance $\delta$ to the boundary")
    fig.colorbar(im, ax=ax, extend="min", pad=.03).set_label(r"$\varepsilon\,|\nabla u_\varepsilon|$")

    with Pool(workers(len(EPS))) as p:
        E = cached("expansion", lambda: np.array(p.map(errors, EPS, chunksize=1)))
    bare(bx)
    for j, c in enumerate(("#0b2f5c", BLUE, "#f4a37a", ORANGE)):
        s = (j + 1) / 4
        fit = .55 * np.exp(np.mean(np.log(E[:, j]) - s * np.log(EPS))) * EPS[[0, -1]]**s
        bx.plot(EPS[[0, -1]], fit, color=LINE, lw=1.4, ls=(0, (4, 3)))
        power = (r"$\varepsilon^{1/4}$", r"$\varepsilon^{1/2}$", r"$\varepsilon^{3/4}$", r"$\varepsilon$")[j]
        bx.text(EPS[0] * 1.25, fit[0], power, va="center", color=SOFT)
        bx.plot(EPS, E[:, j], color=c, lw=2.2, marker="o", ms=5, mec="white", mew=.7)
        bx.text(EPS[-1] / 1.3, E[-1, j], "$J=%d$" % j, ha="right", va="center", color=INK)
    bx.set(xscale="log", yscale="log", xlim=(3.5e-6, 6e-2), xticks=(1e-5, 1e-4, 1e-3, 1e-2))
    bx.set_xlabel(r"$\varepsilon$")
    bx.set_ylabel(r"largest value of $(\varepsilon+\delta)\,|\nabla(u_\varepsilon-w_J)|$")
    fig.tight_layout(w_pad=2.5)
    save(fig, sys.argv[1])
