"""A smooth function plus cones: the homogenized Dirichlet datum of the example of cones.py in the plane.

A = (1 + eta a) I and g(x, y) = V . (grad a(y) + SHIFT x). The second term of g does not oscillate, and it adds the smooth function
SHIFT V . n to the homogenized datum. The number SHIFT is chosen such that the datum is orthogonal to the linear functions. The datum
is computed at the angles 0.025, 0.075, ... degrees.

The slope b of the cone at each rational direction nu = k/|k| is computed from the cone formula, at the direction itself. The peak
which is subtracted from the datum is (b r / 4) (1 - |s| / r)^4 for |s| < r and zero for |s| > r. Here s is the angle between n and nu,
and r = RADIUS / sqrt(|k|). So its derivative jumps from b to -b at nu, and elsewhere it has three continuous derivatives."""
import sys
from multiprocessing import Pool
from math import gcd
import numpy as np
from cones import Example
from model import cached, workers
from style import BLUE, INK, LINE, ORANGE, SOFT, bare, plt, save

DECAY, R = .4, 14
V = np.sqrt([3., 2]) / np.sqrt(5)
N = 7200                                               # directions on the circle: every 0.05 degrees
RADIUS = np.radians(40)
HEIGHT = 12                                            # cones are subtracted at the rational directions with |k| <= HEIGHT
FROM, TO = -45, 135
GROUPS = [((1, 1), "$|k|=1$", "#7a2a08"), ((2, 2), r"$|k|=\sqrt{2}$", "#c9541d"), ((5, 5), r"$|k|=\sqrt{5}$", ORANGE), ((6, HEIGHT**2), r"$|k|\geq\sqrt{10}$", "#fbb48c")]
MARKED = [(1, -1), (2, -1), (1, 0), (2, 1), (1, 1), (1, 2), (0, 1), (-1, 2), (-1, 1)]


def datum(t):
    return datum.example.datum(np.array([np.cos(t), np.sin(t)]))


def slope(k):
    return datum.example.cone(k)


def start():
    datum.example = Example(R, 2, DECAY)


def lattice(height):
    r = range(-height, height + 1)
    return [(p, q) for p in r for q in r if gcd(p, q) == 1 and p * p + q * q <= height**2]


def compute():
    t = (np.arange(N // 2) + .5) * 2 * np.pi / N       # half of the circle: G(-n) = - G(n)
    with Pool(workers(14), start) as p:
        return np.array(p.map(datum, t, chunksize=8))


def slopes():
    k = [q for q in lattice(HEIGHT) if q > (0, 0)]
    with Pool(workers(14), start) as p:
        return np.c_[k, p.map(slope, k, chunksize=2)]


def peak(s, r):
    """The cut-off cone with the slope one and its vertex at s = 0."""
    return r / 4 * np.maximum(1 - np.abs(s) / r, 0)**4


if __name__ == "__main__":
    G, S = cached("planar", compute), cached("planar-cones", slopes)
    t = (np.arange(N) + .5) * 2 * np.pi / N
    G = np.vstack([G, -G])
    n = np.c_[np.cos(t), np.sin(t)]
    shift = (G * n).sum(1).mean()
    v = (shift * n - G) @ V
    # the peaks at the rational directions
    k = np.vstack([S[:, :2], -S[:, :2]])
    b = np.r_[S[:, 2:] @ V, -S[:, 2:] @ V]
    height = (k**2).sum(1)
    away = np.radians((np.degrees(t[:, None] - np.arctan2(k[:, 1], k[:, 0])) + 180) % 360 - 180)
    c = peak(away, RADIUS / height**.25)
    smooth = v - c @ b
    # difference quotients
    step, deg = 2 * np.pi / N, np.degrees(t)
    dv, ds = [(np.roll(f, -1) - np.roll(f, 1)) / (2 * step) for f in (v, smooth)]
    print("eta", Example(R, 2, DECAY).eta, "SHIFT", shift, "max", abs(v).max(), "largest slope", abs(dv).max())
    for q in MARKED:
        print(q, "slope of the peak", b[(k == q).all(1)][0])
    print("second difference quotients of the smooth part", np.abs(np.roll(smooth, -1) - 2 * smooth + np.roll(smooth, 1)).max() / step**2,
          "and of the datum", np.abs(np.roll(v, -1) - 2 * v + np.roll(v, 1)).max() / step**2)

    def turn(x):                                       # the half circle between FROM and TO, in increasing order
        d = (deg - FROM) % 360
        i = np.argsort(d)
        i = i[d[i] < TO - FROM]
        return (d + FROM)[i], x[i]

    fig, (ax, bx, cx) = plt.subplots(3, 1, figsize=(11, 9.4), sharex=True, height_ratios=(1.25, .8, 1.25))
    marks = [np.degrees(np.arctan2(q, p)) for p, q in MARKED]
    for a, name in ((ax, "the homogenized datum"), (bx, "the cones"), (cx, "the derivative")):
        bare(a)
        a.axhline(0, color=LINE, lw=.8)
        a.tick_params(labelsize=13)
        a.set_ylabel(name, fontsize=15, labelpad=8)
        for m in marks:
            a.axvline(m, color=LINE, lw=.8, ls=(0, (3, 3)), zorder=0)
    ax.plot(*turn(smooth), color=SOFT, lw=2.2)
    ax.plot(*turn(v), color=BLUE, lw=2.6)
    ax.text(5, .0165, r"$\bar g$", color=BLUE, fontsize=20)
    ax.text(5, -.0145, "smooth part", color=SOFT, fontsize=15, ha="right")
    for (lo, hi), label, color in GROUPS:
        i = (height >= lo) & (height <= hi)
        x, y = turn(c[:, i] @ b[i])
        bx.fill_between(x[::10], 0, y[::10], color=color, alpha=.22, lw=0)
        bx.plot(x, y, color=color, lw=2, label=label)
    bx.legend(frameon=False, loc="upper right", fontsize=14, handlelength=1.4, labelspacing=.35, borderaxespad=0)
    x, y = turn(ds)
    cx.plot(x, y, color=SOFT, lw=2.2)
    x, y = turn(dv)
    for p, q in lattice(6):                            # no difference quotient across the jumps
        m = (np.degrees(np.arctan2(q, p)) - FROM) % 360 + FROM
        y[abs(x - m) < .06] = np.nan
    cx.plot(x, y, color=BLUE, lw=2.2)
    ax.set(xlim=(FROM, TO), yticks=[-.02, -.01, 0, .01, .02])
    bx.set(yticks=[0, .01, .02])
    cx.set(yticks=[-.2, -.1, 0, .1, .2], ylim=(-.21, .21), xticks=[-45, 0, 45, 90, 135])
    cx.set_xticklabels(["−45°", "0°", "45°", "90°", "135°"])
    cx.set_xlabel("angle of the normal vector $n$", fontsize=15)
    for m, (p, q) in zip(marks, MARKED):
        ax.annotate("(%s, %s)" % (str(p).replace("-", "−"), str(q).replace("-", "−")), (m, 1.03), xycoords=("data", "axes fraction"), ha="center", va="bottom", fontsize=13.5)
    fig.align_ylabels()
    fig.tight_layout(h_pad=1.2)
    save(fig, sys.argv[1])
