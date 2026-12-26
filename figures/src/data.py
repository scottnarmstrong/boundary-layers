"""The homogenized datum of the running example as a function of the direction, and its difference quotients."""
import sys
import numpy as np
from model import cached, homogenized_datum
from style import BLUE, INK, LINE, ORANGE, bare, plt, save

if __name__ == "__main__":
    n = 1440
    # the grid contains every multiple of 45 degrees; no difference quotient crosses one of them
    t = np.arange(n + 1) / n * 2 * np.pi
    v = cached("data", lambda: homogenized_datum(t[:-1]))
    v = np.append(v, v[0])
    deg = np.degrees(t)
    fig, ax = plt.subplots(2, 1, figsize=(9.2, 6.0), sharex=True, height_ratios=(1.15, 1))
    for b in ax:
        bare(b)
        b.axhline(0, color=LINE, lw=.8)
        for q in range(0, 361, 45):
            b.axvline(q, color=LINE, lw=.8, ls=(0, (3, 3)))
    ax[0].plot(deg, v, color=BLUE, lw=2)
    ax[0].set_ylabel(r"$\bar g(n)$", fontsize=14)
    d = np.diff(v) / np.diff(t)
    mid = (deg[1:] + deg[:-1]) / 2
    for q in range(0, 360, 45):
        s = (mid > q) & (mid < q + 45)
        ax[1].plot(mid[s], d[s], color=ORANGE, lw=1.6)
    ax[1].set_ylabel("slope (difference quotients)", fontsize=12)
    ax[1].set_xticks(range(0, 361, 45), [r"$e_1$", r"$(1,1)$", r"$e_2$", r"$(-1,1)$", r"$-e_1$", r"$(-1,-1)$", r"$-e_2$", r"$(1,-1)$", r"$e_1$"], color=INK)
    ax[1].set_xlabel("direction of the normal vector $n$")
    ax[0].set_xlim(0, 360)
    fig.tight_layout()
    save(fig, sys.argv[1])
    print("largest slope", np.abs(d).max(), "jumps", [(q, round(float(np.diff(d)[4 * q - 1]), 3)) for q in range(45, 360, 45)])
