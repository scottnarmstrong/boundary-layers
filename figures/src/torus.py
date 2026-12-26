"""Pieces of three boundary lines, wrapped on the period cell. The color is the value of the boundary data."""
import sys
import numpy as np
from halfplanes import GOLDEN
from layers import direction
from model import g
from style import LINE, SIGNED, plt, save

CASES = [(0, "$n=e_1$"), (np.arctan(1 / 12), "slope 1/12"), (GOLDEN, "slope 0.618…")]
LENGTH = 12

if __name__ == "__main__":
    fig, ax = plt.subplots(1, 3, figsize=(10.2, 3.75))
    s = np.linspace(-LENGTH / 2, LENGTH / 2, 9001)
    for b, (angle, title) in zip(ax, CASES):
        n = direction(angle)
        y = np.mod(np.array([.25 - s * n[1], .25 + s * n[0]]), 1)
        b.scatter(*y, c=g(*y), cmap=SIGNED, vmin=-2, vmax=2, s=9, lw=0)
        b.set(xlim=(0, 1), ylim=(0, 1), aspect="equal", xticks=[], yticks=[])
        for v in b.spines.values():
            v.set_color(LINE)
        b.set_title(title, fontsize=13)
    fig.subplots_adjust(left=.01, right=.99, top=.9, bottom=.02, wspace=.08)
    save(fig, sys.argv[1])
