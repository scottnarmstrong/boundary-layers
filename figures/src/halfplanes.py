"""Solutions in half-planes with four different boundaries. The boundary is drawn at the bottom."""
import sys
from multiprocessing import Pool
import numpy as np
from layers import Layer, direction
from model import OFFSET, ghat, medium, workers
from style import INK, SIGNED, plt, save

WIDTH, DEPTH, PX = 12, 9, 34
GOLDEN = np.arctan(2 / (1 + np.sqrt(5)))
CASES = [(0, .25, r"$n=e_1$"), (0, .75, r"$n=e_1$, another position"), (np.arctan(1 / 12), .25, "slope 1/12"),
         (GOLDEN, .25, "slope 0.618…")]


def points(angle):
    """Points of the half-plane {x . n < 0}: the coordinate s along the boundary, the depth t from the bottom to the top."""
    s = (np.arange(WIDTH * PX) + .5) / PX - WIDTH / 2
    t = (np.arange(DEPTH * PX) + .5) / PX
    s, t = np.meshgrid(s, t)
    n = direction(angle)
    return -s * n[1] - t * n[0], s * n[0] - t * n[1]


def field(case):
    angle, shift, _ = case
    layer = Layer(medium, direction(angle + OFFSET)).solve(ghat)
    return layer.field(*points(angle), shift=(shift, 0)), layer.tail(ghat)


if __name__ == "__main__":
    with Pool(workers(4)) as p:
        done = p.map(field, CASES)
    fig, ax = plt.subplots(1, 4, figsize=(13.2, 2.95))
    for b, (v, tail), (_, _, title) in zip(ax, done, CASES):
        im = b.imshow(v, origin="lower", extent=(-WIDTH / 2, WIDTH / 2, 0, DEPTH), cmap=SIGNED, vmin=-2, vmax=2, interpolation="bilinear")
        b.set_title(title, fontsize=12)
        b.set_xticks([])
        b.set_yticks([0, 4, 8] if b is ax[0] else [])
        for s in ("top", "right", "left"):
            b.spines[s].set_visible(False)
        b.spines["bottom"].set(color=INK, linewidth=2)
        print(title, "mean of the top row", round(float(v[-1].mean()), 3), "homogenized datum", round(tail, 3))
    ax[0].set_ylabel("distance to the boundary")
    fig.subplots_adjust(left=.05, right=.925, top=.98, bottom=0, wspace=.06)
    c = fig.colorbar(im, cax=fig.add_axes([.94, .11, .012, .76]), ticks=[-2, -1, 0, 1, 2])
    c.outline.set_visible(False)
    save(fig, sys.argv[1])
