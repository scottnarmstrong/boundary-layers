"""The difference between the solution and its limit in the disk, for two values of eps."""
import sys
from multiprocessing import Pool
import numpy as np
import disk
from convergence import grid, limit
from model import a, cached, g, workers
from style import INK, SIGNED, plt, save

CELLS = (20.25, 81.25)
SIZE = 520


def error(cells):
    r, th, u, bd = disk.solve(a, g, 1 / cells, per_cell=16, tol=1e-4, workers=6)
    return disk.sample(r, th, u, *grid(SIZE), bd)


if __name__ == "__main__":
    ref = limit(SIZE)
    with Pool(workers(2)) as p:
        done = cached("flares", lambda: np.array(p.map(error, CELLS)))
    fig, ax = plt.subplots(1, 2, figsize=(10.4, 5.35))
    for b, v, c in zip(ax, done, CELLS):
        v = (v - ref).reshape(SIZE, 2, SIZE, 2).mean((1, 3))
        im = b.imshow(v, extent=(-1.004, 1.004, -1.004, 1.004), cmap=SIGNED, vmin=-1, vmax=1, interpolation="lanczos")
        b.add_patch(plt.Circle((0, 0), 1, fill=False, color=INK, lw=.8))
        b.set_title(rf"$u_\varepsilon-\bar u$,   $\varepsilon\approx1/{int(c)}$", fontsize=14)
        b.axis("off")
        # arcs of length sqrt(eps) around the directions of the lattice vectors (1,0), (1,1), ...
        for q in range(0, 360, 45):
            t = np.radians(q) + np.linspace(-.5, .5, 30) / np.sqrt(c)
            b.plot(1.03 * np.cos(t), 1.03 * np.sin(t), color=INK, lw=3, solid_capstyle="butt")
        b.set(xlim=(-1.06, 1.06), ylim=(-1.06, 1.06))
    fig.subplots_adjust(left=.01, right=.92, top=.92, bottom=.01, wspace=.03)
    c = fig.colorbar(im, cax=fig.add_axes([.94, .12, .012, .7]), ticks=[-1, 0, 1])
    c.outline.set_visible(False)
    save(fig, sys.argv[1])
