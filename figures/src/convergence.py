"""The solution in the disk while eps decreases, next to its limit."""
import sys
from multiprocessing import Pool
import numpy as np
from PIL import Image
import disk
from model import a, cached, g, homogenized_datum, workers
from style import INK, SIGNED, gif, plt

SIZE, LIMIT = 460, .75
CELLS = np.concatenate([np.arange(6, 24, .25), np.arange(24, 40.01, .25)])


def grid(size=SIZE):
    x = np.linspace(-1.004, 1.004, 2 * size)
    return np.meshgrid(x, -x)


def frame(cells):
    r, th, u, bd = disk.solve(a, g, 1 / cells, per_cell=16, tol=1e-4, workers=2)
    return disk.sample(r, th, u, *grid(), bd).astype(np.float32)


def limit(size=SIZE):
    ang = np.arange(1024) / 1024 * 2 * np.pi
    values = cached("circle", lambda: homogenized_datum(ang))
    rr = np.linspace(0, 1, 300)
    return disk.sample(rr, ang, disk.harmonic(rr, values), *grid(size))


def picture(v):
    """An RGB image, averaged over 2 x 2 points, white outside the disk."""
    rgb = SIGNED(np.clip(v / LIMIT, -1, 1) / 2 + .5)[..., :3]
    rgb[np.isnan(v)] = 1
    return rgb.reshape(v.shape[0] // 2, 2, -1, 2, 3).mean((1, 3))


def draw(left, right, cells):
    fig = plt.figure(figsize=(10.0, 5.45), dpi=100)
    for i, (im, title) in enumerate(((left, rf"$u_\varepsilon$,   $\varepsilon=1/{cells:.2f}$"), (right, r"the limit $\bar u$"))):
        ax = fig.add_axes([.02 + .5 * i, .02, .46, .46 * 10 / 5.45])
        ax.imshow(im, extent=(-1.004, 1.004, -1.004, 1.004), interpolation="lanczos")
        ax.add_patch(plt.Circle((0, 0), 1, fill=False, color=INK, lw=.8))
        ax.axis("off")
        fig.text(.25 + .5 * i, .925, title, ha="center", fontsize=16)
    fig.canvas.draw()
    out = np.asarray(fig.canvas.buffer_rgba())[..., :3].copy()
    plt.close(fig)
    return Image.fromarray(out)


if __name__ == "__main__":
    right = picture(limit())
    with Pool(workers(12)) as p:
        values = cached("convergence", lambda: np.array(p.map(frame, CELLS[::-1], chunksize=1)[::-1]))
        frames = p.starmap(draw, [(picture(v), right, c) for c, v in zip(CELLS, values)])
    gif(frames, sys.argv[1], [700] + [110] * (len(frames) - 2) + [2500])
