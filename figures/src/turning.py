"""A half-plane turns in a fixed medium: the solution in it, and the homogenized datum as a function of the direction."""
import sys
from multiprocessing import Pool
import numpy as np
from PIL import Image
from halfplanes import DEPTH, WIDTH, points
from layers import Layer, direction
from model import OFFSET, cached, ghat, homogenized_datum, medium, workers
from style import BLUE, INK, LINE, ORANGE, SIGNED, bare, gif, plt

FROM, TO = -12, 102
ANGLES = np.arange(FROM, TO + .01, .5)


def field(deg):
    layer = Layer(medium, direction(np.radians(deg) + OFFSET)).solve(ghat)
    return layer.field(*points(np.radians(deg)), shift=(.25, .25)).astype(np.float32)


def draw(v, tail, deg, curve):
    fig = plt.figure(figsize=(10, 3.5), dpi=100)
    ax = fig.add_axes([.055, .03, .415, .87])
    ax.imshow(v, origin="lower", extent=(-WIDTH / 2, WIDTH / 2, 0, DEPTH), cmap=SIGNED, vmin=-2, vmax=2, interpolation="bilinear", aspect="auto")
    ax.set_xticks([])
    ax.set_yticks([0, 4, 8])
    ax.set_ylabel("distance to the boundary", fontsize=11)
    for s in ("top", "right", "left"):
        ax.spines[s].set_visible(False)
    ax.spines["bottom"].set(color=INK, linewidth=2)
    d = fig.add_axes([.485, .60, .115, .115 * 10 / 3.5])
    d.set(xlim=(-1.25, 1.25), ylim=(-1.25, 1.25), aspect="equal")
    d.axis("off")
    d.add_patch(plt.Circle((0, 0), 1, fill=False, color=LINE, lw=1.2))
    n = direction(np.radians(deg))
    d.annotate("", xy=1.12 * n, xytext=(0, 0), arrowprops=dict(arrowstyle="-|>", color=INK, lw=1.5, shrinkA=0, shrinkB=0))
    d.plot([-n[1], n[1]], [n[0], -n[0]], color=INK, lw=2)
    d.text(0, -1.7, "$n$", ha="center", fontsize=13)
    b = fig.add_axes([.67, .17, .315, .73])
    bare(b)
    b.axhline(0, color=LINE, lw=.8)
    for q in (0, 45, 90):
        b.axvline(q, color=LINE, lw=.8, ls=(0, (3, 3)))
    b.plot(*curve, color=LINE, lw=1.6)
    s = curve[0] <= deg + 1e-6
    b.plot(curve[0][s], curve[1][s], color=BLUE, lw=2.2)
    b.plot([deg], [tail], "o", ms=8, color=ORANGE)
    b.set(xlim=(FROM - 3, TO + 3), ylim=(-.05, .47), xticks=[0, 45, 90], yticks=[0, .2, .4])
    b.set_xticklabels(["$e_1$", "$(1,1)$", "$e_2$"], color=INK, fontsize=12)
    b.set_title(r"homogenized datum $\bar g(n)$", fontsize=12)
    fig.canvas.draw()
    out = Image.fromarray(np.asarray(fig.canvas.buffer_rgba())[..., :3].copy())
    plt.close(fig)
    return out


if __name__ == "__main__":
    fine = np.linspace(FROM, TO, 4 * (TO - FROM) + 1)
    curve = (fine, cached("curve", lambda: homogenized_datum(np.radians(fine), 20)))
    with Pool(workers(20)) as p:
        fields = cached("turning", lambda: np.array(p.map(field, ANGLES, chunksize=2)))
        frames = p.starmap(draw, [(v, curve[1][2 * i], d, curve) for i, (v, d) in enumerate(zip(fields, ANGLES))])
    if len(sys.argv) > 2:
        for k in (24, 34, 90, 204):
            frames[k].save(f"{sys.argv[2]}{k}.png")
    time = [100] * len(frames)
    for q in (0, 45, 90):
        time[int(round((q - FROM) / .5))] = 1200
    gif(frames, sys.argv[1], time)
