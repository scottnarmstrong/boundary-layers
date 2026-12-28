"""Why a rational direction makes a cone: solutions in half-planes whose normal vector n is at a small distance rho from e_1.

The medium and the boundary values are those of the running example (model.py). At n = e_1 the solution tends to a constant phi(s),
which depends on the position s of the boundary {x . e_1 = s}. The function phi has the period one. For a normal n close to e_1 the
position s varies slowly along the boundary {x . n = 0}: at the point with the coordinate z along the boundary, s = -rho z.
First row: the solution. Second row: the solution of the homogenized equation, here the Laplace equation, with the boundary values
phi(-rho z)."""
import sys
from multiprocessing import Pool
import numpy as np
from layers import TWO_PI, Layer, direction
from model import OFFSET, ghat, medium, workers
from style import INK, SIGNED, plt, save

RHO = (1 / 4, 1 / 8, 1 / 16)
WIDTH, DEPTH, PX = 16, 8, 40


def limits(n=64):
    """The Fourier coefficients c_j of phi, from the solution at n = e_1 (up to a tiny rotation) at a depth between 5 and 6."""
    layer = Layer(medium, direction(OFFSET)).solve(ghat)
    s = np.arange(n) / n
    # the half-plane {x_1 < 0}, and the medium shifted by s: the boundary is at the position s of the medium
    v = np.array([layer.field(np.array([-5.5]), np.array([0.]), shift=(q, 0.))[0] for q in s])
    w = np.array([layer.field(np.array([-5.0]), np.array([.3]), shift=(q, 0.))[0] for q in s])
    assert np.abs(v - w).max() < 1e-5                           # it is constant there
    return np.fft.fft(v) / n


def grid():
    z = (np.arange(WIDTH * PX) + .5) / PX - WIDTH / 2
    t = (np.arange(DEPTH * PX) + .5) / PX
    return np.meshgrid(z, t)


def solution(rho):
    angle = np.arcsin(rho)                                      # n = sqrt(1 - rho^2) e_1 + rho e_2
    n = direction(angle)
    z, t = grid()
    layer = Layer(medium, n).solve(ghat)
    return layer.field(-z * n[1] - t * n[0], z * n[0] - t * n[1]), layer.tail(ghat)


def homogenized(rho, c):
    z, t = grid()
    j = np.fft.fftfreq(len(c), 1 / len(c))
    keep = abs(j) <= 8
    return sum((q * np.exp(TWO_PI * (-1j * k * z - abs(k) * t) * rho)).real for q, k in zip(c[keep], j[keep]))


def picture(done, c):
    z, t = grid()
    width, left, gap, top = 13.2, .95, .26, .52
    w = (width - left - .92 - 2 * gap) / 3                      # the panels have the proportions of the region
    h = w * DEPTH / WIDTH
    height = top + 2 * h + .36 + .52
    fig = plt.figure(figsize=(width, height))
    for col, (rho, (v, tail)) in enumerate(zip(RHO, done)):
        for row, f in enumerate((v, homogenized(rho, c))):
            y = height - top - h - row * (h + .36)
            b = fig.add_axes([(left + col * (w + gap)) / width, y / height, w / width, h / height])
            im = b.imshow(f, origin="lower", extent=(-WIDTH / 2, WIDTH / 2, 0, DEPTH), cmap=SIGNED, vmin=-2, vmax=2, interpolation="bilinear", aspect="auto")
            b.set_xticks([])
            b.set_yticks([0, 2, 4, 6, 8] if col == 0 else [])
            b.tick_params(labelsize=13)
            for s in ("top", "right", "left"):
                b.spines[s].set_visible(False)
            b.spines["bottom"].set(color=INK, linewidth=2)
            b.axhline(1 / (TWO_PI * rho), color=INK, lw=1, ls=(0, (5, 4)), alpha=.75)
            if row == 0:
                b.set_title(r"$\rho=1/%d$" % round(1 / rho), fontsize=18, pad=8)
            if col == 0:
                b.set_ylabel(("the solution", "homogenized\nequation")[row], fontsize=14, labelpad=6)
        b.annotate("", xy=(-WIDTH / 2, -.42), xytext=(-WIDTH / 2 + 1 / rho, -.42), annotation_clip=False,
                   arrowprops=dict(arrowstyle="<->", color=INK, lw=1, shrinkA=0, shrinkB=0))
        b.text(-WIDTH / 2 + .5 / rho, -.62, r"period $1/\rho$" if col else r"$1/\rho$", ha="center", va="top", fontsize=15)
    b.text(WIDTH / 2 - .15, 1 / (TWO_PI * rho) + .12, r"depth $1/(2\pi\rho)$", ha="right", va="bottom", fontsize=15)
    y0 = height - top - 2 * h - .36
    cb = fig.colorbar(im, cax=fig.add_axes([(width - .72) / width, y0 / height, .15 / width, (2 * h + .36) / height]), ticks=[-2, -1, 0, 1, 2])
    cb.outline.set_visible(False)
    cb.ax.tick_params(labelsize=13)
    return fig


if __name__ == "__main__":
    c = limits()
    with Pool(workers(3)) as p:
        done = p.map(solution, RHO)
    print("phi: mean", c[0].real.round(6), "modes", np.abs(c[1:4]).round(6))
    t = grid()[1]
    for rho, (v, tail) in zip(RHO, done):
        w = homogenized(rho, c)
        for q in (.25, .5, 1, 2, 4):
            row = np.argmin(abs(t[:, 0] - q))
            print("rho", rho, "depth", q, "largest |v - w|", np.abs(v - w)[row].max().round(4), "largest |w|", np.abs(w[row]).max().round(4))
        print("rho", rho, "homogenized datum", round(tail, 5), "divided by rho", round(tail / rho, 5))
    save(picture(done, c), sys.argv[1])
