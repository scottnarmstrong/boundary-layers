"""The Dirichlet problem -div(a(x/eps) grad u) = 0 in the unit disk, u = g(x/eps) on the circle.

Finite volumes on a polar grid. The linear system is solved by conjugate gradients; the preconditioner is the Laplace operator,
which is inverted with the Fourier transform in the angle and elimination in the radius."""
import sys
import numpy as np
from scipy.fft import irfft, rfft


def solve(a, g, eps, per_cell=20, tol=1e-6, workers=8):
    nr = int(np.ceil(per_cell / eps))
    nt = 2 * int(2 ** np.ceil(np.log2(np.pi * nr / 1.25)))
    h, w = 1 / nr, 2 * np.pi / nt
    r, rf, th = (np.arange(nr) + 0.5) * h, np.arange(nr + 1) * h, np.arange(nt) * w
    at = lambda R, T: a(R * np.cos(T) / eps, R * np.sin(T) / eps)
    cr = at(rf[:, None], th[None]) * rf[:, None] / h * w      # radial faces, 0 .. nr (the last one is the boundary)
    ct = at(r[:, None], th[None] + w / 2) / r[:, None] * h / w  # angular faces, between j and j + 1
    cr[0], cr[-1] = 0, cr[-1] * 2                             # half a cell to the boundary
    bd = g(np.cos(th) / eps, np.sin(th) / eps)
    diag = cr[:-1] + cr[1:] + ct + np.roll(ct, 1, 1)

    def apply(u):
        out = diag * u
        out[1:] -= cr[1:-1] * u[:-1]
        out[:-1] -= cr[1:-1] * u[1:]
        f = ct * np.roll(u, -1, 1)
        out -= f
        out -= np.roll(ct * u, 1, 1)
        return out

    m = np.arange(nt // 2 + 1)
    lam = (2 - 2 * np.cos(m * w)) * (h / w)
    up = rf * w / h
    up[-1] *= 2
    d = up[:-1, None] + up[1:, None] + lam[None] / r[:, None]
    c = np.empty_like(d)
    piv = np.empty_like(d)
    piv[0] = d[0]
    for i in range(1, nr):
        c[i - 1] = up[i] / piv[i - 1]
        piv[i] = d[i] - up[i] * c[i - 1]

    def precondition(f):
        F = rfft(f, axis=1, workers=workers)
        F[0] /= piv[0]
        for i in range(1, nr):
            F[i] = (F[i] + up[i] * F[i - 1]) / piv[i]
        for i in range(nr - 2, -1, -1):
            F[i] += c[i] * F[i + 1]
        return irfft(F, nt, axis=1, workers=workers)

    b = np.zeros((nr, nt))
    b[-1] = cr[-1] * bd
    u = np.zeros_like(b)
    res = b.copy()
    z = precondition(res)
    p, rz = z.copy(), (res * z).sum()
    start = rz
    for it in range(400):
        q = apply(p)
        al = rz / (p * q).sum()
        u += al * p
        res -= al * q
        z = precondition(res)
        new = (res * z).sum()
        if new < tol**2 * start:
            break
        p = z + new / rz * p
        rz = new
    print(f"eps = 1/{1 / eps:g}: grid {nr} x {nt}, {it + 1} iterations", file=sys.stderr)
    return r, th, u, bd


def harmonic(r, values):
    """The harmonic function in the disk with equidistant boundary values, at the radii r and the same angles."""
    F = rfft(values) / len(values)
    m = np.arange(len(F))
    return irfft(np.power(np.asarray(r)[:, None], m[None]) * F[None], len(values), axis=1) * len(values)


def sample(r, th, u, x, y, boundary=None):
    """Bilinear interpolation at points with Cartesian coordinates x, y. Points outside the disk give nan."""
    if boundary is not None:
        r, u = np.append(r, 1), np.vstack([u, boundary])
    R, T = np.hypot(x, y), np.mod(np.arctan2(y, x), 2 * np.pi)
    i = np.clip(np.searchsorted(r, R) - 1, 0, len(r) - 2)
    s = np.clip((R - r[i]) / (r[i + 1] - r[i]), 0, 1)
    q = T / (2 * np.pi) * len(th)
    j = q.astype(int) % len(th)
    f = q - np.floor(q)
    k = (j + 1) % len(th)
    v = (1 - s) * ((1 - f) * u[i, j] + f * u[i, k]) + s * ((1 - f) * u[i + 1, j] + f * u[i + 1, k])
    return np.where(R <= 1, v, np.nan)
