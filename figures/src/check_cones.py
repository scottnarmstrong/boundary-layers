"""Numerical checks of the computations for sphere.py and decomposition.py. It prints the numbers.

    python3 check_cones.py"""
import sys
from multiprocessing import Pool
import numpy as np
import scipy.linalg
from cones import TAU, Example, unit
from model import workers
import decomposition
import sphere


def by_eigenvectors(e, n):
    """G(n) by another method: a sorted Schur decomposition of the matrix of the linear system, in the basis exp(2 pi i k . y)."""
    n = unit(np.asarray(n, float))
    k = np.vstack([np.zeros((1, e.d)), e.k, -e.k])
    q = np.sqrt(((k[:, None] - k[None])**2).sum(-1))
    A = np.eye(len(k)) + e.eta * np.where(q > 0, np.exp(-e.decay * q), 0)
    ell = TAU * k
    a = (ell @ n)[1:]
    b = (ell - np.outer(ell @ n, n))[1:]
    M = np.block([[np.diag(1j * a), -np.linalg.inv(A)[1:, 1:]], [-(b @ b.T) * A[1:, 1:], np.diag(1j * a)]])
    _, Z, m = scipy.linalg.schur(M, output="complex", sort=lambda x: x.real < 0)
    assert m == len(a)
    X = Z[m:, :m] @ np.linalg.inv(Z[:m, :m])
    chi = np.linalg.solve((ell[1:] @ ell[1:].T) * A[1:, 1:], 1j * ell[1:] * A[1:, :1])
    hom = np.eye(e.d) + (A[0, 1:, None] * 1j * ell[1:]).T @ chi
    g = -1j * ell[1:] * np.exp(-e.decay * q[1:, :1])
    return (np.conj(-chi @ n) @ X @ g).real / (n @ hom @ n).real


def exact(n):
    """G(n) with the frequencies |k| <= R, and the first variation of the others."""
    e = Example(exact.R, 3, sphere.DECAY)
    big = Example(sphere.R_FIRST, 3, sphere.DECAY, matrices=False)
    n = unit(n + sphere.OFF)
    return e.datum(n) + e.eta * (big.first_variation(n) - e.first_variation(n))


def quotient(e, k, w, r):
    """Half of the jump of the derivative of G at k/|k| in the direction w, from differences with the step r."""
    nu, w = unit(np.asarray(k, float)), unit(np.asarray(w, float))
    G = lambda s: e.datum(np.sqrt(1 - s * s) * nu + s * w)
    d = 1e-7
    # G(nu) by extrapolation from the distances d and 2 d
    at = G(d) + G(-d) - (G(2 * d) + G(-2 * d)) / 2
    return (G(r) + G(-r) - 2 * at) / (2 * r)


if __name__ == "__main__":
    np.set_printoptions(precision=7, suppress=True, linewidth=150)
    rng = np.random.default_rng(1)
    print("1. Two methods for the linear system")
    for e in (Example(8, 2, .4), Example(4, 3, .4)):
        n = unit(rng.normal(size=(5, e.d)))
        print("  d =", e.d, "largest difference", max(np.abs(e.datum(q) - by_eigenvectors(e, q)).max() for q in n))

    print("2. Small eta: (G / eta - F) / |F| for the contrast 0.45, 0.045, 0.0045")
    for d, R in ((2, 8), (3, 5)):
        n = unit(rng.normal(size=d))
        for c in (.45, .045, .0045):
            e = Example(R, d, .4, contrast=c)
            F = e.first_variation(n)
            print("  d =", d, "contrast", c, np.linalg.norm(e.datum(n) / e.eta - F) / np.linalg.norm(F))

    print("3. Symmetry: G(S n) = S G(n) for a signed permutation S, computed without using it")
    e, n = Example(6, 3, .4), unit(rng.normal(size=3))
    G, H = e.datum(n), e.datum(np.array([-n[2], n[0], -n[1]]))
    print("  difference", np.abs(H - np.array([-G[2], G[0], -G[1]])).max())

    print("4. Slopes at rational directions: difference quotients (steps 1e-2, 1e-3, 1e-4), cone formula")
    e = Example(decomposition.R, 2, decomposition.DECAY)
    for k in ((1, 0), (1, 1), (2, 1), (3, 1), (3, 2)):
        print("  d = 2", k, *[quotient(e, k, (-k[1], k[0]), r) @ decomposition.V for r in (1e-2, 1e-3, 1e-4)], e.cone(k) @ decomposition.V)
    e = Example(6, 3, sphere.DECAY)
    for k in ((1, 0, 0), (1, 1, 0), (1, 1, 1), (2, 1, 0)):
        a = np.cross(k, (.2, .5, .7))
        for w in (a, np.cross(k, a)):
            print("  d = 3", k, *[quotient(e, k, w, r) @ sphere.V for r in (1e-2, 1e-3, 1e-4)], e.cone(k) @ sphere.V)

    print("5. The sphere: number of frequencies and interpolation. Errors relative to max |gbar|, after subtraction of the linear part")
    n = unit(np.vstack([rng.normal(size=(20, 3)), [[1, 0, 0], [1, 1, 0], [1, 1, 1], [2, 1, 0], [2, 1, 1], [2.02, 1, 1.01], [3, 2, 1]]]))
    out = {}
    for R, m in ((7, 14), (8, 14), (9, 14), (10, 9)):
        exact.R = R
        with Pool(workers(m)) as p:
            out[R] = np.array(p.map(exact, n, chunksize=1)) @ sphere.V
    out["picture"] = sphere.vector(n) @ sphere.V
    _, _, value = sphere.surface()
    top = float(sphere.surface.top)
    for R in (7, 8, 9, "picture"):
        d = out[R] - out[10]
        d -= n @ np.linalg.lstsq(n, d, rcond=None)[0]
        print("  ", R, "against R = 10:", np.abs(d).max() / top)
