"""The homogenized Dirichlet datum of the example "Kinks at every rational normal", in dimension two or three.

The coefficient is A = (1 + eta a) I, and the boundary values are g = -u . grad a. The Fourier coefficients of a are a_0 = 0 and
a_k = exp(-decay |k|) for k != 0. The number eta is chosen such that eta max|a| = CONTRAST < 1/2.

Only the frequencies |k| <= R are kept. Then a layer is the decaying solution of a linear system u' = D u - G h, h' = D h - B u in
the depth, with constant coefficients: u is the potential, h the normal flux, D = n . grad, G is the inverse of the multiplication
by 1 + eta a, and B = -(P grad) . (1 + eta a) (P grad) with the projection P to the boundary. For the decaying solutions h = X u with
a symmetric matrix X, which solves the Riccati equation X G X = B + X D - D X. For eta = 0 it is the diagonal matrix p = |P 2 pi k|.
Since a is even, everything is real in the basis of the functions cos(2 pi k . y), sin(2 pi k . y).

The datum is linear in u. So the program computes the vector G(n) with gbar(n) = u . G(n)."""
import os
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
import numpy as np

TAU = 2 * np.pi
CONTRAST = .45


class Example:
    def __init__(self, R, d, decay, contrast=CONTRAST, matrices=True):
        self.R, self.d, self.decay = R, d, decay
        big = int(np.ceil(40 / decay)) if d == 2 else int(np.ceil(24 / decay))
        r = np.arange(-big, big + 1)
        norm = np.sqrt(sum(x.astype(float)**2 for x in np.meshgrid(*[r] * d, indexing="ij", sparse=True)))
        self.eta = contrast / (np.exp(-decay * norm).sum() - 1)
        r = np.arange(-R, R + 1)
        k = np.stack(np.meshgrid(*[r] * d, indexing="ij"), -1).reshape(-1, d)
        k = k[(k**2).sum(1) <= R * R]
        lead = np.array([next((x for x in q if x), 0) for q in k])
        k = k[lead > 0]                                             # one of k, -k
        self.k = k = k[np.argsort((k**2).sum(1), kind="stable")]
        self.l = TAU * k
        self.h = h = len(k)
        if not matrices:                                            # enough for the first variation
            return
        ahat = lambda q: np.where((q == 0).all(-1), 0, np.exp(-decay * np.sqrt((q**2).sum(-1))))
        minus, plus = ahat(k[:, None] - k[None]), ahat(k[:, None] + k[None])
        one = ahat(k)
        self.Ac = np.eye(h) + self.eta * (minus + plus)             # cos - cos and sin - sin
        self.As = np.eye(h) + self.eta * (minus - plus)
        full = np.block([[np.ones((1, 1)), np.sqrt(2) * self.eta * one[None]], [np.sqrt(2) * self.eta * one[:, None], self.Ac]])
        self.Gc = np.linalg.inv(full)[1:, 1:]
        self.Gs = np.linalg.inv(self.As)
        # correctors (sine series, in the orthonormal basis sqrt2 sin), homogenized matrix, boundary values
        rhs = -np.sqrt(2) * self.eta * self.l * one[:, None]        # the sine coefficients of d_l (eta a)
        self.chi = np.linalg.solve(self.l @ self.l.T * self.Ac, rhs)
        self.hom = np.eye(d) + np.sqrt(2) * self.eta * (one[:, None] * self.l).T @ self.chi
        self.g = np.sqrt(2) * self.l * one[:, None]                 # the sine coefficients of -d_i a

    def riccati(self, n, tol=1e-9, steps=200, info=False):
        """The matrix X at the normal n (irrational, up to rounding), by a fixed point iteration."""
        h, a = self.h, self.l @ n
        b = self.l - a[:, None] * n
        p = np.sqrt((b**2).sum(1))
        bb = b @ b.T
        Bc, Bs = bb * self.As, bb * self.Ac                         # grad cos = - sin, grad sin = cos
        w = 1 / np.sqrt(p)
        d1 = 1 / (p[:, None] + p + 1j * (a[:, None] - a))
        d2 = 1 / (p[:, None] + p + 1j * (a[:, None] + a))
        X = np.diag(np.r_[p, p])
        W = np.r_[w, w]
        for it in range(steps):
            GX = np.vstack([self.Gc @ X[:h], self.Gs @ X[h:]])
            r = -X @ GX
            r[:h, :h] += Bc
            r[h:, h:] += Bs
            # X D - D X with D (c, s) = (a s, -a c)
            r[:h, :h] -= X[:h, h:] * a + a[:, None] * X[h:, :h]
            r[:h, h:] += X[:h, :h] * a - a[:, None] * X[h:, h:]
            r[h:, :h] += -X[h:, h:] * a + a[:, None] * X[:h, :h]
            r[h:, h:] += X[h:, :h] * a + a[:, None] * X[:h, h:]
            cc, cs, sc, ss = r[:h, :h], r[:h, h:], r[h:, :h], r[h:, h:]
            e1 = ((cc + ss) + 1j * (cs - sc)) * d1
            e2 = ((cc - ss) - 1j * (cs + sc)) * d2
            step = np.block([[e1.real + e2.real, e1.imag - e2.imag], [-e1.imag - e2.imag, e1.real - e2.real]]) / 2
            X = X + step
            X = (X + X.T) / 2
            size = np.abs(step * W * W[:, None]).max()
            if info:
                print(it, size)
            if size < tol:
                return X
            if not size < 1e3:
                break
        raise RuntimeError(f"no convergence at {n}: {size}")

    def datum(self, n, **kw):
        """The vector G(n)."""
        n = np.asarray(n, float) / np.linalg.norm(n)
        X = self.riccati(n, **kw)[self.h:, self.h:]
        return -(self.chi @ n) @ X @ self.g / (n @ self.hom @ n)

    def first_variation(self, n):
        """The derivative of G(n) at eta = 0, a sum over the frequencies; n may be an array of normals."""
        a = n @ self.l.T
        L = (self.l**2).sum(1)
        p = np.sqrt(np.maximum(L - a**2, 0))
        return 2 * (p * a * (np.exp(-2 * self.decay * np.sqrt(L) / TAU) / L)) @ self.l

    def cone(self, k):
        """The slopes of the cones at the rational direction nu = k/|k|, as a vector which is linear in u like G(n): near nu,
        gbar(n) = gbar(nu) + rho u . cone(k) + a linear function + O(rho^2) with rho = |P_nu n|. This is the formula of the
        theorem on the cones, sum_j |2 pi j| Lambda conj(c~_j) c_j / (nu . Ahat nu) over the multiples j of k, where c_j and c~_j are
        the coefficients of the limits of the layers with the boundary values g and - nu . chi. (For d = 3 it is used that
        Ahat is a multiple of the identity in this example.)"""
        k = np.asarray(k, int)
        nu = k / np.linalg.norm(k)
        shift = np.eye(self.d) - np.outer(nu, nu)
        shift = shift @ np.array([1, -np.sqrt(2), np.sqrt(3)])[:self.d]        # a direction orthogonal to nu
        X = self.riccati(unit(nu + 1e-8 * shift))
        h, a = self.h, self.l @ nu
        slow = np.nonzero((self.l**2).sum(1) - a**2 < 1e-6)[0]
        fast = np.setdiff1d(np.arange(h), slow)
        F = np.r_[fast, h + fast]
        GX = np.vstack([self.Gc @ X[:h][:, F], self.Gs @ X[h:][:, F]])
        D = np.zeros((2 * h, 2 * h))
        D[np.arange(h), h + np.arange(h)], D[h + np.arange(h), np.arange(h)] = a, -a
        C = D[np.ix_(F, F)] - GX[F]                                 # the evolution of the fast potentials
        f = np.vstack([np.zeros((h, self.d + 1)), np.c_[self.g, -self.chi @ nu]])
        N, t = nu @ self.hom @ nu, shift / np.linalg.norm(shift)
        Lam = np.sqrt(N * (t @ self.hom @ t) - (nu @ self.hom @ t)**2)
        out = np.zeros(self.d)
        for j in slow:
            row = lambda M: (M[j] - 1j * M[h + j]) / np.sqrt(2)     # the coefficient of exp(2 pi i j . y)
            c = row(f) - row(GX) @ np.linalg.solve(1j * a[j] * np.eye(len(F)) - C, f[F])
            out += 2 * abs(a[j]) * Lam / N * (np.conj(c[-1]) * c[:-1]).real
        return out


def unit(p):
    return p / np.linalg.norm(p, axis=-1, keepdims=True)
