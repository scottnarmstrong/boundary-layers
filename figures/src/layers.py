"""Boundary layers in half-planes for the scalar equation with coefficient a(y) in two dimensions.

In the moving phase U(y, t) the equation (D - n d_t) . a(y) (D - n d_t) U = 0 has a coefficient which does not depend on the
distance t. So its solutions are sums of exponentials exp(-mu t) u(y), and these solve a quadratic eigenvalue problem in y.
For an irrational direction the bounded solutions are the constants and the exponentials with Re mu > 0, and the homogenized
datum of g is the constant part of g in this expansion. The computation keeps finitely many Fourier modes. It needs a direction
which is not parallel to any of their wave vectors, up to rounding."""
import numpy as np

TWO_PI = 2 * np.pi


class Medium:
    """The periodic coefficient a, given by a function of two variables, with the Fourier modes |k_1|, |k_2| <= K."""

    def __init__(self, a, K=7, fine=64):
        self.a, self.K = a, K
        y = np.arange(fine) / fine
        self.coef = np.fft.fft2(a(*np.meshgrid(y, y, indexing="ij"))) / fine**2
        r = np.arange(-K, K + 1)
        self.k = np.array([(i, j) for i in r for j in r])
        self.zero = len(self.k) // 2
        d = self.k[:, None, :] - self.k[None, :, :]
        self.A = self.coef[d[..., 0] % fine, d[..., 1] % fine]
        self.fine = fine

    def coefficients(self, g):
        """Fourier coefficients of a function on the torus, in the order of the modes."""
        y = np.arange(self.fine) / self.fine
        c = np.fft.fft2(g(*np.meshgrid(y, y, indexing="ij")) * np.ones((self.fine, self.fine))) / self.fine**2
        return c[self.k[:, 0] % self.fine, self.k[:, 1] % self.fine]


class Layer:
    """The bounded solutions in the half-plane {x . n < 0}, with outer normal n."""

    def __init__(self, medium, n):
        self.m, self.n = medium, np.asarray(n, float) / np.hypot(*n)
        A, l = medium.A, TWO_PI * medium.k
        al = l @ self.n                                       # E = i l U - n U'
        L0 = -np.einsum("ia,ij,ja->ij", l, A, l)              # (i l - n s) . A (i l - n s) u = 0 with s = -mu
        L1 = -1j * (al[:, None] * A + A * al[None, :])
        N = len(A)
        inv = np.linalg.inv(A)
        M = np.block([[np.zeros((N, N)), np.eye(N)], [-inv @ L0, -inv @ L1]])
        s, w = np.linalg.eig(M)
        order = np.argsort(s.real)
        s, w = s[order], w[:N, order]
        self.mu, self.u = -s[: N - 1], w[:, : N - 1]          # the N - 1 decaying exponentials; the constant is added by hand
        const = np.zeros((N, 1), complex)
        const[medium.zero] = 1
        self.basis = np.hstack([const, self.u])
        self.weight = np.linalg.solve(self.basis.T, np.eye(N)[:, 0])   # datum -> its constant part

    def tail(self, ghat):
        """The homogenized datum of the function with Fourier coefficients ghat."""
        return (self.weight @ ghat).real

    def density(self, y1, y2):
        """The density of the homogenized datum: tail(g) is the integral of g against it."""
        phase = np.exp(-1j * TWO_PI * (np.multiply.outer(y1, self.m.k[:, 0]) + np.multiply.outer(y2, self.m.k[:, 1])))
        return (phase @ self.weight).real

    def solve(self, ghat):
        self.c = np.linalg.solve(self.basis, ghat)
        return self

    def field(self, x1, x2, shift=(0, 0)):
        """The solution at the points x of the half-plane; the medium is shifted by `shift`."""
        x1, x2 = np.asarray(x1, float), np.asarray(x2, float)
        t = -(x1 * self.n[0] + x2 * self.n[1])
        y1, y2 = x1 + shift[0], x2 + shift[1]
        out = np.empty(x1.size, complex)
        K = self.m.K
        r = np.arange(-K, K + 1)
        for lo in range(0, x1.size, 20000):
            sl = slice(lo, lo + 20000)
            tt = np.maximum(t.ravel()[sl], 0)
            modes = (np.exp(-np.multiply.outer(tt, self.mu)) * self.c[1:]) @ self.u.T
            e1 = np.exp(1j * TWO_PI * np.multiply.outer(y1.ravel()[sl], r))
            e2 = np.exp(1j * TWO_PI * np.multiply.outer(y2.ravel()[sl], r))
            out[sl] = np.einsum("pij,pi,pj->p", modes.reshape(-1, len(r), len(r)), e1, e2) + self.c[0]
        return out.reshape(x1.shape).real

    def gradient_norm(self, t):
        """The L2 norm on the torus of the gradient at the distances t."""
        l = TWO_PI * self.m.k
        out = []
        for tt in np.atleast_1d(t):
            ex = np.exp(-self.mu * tt) * self.c[1:]
            U, dU = self.u @ ex, self.u @ (-self.mu * ex)
            E = 1j * l * U[:, None] - self.n * dU[:, None]
            out.append(np.sqrt((np.abs(E) ** 2).sum()))
        return np.array(out)


def direction(angle):
    return np.array([np.cos(angle), np.sin(angle)])
