"""The expansion of the paper "Boundary layers to all orders in periodic homogenization" for the Laplace equation in the
unit disk with the boundary values a(p) exp(2 pi i y_1), a = 1 + 0.3 cos(phi) + 0.2 sin(2 phi), at p = (cos phi, sin phi).

The coefficients are constant, so there are no cell problems, and only the pieces of order zero matter. On a piece with
the reference normal nu let kappa = |P_nu e_1|.
  kappa = 0: the layer is equal to its limit exp(2 pi i theta_1), and the later layers are zero;
  kappa > 0: the limit is zero, and Z_j = exp(2 pi i y_1 + rho t) w_j(phi, t) with rho = 2 pi i nu_1 - 2 pi kappa
             and a polynomial w_j in t, which is computed from w_(j-1).
So v_0 is the harmonic function with the boundary values of the first kind, and v_j = 0 for j >= 1. The factor
1/(1 - eps t) in the operator R is expanded in powers of eps t, and the derivatives in phi are exact."""
import numpy as np
from math import factorial

TP = 2*np.pi
MT = 10                     # powers of eps*t kept in 1/(1-eps t)

# Taylor jets


def jmul(a, b):
    """product of Taylor jets, axis -2 is the jet order"""
    K = min(a.shape[-2], b.shape[-2])
    sh = np.broadcast_shapes(a.shape[:-2], b.shape[:-2])
    out = np.zeros(sh+(K, max(a.shape[-1], b.shape[-1])), complex)
    for r in range(K):
        for i in range(r+1):
            out[..., r, :] += a[..., i, :]*b[..., r-i, :]
    return out


def jdiff(a):
    K = a.shape[-2]
    return a[..., 1:, :]*np.arange(1, K)[:, None]


def step_jet(x, K):
    """jets of Theta(x) = 1/(1+exp(1/x-1/(1-x))), 0<=x<=1 (smooth step)."""
    x = np.asarray(x, float)
    flip = x > .5
    z = np.where(flip, 1-x, x)
    out = np.zeros((K, x.size))
    ok = z > 2e-3
    zz = z[ok]
    if zz.size:
        g = np.array([-(-1.)**i/zz**(i+1) + 1/(1-zz)**(i+1) for i in range(K)])
        E = np.zeros_like(g); E[0] = np.exp(g[0])
        for k in range(1, K):
            E[k] = sum(i*g[i]*E[k-i] for i in range(1, k+1))/k
        s = np.zeros_like(g)                       # s = E/(1+E)
        for k in range(K):
            s[k] = (E[k]-sum(s[k-i]*E[i] for i in range(1, k+1)))/(1+E[0])
        out[:, ok] = s
    sg = (-1.)**np.arange(K)
    out[:, flip] *= -sg[:, None]
    out[0, flip] += 1
    return out


def theta(x):
    x = np.clip(np.asarray(x, float), 0, 1)
    return step_jet(x.ravel(), 1)[0].reshape(x.shape)


def amp(phi):
    return 1+.3*np.cos(phi)+.2*np.sin(2*phi)


def amp_jet(phi, K):
    o = np.zeros((K, phi.size))
    for r in range(K):
        o[r] = (.3*np.cos(phi+r*np.pi/2)+.2*2**r*np.sin(2*phi+r*np.pi/2))/factorial(r)
    o[0] += 1
    return o

# patches


class Patches:
    """Centres at spacing h ~ q^2, references by the rounding lemma, weights
    phi_i = 1-Theta((phi-phi_i)/h) right of the centre, Theta((phi-phi_{i-1})/h) left."""

    def __init__(s, eps, lim=None):       # lim: references only for angles <= lim
        s.eps = eps; s.q = q = eps**.25
        s.M = 2*int(np.ceil(np.pi/q**2)); s.h = TP/s.M
        s.phi = np.arange(s.M)*s.h
        B = int(1/q)
        b = np.array([(i, j) for i in range(-B, B+1) for j in range(-B, B+1)
                      if 0 < i*i+j*j <= q**-2])
        b = b[np.argsort((b**2).sum(1), kind='stable')]
        nb = np.sqrt((b**2).sum(1))
        n0 = np.array([np.cos(s.phi), np.sin(s.phi)]).T
        k0 = np.rint(n0/q**2)
        s.nu = np.zeros((s.M, 2)); s.T = np.zeros(s.M); s.k = np.zeros((s.M, 2), int)
        for i in range(s.M if lim is None else int(lim/s.h)):
            mu = k0[i]/np.hypot(*k0[i])
            c = np.abs(mu[0]*b[:, 1]-mu[1]*b[:, 0])
            w = np.nonzero(c < q)[0]
            if w.size:                             # shortest admissible b
                bb = b[w[0]]*(1 if b[w[0]]@mu > 0 else -1)
                s.k[i] = bb; s.T[i] = nb[w[0]]
            else:
                s.k[i] = k0[i]; s.T[i] = 1/q
            s.nu[i] = s.k[i]/np.hypot(*s.k[i])
        s.polar = s.k[:, 1] == 0
        s.kap = np.abs(s.nu[:, 1])

    def cell(s, phi):
        """index i with phi in [phi_i,phi_{i+1}) and x = (phi-phi_i)/h"""
        z = np.mod(phi, TP)/s.h
        i = np.minimum(z.astype(int), s.M-1)
        return i, z-i

    def chi_polar(s, phi):
        i, x = s.cell(phi); th = theta(x)
        return np.where(s.polar[i], 1-th, 0)+np.where(s.polar[(i+1) % s.M], th, 0)

# layers


def dtr(c, rho):                                   # (d_t + rho) on coefficients, axis 0 = degree
    o = rho*c
    m = np.arange(1, c.shape[0]).reshape((-1,)+(1,)*(c.ndim-1))
    o[:-1] += m*c[1:]
    return o


def mtimes(c, eps):                                # multiply by sum_{k<=MT} (eps t)^k
    o = c.copy()
    for k in range(1, MT+1):
        if k < c.shape[0]:
            o[k:] += eps**k*c[:-k]
    return o


def layer_coeffs(eps, phi, hjet, nu, J):
    """Coefficients of w_0..w_J at angles phi.  hjet: jets (J+2, npts) of phi_alpha*a.
    nu: (2, npts), nu_2 != 0.  Returns list of arrays (deg, jet, npts)."""
    K = J+2; npt = phi.size; Nd = J+1+MT
    kap = np.abs(nu[1]); rho = 2j*np.pi*nu[0]-TP*kap; c4 = 4*np.pi*kap
    nj = np.zeros((2, K, npt)); ej = np.zeros((2, K, npt))
    for r in range(K):
        f = 1/factorial(r)
        nj[0, r] = np.cos(phi+r*np.pi/2)*f; nj[1, r] = np.sin(phi+r*np.pi/2)*f
        ej[0, r] = -np.sin(phi+r*np.pi/2)*f; ej[1, r] = np.cos(phi+r*np.pi/2)*f
    dn = nj.copy(); dn[:, 0] -= nu

    def Dg(w):
        a = dtr(w, rho)
        return [2j*np.pi*w-nu[0]*a, -nu[1]*a]

    def Rg(w):
        a = dtr(w, rho)[:, :-1]; b = eps*mtimes(jdiff(w), eps)
        return [-jmul(dn[i][None], a)+jmul(ej[i][None], b) for i in (0, 1)]

    def Ddiv(V):
        return 2j*np.pi*V[0]-nu[0]*dtr(V[0], rho)-nu[1]*dtr(V[1], rho)

    def Rdiv(V):
        o = 0
        for i in (0, 1):
            o = o - jmul(dn[i][None], dtr(V[i], rho)[:, :-1]) \
                  + jmul(ej[i][None], eps*mtimes(jdiff(V[i]), eps))
        return o
    w0 = np.zeros((Nd, K, npt), complex); w0[0] = hjet
    W = [w0]; Q = Dg(w0)
    for j in range(1, J+1):
        RW = Rg(W[-1])
        s = -Ddiv(RW)-Rdiv(Q)                      # jets lose one order per level
        v = np.zeros_like(s)
        for m in range(Nd-1, -1, -1):
            up = (m+1)*v[m+1] if m+1 < Nd else 0
            v[m] = (up-s[m])/c4
        w = np.zeros_like(s)
        w[1:] = v[:-1]/np.arange(1, Nd)[:, None, None]
        DW = Dg(w)
        Q = [DW[i]+RW[i] for i in (0, 1)]
        W.append(w)
    return W


def zcut(delta):
    """zeta(delta) = 1 for delta<=1/4, 0 for delta>=1/2, and zeta'"""
    x = np.clip((delta-.25)*4, 0, 1)
    s = step_jet(np.array([x]), 2)
    return 1-s[0, 0], -4*s[1, 0]


class Layers:
    def __init__(s, P, phi, J):
        s.P, s.phi, s.J, s.eps = P, phi, J, P.eps
        i, x = P.cell(phi); K = J+2
        tj = step_jet(x, K)/P.h**np.arange(K)[:, None]
        aj = amp_jet(phi, K)
        s.items = []
        for side in (0, 1):
            a = (i+side) % P.M
            wj = tj.copy() if side else -tj
            if not side: wj[0] += 1
            sel = np.nonzero(~P.polar[a])[0]
            if sel.size == 0: continue
            hj = jmul(wj[:, sel], aj[:, sel])
            nu = P.nu[a[sel]].T
            W = layer_coeffs(P.eps, phi[sel], hj, nu, J)
            rho = 2j*np.pi*nu[0]-TP*np.abs(nu[1])
            # keep w, (dt+rho) w, d_phi w at jet order zero
            C = np.array([[w[:, 0], dtr(w, rho)[:, 0], w[:, 1]] for w in W])
            s.items.append((sel, nu, C))

    def eval(s, delta):
        """arrays (J+1, npts) of the sums over the patches of Z_j, and of the radial
        and angular components of eps grad(zeta Z_j)"""
        n = s.phi.size; J1 = s.J+1; t = delta/s.eps
        Z = np.zeros((J1, n), complex); Gr = Z.copy(); Ga = Z.copy()
        ze, dz = zcut(delta)
        if ze == 0: return Z, Gr, Ga
        cs, sn = np.cos(s.phi), np.sin(s.phi)
        for sel, nu, C in s.items:
            v = C[:, :, -1].copy()
            for m in range(C.shape[2]-2, -1, -1):
                v = v*t+C[:, :, m]
            c = cs[sel]
            ex = np.exp(2j*np.pi*(c/s.eps+t*(nu[0]-c)) - TP*np.abs(nu[1])*t)
            w, dw, pw = v[:, 0]*ex, v[:, 1]*ex, v[:, 2]*ex
            Z[:, sel] += ze*w
            Gr[:, sel] += ze*(2j*np.pi*c*w-dw) - s.eps*dz*w
            Ga[:, sel] += ze*(-2j*np.pi*sn[sel]*w + s.eps/(1-delta)*pw)
        return Z, Gr, Ga

# exact solution


class Harmonic:
    """Poisson extension of boundary data given on N equispaced angles, evaluated at
    N/fold equispaced angles by folding the damped spectrum."""

    def __init__(s, data, Nout):
        s.N = data.size; s.Nout = Nout
        s.c = np.fft.fft(data)/s.N
        k = np.fft.fftfreq(s.N, 1/s.N); s.k = k; s.ak = np.abs(k)

    def fold(s, c):
        return np.fft.ifft(c.reshape(-1, s.Nout).sum(0))*s.Nout

    def eval(s, delta):
        """value, d_r, (1/r) d_phi"""
        if delta >= 1:
            e0 = (s.ak == 0)*1.; e1 = (s.ak == 1)*1.
        else:
            L = np.log1p(-delta)
            e0 = np.exp(s.ak*L); e1 = np.where(s.ak > 0, np.exp((s.ak-1)*L), 0)
        return s.fold(s.c*e0), s.fold(s.c*e1*s.ak), s.fold(s.c*e1*1j*s.k)


def fft_size(eps):
    return int(max(2**17, 2**np.ceil(np.log2(4*TP/eps))))


def depths(eps, dtau=.1, s0=.1):
    """delta = s0 eps (e^tau - 1), tau uniform, from 0 to 1; Simpson weights"""
    Tm = np.log(1+1/(eps*s0)); n = 2*int(np.ceil(Tm/dtau/2))
    tau = np.linspace(0, Tm, n+1)
    d = s0*eps*np.expm1(tau); d[-1] = 1.
    w = np.ones(n+1); w[1:-1:2] = 4; w[2:-1:2] = 2
    return d, w*(tau[1]/3)*s0*eps*np.exp(tau)


def errors(eps, J=3, Nout=2**16):
    """The maximum of (eps + delta) |grad(u - w_j)| in the disk for j = 0, ..., J."""
    pieces, n = Patches(eps), fft_size(eps)
    ph = np.arange(n) * TP / n
    g = amp(ph) * np.exp(2j * np.pi * np.cos(ph) / eps)
    rest = Harmonic((1 - pieces.chi_polar(ph)) * g, Nout)     # u - v_0
    layers, out = Layers(pieces, np.arange(Nout) * TP / Nout, J), np.zeros(J + 1)
    for delta in depths(eps)[0]:
        _, r, a = rest.eval(delta)
        _, zr, za = layers.eval(delta)
        d = np.hypot(abs(r - np.cumsum(zr, 0) / eps), abs(a - np.cumsum(za, 0) / eps))
        out = np.maximum(out, (eps + delta) * d.max(1))
    return out
