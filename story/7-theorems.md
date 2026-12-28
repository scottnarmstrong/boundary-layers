# Step 7. The theorems

[Overview](../README.md) · [← Step 6](6-rates.md) · [Step 8 →](8-cones.md)

This page summarizes the theorems which are proved in Lean, in the usual notation. The page [Theorems](../lean/docs/theorems.md) contains the complete statements, with links to the fifty formal statements. The page [Lean formalization](../lean/README.md) also links to their proofs. The expansion in the layer is not treated in this guide. Its theorem is on the [front page](../README.md#the-solution-in-the-layer), and the proof is in the [paper](../paper/boundary-layers-to-all-orders.pdf).

## The setting

- $d\geq2$ is the dimension and $m\geq1$ the number of equations.
- The coefficients $A(y)$ are smooth, periodic with respect to $\mathbb Z^d$, and elliptic: $\lambda\vert E\vert^2\leq A(y)E\cdot E$ for a number $\lambda\gt0$, all $y$ and all $E\in\mathbb R^{d\times m}$. They need not be symmetric.
- $\Omega\subset\mathbb R^d$ is a smooth, bounded and uniformly convex domain, with the outer normal vector $n$.
- $\widehat A$ is the homogenized matrix.

**The Dirichlet problem** (D). The data are a smooth function $g(x,y)$ which is periodic in $y$:

$$-\nabla\cdot\big(A(\tfrac x\varepsilon)\nabla u_\varepsilon\big)=0\ \text{ in }\Omega ,\qquad u_\varepsilon=g(x,\tfrac x\varepsilon)\ \text{ on }\partial\Omega .$$

Its limit is the problem with the matrix $\widehat A$ and the boundary values $\bar g$.

**The Neumann problem** (N). The data are smooth functions $g_{ij}(x,y)$, for $1\leq i,j\leq d$, which are periodic in $y$:

$$-\nabla\cdot\big(A(\tfrac x\varepsilon)\nabla u_\varepsilon\big)=0\ \text{ in }\Omega ,\qquad n\cdot A(\tfrac x\varepsilon)\nabla u_\varepsilon=\sum_{i,j}T_{ij}\cdot\nabla\big(g_{ij}(x,\tfrac x\varepsilon)\big)\ \text{ on }\partial\Omega ,$$

where $T_{ij}=n_ie_j-n_je_i$, and where the integrals of $u_\varepsilon$ and of its limit over $\Omega$ are zero. The derivatives are tangential, but they act on the fast variable too, so the flux can be as large as $1/\varepsilon$. Its limit is the problem with the matrix $\widehat A$ and the flux $\sum_{ij}T_{ij}\cdot\nabla\bar g_{ij}$, in the weak sense. In the convergence theorems a second term $g_0(x,x/\varepsilon)$ without derivatives is allowed. The Neumann problem has a solution only if the integral of this term over $\partial\Omega$ is zero, so its mean over $\partial\Omega$ is subtracted, for each $\varepsilon$. In the limit this term becomes its average over $y$, minus the mean of this average over $\partial\Omega$.

The function $\bar g$ is given by an explicit formula at every boundary point, and the functions $\bar g_{ij}$ at every point with a good normal vector. [Step 2](2-formula.md) explains them.

Two norms of the data occur, one with the mean square in the fast variable and one with the supremum:

$$R_g=\Big(\int_{\mathbb T^d}\Vert g(\cdot,y)\Vert_{C^1(\partial\Omega)}^2 dy\Big)^{1/2} ,\qquad S_g=\sup_{y\in\mathbb T^d}\Vert g(\cdot,y)\Vert_{C^1(\partial\Omega)} .$$

The $C^1$ norm contains the function and its tangential gradient in $x$. The constants in the convergence rates depend on the domain, the coefficients, the data and the exponents, but not on $\varepsilon$. The convergence theorems also state that the homogenized data exist and that the problems have unique solutions.

## The convergence

**Armstrong, Kuusi, Mourrat and Prange 2017, Theorem 1.** For the Dirichlet problem, every $2\leq q\lt\infty$ and every $\delta\gt0$,

$$\int_\Omega\vert u_\varepsilon-\bar u\vert^q\leq C\varepsilon^{\beta-\delta} ,\qquad \beta=\tfrac13\ (d=2) ,\quad \tfrac23\ (d=3) ,\quad 1\ (d\geq4) .$$

The function $\bar g$ is bounded. If $d=2$, it is in $W^{s,1}(\partial\Omega)$ for every $0\lt s\lt\frac23$. If $d\geq3$, its gradient is in weak $L^{2(d-1)/3}$.

**Shen and Zhuge 2018, Theorem 1.2.** For the Dirichlet problem in $d=2$ and $d=3$ and every $\sigma\gt0$,

$$\Vert u_\varepsilon-\bar u\Vert_{L^2(\Omega)}\leq C\varepsilon^{\gamma-\sigma} ,\qquad \gamma=\tfrac14\ (d=2) ,\quad \tfrac12\ (d=3) .$$

If $d\geq3$, then $\Vert\bar g\Vert_{W^{1,q}(\partial\Omega)}\leq C_qS_g$ for $1\leq q\lt d-1$. The formal statement also contains the corresponding bound in the plane, for $W^{s,1}(\partial\Omega)$ and every $0\lt s\lt1$.

**Shen and Zhuge 2018, Theorem 1.1.** For the Neumann problem, $d\geq3$ and $0\lt\sigma\lt\frac12$,

$$\Vert u_\varepsilon-\bar u\Vert_{L^2(\Omega)}\leq C\varepsilon^{1/2-\sigma} ,$$

and the functions $\bar g_{ij}$ satisfy the same bound in $W^{1,q}(\partial\Omega)$ for $1\leq q\lt d-1$. A second formal statement is for terms $g_0$ for which the integrals over $\partial\Omega$ are zero from the beginning, for each $\varepsilon$ and in the limit, so that nothing is subtracted.

**Shen and Zhuge 2018, Theorem 9.1.** Let $d\geq3$, and consider a Neumann problem with a smooth source $F$ in $\Omega$ and a smooth flux $g$ which do *not* oscillate, with $\int_\Omega F+\int_{\partial\Omega}g=0$. All solutions have the mean zero. There is a function $v$ which does not depend on $\varepsilon$, such that for $0\lt\sigma\lt\frac12$

$$\Big\Vert u_\varepsilon-\bar u-\varepsilon\sum_k\chi_k(\tfrac x\varepsilon)\partial_k\bar u-\varepsilon v\Big\Vert_{L^2(\Omega)}\leq C\varepsilon^{3/2-\sigma}\Vert\bar u\Vert_{W^{3,\infty}(\Omega)} .$$

Here $\chi_k$ are the correctors of $A$. The function $v$ solves a homogenized Neumann problem. Its source is a combination of third derivatives of $\bar u$. Its flux is the sum of the homogenized flux of a boundary layer and of a combination of second derivatives of $\bar u$, and it is bounded in $L^q(\partial\Omega)$, for $1\lt q\lt d-1$, by a constant times the norm of $\bar u$ in $W^{2,\infty}(\Omega)$. The constants do not depend on $F$ and $g$.

**The best rates together.** The formalization also states what one gets from all these results, for all small $\delta,\sigma\gt0$:

| | $d=2$ | $d\geq3$ |
|---|---|---|
| (D), integral of $\vert u_\varepsilon-\bar u\vert^q$, for $2\leq q\lt\infty$ | $\varepsilon^{1/2-\delta}$ | $\varepsilon^{1-\delta}$ |
| (N), norm in $L^2(\Omega)$ | $\varepsilon^{1/4-\sigma}$ | $\varepsilon^{1/2-\sigma}$ |

The convergence rate for the Neumann problem in the plane is not contained in the papers. It follows from the same proof, together with the regularity theorem of 2020.

## The regularity of the homogenized data

The theorems above contain statements about the regularity of $\bar g$. The following ones are stronger.

**Shen and Zhuge 2020, Theorems 1.1 and 1.2.** For both problems, $d\geq2$ and $1\lt p\lt\infty$,

$$\Vert\bar g\Vert_{W^{1,p}(\partial\Omega)}\leq C_pR_g .$$

The number of derivatives of $A$ on which $C_p$ depends is determined by $d$ and $p$. It follows that the data are Hölder continuous with every exponent below one. Lean states this consequence separately for the two problems.

***Homogenized boundary data are Lipschitz*, Theorem 1.** There is an integer $K$ which depends only on $d$, such that the homogenized data of both problems agree almost everywhere on $\partial\Omega$ with a function $\bar g$ for which

$$\sup_{x}\vert\bar g(x)\vert+\sup_{x\neq x'}\frac{\vert\bar g(x)-\bar g(x')\vert}{\vert x-x'\vert}\leq C R_g .$$

The constant $C$ depends on $d$, $m$, $\lambda$, $\Omega$ and a bound for the derivatives of $A$ up to the order $K$.

**Theorem 2 of the same note.** Let $\Omega$ be the unit ball, and consider the scalar equation with $A(y)=(1+\frac1{50}\cos(2\pi y_1))I$. For the Dirichlet problem with $g=\sin(2\pi y_1)$, and for the Neumann problem with $g_{12}=\sin(2\pi y_1)$ and $g_{ij}=0$ otherwise, no function which agrees with the homogenized data almost everywhere is differentiable along the sphere at the point $e_1$.

In the Neumann problem these are statements about the functions $\bar g_{ij}$, not about the flux, which contains their derivatives. The proof of the last two theorems is in [the note](../paper/homogenized-boundary-data.pdf). The convergence theorems do not use them.

## The structure of the homogenized data

These are the main theorems of [*The structure of homogenized boundary data*](../paper/homogenized-boundary-data-structure.pdf). They hold for $d\geq2$ and for both problems. Let $D=d-1$ be the dimension of the boundary. For a primitive lattice vector $k$ let $\nu=k/\vert k\vert$, and near $\nu$ write $n=\sqrt{1-\rho^2} \nu+\rho \omega$ with a unit vector $\omega$ orthogonal to $\nu$. [Step 8](8-cones.md) explains the proof.

**The structure.** The homogenized data are given by a kernel, $\bar g(x)=\int_{\mathbb T^d}K(n(x),y) g(x,y) dy$, and

$$K(n)=K_0(n)+\sum_\nu\rho_\nu B_\nu(\rho_\nu,\omega_\nu) .$$

The functions $K_0$ and $B_\nu$ are smooth. All derivatives of $B_\nu$ decrease faster than every power of $\vert k\vert$.

**The regularity.** For $1\leq p\lt\infty$ the function $\bar g$ is in $W^{s,p}(\partial\Omega)$ for every $s\lt1+\frac Dp$. For $1\leq p\leq\infty$ it is in the Besov space $B^s_{p,\infty}(\partial\Omega)$ with $s=1+\frac Dp$. If $1\leq j\leq d-1$, then the derivatives of order $j$ are functions, which are bounded for $j=1$ and in weak $L^{D/(j-1)}$ for $j\geq2$. For $d\geq3$ the derivatives of order $d$ are a function plus point masses and principal values at the rational points. For $d=2$ the first derivative is a Lipschitz function plus a series of jumps.

**One kink.** If $\bar g$ is not differentiable at one point, then it is not in $W^{s,p}(\partial\Omega)$ for $s=1+\frac Dp$, for any $p\lt\infty$. If it is differentiable at every point, then it is in $C^{1,1}$, and in $W^{s,p}(\partial\Omega)$ for $s\lt2+\frac Dp$. It is always differentiable at the points with an irrational normal.

**Single points.** At a point with a rational normal $\bar g$ has an expansion of every order in powers of $\rho$, with coefficients which are smooth functions of $\omega$. At a point with a Diophantine normal it has a Taylor expansion of every order. This is the case at almost every point of the boundary. Outside of a set of arbitrarily small measure $\bar g$ agrees with a smooth function.

**The cone formula.** The term of first order at a rational normal is a linear function of $\omega$ plus an energy: the pairing of two solutions of the homogenized equation in the half-space. Their boundary values are the limits of the layer at $\nu$, for the given problem and for the adjoint one. All terms are explicit. For a laminate they can be computed by hand.

**Kinks at every rational normal.** Let $a$ be a smooth periodic function all of whose Fourier coefficients $a_k$ with $k\neq0$ are different from zero. On the unit ball there are smooth data for which the homogenized data of both problems have a kink at every rational normal, if the coefficients are $1+\eta a(y)$ and $\eta$ is small, except for countably many values of $\eta$.

---

[← Step 6](6-rates.md) · [Overview](../README.md) · [Step 8: The cones →](8-cones.md)
