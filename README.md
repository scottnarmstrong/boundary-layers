# Boundary layers in periodic homogenization

[![Build and verify](https://github.com/scottnarmstrong/boundary-layers/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/scottnarmstrong/boundary-layers/actions/workflows/build.yml)
[![Comparator](https://github.com/scottnarmstrong/boundary-layers/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/scottnarmstrong/boundary-layers/actions/workflows/comparator.yml)

This repository contains a [formalization in Lean 4](lean/README.md) of the main theorems of five papers on elliptic systems with oscillating coefficients and oscillating boundary data. This page describes the problem, the theorems and the ideas of the proofs.

<p align="center"><img src="figures/sphere.webp" width="640" alt="A turning sphere with a relief: cones of different heights sit at the directions of the lattice vectors"></p>

*Homogenized boundary data on the unit sphere in dimension three (computed). The height of the relief above the direction $n$ is the value at the boundary point with the normal vector $n$; negative values are blue and positive values orange. The function has cones at the directions of the lattice vectors, and they become smaller very fast when the vector gets longer.*

| | |
|---|---|
| S. Armstrong, T. Kuusi, J.-C. Mourrat and C. Prange, [*Quantitative analysis of boundary layers in periodic homogenization*](https://doi.org/10.1007/s00205-017-1142-z), 2017 | convergence rates for the Dirichlet problem, optimal in dimension four and higher |
| Z. Shen and J. Zhuge, [*Boundary layers in periodic homogenization of Neumann problems*](https://doi.org/10.1002/cpa.21740), 2018 | the Neumann problem in dimension three and higher, with a first-order expansion, and the optimal rates for the Dirichlet problem in dimensions two and three |
| Z. Shen and J. Zhuge, [*Regularity of homogenized boundary data in periodic homogenization of elliptic systems*](https://doi.org/10.4171/jems/976), 2020 | the boundary data of the limit are in $W^{1,p}$ for every finite $p$ |
| [*Boundary layers to all orders in periodic homogenization*](paper/boundary-layers-to-all-orders.pdf), 2026, a paper in this repository | an expansion of the solution of the Dirichlet problem and of its derivatives, up to the boundary and to every order in $\varepsilon$ |
| [*The structure of homogenized boundary data*](paper/homogenized-boundary-data-structure.pdf), 2026, a paper in this repository | the boundary data of the limit are a smooth function plus a series of cones, and this gives their exact regularity |

Everything which the theorems use is proved in Lean too.

## The problem

Take a material with a fine periodic structure, and prescribe boundary values which oscillate on the same scale $\varepsilon$:

$$-\nabla\cdot\big(A(\tfrac x\varepsilon)\nabla u_\varepsilon\big)=0\quad\text{in }\Omega ,\qquad u_\varepsilon(x)=g(x,\tfrac x\varepsilon)\quad\text{on }\partial\Omega .$$

The coefficients $A(y)$ and the function $g(x,y)$ are periodic in $y$ with respect to the lattice $\mathbb Z^d$. When $\varepsilon\to0$, the solution inside the domain sees only an average. The coefficients are replaced by a constant matrix, as in the classical theory of homogenization, and the boundary values are replaced by a function $\bar g$ on $\partial\Omega$, the *homogenized boundary data*. The limit $\bar u$ solves the problem with this matrix and these boundary values.

What is $\bar g$? In general it is not the mean of $g$ over a period, because the averaging takes place in a layer near the boundary, where the coefficients oscillate too. To find it, zoom in at a boundary point, and freeze the first variable of $g$ there. On the scale $\varepsilon$ the domain is a half-space. All that is left to know about the boundary is its outer normal vector $n$, and its position in the periodic structure.

![Solutions in four half-planes](figures/halfplanes.png)

*Solutions in half-planes with the same coefficients and the same periodic boundary values, drawn with the boundary at the bottom. In the first two pictures the boundary runs along the lattice, up to a tiny tilt which is used in the computation. It sees the same part of the structure over and over, and in the depth which is shown the value depends on the position of the boundary. In the last picture the slope of the normal vector is irrational. The boundary sees everything, and the value far away does not depend on the position. In the third picture the direction is close to the first one. One has to go farther to see the limit.*

Call the direction $n$ rational if it is the direction of a vector of the lattice, and irrational otherwise. If $n$ is irrational, then the solution in the half-space tends to a constant which does not depend on the position of the half-space. This constant is $\bar g$ at the point with the normal $n$. If $n$ is rational, then the solution also tends to a constant, but in general to a different one for each position. The rational directions are dense. This is the difficulty of the subject: how fast the boundary values average out depends on the arithmetic of the normal vector, and it changes from point to point.

![The solution of an oscillating problem in a disk, and its limit](figures/convergence.gif)

*Left: the solution of an elliptic equation in a disk. The coefficients and the boundary values oscillate on the scale ε, which decreases during the film; negative values are blue and positive values orange. Right: the limit. The oscillation of the boundary values averages out, but not equally fast everywhere. It takes longer near the points where the normal vector of the circle has a simple lattice direction, such as (1,0), (0,1) or (1,1).*

## The homogenized boundary data

So $\bar g$ is a function on the boundary which knows about the arithmetic of the normal vector. What does it look like?

### A smooth function and cones

The function $\bar g$ depends linearly on $g$. There is a kernel $K(n,y)$, which depends only on the coefficients and on the type of the problem, with

$$\bar g(x)=\int_{\mathbb T^d}K(n(x),y) g(x,y) dy .$$

Let $\nu=k/\vert k\vert$ be a rational direction, where $k$ is a vector of the lattice without common divisor. Close to $\nu$ write $n=\sqrt{1-\rho^2} \nu+\rho \omega$, with a unit vector $\omega$ orthogonal to $\nu$. So $\rho$ measures the distance from $\nu$, and $\omega$ is the direction in which one goes away from it.

**Theorem** (*The structure of homogenized boundary data*, 2026). For the Dirichlet and for the Neumann problem

$$K(n)=K_0(n)+\sum_{\nu\ \text{rational}}\rho_\nu B_\nu(\rho_\nu,\omega_\nu) .$$

The functions $K_0$ and $B_\nu$ are smooth, and the size of $B_\nu$, with all its derivatives, decreases faster than every power of $\vert k\vert$.

Each term of the series is a cone with its vertex at $\nu$, up to terms of higher order. The vertices are dense, but almost all cones are tiny.

<p align="center"><img src="figures/decomposition.svg" width="820" alt="The homogenized datum in the plane as the sum of a smooth function and of cones, and its derivative"></p>

*An example in the plane, as a function of the angle of $n$ (computed). At the top $\bar g$ and its smooth part, in the middle the cones, whose slopes are computed from the formula below. At the bottom the derivatives. The derivative of $\bar g$ jumps at the lattice directions, and that of the smooth part has no visible jumps.*

### Why a rational direction makes a cone

Take a half-space whose normal is close to the rational direction $\nu$. In a first layer near the boundary the solution behaves as if the normal were $\nu$: it settles to a value which depends on the position of the boundary in the periodic structure. But this position changes slowly along the boundary, with a period of order $1/\rho$. So below the first layer there is a second problem, with constant coefficients, in which a wave of this long period decays. Its flux is proportional to the frequency of the wave, that is, to $\rho$, and it depends on the direction $\omega$ of the wave. A function of the form $\rho$ times a function of $\omega$ is a cone.

![Solutions in three half-planes whose normal vectors tend to a lattice direction](figures/two-layers.png)

*First row: solutions in half-planes, with the boundary at the bottom, for three normal vectors at the distance $\rho$ from $\nu=(1,0)$. Second row: the solutions of the homogenized equation whose boundary values are the limits for $n=\nu$, as a function of the position of the boundary. Above the first layer the two agree better and better when $\rho$ becomes small. Far from the boundary the solutions in the first row tend to $0.24$, $0.13$ and $0.06$. This is $\bar g$, and it is nearly proportional to $\rho$.*

That the second problem determines the value of $\bar g$ at $\nu$ was shown by [Feldman and Zhang 2019](https://doi.org/10.2140/apde.2019.12.1963). It also determines the slope of the cone:

**Theorem** (cone formula). At a point $x_0$ with rational normal $\nu$, for the Dirichlet problem and with a linear function $L$,

$$\bar g(x)=\bar g(x_0)+\rho \Big(L\omega+\bar A_{\nu\nu}^{-1} \big\langle\tilde\varphi^{\mathsf T} \mathcal N_\omega\varphi\big\rangle\Big)+O(\rho^2) .$$

Here $\bar A$ is the homogenized matrix, $\varphi$ is the slow wave, $\tilde\varphi$ is the wave for the adjoint problem with a corrector as boundary values, $\mathcal N_\omega$ maps the boundary values of a solution of the homogenized equation to its flux, and the brackets denote a mean value. There is a similar formula for the Neumann problem.

### Regularity

How many derivatives does $\bar g$ have? For both problems and every $1\lt p\lt\infty$, Shen and Zhuge proved in 2020 that $\bar g\in W^{1,p}(\partial\Omega)$, with the estimate

$$\Vert\bar g\Vert_{W^{1,p}(\partial\Omega)}\leq C_p\Big(\int_{\mathbb T^d}\Vert g(\cdot,y)\Vert_{C^1(\partial\Omega)}^2 dy\Big)^{1/2} .$$

The structure theorem gives the exact answer. A cone in dimension $d-1$ which is not linear has $s$ derivatives in $L^p$ if and only if $s\lt1+\frac{d-1}p$, and the sum of all cones is as good as a single one.

**Theorem** (*The structure of homogenized boundary data*, 2026). For both problems

$$\bar g\in W^{s,p}(\partial\Omega)\qquad\text{for all }1\leq p\lt\infty\text{ and }s\lt1+\tfrac{d-1}p .$$

If there is a single point at which $\bar g$ is not differentiable, then this is false for $s=1+\frac{d-1}p$, whatever $p$ is. If $\bar g$ is differentiable everywhere, then it has one more derivative: it is in $C^{1,1}$, and in $W^{s,p}$ for $s\lt2+\frac{d-1}p$.

<p align="center"><img src="figures/spaces.svg" width="560" alt="The range of the spaces in dimension three"></p>

*The spaces $W^{s,p}(\partial\Omega)$ in dimension three. The homogenized data belong to all spaces below the orange line, for finite $p$. Above the line all functions are $C^1$, and in general $\bar g$ is not.*

In particular $\bar g$ is Lipschitz. A short [note](paper/homogenized-boundary-data.pdf) in this repository has a direct proof of this fact, and an explicit example in which $\bar g$ is not differentiable; both are formalized as well.

### Far from the rational directions, and close to all of them

Most points of the boundary have a normal vector which is badly approximated by rational directions. The cones near such a point are so small that they cannot be seen from there. At every point with a Diophantine normal, and so at almost every point, $\bar g$ has a Taylor expansion of every order. More precisely, outside of a set of arbitrarily small measure $\bar g$ coincides with a smooth function.

On the other hand, there are examples in which $\bar g$ has a kink at *every* point with rational normal, for the Dirichlet and for the Neumann problem. The coefficients are $1+\eta a(y)$ with a fixed function $a$, and this holds for all small numbers $\eta$ except for countably many.

## Convergence

The convergence theorems hold for elliptic systems of any size, with smooth periodic coefficients and data, and without any symmetry, in smooth, bounded and uniformly convex domains. Besides the Dirichlet problem above, they cover the Neumann problem in which the flux through the boundary is a sum of tangential derivatives of oscillating functions $g_{ij}(x,\frac x\varepsilon)$. For this problem $\bar g$ is the array of the homogenized functions $\bar g_{ij}$.

**Dirichlet problem** (Armstrong, Kuusi, Mourrat and Prange 2017; Shen and Zhuge 2018). For $2\leq q\lt\infty$ and every $\delta\gt0$,

$$\int_\Omega\vert u_\varepsilon-\bar u\vert^q\leq C\varepsilon^{\beta-\delta} ,\qquad \beta=\tfrac12\ \text{ if }d=2 ,\qquad \beta=1\ \text{ if }d\geq3 .$$

The first paper proves this for $d\geq4$, and with the exponents $\frac13$ and $\frac23$ for $d=2$ and $d=3$. The second one improves the regularity of $\bar g$, and this gives the exponents $\frac12$ and $1$. Up to $\delta$ these are the rates for constant coefficients, and they are optimal.

**Neumann problem** (Shen and Zhuge 2018). For $d\geq3$, solutions with mean zero and every small $\sigma\gt0$,

$$\Vert u_\varepsilon-\bar u\Vert_{L^2(\Omega)}\leq C\varepsilon^{1/2-\sigma} .$$

If the data do not oscillate, then the next term of the expansion in $\varepsilon$ also contains a boundary layer. The paper identifies this term, also for $d\geq3$, and the error in $L^2(\Omega)$ is at most $C\varepsilon^{3/2-\sigma}$. The formalization adds the rate $\varepsilon^{1/4-\sigma}$ for the Neumann problem with oscillating data in dimension two. It follows by the same method from the regularity theorem of 2020.

## The solution in the layer

The convergence theorems compare the values of $u_\varepsilon$ and $\bar u$, but not their gradients. In a layer near the boundary the gradient of $u_\varepsilon$ is of size $1/\varepsilon$ if the boundary values oscillate. The paper *Boundary layers to all orders* describes the solution there. Let $\delta(x)$ be the distance of $x$ to the boundary.

**Theorem** (*Boundary layers to all orders in periodic homogenization*, 2026). Let $\Omega$ be a smooth bounded domain, $d\geq2$, and let the coefficients and the data be smooth. For every $J\geq0$ and every small $\varepsilon$ there is a sum $w_J$ of $J+1$ terms, computed from solutions of problems in half-spaces, of periodic cell problems, and of problems with constant coefficients in $\Omega$, such that $w_J=u_\varepsilon$ on $\partial\Omega$ and in $\Omega$

$$\vert u_\varepsilon-w_J\vert\leq C\varepsilon^{(J+1)/4} ,\qquad \vert\nabla(u_\varepsilon-w_J)\vert\leq C\frac{\varepsilon^{(J+1)/4}}{\varepsilon+\delta} .$$

There are similar bounds for all higher derivatives, and bounds in $L^r(\Omega)$ for every $1\leq r\leq\infty$ follow by integration. The domain need not be convex, and its boundary may contain flat pieces. For such domains $u_\varepsilon$ does not have a limit in general. This is no contradiction, because the problems with constant coefficients also depend on $\varepsilon$. The proof is in the [paper](paper/boundary-layers-to-all-orders.pdf).

![The gradient near the boundary, and the error of the expansion](figures/layer.png)

*The unit disk with $A=I$ and the boundary values $a(p) e^{2\pi iy_1}$, where $a$ is a smooth function. Left: the size of $\varepsilon\nabla u$ for $\varepsilon=1/300$, at the distance $\delta$ from a boundary point with the normal vector $n$. The curve is the depth of the layer in the half-space with the same normal. Near the lattice direction $e_1$ the layer is much deeper. Right: the largest error of the gradient after $J+1$ terms, multiplied by $\varepsilon+\delta$, for thirteen values of $\varepsilon$. The dashed lines show the powers of $\varepsilon$ in the theorem.*

## The ideas of the proofs of convergence

This section and the steps 1 to 7 of the guide explain the proofs of the first three papers. Step 8 is about the structure of the homogenized data. The proofs for the last two papers are in the papers themselves.

**1. Only the boundary matters.** In the Dirichlet problem the solution at a point $x_0$ is an integral of the boundary values against the Poisson kernel. If $x_0$ is not too close to the boundary point $x$, then the kernel of the oscillating equation is close to the kernel $\bar P$ of the limit, times an oscillating factor. Near each boundary point this factor is close to that of a half-space:

$$u_\varepsilon(x_0)\approx\int_{\partial\Omega}\bar P(x_0,x) \omega\big(n(x),\tfrac x\varepsilon\big) g\big(x,\tfrac x\varepsilon\big) d\sigma(x) .$$

The factor $\omega(n,y)$ is periodic in $y$. It comes from the solution of the adjoint equation in the half-space with the normal $n$. If the oscillation averages out, what remains is the mean of the product over the period cell,

$$\bar g(x)=\int_{\mathbb T^d}\omega(n(x),y) g(x,y) dy .$$

**2. The boundary is cut according to the arithmetic of the normal.** Near a boundary point the domain is replaced by a half-space. The smaller the piece of the boundary, the better is this approximation. On the other hand the piece must be large enough for the oscillation to average out, and near a simple lattice direction this takes longer. So the pieces have different sizes, between $\varepsilon$ and $\sqrt\varepsilon$ up to small powers. On the largest ones the approximation is not good, but they cover only a small part of the boundary.

![The boundary covered by disks of different sizes](figures/cover.png)

*An illustration of the pieces, on the unit circle. The largest disks sit at the simplest lattice directions.*

**3. The half-space is turned.** In each piece the mean is taken with one normal vector, and one has to know how much $\bar g$ changes from there to the other points of the piece. In low dimensions this was the largest error in the first paper. So how does the value far from the boundary change when the half-space is turned?

![A half-plane turns in a fixed medium](figures/turning.gif)

*Left: the solution in a half-plane whose normal vector n turns from one coordinate axis to the other. The medium does not move. Right: the value infinitely far from the boundary. Near a direction of the lattice the layer becomes much longer than the strip in the picture, and the color at its top is not yet the limit.*

If two half-spaces are compared, starting from the same position in the periodic structure, then the coefficients at the distance $t$ from the boundary differ by up to $Ct\vert n-n'\vert$. This is costly if the layers are long. In 2018 Shen and Zhuge measured the energy of the difference with a negative power of $t$ as a weight, which gives less importance to what happens far away. In 2020 they combined this with sharper bounds for the layers, and obtained an estimate which loses only an arbitrarily small power of their length. This is why $\bar g$ is in $W^{1,p}$ for every finite $p$.

**The formal proof** follows this line, but it avoids Poisson, Green and Neumann functions. The picture shows how its parts fit together. Instead of the values of $u_\varepsilon$ at points it estimates integrals of $u_\varepsilon$ against test functions, with the help of solutions of the adjoint equation.

![The structure of the proofs](figures/proof-map.svg)

## The proofs, step by step

| Step | |
|---|---|
| [1. The torus](story/1-torus.md) | layers in half-spaces, with one more variable and a degenerate equation |
| [2. The formula](story/2-formula.md) | the homogenized data are an average with a density |
| [3. Long layers](story/3-layers.md) | how strong a layer is, and how far it reaches |
| [4. Two directions](story/4-two-directions.md) | the comparison of two half-spaces, and the regularity of the data |
| [5. The curved boundary](story/5-boundary.md) | from the domain to the half-space |
| [6. The rates](story/6-rates.md) | the cover of the boundary, and the count of the errors |
| [7. The theorems](story/7-theorems.md) | what exactly is proved |
| [8. The cones](story/8-cones.md) | why the homogenized data are a smooth function plus cones |

## Background

**Half-spaces.** For rational directions the solution converges exponentially fast to a constant, which can depend on the position of the half-space ([Moskow and Vogelius 1997](https://doi.org/10.1017/s0308210500027050), [Allaire and Amar 1999](https://doi.org/10.1051/cocv:1999110)). [Gérard-Varet and Masmoudi 2011](https://doi.org/10.4171/jems/286) treated directions which are badly approximated by rational ones. [Prange 2013](https://doi.org/10.1137/120876502) proved the convergence for every irrational direction, and showed that in general there is no algebraic rate, even for the Laplace equation in the plane.

**Homogenization.** [Gérard-Varet and Masmoudi 2012](https://doi.org/10.1007/s11511-012-0083-5) proved that $u_\varepsilon$ converges, with a rate, in smooth uniformly convex domains. The rates above for the Dirichlet problem are improvements of theirs. [Zhuge 2018](https://doi.org/10.1080/03605302.2018.1446160) treated the Dirichlet problem in domains of finite type.

**Continuity of the data.** Gérard-Varet and Masmoudi also proved the first estimates for the regularity of $\bar g$. [Aleksanyan 2017](https://doi.org/10.1007/s00229-016-0905-4) treated media which do not depend on one lattice direction $\nu_0$, and proved a Lipschitz bound for the Dirichlet data on every set $\vert n\cdot\nu_0\vert\gt\tau\gt0$. For linear systems, [Feldman and Zhang 2019](https://doi.org/10.2140/apde.2019.12.1963) found the limits of the Dirichlet data at the rational directions, and proved Hölder continuity with every exponent below $1/d$. For nonlinear equations the homogenized data can be discontinuous in dimension $d\geq3$: see [Feldman and Kim 2017](https://doi.org/10.24033/asens.2338) for equations in nondivergence form, and Feldman and Zhang for an example in divergence form.

## The formalization

The library has about 278,000 lines in 1292 files. It contains no `sorry` and uses only the three standard axioms of Lean. Nothing is assumed from the theory of elliptic systems: what is not in [Mathlib](https://github.com/leanprover-community/mathlib4) is proved here, for instance the solvability of the boundary value problems, the smoothness of the solutions, the uniform Lipschitz estimates of [Avellaneda and Lin](https://doi.org/10.1002/cpa.3160400607) in the form needed here, and the theory of the layers in half-spaces.

One does not have to read the library to know what is proved. Seven files, called `Challenge.lean`, use nothing but Mathlib and state the theorems with all definitions. A separate program checks that the library proves exactly these statements. There are fifty of them: eleven for the theorems of the first three papers and their consequences, three for the note, thirteen for the expansion, and twenty-three for the structure of the homogenized data.

The page [**Lean formalization**](lean/README.md) contains the statements, the correspondence with the papers, and the instructions for checking. The [differences](lean/docs/differences.md) between the formal statements and the printed ones are listed and explained, together with seven errors and misprints in the arXiv versions of the papers. None of them changes a rate or a regularity exponent.

## What is in this repository

| | |
|---|---|
| [`lean/`](lean) | the formalization |
| [`story/`](story) | the guide to the proofs |
| [`figures/`](figures) | the figures, and the programs which compute them |
| [`paper/`](paper) | the papers *The structure of homogenized boundary data* and *Boundary layers to all orders in periodic homogenization*, with checksums and time stamps, and the note *Homogenized boundary data are Lipschitz*, all as PDF and LaTeX |
| [`formalization.yaml`](formalization.yaml) | data about the formalization in a standard format |

## Use of AI

The formalization was directed by Scott Armstrong, an author of the first paper. The other authors of the first three papers were not involved. Agents based on GPT-6.2 Sol wrote the Lean proofs for the first three papers and for the note, agents based on Claude Sonnet 5.6 and Claude Opus 5.6 those for the expansion, and agents based on GPT-6.2 Sol and Claude Sonnet 5.6 those for the structure of the homogenized data. Claude Opus 5.6 organized the work, and wrote the texts and the programs for the figures. Every formal statement was checked by an agent which had not written it. Lean checks all proofs.

The structure of the homogenized data was found, and first proved, by GPT-6.3 Astra. It had been asked whether these data have more than one derivative in $L^p$ for finite $p$. The expansion and its proof were found by GPT-6.3 Astra as well, which had been asked for an expansion of the gradient in the boundary layer. Some steps were changed in the formalization, and the paper on the expansion follows the formal proof. Claude Opus 5.6 wrote both papers, and other AI agents examined them.

The two theorems of the note were also found, and first proved, by GPT-6.3 Astra. An agent based on Claude Opus 5.6, which refereed this proof, sketched a shorter one, and agents based on GPT-6.2 Sol worked it out; it is the proof in the note, which Claude Opus 5.6 wrote.

## Citation and license

Please cite the papers for the theorems, and [`CITATION.cff`](CITATION.cff) for the formalization. The Lean code and the programs are licensed under the [Apache License 2.0](LICENSE). The papers in `paper/`, the texts and the figures are not covered by this license; all rights to them are reserved.
