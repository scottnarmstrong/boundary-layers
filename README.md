# Boundary layers in periodic homogenization

[![Build and verify](https://github.com/scottnarmstrong/boundary-layers/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/scottnarmstrong/boundary-layers/actions/workflows/build.yml)
[![Comparator](https://github.com/scottnarmstrong/boundary-layers/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/scottnarmstrong/boundary-layers/actions/workflows/comparator.yml)

This repository contains a [formalization in Lean 4](lean/README.md) of the main theorems of five papers on elliptic systems with oscillating coefficients and oscillating boundary data:

| | |
|---|---|
| S. Armstrong, T. Kuusi, J.-C. Mourrat and C. Prange, [*Quantitative analysis of boundary layers in periodic homogenization*](https://doi.org/10.1007/s00205-017-1142-z), 2017 | convergence rates for the Dirichlet problem, optimal in dimension four and higher |
| Z. Shen and J. Zhuge, [*Boundary layers in periodic homogenization of Neumann problems*](https://doi.org/10.1002/cpa.21740), 2018 | the Neumann problem in dimension three and higher, with a first-order expansion, and the optimal rates for the Dirichlet problem in dimensions two and three |
| Z. Shen and J. Zhuge, [*Regularity of homogenized boundary data in periodic homogenization of elliptic systems*](https://doi.org/10.4171/jems/976), 2020 | the regularity of the boundary data of the limit: they are in $W^{1,p}$ for every finite $p$ |
| [*Homogenized boundary data are Lipschitz*](paper/homogenized-boundary-data.pdf), 2026, a short note in this repository | the boundary data of the limit are in $W^{1,\infty}$, and an example shows that this is sharp: in general they are not $C^1$ |
| [*Boundary layers to all orders in periodic homogenization*](paper/boundary-layers-to-all-orders.pdf), 2026, a paper in this repository | an expansion of the solution of the Dirichlet problem and of its derivatives, up to the boundary and to every order in $\varepsilon$, in smooth bounded domains |

Everything which the theorems use is proved in Lean too. This page describes the problem, the theorems and the ideas of the proofs, and a [guide](story) explains the proofs step by step.

![The solution of an oscillating problem in a disk, and its limit](figures/convergence.gif)

*Left: the solution of an elliptic equation in a disk. The coefficients and the boundary values oscillate on the scale ε, which decreases during the film; negative values are blue and positive values orange. Right: the limit. The oscillation of the boundary values averages out, but not equally fast everywhere. It takes longer near the points where the normal vector of the circle has a simple lattice direction, such as (1,0), (0,1) or (1,1).*

## The problem

Take a material with a fine periodic structure, and prescribe boundary values which oscillate on the same scale $\varepsilon$:

$$-\nabla\cdot\big(A(\tfrac x\varepsilon)\nabla u_\varepsilon\big)=0\quad\text{in }\Omega ,\qquad u_\varepsilon(x)=g(x,\tfrac x\varepsilon)\quad\text{on }\partial\Omega .$$

The coefficients $A(y)$ and the function $g(x,y)$ are periodic in $y$ with respect to the lattice $\mathbb Z^d$. When $\varepsilon\to0$, the solution inside the domain sees only an average. The coefficients are replaced by a constant matrix, as in the classical theory of homogenization, and the boundary values are replaced by a function $\bar g$ on $\partial\Omega$, the *homogenized boundary data*. The limit $\bar u$ solves the problem with this matrix and these boundary values.

What is $\bar g$? In general it is not the mean of $g$ over a period, because the averaging takes place in a layer near the boundary, where the coefficients oscillate too. To find it, zoom in at a boundary point, and freeze the first variable of $g$ there. On the scale $\varepsilon$ the domain is a half-space. All that is left to know about the boundary is its outer normal vector $n$, and its position in the periodic structure.

![Solutions in four half-planes](figures/halfplanes.png)

*Solutions in half-planes with the same coefficients and the same periodic boundary values, drawn with the boundary at the bottom. In the first two pictures the boundary runs along the lattice, up to a tiny tilt which is used in the computation. It sees the same part of the structure over and over, and in the depth which is shown the value depends on the position of the boundary. In the last picture the slope of the normal vector is irrational. The boundary sees everything, and the value far away does not depend on the position. In the third picture the direction is close to the first one. One has to go farther to see the limit.*

Call the direction $n$ rational if it is the direction of a vector of the lattice, and irrational otherwise. If $n$ is irrational, then the solution in the half-space tends to a constant which does not depend on the position of the half-space. This constant is $\bar g$ at the point with the normal $n$. If $n$ is rational, then the solution also tends to a constant, but in general to a different one for each position. The rational directions are dense. This is the difficulty of the subject: how fast the boundary values average out depends on the arithmetic of the normal vector, and it changes from point to point.

## The theorems

The convergence and regularity theorems hold for elliptic systems of any size, with smooth periodic coefficients and data, and without any symmetry. The domain is smooth, bounded and uniformly convex; only the expansion at the end of this section does not need convexity. Besides the Dirichlet problem above, they cover the Neumann problem in which the flux through the boundary is a sum of tangential derivatives of oscillating functions $g_{ij}(x,\frac x\varepsilon)$. For this problem $\bar g$ is the array of the homogenized functions $\bar g_{ij}$.

### Convergence

**Dirichlet problem** (Armstrong, Kuusi, Mourrat and Prange 2017; Shen and Zhuge 2018). For $2\leq q\lt\infty$ and every $\delta\gt0$,

$$\int_\Omega\vert u_\varepsilon-\bar u\vert^q\leq C\varepsilon^{\beta-\delta} ,\qquad \beta=\tfrac12\ \text{ if }d=2 ,\qquad \beta=1\ \text{ if }d\geq3 .$$

The first paper proves this for $d\geq4$, and with the exponents $\frac13$ and $\frac23$ for $d=2$ and $d=3$. The second one improves the regularity of $\bar g$, and this gives the exponents $\frac12$ and $1$. Up to $\delta$ these are the rates for constant coefficients, and they are optimal.

**Neumann problem** (Shen and Zhuge 2018). For $d\geq3$, solutions with mean zero and every small $\sigma\gt0$,

$$\Vert u_\varepsilon-\bar u\Vert_{L^2(\Omega)}\leq C\varepsilon^{1/2-\sigma} .$$

If the data do not oscillate, then the next term of the expansion in $\varepsilon$ also contains a boundary layer. The paper identifies this term, also for $d\geq3$, and the error in $L^2(\Omega)$ is at most $C\varepsilon^{3/2-\sigma}$. The formalization adds the rate $\varepsilon^{1/4-\sigma}$ for the Neumann problem with oscillating data in dimension two. It follows by the same method from the regularity theorem of 2020.

### Regularity of the homogenized data

**Theorem** (Shen and Zhuge 2020). For both problems, $d\geq2$ and every $1\lt p\lt\infty$,

$$\Vert\bar g\Vert_{W^{1,p}(\partial\Omega)}\leq C_p\Big(\int_{\mathbb T^d}\Vert g(\cdot,y)\Vert_{C^1(\partial\Omega)}^2 dy\Big)^{1/2} .$$

Here $\mathbb T^d$ is the period cell. In particular $\bar g$ is Hölder continuous with every exponent below one. This is not obvious, since at a dense set of directions the value far from the boundary can depend on the position of the half-space. The two earlier papers contain weaker versions of this theorem, which are formalized as well.

![The homogenized boundary data as a function of the normal vector, and their slope](figures/data.svg)

*The computed boundary values of the limit in the film above, as a function of the normal vector, and their slope. The slope seems to jump at some of the simplest lattice directions.*

### The endpoint

**Theorem** (*Homogenized boundary data are Lipschitz*, 2026). For both problems and $d\geq2$,

$$\Vert\bar g\Vert_{W^{1,\infty}(\partial\Omega)}\leq C\Big(\int_{\mathbb T^d}\Vert g(\cdot,y)\Vert_{C^1(\partial\Omega)}^2 dy\Big)^{1/2} .$$

This is sharp: in general $\bar g$ is not $C^1$. For the coefficient $1+\frac1{50}\cos(2\pi y_1)$ and the boundary values $\sin(2\pi y_1)$ in the unit ball, $\bar g$ is not differentiable at the point $e_1$.

The proof is written up in the [note](paper/homogenized-boundary-data.pdf). It was found by an AI model in the course of this work; see [Use of AI](#use-of-ai). Kinks at rational directions were observed in computations by [Moskow 2026](https://arxiv.org/abs/2610.17026). The theorems of the first three papers do not depend on this result.

### The expansion in the layer

The convergence theorems compare the values of $u_\varepsilon$ and $\bar u$, but not their gradients. In a layer near the boundary the gradient of $u_\varepsilon$ is of size $1/\varepsilon$ if the boundary values oscillate. The last paper describes the solution there. Let $\delta(x)$ be the distance of $x$ to the boundary.

**Theorem** (*Boundary layers to all orders in periodic homogenization*, 2026). Let $\Omega$ be a smooth bounded domain, $d\geq2$, and let the coefficients and the data be smooth. For every $J\geq0$ and every small $\varepsilon$ there is a sum $w_J$ of $J+1$ terms, computed from solutions of problems in half-spaces, of periodic cell problems, and of problems with constant coefficients in $\Omega$, such that $w_J=u_\varepsilon$ on $\partial\Omega$ and in $\Omega$

$$\vert u_\varepsilon-w_J\vert\leq C\varepsilon^{(J+1)/4} ,\qquad \vert\nabla(u_\varepsilon-w_J)\vert\leq C\frac{\varepsilon^{(J+1)/4}}{\varepsilon+\delta} .$$

There are similar bounds for all higher derivatives, and bounds in $L^r(\Omega)$ for every $1\leq r\leq\infty$ follow by integration. The domain need not be convex, and its boundary may contain flat pieces. For such domains $u_\varepsilon$ does not have a limit in general. This is no contradiction, because the problems with constant coefficients also depend on $\varepsilon$. The proof is in the [paper](paper/boundary-layers-to-all-orders.pdf). Like the proof of the endpoint, it was found by an AI model.

![The gradient near the boundary, and the error of the expansion](figures/layer.png)

*The unit disk with $A=I$ and the boundary values $a(p) e^{2\pi iy_1}$, where $a$ is a smooth function. Left: the size of $\varepsilon\nabla u$ for $\varepsilon=1/300$, at the distance $\delta$ from a boundary point with the normal vector $n$. The curve is the depth of the layer in the half-space with the same normal. Near the lattice direction $e_1$ the layer is much deeper. Right: the largest error of the gradient after $J+1$ terms, multiplied by $\varepsilon+\delta$, for thirteen values of $\varepsilon$. The dashed lines show the powers of $\varepsilon$ in the theorem.*

## The ideas of the proofs

This section and the guide explain the proofs of the first three papers. The proofs of the endpoint and of the expansion are in the last two papers.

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

## Background

**Half-spaces.** For rational directions the solution converges exponentially fast to a constant, which can depend on the position of the half-space ([Moskow and Vogelius 1997](https://doi.org/10.1017/s0308210500027050), [Allaire and Amar 1999](https://doi.org/10.1051/cocv:1999110)). [Gérard-Varet and Masmoudi 2011](https://doi.org/10.4171/jems/286) treated directions which are badly approximated by rational ones. [Prange 2013](https://doi.org/10.1137/120876502) proved the convergence for every irrational direction, and showed that in general there is no algebraic rate, even for the Laplace equation in the plane.

**Homogenization.** [Gérard-Varet and Masmoudi 2012](https://doi.org/10.1007/s11511-012-0083-5) proved that $u_\varepsilon$ converges, with a rate, in smooth uniformly convex domains. The rates above for the Dirichlet problem are improvements of theirs. [Zhuge 2018](https://doi.org/10.1080/03605302.2018.1446160) treated the Dirichlet problem in domains of finite type.

**Continuity of the data.** Gérard-Varet and Masmoudi also proved the first estimates for the regularity of $\bar g$. [Aleksanyan 2017](https://doi.org/10.1007/s00229-016-0905-4) treated media which do not depend on one lattice direction $\nu_0$, and proved a Lipschitz bound for the Dirichlet data on every set $\vert n\cdot\nu_0\vert\gt\tau\gt0$. For linear systems, [Feldman and Zhang 2019](https://doi.org/10.2140/apde.2019.12.1963) found the limits of the Dirichlet data at the rational directions, and proved Hölder continuity with every exponent below $1/d$. For nonlinear equations the homogenized data can be discontinuous in dimension $d\geq3$: see [Feldman and Kim 2017](https://doi.org/10.24033/asens.2338) for equations in nondivergence form, and Feldman and Zhang for an example in divergence form.

## The formalization

The library has about 188,000 lines in 742 files. It contains no `sorry` and uses only the three standard axioms of Lean. Nothing is assumed from the theory of elliptic systems: what is not in [Mathlib](https://github.com/leanprover-community/mathlib4) is proved here, for instance the solvability of the boundary value problems, the smoothness of the solutions, the uniform Lipschitz estimates of [Avellaneda and Lin](https://doi.org/10.1002/cpa.3160400607) in the form needed here, and the theory of the layers in half-spaces.

One does not have to read the library to know what is proved. Six files, called `Challenge.lean`, use nothing but Mathlib and state the theorems with all definitions. A separate program checks that the library proves exactly these statements. There are twenty-seven of them: eleven for the theorems of the first three papers and their consequences, three for the endpoint, and thirteen for the expansion.

The page [**Lean formalization**](lean/README.md) contains the statements, the correspondence with the papers, and the instructions for checking. The [differences](lean/docs/differences.md) between the formal statements and the printed ones are listed and explained, together with seven errors and misprints in the arXiv versions of the papers. None of them changes a rate or a regularity exponent.

## What is in this repository

| | |
|---|---|
| [`lean/`](lean) | the formalization |
| [`story/`](story) | the guide to the proofs |
| [`figures/`](figures) | the figures, and the programs which compute them |
| [`paper/`](paper) | the note *Homogenized boundary data are Lipschitz* and the paper *Boundary layers to all orders in periodic homogenization*, as PDF and LaTeX, with checksums and time stamps for the second one |
| [`formalization.yaml`](formalization.yaml) | data about the formalization in a standard format |

## Use of AI

The formalization was directed by Scott Armstrong, an author of the first paper. The other authors of the first three papers were not involved. Agents based on GPT-6.2 Sol wrote the Lean proofs for the first four papers, and agents based on Claude Sonnet 5.6 and Claude Opus 5.6 those for the expansion. Claude Opus 5.6 organized the work, and wrote the texts and the programs for the figures. Every formal statement was checked by an agent which had not written it, and so was every formal proof for the first four papers. Lean checks all proofs.

The two theorems of the note were found, and first proved, by GPT-6.3 Astra. It had been asked whether the regularity theorem of Shen and Zhuge can be improved. An agent based on Claude Opus 5.6, which refereed this proof, sketched a shorter one, and agents based on GPT-6.2 Sol worked it out; it is the proof in the note, which Claude Opus 5.6 wrote. Independent AI reviewers examined the argument.

The expansion and its proof were found by GPT-6.3 Astra as well. It had been asked for an expansion of the gradient in the boundary layer. Some steps were changed in the formalization, and the paper, which Claude Opus 5.6 wrote, follows the formal proof.

## Citation and license

Please cite the papers for the theorems, and [`CITATION.cff`](CITATION.cff) for the formalization. The Lean code and the programs are licensed under the [Apache License 2.0](LICENSE). The two papers in `paper/`, the texts and the figures are not covered by this license; all rights to them are reserved.
