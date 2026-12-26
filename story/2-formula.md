# Step 2. A formula for the homogenized data

[Overview](../README.md) · [← Step 1](1-torus.md) · [Step 3 →](3-layers.md)

In the Dirichlet problem, at a point with a good normal vector, $\bar g$ is the value of a layer far from the boundary. For the proofs it is better to have a formula in which only the boundary appears. Armstrong, Kuusi, Mourrat and Prange found it for the Dirichlet problem, and Shen and Zhuge for the Neumann problem.

![The density of the homogenized data for four directions](../figures/density.png)

*The density with which the boundary values are averaged, on one period cell, for four directions of the normal vector. The coefficient is the same in all pictures. The mean of each density is one; it is larger than one where it is orange and smaller where it is blue.*

## What is hard

The value of $V$ at infinity depends on the direction $n$ through the solution of a boundary value problem on an unbounded domain. To compare two directions one would have to compare two solutions at infinity, where nothing is explicit.

## What the proof does

**Average with a density.** The constant at infinity is a linear function of the boundary values. For the Dirichlet problem, a scalar equation and a [good direction](1-torus.md) it is an average

$$\bar g(x)=\int_{\mathbb T^d}\omega_n(\theta) g(x,\theta) d\theta ,\qquad n=n(x) ,$$

with a density $\omega_n$ which depends only on the coefficients and on the normal vector, and which has the mean one. For constant coefficients $\omega_n=1$, and $\bar g$ is the mean of $g$ over a period.

**The density is a flux.** Which density is it? The answer comes from Green's identity with a solution of the adjoint equation, whose coefficient is the transposed matrix $A^\ast$. We need three objects from the classical theory of homogenization, and one layer.

- The corrector $\chi_k^\ast$ is the periodic function with mean zero for which $y_k+\chi_k^\ast(y)$ solves the adjoint equation.
- The mean of the flux $A^\ast\nabla(y_k+\chi_k^\ast)$ is the column $k$ of the homogenized matrix $\widehat A^\ast$. The difference between the flux and its mean is the periodic vector field with the components $b^\ast_{ik}$, $i=1,\ldots,d$.
- Let $V_k$ be the layer for the adjoint equation with the trace $-\chi_k^\ast$, and let $h_k$ be its flux.

The sum of $y_k+\chi_k^\ast$ and of the layer $V_k$ is a solution in the half-space which is equal to $y_k$ on the boundary. The density is the flux of the combination of these solutions in the direction $n$, divided by its mean $H=n\cdot\widehat A^\ast n$:

$$\omega_n=\frac1H\Big(H+\sum_{i,k}n_in_kb^\ast_{ik}+\sum_kn_kh_k\Big) .$$

The dependence of $H$ and of the second term on $n$ is explicit. The only difficult terms are the fluxes $h_k$ of the layers $V_k$. The traces $-\chi_k^\ast$ of these layers *do not depend on the direction*.

**What the formula is good for.** It has two uses. In the convergence proof the density appears by itself, when the solution $u_\varepsilon$ is tested with a solution of the adjoint equation ([Step 5](5-boundary.md)). And it reduces the regularity of $\bar g$ to a question about layers: fix smooth periodic boundary values, and let $h_n$ be the flux of the layer in the half-space with the normal vector $n$. How large is $h_n-h_{n'}$ in $L^2(\mathbb T^d)$, for two good directions? This is [Step 4](4-two-directions.md).

**The Neumann problem.** Here each of the data $\bar g_{ij}$ is a sum of weighted averages of all the functions $g_{ij}$. The weights contain the *tangential derivatives of the traces* of adjoint layers $V_k$ with the prescribed flux $-\sum_in_ib^\ast_{ik}$, whose traces have the mean zero. This flux depends on $n$, but it can be written as

$$h=\sum_{i,j}T_{ij}\cdot\nabla_\theta w_{ij} ,\qquad T_{ij}=n_ie_j-n_je_i ,$$

with periodic functions $w_{ij}$ which do not depend on $n$. Here one has to compare the functions $T_{ij}\cdot\nabla_\theta V(\cdot,0)$ for two directions and fixed $w_{ij}$. The complete formulas for both problems and for systems are in [The proof in Lean](../lean/docs/proof.md), Section 6.5.

**A remark on systems.** For a system, the coefficients and the number $H$ are matrices, and their order matters. The formal proof uses the order which follows from Green's identity. The [differences](../lean/docs/differences.md) list the corrections to the formulas in the arXiv versions of the three papers.

## Where to read more

- [The proof in Lean](../lean/docs/proof.md), Section 6.5.
- Lean: the definitions [`Defs/Main/Layers.lean`](../lean/BoundaryLayers/Defs/Main/Layers.lean); [`Data/Formula.lean`](../lean/BoundaryLayers/Statements/Data/Formula.lean) for the formulas; [`Rate/BoundaryAverage.lean`](../lean/BoundaryLayers/Statements/Rate/BoundaryAverage.lean) for the proof that these data are the boundary values of the limit.
- The formula appears in [Armstrong, Kuusi, Mourrat and Prange 2017](https://doi.org/10.1007/s00205-017-1142-z), and for the Neumann problem in [Shen and Zhuge 2018](https://doi.org/10.1002/cpa.21740).

---

[← Step 1](1-torus.md) · [Overview](../README.md) · [Step 3 →](3-layers.md)
