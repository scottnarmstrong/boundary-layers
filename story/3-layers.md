# Step 3. Long layers

[Overview](../README.md) · [← Step 2](2-formula.md) · [Step 4 →](4-two-directions.md)

Near a lattice direction the layers are long. This step says how strong a layer can be at the distance $t$ from the boundary, and how far it reaches.

![The gradient of the layer at the distance t, for four directions](../figures/depth.svg)

*The gradient at the distance t from the boundary, as a root mean square over the period cell, multiplied by t. The scale of t is logarithmic. The boundary values are the same for all curves. The slope of the normal vector is 1/4, 1/16, 1/64 and 1/256, up to a tiny change which makes it irrational. The second bump comes from a slow oscillation. When the direction approaches the lattice direction, the bump moves away, but it does not grow.*

## What is hard

For the Laplace equation the frequency $k$ decays like $e^{-pt}$ with $p=2\pi\vert P_nk\vert$. Near the direction of $k$ the number $p$ is small, and the layer reaches to the distance $1/p$. For every irrational direction there are frequencies for which $p$ is as small as one likes, so a layer can have infinitely many scales. In an oscillating medium the frequencies are coupled, and a single one has no decay rate of its own.

The energy estimate does not see this. It bounds the integral of $\vert D_nV\vert^2$ over all $t$, but it does not say at which distance the energy sits.

## What the proof does

We write $\Vert\cdot\Vert$ for the norm of $L^2(\mathbb T^d)$, and $V$ for a layer with smooth data as in [Step 1](1-torus.md). In the Neumann problem $n$ is a good direction. All constants $C$ below are independent of the direction $n$.

**1. The energy.** Differentiate the equation of [Step 1](1-torus.md) in $\theta$. The terms with derivatives of the coefficients are controlled by the energy of the lower derivatives, and the equation itself gives the derivatives in $t$. So the energy estimate holds for all derivatives:

$$\int_0^\infty\Vert\partial^\alpha D_nV(\cdot,t)\Vert^2 dt\leq C_\alpha .$$

**2. A bound at each distance.** At the distance $t$ from the boundary the gradient is at most

$$\vert D_nV(\theta,t)\vert\leq\frac C{1+t} .$$

For $t\leq1$ this follows from the first estimate. For $t\geq1$ one goes back to the solution $v$ in the half-space, where the equation is an ordinary elliptic one. The main tool is the Lipschitz estimate of Avellaneda and Lin, which holds with one constant on all scales. In the Dirichlet problem $v$ is bounded, as one sees by testing with a solution of the adjoint equation, and the Lipschitz estimate in a ball of the radius $t/2$ bounds the gradient by $C/t$. In the Neumann problem one tests the gradient at a point with a solution of the adjoint equation whose source sits near this point. An integration by parts along the boundary moves the tangential derivative from the data to the test solution. There, at the distance $r$ from the source, the derivative is at most $Cr^{-d}$, and the integral of $r^{-d}$ over the boundary is of the order $1/t$.

**3. The end of the layer.** For a good direction the energy beyond the distance $T$,

$$E(T)=\int_T^\infty\Vert D_nV(\cdot,t)\Vert^2 dt ,$$

can be estimated by the values at $T$. Integrate the equation against $V$, minus its mean over the torus. Since $\vert P_nk\vert\geq\kappa\vert k\vert^{-2}$, with $\kappa=\kappa(n)$, the function without its mean is bounded by the gradient, at the price of a factor $1/\kappa$ and two derivatives. By interpolation with higher derivatives, which are bounded, one finds for every $0\lt\gamma\lt1$

$$E(2R)\leq\frac{C_\gamma}{\kappa R} E(R)^{1-\gamma} .$$

If this is used at the distances $R=1/\kappa, 2/\kappa, 4/\kappa,\ldots$, then it gives a decay which is faster than any power. Together with the second estimate, for every $0\lt\nu\lt1$ and every $N$,

$$\vert D_nV(\theta,t)\vert\leq\frac{C}{(1+t)^{1-\nu} (1+\kappa t)^N} .$$

So the bound is almost $1/t$ up to the distance $1/\kappa$, and beyond it decreases faster than any power. The derivatives of $D_nV$ satisfy the same bounds. The difference between $V$ and its value at infinity is at most $C\kappa^{-\nu}$.

**4. Weights.** Shen and Zhuge introduced weights in the distance into the subject in 2018. Let $U$ be the solution with finite energy of the equation with a source $G$ in $L^2$,

$$D_n\cdot\big(A(\theta-tn)D_nU-G\big)=0 ,$$

with zero boundary values in the Dirichlet problem, and with $n\cdot(A D_nU-G)=0$ on the boundary in the Neumann problem. Then for every $-1\lt\beta\lt1$

$$\int_0^\infty\Vert D_nU\Vert^2 t^\beta dt\leq C_\beta\int_0^\infty\Vert G\Vert^2 t^\beta dt .$$

For $\beta=0$ this is the energy estimate. For other $\beta$, cut the source into its parts at the distances $R\leq t\leq2R$, with $R=2^j$. Near the boundary, at a distance $r$ much smaller than $R$, the gradient which comes from this part is bounded by its root mean square on the scale $R$, by the Lipschitz estimate. So its norm in $L^2$ on the strip $r\leq t\leq2r$ is at most $C\sqrt{r/R}$ times the norm of this part of the source. By duality the factor is $C\sqrt{R/r}$ if $r$ is much larger than $R$. The weight changes these factors by $(r/R)^{\beta/2}$, and the sums over all strips still converge if $\vert\beta\vert\lt1$.

Shen and Zhuge use the theory of Muckenhoupt weights in the half-space instead. The formal proof uses the sum over the strips.

## Where to read more

- [The proof in Lean](../lean/docs/proof.md), Sections 7.1 to 7.4. The Lipschitz estimate is in Section 2, and the test solutions are in Section 3.
- Lean: [`Lift/Energy.lean`](../lean/BoundaryLayers/Statements/Lift/Energy.lean), [`Lift/Physical.lean`](../lean/BoundaryLayers/Statements/Lift/Physical.lean), [`Lift/Decay.lean`](../lean/BoundaryLayers/Statements/Lift/Decay.lean) and [`Lift/Weight.lean`](../lean/BoundaryLayers/Statements/Lift/Weight.lean) for the four estimates.
- The papers: [Gérard-Varet and Masmoudi 2012](https://doi.org/10.1007/s11511-012-0083-5) for the decay, [Shen and Zhuge 2018](https://doi.org/10.1002/cpa.21740) for the bound of the gradient in the Neumann problem and for the weights, [Shen and Zhuge 2020](https://doi.org/10.4171/jems/976) for the sharper bounds with small powers.

---

[← Step 2](2-formula.md) · [Overview](../README.md) · [Step 4 →](4-two-directions.md)
