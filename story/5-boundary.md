# Step 5. The curved boundary

[Overview](../README.md) · [← Step 4](4-two-directions.md) · [Step 6 →](6-rates.md)

So far the boundary was flat. This step reduces the convergence of $u_\varepsilon$ in the domain $\Omega$ to a question about integrals over the boundary, and replaces the curved boundary near each point by its tangent plane.

![The difference between the solution and its limit for two values of epsilon](../figures/flares.png)

*The difference between the solution and its limit, for two values of ε. It is largest near the boundary, and it reaches farther into the domain near some of the points whose normal vectors are simple lattice directions. The marks belong to arcs of the length √ε of the unit circle.*

## What is hard

Close to the boundary $u_\varepsilon$ and its limit do not agree: one oscillates and the other one does not. So one cannot expect convergence in the energy norm. In $L^2(\Omega)$ the region near the boundary counts little, because it is thin, but it is not equally thin everywhere. In the rest of the domain one has to show that the oscillation averages out.

## What the proof does

**Test with a solution of the adjoint equation.** Take a function $F$ in the domain, and let $\varphi_\varepsilon$ solve the adjoint equation with the source $F$ and zero boundary values. By Green's identity

$$\int_\Omega u_\varepsilon\cdot F=-\int_{\partial\Omega}g(x,\tfrac x\varepsilon)\cdot\big(n\cdot A^\ast(\tfrac x\varepsilon)\nabla\varphi_\varepsilon\big) d\sigma .$$

If the right side is known for all $F$, then $u_\varepsilon$ is known. In the papers the test function is concentrated at a point, and $\varphi_\varepsilon$ is the Green function. For estimates in $L^2(\Omega)$ this is not necessary, and the formal proof uses functions $F$ in $L^2$.

**The test solution at the boundary.** Inside the domain $\varphi_\varepsilon$ is close to the solution $\varphi_0$ of the homogenized equation, and its gradient is close to that of the usual expansion with the correctors $\chi_k^\ast$. At the boundary the correctors have to be changed, because they do not vanish there. Let $\Phi_k$ be the solution of the adjoint equation in $\Omega$ with the boundary values $x_k$. Then

$$\nabla\varphi_\varepsilon=\sum_k\nabla\Phi_k \partial_k\varphi_0+\text{error} ,\qquad\Vert\text{error}\Vert_{L^2(\partial\Omega)}\leq C\sqrt\varepsilon \big(1+\log\tfrac1\varepsilon\big)^2\Vert F\Vert_{L^2(\Omega)} .$$

The papers use instead pointwise expansions of the Poisson and Neumann functions by Kenig, Lin and Shen, which are based on the regularity theory of Avellaneda and Lin. The formal proof obtains the estimate above from the energy: up to logarithms, the error of the expansion is of the order $\varepsilon$ in the energy norm, its second derivatives are bounded, and the trace is between the two.

The function $\varphi_0$ does not oscillate. So all the oscillation in the integral over the boundary is in $g$ and in the flux of $\Phi_k$.

**The tangent plane.** Let $p$ be a boundary point, and let $V_k$ be the layer with the boundary values $-\chi_k^\ast$ in the half-space with the normal vector $n(p)$. Near $p$ the function $\Phi_k$ is compared with

$$x_k+\varepsilon\chi_k^\ast(\tfrac x\varepsilon)+\varepsilon V_k ,$$

where $V_k$ is taken on the scale $\varepsilon$. Both functions solve the same equation. At the distance $r$ from $p$ the boundary has left the tangent plane by about $r^2$, so the boundary values differ by at most $C\min(\varepsilon,r^2)$. Let $y$ be a boundary point at a distance of at most $r$ from $p$. In the Dirichlet problem $\varphi_0$ vanishes on the boundary, so that only the flux of $\sum_kn_k\Phi_k$ is needed. By the estimates of Avellaneda and Lin up to the boundary, this flux at the point $y$ and the corresponding flux in the half-space, at the projection of $y$ to the tangent plane, differ by at most

$$C\sqrt\varepsilon+C\min\Big(1,\frac{r^2}\varepsilon\Big) .$$

In the Neumann problem the same is true for the tangential derivatives, if $n(p)$ is good, with a logarithm in the first term. The constant does not depend on $\kappa(n(p))$. The approximation is good if $r$ is much smaller than $\sqrt\varepsilon$.

**What is achieved.** Near each boundary point the integral over the boundary is now an integral over a plane, of a function which varies slowly times the restriction of a periodic function to this plane. In the Dirichlet problem the periodic function is $g$ times the density of [Step 2](2-formula.md), up to a factor which depends only on the normal vector. It remains to average it.

**The Neumann problem.** Here the data contain tangential derivatives of functions which oscillate, and they are as large as $1/\varepsilon$. The first thing to do is to integrate by parts on the boundary. Then the derivatives are on the test solution, and the same argument gives an integral with the tangential derivatives of $\Phi_k$. The functions $\Phi_k$ have the flux of $x_k$ in the homogenized problem as their data. The comparison with the half-space is more difficult, since the flux is a derivative of a function of the size $\varepsilon$, but not small itself. Shen and Zhuge integrate by parts along the boundary a second time in order to use the decay of the test solution.

## Where to read more

- [The proof in Lean](../lean/docs/proof.md), Sections 4 to 6.3.
- Lean: [`Bdry/Expansion.lean`](../lean/BoundaryLayers/Statements/Bdry/Expansion.lean) for the test solution at the boundary, [`Bdry/Duality.lean`](../lean/BoundaryLayers/Statements/Bdry/Duality.lean) for the integrals over the boundary, [`Bdry/Comparison.lean`](../lean/BoundaryLayers/Statements/Bdry/Comparison.lean) for the tangent plane.
- The papers: [Armstrong, Kuusi, Mourrat and Prange 2017](https://doi.org/10.1007/s00205-017-1142-z) for the Dirichlet problem, [Shen and Zhuge 2018](https://doi.org/10.1002/cpa.21740) for the Neumann problem.

---

[← Step 4](4-two-directions.md) · [Overview](../README.md) · [Step 6 →](6-rates.md)
