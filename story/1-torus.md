# Step 1. From the half-space to the torus

[Overview](../README.md) · [Step 2 →](2-formula.md)

Near a boundary point, on the scale $\varepsilon$, the domain looks like a half-space, and the solution looks like a solution in this half-space with periodic boundary values. This step constructs this solution, and singles out the directions for which one knows how fast it settles down away from the boundary.

![Pieces of three boundary lines, wrapped on the period cell](../figures/torus.png)

*Three boundary lines of half-planes, each of the length twelve, wrapped on the period cell. The color is the value of the boundary data. Left: the normal is a lattice direction, and the line meets the same points again and again. Middle: the normal has the slope 1/12. Right: the slope is irrational. If the line is continued, it becomes dense in the cell.*

## What is hard

**The layer is not periodic.** If $n$ is a rational direction, then the coefficients and the boundary values are periodic along the boundary of the half-space $\lbrace x\cdot n\lt0\rbrace$. For other directions there are in general not enough periods. In the plane, for instance, there is then in general no period at all.

**The decay depends on arithmetic.** For the Laplace equation, the oscillation $e^{2\pi ik\cdot x}$ on the boundary, with $k\in\mathbb Z^d$ and $k\neq0$, continues into the half-space as

$$e^{2\pi ik\cdot x'}e^{-2\pi\vert P_nk\vert t} ,\qquad P_nk=k-(k\cdot n)n ,$$

where $t$ is the distance to the boundary and $x'$ the projection to it. The number $\vert P_nk\vert$ vanishes when $k$ is parallel to $n$. For an irrational direction it never vanishes, but it can be very small.

## What the proof does

**One more variable.** The torus $\mathbb T^d$ is the period cell with opposite faces identified. Following Gérard-Varet and Masmoudi, look for a function $V(\theta,t)$ of $\theta\in\mathbb T^d$ and $t\geq0$, and set

$$v(x)=V(x+tn,t) ,\qquad t=-x\cdot n .$$

Here $x+tn$ is the point of the boundary closest to $x$, taken modulo the lattice. The function $v$ solves the equation in the half-space if

$$D_n\cdot\big(A(\theta-tn)D_nV\big)=0 ,\qquad D_n=P_n\nabla_\theta-n\partial_t .$$

The gradient of $v$ is $D_nV$, taken at the same point. We call $V$ a *layer*. Its boundary values $V(\theta,0)$ are its *trace*, and $h=n\cdot A(\theta)D_nV(\theta,0)$ is its outward *flux*. The energy is the integral of $\vert D_nV\vert^2$ over $\theta$ and $t$. In the Dirichlet problem the trace is given. In the Neumann problem the flux is given, as a sum of tangential derivatives.

Now everything is periodic in $\theta$, for every direction $n$. The price is that the equation is degenerate. There are $d+1$ variables, but the energy controls only $d$ derivatives. The derivative in the direction $n$ on the torus is missing.

**Good directions.** To each direction belongs the number

$$\kappa(n)=\inf_{k\in\mathbb Z^d, k\neq0}\vert P_nk\vert \vert k\vert^2 .$$

It is zero for rational directions, and small near the simplest of them. A direction is called *good* if $\kappa(n)\gt0$. The directions with $\kappa(n)\lt s$ are a set of measure at most $Cs^{d-1}$, so almost every direction is good. Since the boundary of $\Omega$ has positive curvature, almost every boundary point has a good normal vector. For a good direction and smooth boundary values there is exactly one bounded layer $V$ with finite energy. It is smooth, and its gradient decays faster than any power of $t$. The same is true for the Neumann problem, if the flux is a sum of tangential derivatives as above, and if the mean of the trace is required to be zero. (In the Dirichlet problem the layer exists for every direction, but without this condition on $n$ it does not decay in this way in general.)

**What has to be watched.** If $\kappa(n)$ is small, then one may have to go far from the boundary before the decay begins. Good directions with small $\kappa(n)$ are everywhere on the boundary. So in all estimates one has to know which power of $1/\kappa(n)$ is lost. This is the subject of [Step 3](3-layers.md).

## Where to read more

- [The proof in Lean](../lean/docs/proof.md), Section 7.1.
- Lean: [`Statements/Lift`](../lean/BoundaryLayers/Statements/Lift), with [`Solve.lean`](../lean/BoundaryLayers/Statements/Lift/Solve.lean) for the existence and [`Decay.lean`](../lean/BoundaryLayers/Statements/Lift/Decay.lean) for the decay; [`Dio/Normals.lean`](../lean/BoundaryLayers/Statements/Dio/Normals.lean) for the good directions.
- The idea of the additional variable: [Gérard-Varet and Masmoudi 2011](https://doi.org/10.4171/jems/286) and [2012](https://doi.org/10.1007/s11511-012-0083-5).

---

[Overview](../README.md) · [Step 2 →](2-formula.md)
