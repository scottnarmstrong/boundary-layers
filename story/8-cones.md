# Step 8. The cones

[Overview](../README.md) · [← Step 7](7-theorems.md)

The regularity theorem of [Step 4](4-two-directions.md) compares two directions and loses a small power of $1/\kappa$. This page explains why the homogenized data are in fact a smooth function plus a series of cones, and why no Diophantine condition is needed to prove this. It is a guide to the paper [*The structure of homogenized boundary data*](../paper/homogenized-boundary-data-structure.pdf).

![Solutions in three half-planes whose normal vectors tend to a lattice direction](../figures/two-layers.png)

*First row: solutions in half-planes, with the boundary at the bottom. The normal vector is at the distance $\rho$ from the lattice direction $e_1$. Second row: the solutions of the homogenized equation whose boundary values are the limits for $n=e_1$.*

## What is hard

The density in [Step 2](2-formula.md) is defined for almost every direction $n$, by a layer. Near a rational direction the layers are very long, and near a direction which is almost rational they are long too. The rational directions are dense. So every small piece of the sphere contains directions with arbitrarily long layers, and an estimate which depends on the length of the layer cannot be better than the integrability of $1/\kappa$.

## What the proof does

**Finitely many waves.** On the torus the layer is a function of $\theta\in\mathbb T^d$ and of the depth $t$. In suitable coordinates its coefficients do not depend on $t$. Keep only the Fourier modes $k\in\mathbb Z^d$ with $\vert k\vert\leq R$. Then the layer problem becomes a system of ordinary differential equations in $t$ with constant coefficients. The unknowns are two numbers (or vectors) for each mode, the value $u_k$ and the flux $h_k$. The solutions which decay form a linear space, and the density can be computed from it.

**The energy.** The sum of the products $\bar u_kh_k$ is an energy. It decreases with the depth, and it controls the solution. Let $p_k$ be the length of the projection of $2\pi k$ to the boundary plane. This is the frequency of the mode $k$ along the boundary, and it can be very small, but it is not zero if $n$ is not parallel to $k$. The energy controls $\sqrt{p_k} u_k$ and $h_k/\sqrt{p_k}$. The estimates seem to fail when $p_k$ is small. But the data and the quantities which enter the density always contain the missing factor $\sqrt{p_k}$. Therefore the density $K_R$ of the system with the modes $\vert k\vert\leq R$ satisfies

$$\Vert K_{2R}(n)-K_R(n)\Vert\leq C_qR^{-q}\qquad\text{for every }q\text{ and all directions }n ,$$

with a constant which does not depend on the direction. This replaces the Diophantine condition.

**One rational direction.** The coefficients of the finite system are smooth functions of $n$. So $K_R$ can only be singular where one of the frequencies $p_k$ with $0\lt\vert k\vert\leq R$ vanishes, that is, at finitely many rational directions. Let $\nu$ be one of them, and $n=\sqrt{1-\rho^2} \nu+\rho \omega$. The modes parallel to $\nu$ have a frequency proportional to $\rho$. They are slow, and all the others are fast. The slow modes of a layer have a flux of order $\rho$. If one divides it by $\rho$, then the system has a limit as $\rho\to0$, in which each slow mode solves an equation with constant coefficients. These coefficients converge to the homogenized ones as $R\to\infty$. The slow modes do not interact in the limit, because at $\nu$ they oscillate in depth with different frequencies.

The result is a smooth function of $\rho$ and $\omega$, up to $\rho=0$. This is not the same as a smooth function of $n$: the function $\rho$ itself is the distance from $\nu$, a cone. So near $\nu$ the density $K_R$ is its value at $\nu$ plus a term $\rho B(\rho,\omega)$.

**All rational directions.** The derivatives of $K_R$, taken in these coordinates near the finitely many singular directions, are at most $CR^{C}$. The differences $K_{2R}-K_R$ are smaller than every power of $R$. By interpolation the same is true for all derivatives of the differences. Two rational directions $k/\vert k\vert$ with $\vert k\vert\leq R$ are at a distance of at least $R^{-2}$ from each other. So one can cut out the cones of the difference one after the other, and add them up for $R=2,4,8,\dots$. This gives

$$K(n)=K_0(n)+\sum_{\nu\ \text{rational}}\rho_\nu B_\nu(\rho_\nu,\omega_\nu) ,$$

where $K_0$ is smooth, and where $B_\nu$ with all its derivatives decreases faster than every power of $\vert k\vert$ for $\nu=k/\vert k\vert$.

**The slope of a cone.** The first-order term $\rho B_\nu(0,\omega)$ comes from the slow modes. By reciprocity it is a pairing of two solutions of the homogenized equation in the half-space with the normal vector $\nu$. The first one has the boundary values $\varphi(-x\cdot\omega)$. Here $\varphi(s)$ is the constant to which the layer with the rational normal vector $\nu$ converges if the boundary is the plane $x\cdot\nu=s$. The second one comes in the same way from the adjoint problem. The formula is on the [front page](../README.md#why-a-rational-direction-makes-a-cone).

## What follows

<p align="center"><img src="../figures/sphere.png" width="720" alt="A sphere with a relief, with labels at eleven lattice directions which are vertices of cones"></p>

*Homogenized boundary data on the unit sphere in dimension three, as a relief (computed). The labels are lattice vectors. The longer the vector, the smaller the cone.*

**Regularity.** A cone in dimension $d-1$ has a gradient which jumps at the vertex, and second derivatives of the size $1/\rho$. So it belongs to $W^{s,p}$ for $s\lt1+\frac{d-1}p$. The sum of the norms of all cones is finite, and $\bar g$ has the same regularity. One cone which is not linear at its vertex is enough to exclude $s=1+\frac{d-1}p$, because the other cones cannot cancel it: their sum is differentiable at this vertex.

**Expansions.** Suppose that $\vert n(x_0)-\nu\vert\geq\kappa\vert k\vert^{-\sigma}$ for all rational directions $\nu=k/\vert k\vert$. If a cone is close to $x_0$, then its $\vert k\vert$ is large, and the cone is smaller than every power of the distance. Cut off the tip of every cone, within the distance $\frac14\kappa\vert k\vert^{-\sigma}$ of its vertex. The rest is a smooth function $G$, and

$$\vert\bar g(x)-G(x)\vert\leq C_l \kappa^{-l} \vert x-x_0\vert^{l+1}\qquad\text{for every }l .$$

So $\bar g$ has at $x_0$ the Taylor expansion of $G$, to every order.

**In the formalization** the proof follows the same steps. The space of the decaying solutions near a rational direction is the graph of a function which solves a quadratic equation. It is found as a fixed point of a contraction, together with bounds for all its derivatives. The function spaces are defined in local coordinates.

## Where to read more

- The paper: [The structure of homogenized boundary data](../paper/homogenized-boundary-data-structure.pdf).
- [The theorems in Lean](../lean/docs/theorems.md), and the [correspondence](../lean/docs/correspondence.md) between the paper and the formal proof.
- Lean: [`Main/Structure.lean`](../lean/BoundaryLayers/Statements/Main/Structure.lean) for the kernel and the regularity, [`Main/Points.lean`](../lean/BoundaryLayers/Statements/Main/Points.lean) for the expansions and the examples, [`Main/Cones.lean`](../lean/BoundaryLayers/Statements/Main/Cones.lean) for the slope of the cones, [`Main/Principal.lean`](../lean/BoundaryLayers/Statements/Main/Principal.lean) for the derivatives of order $d$, [`Regularity/Series.lean`](../lean/BoundaryLayers/Statements/Regularity/Series.lean) for the sum of the cones.

---

[← Step 7](7-theorems.md) · [Overview](../README.md)
