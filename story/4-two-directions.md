# Step 4. Two directions

[Overview](../README.md) · [← Step 3](3-layers.md) · [Step 5 →](5-boundary.md)

How much do the homogenized data change when the half-space is turned? This step contains the regularity theorem of Shen and Zhuge.

![Two half-planes in one medium](../figures/two-normals.png)

*The half-planes with the normal vectors n and n' in the same periodic medium.*

## What is hard

By [Step 2](2-formula.md) one has to compare two layers $V$ and $V'$ with the same data, for the directions $n$ and $n'$. In the Dirichlet problem they agree at $t=0$, as functions on the torus. But the coefficients of their equations are $A(\theta-tn)$ and $A(\theta-tn')$, and at the distance $t$ these differ by up to $Ct\vert n-n'\vert$. This grows with $t$, and the layers can reach to the distance $1/\kappa$.

So a local Lipschitz estimate for $\bar g$ may contain a power of $1/\kappa$, and the power decides how regular $\bar g$ is. The function $1/\kappa(n(x))$ is in $L^q(\partial\Omega)$ for $q\lt d-1$. If the power is $a$, then the gradient of $\bar g$ is in $L^p$ for $p\lt(d-1)/a$.

| | power of $1/\kappa$ | gradient of $\bar g$, for $d\geq3$ |
|---|---|---|
| Armstrong, Kuusi, Mourrat and Prange 2017 | $\frac32$ | weak $L^p$ with $p=\frac{2(d-1)}3$ |
| Shen and Zhuge 2018 | $1+\gamma$ for every $\gamma\gt0$ | $L^p$ for every $p\lt d-1$ |
| Shen and Zhuge 2020 | every $\gamma\gt0$ | $L^p$ for every $p\lt\infty$ |

The first two estimates contain another factor $1+r/\kappa$, where $r$ is the distance of the two points. It is bounded as long as $r$ is at most of the order $\kappa$.

## What the proof does

**The equation of the difference.** Let $\kappa$ be the smaller one of $\kappa(n)$ and $\kappa(n')$. The difference $W=V-V'$ solves the equation for the direction $n'$ with a source $G$, and in the Dirichlet problem $W=0$ on the boundary. The source contains the difference of the coefficients, which is at most $Ct\vert n-n'\vert$, and the difference of the operators $D_n$ and $D_{n'}$. (A part of it has first to be written as a divergence, by an integration in $t$.) By [Step 3](3-layers.md), for every small $\nu\gt0$ and every $N$,

$$\vert G(\theta,t)\vert\leq\frac{C\vert n-n'\vert}{\kappa^\nu (1+\kappa t)^N} .$$

This allows a source which does not decay before the distance $1/\kappa$. So the bound for its norm in $L^2$ is $C\vert n-n'\vert \kappa^{-1/2-\nu}$, and the energy estimate would lose this power.

**The weight.** Use the weighted estimate with $t^{\beta}$, where $\beta=s-1$ and $s\gt0$ is small. Then

$$\int_0^\infty\Vert D_{n'}W\Vert^2 t^{s-1}dt\leq C\int_0^\infty\Vert G\Vert^2 t^{s-1} dt\leq C\vert n-n'\vert^2\kappa^{-2\nu-s} ,$$

because with this weight the integral depends very little on the distance at which the source ends. What we want to know is the gradient at the boundary. For $0\lt t\lt1$ the weight is at least one. The same estimate holds for the derivatives in $\theta$, and the equation then gives the derivative in $t$. Together they control the trace of $D_{n'}W$ at $t=0$. To obtain the difference of the two gradients one has to add $(D_n-D_{n'})V$, which is at most $C\vert n-n'\vert\kappa^{-\nu}$. Since $\nu$ and $s$ are as small as we like,

$$\Vert D_nV(\cdot,0)-D_{n'}V'(\cdot,0)\Vert_{L^2(\mathbb T^d)}\leq C_\gamma \vert n-n'\vert \kappa^{-\gamma}\qquad\text{for every }\gamma\gt0 .$$

In the Neumann problem the equation of the difference has a flux at the boundary which does not vanish. Its mean is zero, and the formal proof removes it with an explicit vector field without divergence. This also costs only a small power of $1/\kappa$.

**From two points to a gradient.** Together with the formula of [Step 2](2-formula.md) this gives, for all points $x$ and $x'$ with good normal vectors,

$$\vert\bar g(x)-\bar g(x')\vert\leq C_\gamma R_g \vert x-x'\vert \big(\kappa(n(x))^{-\gamma}+\kappa(n(x'))^{-\gamma}\big) ,$$

where $R_g$ is the norm of the data in the theorem below, which is defined in [Step 7](7-theorems.md). The domain is uniformly convex. So the normal vector takes each value once, and the set of the points with $\kappa(n(x))\lt s$ has a measure of at most $Cs^{d-1}$. If $\gamma p\lt d-1$, then the function $\kappa^{-\gamma}$ is in $L^p(\partial\Omega)$. For $1\lt p\lt\infty$, an estimate of this form with a function in $L^p$ on the right side gives a gradient in $L^p$, as one sees by smoothing $\bar g$. For every finite $p$ one can choose such a $\gamma$, and this proves the theorem:

$$\Vert\bar g\Vert_{W^{1,p}(\partial\Omega)}\leq C_p R_g\qquad\text{for every }1\lt p\lt\infty .$$

By the embedding theorem of Morrey $\bar g$ is Hölder continuous with every exponent below one. This is the form in which the theorem is used for the rates in [Step 6](6-rates.md).

**In the formalization** the regularity is proved once, by this argument. The weaker statements of the first two papers are deduced from it. The paper of 2020 and the formal proof differ in one detail: the paper has the larger one of the two numbers $\kappa(n)$ and $\kappa(n')$ in the estimate, and the formal proof the smaller one, which is enough.

## Where to read more

- [The proof in Lean](../lean/docs/proof.md), Sections 7.5 and 7.6.
- Lean: [`Data/Comparison.lean`](../lean/BoundaryLayers/Statements/Data/Comparison.lean) for the two directions, [`Data/Surface.lean`](../lean/BoundaryLayers/Statements/Data/Surface.lean) and [`Data/Regularity.lean`](../lean/BoundaryLayers/Statements/Data/Regularity.lean) for the step to the Sobolev space, [`Main/SZ17.lean`](../lean/BoundaryLayers/Statements/Main/SZ17.lean) for the theorems.
- The paper: [Shen and Zhuge 2020](https://doi.org/10.4171/jems/976).

---

[← Step 3](3-layers.md) · [Overview](../README.md) · [Step 5 →](5-boundary.md)
