# Step 6. The rates

[Overview](../README.md) · [← Step 5](5-boundary.md) · [Step 7 →](7-theorems.md)

The oscillation of the boundary values averages out at different speeds in different directions. This step turns the film on the first page into a theorem: how close are $u_\varepsilon$ and its limit?

![The boundary covered by disks of different sizes](../figures/cover.png)

*An illustration of the cover, on the unit circle and for h = 1/300. The largest disks sit at the simplest lattice directions.*

## What is hard

By [Step 5](5-boundary.md) the boundary can be replaced near a point by its tangent plane, but only in a disk whose radius $a$ is small: the error is small only if $a^2\ll\varepsilon$.

On the other hand the oscillation must have room to average out. An oscillation with the frequency $k$ has the wavelength $\varepsilon/\vert P_nk\vert$ along the boundary. Near a rational direction this is long for some $k$.

So the pieces of the boundary should be small for one reason and large for another, and the balance is different at each point.

## What the proof does

**A cover which follows the arithmetic.** The number $\kappa(n)$ of [Step 1](1-torus.md) is positive at the good points and small near the simplest rational directions. In a disk of radius $a$ the oscillations average out if $\varepsilon/(a\kappa(n))$ is small. So fix a small $\eta\gt0$, put $h=\varepsilon^{1-\eta}$, and use at the point $x$ the scale

$$a(x)=\inf_{z\text{ good}}\Big(\frac h{\kappa(n(z))}+\vert x-z\vert\Big) .$$

A point with a bad normal vector may thus borrow a better one from a point nearby, and pays with the distance. Within a small distance $r$ of any point there is a good point with $\kappa(n)\geq cr$. With $r=\sqrt h$ this gives

$$h\leq a(x)\leq C\sqrt h .$$

The boundary is covered by disks with these radii, up to constant factors, and to each disk belongs a good point nearby. The disks with a radius of at least $s$ cover at most the fraction $C(h/s)^{d-1}$ of the boundary. The integral over the boundary is divided among the disks with smooth cutoff functions. The functions which are averaged are smooth too, so that high frequencies have small coefficients. On the plane which belongs to the good point, the average over the oscillation is then equal to the mean over the period cell, up to an error which is at most $C_N\varepsilon^N$, for every $N$.

**Averaging in each disk.** By [Step 5](5-boundary.md) the question is reduced to an integral over the boundary, for a source $F$ which vanishes in slightly larger balls around the disks. (In the Neumann problem the mean of $F$ is subtracted in the adjoint equation, and this leaves a constant source.) In each disk the boundary is replaced by the plane which belongs to the good point, the slow variable is frozen, and the integral is replaced by its mean. By [Step 2](2-formula.md) these means give the homogenized data.

**The count.** In a disk of radius $a$, the comparison with the half-space costs at most $\sqrt\varepsilon+\min(1,a^2/\varepsilon)$, up to logarithms. In the disks of radius $\sqrt\varepsilon$ nothing is gained, but they cover only the fraction $\varepsilon^{(d-1)/2}$ of the boundary, up to small powers. The errors of all disks are added with the Cauchy–Schwarz inequality, and the following sum appears:

$$\sum_{\text{disks}}a^{d-1}\min\Big(1,\frac{a^2}\varepsilon\Big)^2\leq C\varepsilon^{\min(1,\frac{d-1}2)-3\eta} .$$

Its square root bounds the contribution of the minimum. The term $\sqrt\varepsilon$ contributes an error of this order. The region near the boundary which the source had to avoid is thin, and there the solutions are controlled directly. The other errors are not larger, up to small powers. Since $\eta$ is as small as we like, one finds for every $\sigma\gt0$

$$\Vert u_\varepsilon-\bar u\Vert_{L^2(\Omega)}\leq C\varepsilon^{1/4-\sigma}\quad(d=2) ,\qquad
\Vert u_\varepsilon-\bar u\Vert_{L^2(\Omega)}\leq C\varepsilon^{1/2-\sigma}\quad(d\geq3) .$$

These rates hold for both problems, with the normalization of the Neumann problem which is described in [Step 7](7-theorems.md). The solutions of the Dirichlet problem are bounded, so there are also estimates in $L^q$ for all finite $q\geq2$.

**The regularity of the data enters here.** After the averaging, the mean at one point of a disk must be compared with the mean at the other points. For this it is enough that $\bar g$ is Hölder continuous with exponents close to one. The formal proof uses the theorem of [Step 4](4-two-directions.md) here. In the first paper less was known about $\bar g$, and for $d=2$ and $d=3$ this was the largest error.

**One more term.** Let $d\geq3$, and consider a Neumann problem with data which do not oscillate. Subtract from the solution the first two terms of the usual expansion with correctors. Up to small errors, the rest is $\varepsilon$ times the sum of two solutions. The first one solves the problem which was just treated: its flux is a sum of tangential derivatives of oscillating functions of the form $\phi(\frac x\varepsilon)\nabla\bar u(x)$, with periodic functions $\phi$. The data of the second one contain second derivatives of $\bar u$ and do not oscillate. Both have a limit, with an error of the order $\varepsilon^{1/2-\sigma}$. The sum of the limits is the next term $v$, and one obtains an expansion with an error of the order $\varepsilon^{3/2-\sigma}$. The complete statement is in [Step 7](7-theorems.md).

## Where to read more

- The papers: [Armstrong, Kuusi, Mourrat and Prange 2017](https://doi.org/10.1007/s00205-017-1142-z), [Shen and Zhuge 2018](https://doi.org/10.1002/cpa.21740). For the formal proof see [The proof in Lean](../lean/docs/proof.md), Sections 6.4 and 8.
- Lean: [`Dio/RateCover.lean`](../lean/BoundaryLayers/Statements/Dio/RateCover.lean) for the cover, [`Rate/PatchErrors.lean`](../lean/BoundaryLayers/Statements/Rate/PatchErrors.lean) for the averaging, [`Rate/Convergence.lean`](../lean/BoundaryLayers/Statements/Rate/Convergence.lean) for the result, [`Rate/HigherExpansion.lean`](../lean/BoundaryLayers/Statements/Rate/HigherExpansion.lean) for the additional term.

---

[← Step 5](5-boundary.md) · [Overview](../README.md) · [Step 7 →](7-theorems.md)
