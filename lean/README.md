# Lean formalization

[Overview](../README.md) · [The main theorems](docs/theorems.md) · [Correspondence with the papers](docs/correspondence.md) · [Differences from the papers](docs/differences.md) · [Proof](docs/proof.md) · [Sources](docs/sources.md)

A Lean 4 and Mathlib formalization of the main theorems of six papers:

> **[AKMP]** S. Armstrong, T. Kuusi, J.-C. Mourrat and C. Prange, *Quantitative analysis of boundary layers in periodic
> homogenization*, Arch. Ration. Mech. Anal. (2017), [arXiv:1607.06716v2](https://arxiv.org/abs/1607.06716v2).
>
> **[SZ16]** Z. Shen and J. Zhuge, *Boundary layers in periodic homogenization of Neumann problems*, Comm. Pure Appl.
> Math. (2018), [arXiv:1610.05273v2](https://arxiv.org/abs/1610.05273v2).
>
> **[SZ17]** Z. Shen and J. Zhuge, *Regularity of homogenized boundary data in periodic homogenization of elliptic
> systems*, J. Eur. Math. Soc. (2020), [arXiv:1707.03160v1](https://arxiv.org/abs/1707.03160v1).
>
> **[Note]** *Homogenized boundary data are Lipschitz* (2026), [PDF](../paper/homogenized-boundary-data.pdf) in this repository.
>
> **[Expansion]** *Boundary layers to all orders in periodic homogenization* (2026), [PDF](../paper/boundary-layers-to-all-orders.pdf) in this repository.
>
> **[Structure]** *The structure of homogenized boundary data* (2026), [PDF](../paper/homogenized-boundary-data-structure.pdf) in this repository.

The library has about 278,000 lines in 1292 files, including comments and blank lines. It contains no `sorry` and uses only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Mathlib is the sole direct package dependency. The background results are proved here.

## Main results

All theorems are proved with no hypothesis beyond those of the statement, for every dimension $`d`$ in the range shown
and, except for the examples, for every system size. In the rates $`\sigma>0`$ is arbitrarily small, and the constants do not depend on $`\varepsilon`$. The rate
theorems include the existence of the correctors and of the homogenized data, and unique solvability of both problems.

| In the papers | Statement | Proof |
|---|---|---|
| **[AKMP], Theorem 1.** Homogenization of the Dirichlet problem, $`d\ge2`$: $`\Vert u_\varepsilon-u_0\Vert_{L^q}^q\le C\varepsilon^{\beta-\sigma}`$ for $`2\le q\lt\infty`$, with $`\beta=\frac13,\frac23,1`$ for $`d=2`$, $`d=3`$, $`d\ge4`$, and $`\bar g\in W^{s,1}`$ for $`0\lt s\lt2/3`$ in $`d=2`$, with weak $`L^{2(d-1)/3}`$ tangential gradient in $`d\ge3`$ | [`AKMP.Theorem11.Stmt`](BoundaryLayers/Statements/Main/AKMP.lean#L26) | [`AKMP.Theorem11.proof`](BoundaryLayers/Proofs/Main/Rates/Assembly.lean#L42) |
| **[SZ16], Theorem 1.2.** Dirichlet problem, $`d\ge2`$: $`L^2`$ rates $`\varepsilon^{1/4-\sigma}`$ for $`d=2`$ and $`\varepsilon^{1/2-\sigma}`$ for $`d=3`$; $`\bar g\in W^{1,q}`$ for $`1\le q\lt d-1`$ in $`d\ge3`$; the Lean statement adds quantitative $`W^{s,1}`$ bounds for $`0\lt s\lt1`$ in $`d=2`$ | [`SZ16.Theorem12.Stmt`](BoundaryLayers/Statements/Main/SZ16.lean#L26) | [`SZ16.Theorem12.proof`](BoundaryLayers/Proofs/Main/Rates/Assembly.lean#L50) |
| **Both together** ([AKMP], Remark 1.1). Dirichlet problem, $`d\ge2`$: the powered $`L^q`$ rate of the first line with $`\beta=\frac12`$ for $`d=2`$ and $`\beta=1`$ for $`d\ge3`$ | [`Combined.DirichletRate.Stmt`](BoundaryLayers/Statements/Main/Combined.lean#L26) | [`Combined.DirichletRate.proof`](BoundaryLayers/Proofs/Main/Rates/Assembly.lean#L28) |
| **[SZ16], Theorem 1.1.** Neumann problem, $`d\ge3`$: $`L^2`$ rate $`\varepsilon^{1/2-\sigma}`$ for centered loads and $`\bar g\in W^{1,q}`$ for $`1\le q\lt d-1`$. The compatible version gives the rate for the original loads. The same array estimate applies. | [`SZ16.Theorem11.Stmt`](BoundaryLayers/Statements/Main/SZ16.lean#L40)<br>[`SZ16.Theorem11Compatible.Stmt`](BoundaryLayers/Statements/Main/SZ16.lean#L57) | [`SZ16.Theorem11.proof`](BoundaryLayers/Proofs/Main/Rates/Assembly.lean#L56)<br>[`SZ16.Theorem11Compatible.proof`](BoundaryLayers/Proofs/Main/Rates/Assembly.lean#L61) |
| **Centered Neumann problem, $`d\ge2`$.** $`L^2`$ rate $`\varepsilon^{1/4-\sigma}`$ in $`d=2`$ and $`\varepsilon^{1/2-\sigma}`$ in $`d\ge3`$. The planar rate is additional. | [`Combined.NeumannRate.Stmt`](BoundaryLayers/Statements/Main/Combined.lean#L38) | [`Combined.NeumannRate.proof`](BoundaryLayers/Proofs/Main/Rates/Assembly.lean#L35) |
| **[SZ16], Theorem 9.1.** Neumann problem with fixed smooth compatible source and conormal data, $`d\ge3`$: first-order cell and boundary layer expansion, with $`L^2`$ error $`\varepsilon^{3/2-\sigma}`$ | [`SZ16.Theorem91.Stmt`](BoundaryLayers/Statements/Main/SZ16.lean#L73) | [`SZ16.Theorem91.proof`](BoundaryLayers/Proofs/Main/Higher/Assembly.lean#L21) |
| **[SZ17], Theorems 1.1 and 1.2.** $`\bar g\in W^{1,p}(\partial\Omega)`$ for every $`1\lt p\lt\infty`$ (and $`p=1`$ by finite surface measure), $`d\ge2`$, for Dirichlet data and Neumann arrays, with solvability (zero zeroth-order load in the Neumann problem) | [`SZ17.Theorem11.Stmt`](BoundaryLayers/Statements/Main/SZ17.lean#L26)<br>[`SZ17.Theorem12.Stmt`](BoundaryLayers/Statements/Main/SZ17.lean#L42) | [`SZ17.Theorem11.proof`](BoundaryLayers/Proofs/Main/Data/Assembly.lean#L24)<br>[`SZ17.Theorem12.proof`](BoundaryLayers/Proofs/Main/Data/Assembly.lean#L30) |
| **Their consequence.** For each datum, a single representative equal to it surface-almost everywhere is in $`C^{0,\alpha}(\partial\Omega)`$ for every $`0\lt\alpha\lt1`$ | [`SZ17.HolderDirichlet.Stmt`](BoundaryLayers/Statements/Main/SZ17.lean#L56)<br>[`SZ17.HolderNeumann.Stmt`](BoundaryLayers/Statements/Main/SZ17.lean#L66) | [`SZ17.HolderDirichlet.proof`](BoundaryLayers/Proofs/Main/Holder/Assembly.lean#L17)<br>[`SZ17.HolderNeumann.proof`](BoundaryLayers/Proofs/Main/Holder/Assembly.lean#L22) |
| **[Note], Theorem 1.** For both Dirichlet data and first-order Neumann arrays, $`d\ge2`$, there is a representative $`v=\bar g`$ surface-almost everywhere with $`\sup_{\partial\Omega}\Vert v\Vert`$ and its boundary Lipschitz constant each bounded by $`C(\int_{\mathbb T^d}\Vert g(\cdot,y)\Vert_{C^1(\partial\Omega)}^2\,dy)^{1/2}`$. The constant depends on $`d,m,\Omega`$, ellipticity and a coefficient $`C^k`$ bound, with $`k`$ depending only on $`d`$. This is the endpoint $`p=\infty`$ of [SZ17]. | [`Lipschitz.Dirichlet.Stmt`](BoundaryLayers/Statements/Main/Lipschitz.lean#L23)<br>[`Lipschitz.Neumann.Stmt`](BoundaryLayers/Statements/Main/Lipschitz.lean#L29) | [`Lipschitz.Dirichlet.proof`](BoundaryLayers/Proofs/Main/Lipschitz/Assembly.lean#L17)<br>[`Lipschitz.Neumann.proof`](BoundaryLayers/Proofs/Main/Lipschitz/Assembly.lean#L21) |
| **[Note], Theorem 2.** This is sharp. For every $`d\ge2`$, a scalar equation with explicit trigonometric coefficients and data on the unit ball, for which no surface-almost-everywhere equal representative of the homogenized Dirichlet datum, or of the first-order Neumann array, is differentiable along the boundary at $`e_1`$. | [`Lipschitz.Sharp.Stmt`](BoundaryLayers/Statements/Main/Lipschitz.lean#L36) | [`Lipschitz.Sharp.proof`](BoundaryLayers/Proofs/Main/Sharp/Assembly.lean#L19) |
| **[Expansion], Theorem 1.1.** The Dirichlet problem with smooth periodic coefficients and smooth data in a smooth bounded domain, $`d\ge2`$: for every $`J`$ there is a sum $`w_J`$ of $`J+1`$ terms given by the recursion of the paper, with $`w_J=u_\varepsilon`$ on $`\partial\Omega`$, $`\Vert u_\varepsilon-w_J\Vert\le C\varepsilon^{(J+1)/4}`$ and $`\Vert\nabla^i(u_\varepsilon-w_J)\Vert\le C\varepsilon^{(J+1)/4}\,\varepsilon^{1-i}/(\varepsilon+\delta)`$ in $`\Omega`$, where $`\delta`$ is the distance to $`\partial\Omega`$ | [`Expansion.AllOrders.Stmt`](BoundaryLayers/Statements/Main/Expansion.lean#L24) | [`Expansion.AllOrders.proof`](BoundaryLayers/Proofs/Expansion/Assembly.lean#L109) |
| **[Expansion], Theorem 2.3 and Corollary 1.2.** The recursion has a solution for every admissible choice of the pieces of the boundary, and its functions are smooth and unique; the estimates with uniform constants; the errors in all $`L^r`$, $`1\le r\le\infty`$ | [`Expansion.Solvable.Stmt`](BoundaryLayers/Statements/Main/Expansion.lean#L89)<br>[`Expansion.Bounds.Stmt`](BoundaryLayers/Statements/Main/Expansion.lean#L111)<br>[`Expansion.LrBounds.Stmt`](BoundaryLayers/Statements/Main/Expansion.lean#L138) | [`Expansion.Solvable.proof`](BoundaryLayers/Proofs/Expansion/Assembly.lean#L99)<br>[`Expansion.Bounds.proof`](BoundaryLayers/Proofs/Expansion/Assembly.lean#L104)<br>[`Expansion.LrBounds.proof`](BoundaryLayers/Proofs/Expansion/Assembly.lean#L115) |
| **[Expansion], Section 2 and the problem (1.2).** Normal coordinates, cell correctors, existence and uniqueness for the oscillating problem; admissible choices exist and can be extended to higher orders (Proposition 2.2) | [`Expansion.CollarExists.Stmt`](BoundaryLayers/Statements/Main/Expansion.lean#L44)<br>[`Expansion.CorrectorExists.Stmt`](BoundaryLayers/Statements/Main/Expansion.lean#L50)<br>[`Expansion.SolutionExists.Stmt`](BoundaryLayers/Statements/Main/Expansion.lean#L56)<br>[`Expansion.AdmissibleExists.Stmt`](BoundaryLayers/Statements/Main/Expansion.lean#L67)<br>[`Expansion.AdmissibleExtend.Stmt`](BoundaryLayers/Statements/Main/Expansion.lean#L78) | [`Expansion.CollarExists.proof`](BoundaryLayers/Proofs/Expansion/Collar/Main.lean#L371)<br>[`Expansion.CorrectorExists.proof`](BoundaryLayers/Proofs/Expansion/Flat/Corrector.lean#L15)<br>[`Expansion.SolutionExists.proof`](BoundaryLayers/Proofs/Expansion/Assembly.lean#L91)<br>[`Expansion.AdmissibleExists.proof`](BoundaryLayers/Proofs/Expansion/Admissible/Exists.lean#L117)<br>[`Expansion.AdmissibleExtend.proof`](BoundaryLayers/Proofs/Expansion/Assembly.lean#L95) |
| **[Expansion], Proposition 1.3.** If the data oscillate along the boundary, then $`\Vert\nabla u_\varepsilon\Vert_{L^r}\ge c\,\varepsilon^{1/r-1}`$, and the relative error of the gradient is small | [`Expansion.GradientLower.Stmt`](BoundaryLayers/Statements/Main/Expansion.lean#L157)<br>[`Expansion.RelativeError.Stmt`](BoundaryLayers/Statements/Main/Expansion.lean#L170) | [`Expansion.GradientLower.proof`](BoundaryLayers/Proofs/Expansion/Assembly.lean#L119)<br>[`Expansion.RelativeError.proof`](BoundaryLayers/Proofs/Expansion/Assembly.lean#L123) |
| **[Expansion], Proposition 1.4.** Two planar domains with a flat piece of the boundary: for a rational normal without a limit, for an irrational one without an algebraic rate | [`Expansion.FlatNoLimit.Stmt`](BoundaryLayers/Statements/Main/Expansion.lean#L188)<br>[`Expansion.FlatNoRate.Stmt`](BoundaryLayers/Statements/Main/Expansion.lean#L196) | [`Expansion.FlatNoLimit.proof`](BoundaryLayers/Proofs/Expansion/Flat/NoLimit.lean#L21)<br>[`Expansion.FlatNoRate.proof`](BoundaryLayers/Proofs/Expansion/Assembly.lean#L127) |
| **[Structure], Theorem 1.1.** The homogenized data are $`\bar g(x)=\int_{\mathbb T^d}K(n(x),y)g(x,y)dy`$ almost everywhere, $`d\ge2`$, for a continuous kernel $`K`$ which depends only on the coefficient. The kernel is a smooth function on the sphere plus one conical term $`\rho_\nu B_\nu(\rho_\nu,\omega_\nu,y)`$ at every rational direction $`\nu`$, where $`\rho_\nu,\omega_\nu`$ are polar coordinates at $`\nu`$ and $`B_\nu`$ is smooth and smaller than every power of the height of $`\nu`$ | [`Structure.Dirichlet.Stmt`](BoundaryLayers/Statements/Main/Structure.lean#L20)<br>[`Structure.Neumann.Stmt`](BoundaryLayers/Statements/Main/Structure.lean#L24) | [`Structure.Dirichlet.proof`](BoundaryLayers/Proofs/Regularity/Theorems.lean#L48)<br>[`Structure.Neumann.proof`](BoundaryLayers/Proofs/Regularity/Theorems.lean#L52) |
| **[Structure], Theorem 1.2.** In local coordinates $`\bar g\in B^{1+(d-1)/p}_{p,\infty}`$ for $`1\le p\le\infty`$, and $`\bar g\in W^{s,p}`$ for $`1\le p\lt\infty`$, $`0\le s\lt1+(d-1)/p`$; the derivatives of order $`2\le j\le d-1`$ are in weak $`L^{(d-1)/(j-1)}`$ | [`Regularity.Dirichlet.Stmt`](BoundaryLayers/Statements/Main/Structure.lean#L29)<br>[`Regularity.Neumann.Stmt`](BoundaryLayers/Statements/Main/Structure.lean#L33) | [`Regularity.Dirichlet.proof`](BoundaryLayers/Proofs/Regularity/Theorems.lean#L56)<br>[`Regularity.Neumann.proof`](BoundaryLayers/Proofs/Regularity/Theorems.lean#L60) |
| **[Structure], Theorem 1.3.** One point at which $`\bar g`$ is not differentiable excludes $`B^{1+(d-1)/p}_{p,q}`$ for all $`q\lt\infty`$ and $`W^{1+(d-1)/p,p}`$. Without such points $`\bar g`$ is in $`C^{1,1}`$ and has one more derivative in the estimates of Theorem 1.2 | [`Regularity.Sharp.Stmt`](BoundaryLayers/Statements/Main/Structure.lean#L46)<br>[`Regularity.NoKink.Stmt`](BoundaryLayers/Statements/Main/Structure.lean#L51) | [`Regularity.Sharp.proof`](BoundaryLayers/Proofs/Regularity/Theorems.lean#L72)<br>[`Regularity.NoKink.proof`](BoundaryLayers/Proofs/Regularity/Theorems.lean#L76) |
| **[Structure], Sections 1.2 and 1.3 and Proposition 9.3.** $`\bar g`$ is differentiable at every point with irrational normal; for $`d=2`$ its derivative is a Lipschitz function plus a series of jumps; for $`d\ge3`$ its derivatives of order $`d`$ are a function in weak $`L^{(d-1)/(d-2)}`$, a series of point masses and a series of principal values | [`Regularity.Differentiable.Stmt`](BoundaryLayers/Statements/Main/Structure.lean#L41)<br>[`Regularity.Jumps.Stmt`](BoundaryLayers/Statements/Main/Structure.lean#L37)<br>[`Regularity.Principal.Stmt`](BoundaryLayers/Statements/Main/Principal.lean#L22) | [`Regularity.Differentiable.proof`](BoundaryLayers/Proofs/Regularity/Theorems.lean#L68)<br>[`Regularity.Jumps.proof`](BoundaryLayers/Proofs/Regularity/Theorems.lean#L64)<br>[`Regularity.Principal.proof`](BoundaryLayers/Proofs/Regularity/Theorems.lean#L80) |
| **[Structure], Proposition 6.2 and Theorem 1.4.** Expansions of every order of $`\bar g`$ in polar coordinates at the points with rational normal, and Taylor expansions of every order at almost every point of $`\partial\Omega`$, namely at those with Diophantine normal | [`PointExpansion.Rational.Stmt`](BoundaryLayers/Statements/Main/Points.lean#L22)<br>[`PointExpansion.Diophantine.Stmt`](BoundaryLayers/Statements/Main/Points.lean#L28)<br>[`PointExpansion.Measure.Stmt`](BoundaryLayers/Statements/Main/Points.lean#L34) | [`PointExpansion.Rational.proof`](BoundaryLayers/Proofs/Regularity/Theorems.lean#L112)<br>[`PointExpansion.Diophantine.proof`](BoundaryLayers/Proofs/Regularity/Theorems.lean#L116)<br>[`PointExpansion.Measure.proof`](BoundaryLayers/Proofs/Regularity/Theorems.lean#L120) |
| **[Structure], Theorem 1.5, (7.6) and (1.16).** The cone of $`\bar g`$ at a point with rational normal is a mean energy of slowly varying solutions of the homogenized equation in the half-space. This gives a criterion for the differentiability of $`\bar g`$ at the point | [`ConeData.Dirichlet.Stmt`](BoundaryLayers/Statements/Main/Cones.lean#L65)<br>[`ConeData.Neumann.Stmt`](BoundaryLayers/Statements/Main/Cones.lean#L81)<br>[`SymbolScalar.Stmt`](BoundaryLayers/Statements/Main/Cones.lean#L101) | [`ConeData.Dirichlet.proof`](BoundaryLayers/Proofs/Regularity/Theorems.lean#L95)<br>[`ConeData.Neumann.proof`](BoundaryLayers/Proofs/Regularity/Theorems.lean#L100)<br>[`SymbolScalar.proof`](BoundaryLayers/Proofs/Regularity/Theorems.lean#L105) |
| **[Structure], Theorem 1.6.** For the coefficients $`(1+\eta a)I`$ in the unit ball, where all Fourier coefficients of $`a`$ of nonzero frequency are different from zero, and for all small $`\eta`$ outside of a countable set, the homogenized Dirichlet and Neumann data are not differentiable at any rational direction, and the homogenized Neumann datum is discontinuous there | [`KinksEverywhere.Stmt`](BoundaryLayers/Statements/Main/Points.lean#L55) | [`KinksEverywhere.proof`](BoundaryLayers/Proofs/Regularity/Theorems.lean#L124) |
| **[Structure], Theorem 7.1.** The cone formula for the mean of the boundary flux of the Dirichlet layers, and of the boundary values of the Neumann layers, against a given function, as a function of the normal | [`ConeFormula.Dirichlet.Stmt`](BoundaryLayers/Statements/Main/Cones.lean#L24)<br>[`ConeFormula.Neumann.Stmt`](BoundaryLayers/Statements/Main/Cones.lean#L43) | [`ConeFormula.Dirichlet.proof`](BoundaryLayers/Proofs/Regularity/LayerTheorems.lean#L26)<br>[`ConeFormula.Neumann.proof`](BoundaryLayers/Proofs/Regularity/LayerTheorems.lean#L30) |
| **[Structure], Proposition 7.2.** The limits of the boundary values of the Neumann layers, as the normal tends to a rational direction from a given side | [`ConeTrace.Neumann.Stmt`](BoundaryLayers/Statements/Main/Cones.lean#L112) | [`ConeTrace.Neumann.proof`](BoundaryLayers/Proofs/Regularity/LayerTheorems.lean#L34) |
| **[Structure], Section 6, kernels.** Expansions of every order of the kernels at the rational directions, with all derivatives in $`y`$ | [`PointExpansion.Kernels.Stmt`](BoundaryLayers/Statements/Main/Points.lean#L42) | [`PointExpansion.Kernels.proof`](BoundaryLayers/Proofs/Regularity/LayerTheorems.lean#L38) |
| **[Structure], Section 6, layers.** The same for the boundary flux and the boundary values of the layers, as functions of the normal | [`PointExpansion.Layers.Stmt`](BoundaryLayers/Statements/Main/Points.lean#L47) | [`PointExpansion.Layers.proof`](BoundaryLayers/Proofs/Regularity/LayerTheorems.lean#L42) |
| **[Structure], Section 8, Dirichlet data.** For the coefficient $`(1+\eta\cos(2\pi y_1))I`$ in the unit ball and the datum $`\sin(2\pi y_1)`$, the cone of $`\bar g`$ at $`e_1`$ with its constant | [`Laminate.Dirichlet.Stmt`](BoundaryLayers/Statements/Main/Points.lean#L72) | [`Laminate.Dirichlet.proof`](BoundaryLayers/Proofs/Regularity/LayerTheorems.lean#L46) |
| **[Structure], Section 8, Neumann data.** The same for the Neumann array with the only entry $`g_{12}=\sin(2\pi y_1)`$, and a formula for the homogenized Neumann datum which shows that it is discontinuous at $`e_1`$ | [`Laminate.Neumann.Stmt`](BoundaryLayers/Statements/Main/Points.lean#L83) | [`Laminate.Neumann.proof`](BoundaryLayers/Proofs/Regularity/LayerTheorems.lean#L50) |

For each `X`, the statement is `X.Stmt` and the theorem is `BoundaryLayers.X.proof : X.Stmt`. Importing `BoundaryLayers` gives all proofs. The [correspondence](docs/correspondence.md) lists the numbered results of the papers and the sections of the proof, with their Lean counterparts. The proofs of the theorems of the first three papers do not use those of the note. The proofs of the expansion use some of the background results, but none of the other main theorems. The proofs of [Structure] use background results of the first five papers, and in the examples also the theorem of the note.

## How close it is to the papers

[AKMP] and [SZ16] prove the rates with the Poisson and Neumann functions of the oscillating operator and their asymptotic
expansions. The formal proof uses no such functions. The rate proofs start with $`L^2`$ estimates, with finite-$`q`$ Dirichlet estimates following by interpolation. Duality gives the $`L^2`$ estimates: the error is tested against smooth
functions, which leads to an expansion of the adjoint solution in $`H^1`$ and of its gradient on the boundary. Near a boundary
point the corrector is compared with the layer in the tangent half-space, and the oscillating integrals are estimated on a cover
of the boundary by balls whose size depends on how well the normal vector is approximated by rational directions. The
regularity $`\bar g\in W^{1,p}`$, $`p\lt\infty`$, is proved once, by the argument of [SZ17], for both problems; the weaker regularity
statements of the other two papers follow from it.

[docs/differences.md](docs/differences.md) lists what we found in the printed definitions and main theorems,
in the arXiv versions named there, and where the formal statements differ. The published versions were not compared.

| Source | Errata | Deviations |
|---|---:|---:|
| [AKMP] | 3 | 6 |
| [SZ16] | 1 | 8 |
| [SZ17] | 3 | 4 |

No erratum changes a rate or a regularity exponent. The errata which matter for the formal definitions concern the formulas for
$`\bar g`$:

- In the formula for the Neumann data, two spatial indices ([SZ16], (6.9)) and the system indices ([SZ17], (3.6)) are
  interchanged. The first has no effect for a scalar equation with a symmetric matrix, the second none for any scalar equation.
- In the formula for the Dirichlet data in [SZ17], (2.13), the inverse of the adjoint matrix should be that of the matrix itself.
  The change can affect systems with a nonsymmetric homogenized normal block. It has no effect for scalar or self-adjoint equations.
- In [AKMP], the tangent half-space and the formula (6.13) are written for the inner normal, while $`n`$ is defined as the outer one. The slope factor is read transposed, as in the indexed kernel formula. The transpose has no effect for scalar equations, but the side of the half-space can have one.

The main deviations: "strictly convex" is read as uniformly convex, with positive principal curvatures; the constants may depend on the domain; the Neumann theorem of
[SZ16] is stated both for data with the mean subtracted and for compatible data; existence and uniqueness of all solutions are
part of the conclusions. The planar SZ16 Dirichlet result includes a quantitative $`W^{s,1}`$ estimate for $`0\lt s\lt1`$, and a separate centered planar Neumann rate is proved.

The proof in [Expansion] was revised after the formalization, and follows the formal one. The differences between its statements and the formal ones are listed in a [separate section](docs/differences.md#the-expansion-paper).

The formal proofs of [Structure] follow the plan of the paper, and many of the lemmas differ in form. In the formal statements the function spaces are defined in local coordinates with a cutoff function. A [separate section](docs/differences.md#the-structure-paper) lists the differences.

## What the theorems say

[The main theorems](docs/theorems.md) explains the formal statements and their definitions in words. Smooth periodic coefficients are uniformly elliptic, with no symmetry assumption, and the bounded domain has positive curvature. In the theorems of [Expansion] it is only smooth. The rates include unique solvability, the cell correctors and the existence of the homogenized data. Neumann loads are centered or satisfy the compatibility condition.

[The proof](docs/proof.md) gives the argument in ordinary mathematical language, and the [guide](../story) explains it with pictures. Both treat the first three papers. The proofs for the other three are in the papers themselves.

## How it is checked

Lean checks every proof when the library is built. Four other checks can be repeated.

- **Sources.** [`scripts/check-sources.py`](scripts/check-sources.py) scans the shipped Lean sources for forbidden constructs, compares the Challenge and SolutionBasic definitions and statements with those of the library, and checks the declaration headers in Solution. The kernel comparator checks the elaborated theorem types and proofs. [`scripts/test-checks.py`](scripts/test-checks.py) tests the scripts themselves on forged sources.
- **Definitions.** [`scripts/check-terms.py`](scripts/check-terms.py) compares what Lean made of the copied definitions and statements with the library, since a name in the same text could refer to something else.
- **Axioms.** `scripts/check-axioms.py` generates a probe from `scripts/theorems.json` to check that the fifty library theorems use only the three standard axioms.
- **Comparator.** [`Comparator`](Comparator) states the theorems again, in seven files (`Challenge.lean`) which import only
  Mathlib and contain every definition the theorems need. The definitions are copied from the library. Only in the example of
  [Note], Theorem 2 are the proofs that two indices are in range written differently; the file says why. The `sorry`s there, in place of the proofs, are intentional.
  `Solution.lean` proves the same statements from the library. Lean's comparator checks that the two sides agree, and replays
  the proofs in Lean's kernel and in two independent kernels (NanoDa and con-ron). A reader who wants to know what has been
  proved needs to read only a `Challenge.lean`.

The workflows [Build and verify](https://github.com/scottnarmstrong/boundary-layers/actions/workflows/build.yml) and [Comparator](https://github.com/scottnarmstrong/boundary-layers/actions/workflows/comparator.yml) repeat these checks on GitHub.

**What no machine checks.** The kernel checks the formal proofs. AI agents who had not written the formal statements compared them clause by clause with the mathematical statements. A reader can make the comparison using the Challenge files. The note, [Expansion] and [Structure] were examined by independent AI reviewers.

## Building

On Linux, install [elan](https://github.com/leanprover/elan), git, Python 3 and Bash. The comparator also needs bubblewrap with working user namespaces. The toolchain `leanprover/lean4:v4.35.0-rc2` is selected by
`lean-toolchain`, and Mathlib is pinned in `lakefile.lean`.

```bash
git clone https://github.com/scottnarmstrong/boundary-layers && cd boundary-layers/lean
lake exe cache get                     # Mathlib build artifacts
lake build BoundaryLayers Comparator   # the library and the comparator files
```

Then the checks:

```bash
python3 scripts/check-sources.py
python3 scripts/test-checks.py
python3 scripts/check-axioms.py
python3 scripts/check-terms.py
scripts/verify-comparator.sh
```

Each comparator group runs separately. The hosted workflow uses Lake's sandbox.

## Organization

- [`BoundaryLayers/Defs/Main/`](BoundaryLayers/Defs/Main) and [`BoundaryLayers/Statements/Main/`](BoundaryLayers/Statements/Main):
  the main theorems and the definitions they use. Those of the expansion use also `Defs/Expansion/`, and those of [Structure] also `Defs/Regularity/`.
- [`BoundaryLayers/Statements/`](BoundaryLayers/Statements) and [`BoundaryLayers/Defs/`](BoundaryLayers/Defs): the 440 background
  theorems of the proofs and their definitions, in thirteen parts.
- [`BoundaryLayers/Proofs/`](BoundaryLayers/Proofs): the proofs, in the same parts.
- [`Comparator/`](Comparator): the comparator challenges and their solutions.
- [`docs/`](docs) and [`scripts/`](scripts): the documentation and the checks.

| Part | Content |
|---|---|
| `Found` | domains, function spaces, solvability and local estimates at a fixed scale |
| `Cell` | functions on the torus, correctors, flux potentials |
| `Dio` | Diophantine normals, the cover of the boundary, oscillatory integrals |
| `Lip` | a first rate, the Lipschitz estimate at all scales, localized duality |
| `Lift` | layers in half-spaces: existence, decay, weighted estimates |
| `Bdry` | boundary correctors, the expansion in $`H^1`$, comparison with the tangent half-space |
| `Data` | the homogenized boundary data and their regularity |
| `Rate` | the convergence rates and the higher-order expansion |
| `Main` | the proofs of the main theorems from the other parts |
| `Phase`, `Trace`, `Kink` | the theorems of the note: the dependence of the layers on the normal, the Lipschitz bound, and the example |
| `Expansion` | the expansion to all orders: the pieces of the boundary, layers, the recursion and its estimates, and the two examples |
| `Regularity` | the structure of the homogenized data: layers with finitely many modes, the limit of the cutoff, series of cones and their regularity, the cone formula, and the examples |

The comments cite the paper keys and printed result numbers, or lines in the TeX files of the versions listed in [Sources](docs/sources.md). `PROOF §6.4` is Section 6.4 of [proof.md](docs/proof.md). `NOTE §4` is Section 4 of [Homogenized boundary data are Lipschitz](../paper/homogenized-boundary-data.pdf), and "expansion paper" is [Boundary layers to all orders in periodic homogenization](../paper/boundary-layers-to-all-orders.pdf). In the part `Regularity`, "the paper" is [The structure of homogenized boundary data](../paper/homogenized-boundary-data-structure.pdf).

## Use of AI

The formalization was directed by **Scott Armstrong**, an author of [AKMP]. The other authors of the first three papers were not involved. GPT-6.2 Sol wrote the Lean proofs for the first four papers, Claude Sonnet 5.6 and Claude Opus 5.6 those for the expansion, and agents based on GPT-6.2 Sol and Claude Sonnet 5.6 those for the structure paper. Claude Opus 5.6 organized the work and wrote the texts. The theorems of the note were found, and first proved, by GPT-6.3 Astra. An agent based on Claude Opus 5.6, which refereed this proof, sketched a shorter one, and agents based on GPT-6.2 Sol worked it out; it is the proof in the note, which Claude Opus 5.6 wrote. The expansion and its proof, and the theorems of the structure paper and their proofs, were also found by GPT-6.3 Astra. [`formalization.yaml`](../formalization.yaml) gives more details.

To cite this formalization, use [`CITATION.cff`](../CITATION.cff), together with the relevant papers.

## License

Apache License 2.0; see [`LICENSE`](../LICENSE). One lemma is adapted from
[KAM-dev](https://github.com/scottnarmstrong/KAM-dev) (Scott Armstrong and Zohar Komargodski, Apache License 2.0). Two dyadic-shell proof patterns follow Mathlib’s `Mathlib/MeasureTheory/Function/BorelGrowth.lean` (Stefan Kebekus, Apache License 2.0). The three published papers are not included and are not covered by this license. The three papers in [paper/](../paper), the texts and the figures are not covered by it either.
