# The main theorems in Lean

[Lean formalization](../README.md)

The statements below are in the namespace `BoundaryLayers`. Each displayed
`def X.Stmt : Prop` is a proposition. The proved theorem is
`BoundaryLayers.X.proof : BoundaryLayers.X.Stmt`. Importing `BoundaryLayers`
makes all proofs available. Theorems 1 to 11 are those of the papers and their
consequences. Theorems 12 to 14 are those of the note
[Homogenized boundary data are Lipschitz](../../paper/homogenized-boundary-data.pdf), theorems 15 to 27 are those of the paper
[Boundary layers to all orders in periodic homogenization](../../paper/boundary-layers-to-all-orders.pdf), and theorems 28 to 50 are those of the paper
[The structure of homogenized boundary data](../../paper/homogenized-boundary-data-structure.pdf). The paper keys AKMP, SZ16 and SZ17 refer
to the versions in [sources.md](sources.md). In the pinned AKMP version the
main result is called Theorem 1.

## Glossary

Spatial indices range over $`d`$ coordinates and system indices over $`m`$
components. Lean uses indices starting at zero. We write $`H`$ for the
homogenized tensor, $`n`$ for the outward unit normal, $`H_{nn}=\sum_{ij}n_iH_{ij}n_j`$,
$`T_{ij}=n_i e_j-n_j e_i`$, and $`D_{ij}=T_{ij}\cdot\nabla`$ on the boundary.
All matrix products below act on column vectors of system components.

| Paper notion | Lean name | Meaning |
| --- | --- | --- |
| Ambient and system spaces | [`Point`, `Value`, `Field`, `Vec`](../BoundaryLayers/Defs/Main/Geometry.lean) | Euclidean spaces and vector-valued fields. |
| Domain and measures | [`Domain`, `boundary`, `bulk`, `surface`, `SmoothNear`](../BoundaryLayers/Defs/Main/Geometry.lean) | Nonempty bounded convex domain, smooth defining function, outward normal and uniform quadratic supporting-plane bound. Volume and surface measure are restricted to the interior and boundary, respectively. Smoothness near a set means smoothness on an open neighborhood of it. |
| Periodic cell | [`Periodic`, `cell`, `torus`, `average`](../BoundaryLayers/Defs/Main/Geometry.lean) | Unit periods, the half-open unit cube, its volume measure and integration over it. |
| Coefficient, ellipticity | [`Coeff`, `Tensor`, `Elliptic`, `SmoothCoefficients`](../BoundaryLayers/Defs/Main/Cells.lean) | Smooth periodic real coefficients. The block $`A_{ij}`$ sends derivative $`j`$ to flux $`i`$. Ellipticity bounds the quadratic form above and below with positive parameter $`\ell`$ and upper bound $`\ell^{-1}`$. |
| Operator, adjoint, conormal | [`oscillating`, `ellipticOp`, `adjoint`, `conormal`](../BoundaryLayers/Defs/Main/Cells.lean) | $`A(x/\varepsilon)`$, negative divergence of the flux, transpose of both spatial and component indices, and flux contracted with the outward normal. |
| Cell problems | [`Corrector`, `IsCorrector`, `effective`, `HasCells`](../BoundaryLayers/Defs/Main/Cells.lean) | Smooth periodic zero-mean primal and adjoint correctors $`\chi,\chi^*`$, their uniqueness, integrable corrected fluxes and their averages, adjoint identity, elliptic $`H`$ and invertible unit-normal blocks. |
| Oscillating datum | [`BoundaryInput`, `SmoothDatum`, `diagonalDatum`, `NeumannIndex`](../BoundaryLayers/Defs/Main/BoundaryNorms.lean) | A function of slow position $`x`$ and periodic fast position $`y`$, smooth in both, evaluated at $`(x,x/\varepsilon)`$. Neumann arrays have two spatial indices and one system index. |
| Lift to a cylinder | [`halfSpace`, `project`](../BoundaryLayers/Defs/Main/Geometry.lean), [`LiftClass`, `LiftEquation`, `liftDeriv`](../BoundaryLayers/Defs/Main/Layers.lean) | For outward normal $`n`$, inward half-space, phase $`\theta`$, depth $`t\ge0`$ increasing inward, derivative $`(I-n\otimes n)\nabla_\theta-n\partial_t`$ and coefficient $`A(\theta-tn)`$. Smooth periodic class with lifted gradient and all its derivatives in $`L^2`$. |
| Diophantine normal | [`Diophantine`](../BoundaryLayers/Defs/Main/Layers.lean) | Unit $`n`$ with $`\Vert (I-n\otimes n)z\Vert\ge\kappa\Vert z\Vert^{-2}`$ for some $`\kappa\gt0`$ and every nonzero integer vector $`z`$. |
| Effective Dirichlet datum | [`DirichletData`, `DirichletLayers`, `dirichletMultiplier`](../BoundaryLayers/Defs/Main/Layers.lean) | Essentially bounded datum given by the phase average with the adjoint Dirichlet layers, at every boundary point. |
| Dirichlet solutions | [`ClassicalDirichlet`, `BoundedDirichlet`](../BoundaryLayers/Defs/Main/Problems.lean), [`DirichletProblems`](../BoundaryLayers/Defs/Main/Convergence.lean) | Classical microscopic solutions and bounded homogenized solution by transposition against adjoint zero-trace tests, with existence and uniqueness in their respective classes. |
| Fractional boundary regularity | [`BoundaryWsOne`, `BoundaryWsOneBound`](../BoundaryLayers/Defs/Main/BoundaryNorms.lean) | $`W^{s,1}`$ membership and inhomogeneous norm bound, using a double surface integral with denominator $`\mathrm{dist}(x,y)^{d-1+s}`$. |
| Tangential gradient and weak Lebesgue space | [`TangentialGradient`, `WeakLp`](../BoundaryLayers/Defs/Main/BoundaryNorms.lean) | Weak surface gradient with tangent rows, given by integration by parts. Weak $`L^p`$ means a distribution bound $`Ct^{-p}`$ for all $`t\gt0`$ and almost-everywhere strong measurability. |
| Dirichlet error estimates | [`DirichletRate`, `akmpBase`, `optimalBase`, `LowDimensionalRate`, `lowDimensionalBase`](../BoundaryLayers/Defs/Main/Convergence.lean) | Powered $`L^q`$ error (AKMP and combined) or unpowered $`L^2`$ error in $`d=2,3`$ (SZ16). |
| Boundary norms and coefficient bound | [`BoundaryWOneBound`, `LpBound`, `CoefficientBound`, `HasBoundaryC1Sizes`, `supC1`, `rmsC1`](../BoundaryLayers/Defs/Main/BoundaryNorms.lean) | Inhomogeneous boundary $`W^{1,p}`$ bound, finite $`L^p`$ membership with a norm bound, entrywise uniform derivatives through order $`k`$ of $`A`$, finiteness of slow-variable norm suprema, and fast supremum or root mean square of the slow $`C^1`$ norm. |
| Dirichlet regularity estimates | [`DirichletSobolevEstimate`, `DirichletFractionalEstimate`](../BoundaryLayers/Defs/Main/Convergence.lean) | Uniform $`W^{1,q}`$ bound for $`1\le q\lt d-1`$ and quantitative planar $`W^{s,1}`$ bound for $`0\lt s\lt1`$. |
| Neumann zero-order datum | [`averageFlux`, `surfaceMean`, `centeredOscillatingLoad`, `centeredAverageLoad`, `HasCenteringInputs`, `CompatibleOscillatingFlux`](../BoundaryLayers/Defs/Main/Convergence.lean) | Fast average, subtraction of a surface mean, conditions for those averages to exist, and compatibility for using the original loads. |
| Effective Neumann array | [`NeumannData`, `NeumannLayers`, `neumannMeanIntegrand`, `neumannPrefactor`](../BoundaryLayers/Defs/Main/Layers.lean) | Bounded effective array defined by adjoint Neumann layers and cell averages at every Diophantine point, with Diophantine normals surface-almost everywhere. |
| Neumann boundary functional | [`tangent`](../BoundaryLayers/Defs/Main/Geometry.lean), [`TangentialDatum`, `neumannBoundary`](../BoundaryLayers/Defs/Main/Problems.lean), [`oscillatingFlux`](../BoundaryLayers/Defs/Main/Convergence.lean) | Sum of derivatives along $`T_{ij}`$, and its weak action by transferring derivatives to the boundary test function, plus any zero-order load. |
| Neumann solutions | [`ClassicalNeumann`, `WeakNeumann`, `HasWeakGradient`](../BoundaryLayers/Defs/Main/Problems.lean), [`NeumannProblems`](../BoundaryLayers/Defs/Main/Convergence.lean) | Zero-volume-mean solutions, classical microscopically and variational $`H^1`$ for the homogenized equation, with existence and uniqueness at the specified scales. |
| Neumann regularity and rate | [`NeumannSobolevEstimate`, `NeumannRate`](../BoundaryLayers/Defs/Main/Convergence.lean) | Uniform effective-array $`W^{1,q}`$ estimates and unpowered $`L^2`$ error estimate. |
| Higher cell equations | [`HasFluxPotential`, `HasSecondCorrectors`, `thirdOrderIntegrand`, `thirdOrderCoefficient`](../BoundaryLayers/Defs/Main/HigherOrder.lean) | Periodic zero-mean skew flux potential, second correctors and the third-order coefficient obtained by cell averaging. |
| Higher-order Neumann problem | [`NeumannCompatibility`, `fluxPairing`, `HigherRate`](../BoundaryLayers/Defs/Main/Convergence.lean), [`higherSource`, `firstOrderTerm`, `smoothWInfty`](../BoundaryLayers/Defs/Main/HigherOrder.lean) | Volume-plus-boundary compatibility, pairing with an ordinary conormal datum, and expansion with first corrector and homogenized layer in $`L^2`$. |
| All finite Sobolev exponents | [`SZ17SobolevEstimate`](../BoundaryLayers/Defs/Main/Convergence.lean) | Uniform $`W^{1,p}`$ bound with the fast root mean square of the slow $`C^1`$ norm. |
| Hölder consequence | [`HolderRepresentative`](../BoundaryLayers/Defs/Main/BoundaryNorms.lean) | A single surface-almost-everywhere representative obeying every Hölder estimate of order strictly between zero and one. |

## Conventions of theorems 1 to 14

These theorems use $`m\ge1`$ and the geometry in `Domain`. The sharpness example has $`m=1`$. In particular, the
normal $`n`$ satisfies, for some $`c\gt0`$,

```math
c\Vert x-y\Vert^2\le n(x)\cdot(x-y),
\qquad x\in\partial\Omega,\quad y\in\overline\Omega.
```

This is the quantitative curvature condition used to interpret strict
convexity in the papers. The coefficients are smooth and periodic and satisfy

```math
\ell\sum_{i,\alpha}(\xi_i^\alpha)^2
\le\sum_{i,j,\alpha,\beta}\xi_i^\alpha A_{ij}^{\alpha\beta}(y)\xi_j^\beta
\le\ell^{-1}\sum_{i,\alpha}(\xi_i^\alpha)^2,
\qquad \ell\gt0.
```

Only the AKMP statement explicitly requires $`\ell\lt1`$. The form bounds allow nonsymmetric tensors. The operator and conormal are
$`L_\varepsilon u=-\sum_{ij}\partial_i(A_{ij}(x/\varepsilon)\partial_j u)`$
and $`\partial_{\nu_\varepsilon}u=\sum_{ij}n_i A_{ij}(x/\varepsilon)\partial_j u`$.
Write $`L_0=-\mathrm{div}(H\nabla)`$.

In these statements, the asserted cell objects satisfy `HasCells`.
The column $`\chi_k^\beta`$ is smooth, periodic, has zero cell mean, and
$`L_1(y_k e_\beta+\chi_k^\beta)=0`$.
The adjoint correctors satisfy the analogous equations for $`A^*`$.
Both families are unique and their corrected fluxes are integrable.
In matrix notation,

```math
H_{ik}e_\beta=\int_{\mathbb T^d}
\sum_j A_{ij}(y)\partial_j(y_k e_\beta+\chi_k^\beta(y))\,dy.
```

The effective adjoint tensor is $`H^*`$ and $`H`$ satisfies two-sided ellipticity
with some positive parameter, with $`H_{nn}`$ invertible for every unit $`n`$.

### Effective data and solution classes

For the Dirichlet problem, fix a boundary point $`x`$ and its outward normal
$`n`$. Write $`V_k^\beta(\theta,t)`$ for the adjoint lifted layer with trace
$`-\chi_k^{*\beta}(\theta)`$ at $`t=0`$. In the smooth periodic lifted energy
class it is unique on $`t\ge0`$. The slope matrix $`S`$ has entries

```math
S_{\alpha\beta}(\theta)=\delta_{\alpha\beta}
+\sum_k n_k\left(\partial_n\chi_k^{*\beta}(\theta)^\alpha
-\partial_t V_k^\beta(\theta,0)^\alpha\right).
```

With $`A_{nn}(\theta)=\sum_{ij}n_i A_{ij}(\theta)n_j`$, the predicate
`DirichletData` requires $`\bar g\in L^\infty(\partial\Omega)`$ and, at **every**
boundary point, the existence of the layers, invertibility of $`H_{nn}`$ and
integrability and equality in the formula

```math
\bar g(x)=\int_{\mathbb T^d}
H_{nn}^{-1}S(\theta)^T A_{nn}(\theta)g(x,\theta)\,d\theta.
```

This uses AKMP, (6.13), with inward depth, and corrects the adjoint inverse
printed in SZ17, (2.13).

Whenever `DirichletProblems` occurs, it asserts existence and uniqueness of

```math
\begin{aligned}
L_\varepsilon u_\varepsilon&=0,&
u_\varepsilon|_{\partial\Omega}&=g(x,x/\varepsilon),\\
L_0u_0&=0,&u_0|_{\partial\Omega}&=\bar g .
\end{aligned}
```

The microscopic solutions exist for every $`0\lt\varepsilon\le1`$, are smooth
near the closure and unique there. The limit is a bounded transposition
solution, unique volume-almost everywhere. For every smooth test $`\phi`$
vanishing on the boundary the transposition identity is

```math
\int_\Omega u_0\cdot L_0^*\phi
=-\int_{\partial\Omega}\bar g\cdot\partial_{\nu_0^*}\phi .
```

For the Neumann problem, at a Diophantine outward normal the adjoint
lifted layer $`V_k^\beta`$ has outward conormal equal to minus the normal
component of the adjoint cell flux defect. Its phase trace is integrable
and has zero cell mean. The solution is unique on the closed cylinder in the lifted energy
class with bounded values and square-integrable full phase derivatives.
For fixed $`x,n`$, set

```math
(M_k)_\beta=\int_{\mathbb T^d}\sum_{i,j,\alpha}
g_{ij}^\alpha(x,\theta)D_{ij}^{\theta}
\left(\theta_k e_\beta+\chi_k^{*\beta}(\theta)
+V_k^\beta(\theta,0)\right)^\alpha\,d\theta.
```

Here $`D_{ij}^{\theta}`$ differentiates the phase along $`T_{ij}`$.
The predicate `NeumannData` asserts that the array $`\bar g`$ is essentially
bounded and that Diophantine normals occur surface-almost everywhere.
At every boundary point with such a normal it asserts invertibility,
layer existence, integrability of the above integrands and the formula

```math
\bar g_{jk}(x)=\left(\sum_i n_iH_{ji}\right)H_{nn}^{-1}M_k .
```

The order follows from transposing the entire adjoint coefficient product.
This corrects SZ16, (6.9), and SZ17, (3.6).

Given zero-order loads $`h_\varepsilon,h_0`$, `NeumannProblems` specifies

```math
\begin{aligned}
L_\varepsilon u_\varepsilon&=0,&
\partial_{\nu_\varepsilon}u_\varepsilon
&=\sum_{ij}D_{ij}(g_{ij}(x,x/\varepsilon))+h_\varepsilon,\\
L_0u_0&=0,&
\partial_{\nu_0}u_0&=\sum_{ij}D_{ij}\bar g_{ij}+h_0.
\end{aligned}
```

The derivative of the microscopic datum acts on the composite in $`x`$.
The loads are integrable on the surface and the effective array is
essentially bounded. Both solutions have zero volume integral.
Existence and uniqueness are asserted for classical microscopic solutions
(on the closure) at the specified scales and for the variational $`H^1`$
limit (volume-almost everywhere). Its boundary functional is

```math
b(\phi)=\int_{\partial\Omega}h_0\cdot\phi
-\int_{\partial\Omega}\sum_{ij}\bar g_{ij}\cdot D_{ij}\phi.
```

All smooth tests near the closure are allowed in the weak equation,
which equates the volume integral of the weak gradient flux paired with
the test gradient to the boundary functional.
The integrability conditions on the volume and boundary data are included
in the predicates. A rate estimate applies to every pair of solutions of
the indicated classes, and includes the stated finite Lebesgue membership.

### Norms in the quantitative data estimates

For a smooth input $`g`$, use $`N_g(y)=\sup_{x\in\partial\Omega}\Vert g(x,y)\Vert+\sup_{x\in\partial\Omega}\Vert\nabla_{\mathrm{tan},x}g(x,y)\Vert`$,
where the derivative is in the slow argument, projected tangentially,
with Euclidean norm on its rows taken together. In what follows write

```math
S_g=\sup_{y\in[0,1)^d}N_g(y),\qquad
R_g=\left(\int_{\mathbb T^d}N_g(y)^2\,dy\right)^{1/2}.
```

The estimates assert finiteness of the constituent slow suprema and,
respectively, boundedness of $`N_g`$ on the cell or integrability of $`N_g^2`$.
The assumption `CoefficientBound k M A` means that every coefficient
entry has Fréchet derivatives of orders $`0`$ through $`k`$ of norm at most $`M`$
on the cell. All the $`W^{1,p}`$ bounds use the sum of the $`L^p`$ norms of
the value and its weak tangential gradient. The fractional norm used here is

```math
\Vert u\Vert_{W^{s,1}}=\int_{\partial\Omega}\Vert u(x)\Vert\,d\sigma(x)
+\int_{\partial\Omega\times\partial\Omega}
\frac{\Vert u(x)-u(y)\Vert}{\mathrm{dist}(x,y)^{d-1+s}}
\,d\sigma(x)d\sigma(y).
```

Both integrals must be finite.

## 1. AKMP — Dirichlet rate and data regularity

[`AKMP.Theorem11.Stmt`](../BoundaryLayers/Statements/Main/AKMP.lean)
(AKMP, Theorem 1).

For every $`d\ge2`$, $`m\ge1`$, real $`\ell\lt1`$, and admissible domain,
elliptic smooth periodic coefficient and smooth periodic input $`g`$,
there exist the three cell objects $`\chi,\chi^*,H`$ and a bounded effective
datum $`\bar g`$ of the form above. The Dirichlet problems have solutions
with the stated existence and uniqueness. In the plane,
$`\bar g\in W^{s,1}`$ for every $`0\lt s\lt2/3`$. If $`d\gt2`$, the datum
has a weak tangential gradient in $`L^{2(d-1)/3,\infty}`$.

For every real $`q\ge2`$ and $`\delta\gt0`$ there is $`C\gt0`$, independent
of the scale and of the solutions, such that for all $`0\lt\varepsilon\le1`$,

```math
\Vert u_\varepsilon-u_0\Vert_{L^q(\Omega)}^q\le
 C\varepsilon^{a(d)-\delta},\qquad
a(d)=\begin{cases}1/3&d=2,\\2/3&d=3,\\1&d\ge4.\end{cases}
```

```lean
def AKMP.Theorem11.Stmt : Prop :=
  ∀ (d m : ℕ), 2 ≤ d → 0 < m →
  ∀ (ell : ℝ), ell < 1 → ∀ (Ω : Domain d) (A : Coeff d m) (g : BoundaryInput d (Fin m)),
    Elliptic ell A → SmoothCoefficients A → SmoothDatum g →
    ∃ χ χstar H gbar, HasCells A χ χstar H ∧
      DirichletData Ω A H χstar g gbar ∧ DirichletProblems Ω A H g gbar ∧
      (d = 2 → ∀ s : ℝ, 0 < s → s < 2 / 3 → BoundaryWsOne Ω s gbar) ∧
      (2 < d → ∃ G, TangentialGradient Ω gbar G ∧ WeakLp (2 * ((d : ℝ) - 1) / 3)
        (surface Ω) G) ∧
      DirichletRate Ω A H g gbar (akmpBase d)
```

The formula for the datum is included at every boundary point, as in
AKMP, Definition 6.2. The half-space in AKMP, Section 1.2 has its inequality
reversed for an outward normal. Lean uses the inward side and the
corresponding depth sign. Coercivity uses the actual operator's index order,
resolving the discrepancy in AKMP, (1.3). The cell solvability, integrability
and uniqueness statements make the objects in the printed theorem explicit.

## 2. SZ16 — improved Dirichlet regularity and rates

[`SZ16.Theorem12.Stmt`](../BoundaryLayers/Statements/Main/SZ16.lean)
(SZ16, Theorem 1.2).

For every $`d\ge2`$ there is an integer $`k\ge1`$ depending only on $`d`$,
such that for every $`m\ge1`$ both estimates below hold.

- For every domain, real $`\ell,M`$ and $`1\le q\lt d-1`$, there exists
  $`C\gt0`$ such that for all admissible coefficients with
  `CoefficientBound k M A`, smooth inputs, and cell objects and effective
  Dirichlet data satisfying their predicates,

```math
\Vert\bar g\Vert_{W^{1,q}(\partial\Omega)}\le C S_g .
```

- If $`d=2`$, for every domain, real $`\ell,M`$ and $`0\lt s\lt1`$,
  there exists $`C\gt0`$ with the same uniformity in coefficients, input
  and cell and data witnesses, such that

```math
\Vert\bar g\Vert_{W^{s,1}(\partial\Omega)}\le C S_g .
```

For each admissible domain, real ellipticity parameter, coefficient and
input, cells, effective datum and the Dirichlet problems exist as above.
When $`d=2`$ or $`d=3`$, for every real $`\sigma\gt0`$ there exists $`C\gt0`$
such that for every $`0\lt\varepsilon\lt1`$,

```math
\Vert u_\varepsilon-u_0\Vert_{L^2(\Omega)}
\le C\varepsilon^{b(d)-\sigma},\qquad
b(2)=1/4,\quad b(3)=1/2 .
```

The rate constant is chosen after the domain, coefficient, ellipticity parameter,
input, effective objects and loss, and before the scales and solutions.

```lean
def SZ16.Theorem12.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ k : ℕ, 1 ≤ k ∧ ∀ m : ℕ, 0 < m →
    DirichletSobolevEstimate d m k ∧ DirichletFractionalEstimate d m k ∧
    ∀ (Ω : Domain d) (ell : ℝ) (A : Coeff d m) (g : BoundaryInput d (Fin m)),
      Elliptic ell A → SmoothCoefficients A → SmoothDatum g →
      ∃ χ χstar H gbar, HasCells A χ χstar H ∧
        DirichletData Ω A H χstar g gbar ∧ DirichletProblems Ω A H g gbar ∧
        LowDimensionalRate Ω A H g gbar
```

The quantitative regularity constants may depend on the domain, as is
necessary for the inhomogeneous norm. Strict convexity has the curvature
meaning above. In the plane the ordinary Sobolev range $`1\le q\lt d-1`$
is empty. The fractional reading follows AKMP, Remark 6.5, and the bound
with constant uniform over the inputs and bounded coefficients is an
additional assertion. In the plane and in dimension three the estimate
(1.18) is asserted for every positive loss, with no upper restriction
on $`\sigma`$. The rate clause applies to these two dimensions.

## 3. Combined Dirichlet rate

[`Combined.DirichletRate.Stmt`](../BoundaryLayers/Statements/Main/Combined.lean)
(AKMP, Theorem 1 and Remark 1.1; SZ16, Theorem 1.2).

For every $`d\ge2,m\ge1`$, domain, real $`\ell`$ and admissible coefficient
and Dirichlet input, there exist cells, effective datum and unique
solutions in the classes above. For each real $`q\ge2`$ and $`\delta\gt0`$,
there exists a positive constant, uniform in $`0\lt\varepsilon\le1`$
and the solutions, with

```math
\Vert u_\varepsilon-u_0\Vert_{L^q(\Omega)}^q
\le C\varepsilon^{a(d)-\delta},\qquad
a(d)=\begin{cases}1/2&d=2,\\1&d\ge3.\end{cases}
```

The constant can depend on the domain, coefficient, input,
ellipticity parameter, dimensions, effective objects, $`q`$ and $`\delta`$.

```lean
def Combined.DirichletRate.Stmt : Prop :=
  ∀ (d m : ℕ), 2 ≤ d → 0 < m →
  ∀ (Ω : Domain d) (ell : ℝ) (A : Coeff d m) (g : BoundaryInput d (Fin m)),
    Elliptic ell A → SmoothCoefficients A → SmoothDatum g →
    ∃ χ χstar H gbar, HasCells A χ χstar H ∧ DirichletData Ω A H χstar g gbar ∧
      DirichletProblems Ω A H g gbar ∧ DirichletRate Ω A H g gbar (optimalBase d)
```

This collects the improved low-dimensional powered estimates from AKMP,
(1.9), and the higher-dimensional AKMP rate into one proposition.
The inward-side and operator tensor conventions apply.

## 4. SZ16 — centered Neumann problem

[`SZ16.Theorem11.Stmt`](../BoundaryLayers/Statements/Main/SZ16.lean)
(SZ16, Theorem 1.1).

For every $`d\ge3`$ there exists an integer $`k\ge1`$, depending only on $`d`$.
For every $`m\ge1`$, domain, real $`\ell,M`$ and $`1\le q\lt d-1`$, there exists
$`C\gt0`$ such that for every admissible coefficient with
`CoefficientBound k M A`, smooth array $`g`$, and cell and effective
Neumann data witnesses,

```math
\Vert\bar g\Vert_{W^{1,q}(\partial\Omega)}\le C S_g .
```

The right side uses the first-order array $`g`$ alone. For every admissible
domain, coefficient with ellipticity parameter $`\ell`$, and smooth
slow-fast vector $`g_0`$ and array $`g`$, the surface area is positive and
finite, all boundary phase slices of $`g_0`$ are integrable, and
$`\langle g_0\rangle(x)=\int_{\mathbb T^d}g_0(x,y)\,dy`$ and
$`g_0(x,x/\varepsilon)`$ are surface-integrable (the latter for all
$`0\lt\varepsilon\lt1`$).

Writing $`\mathrm{mean}_{\partial\Omega}h= \frac{1}{\lvert\partial\Omega\rvert}\int_{\partial\Omega}h\,d\sigma`$,
there exist cells, effective Neumann array and solutions in the Neumann
classes above for $`0\lt\varepsilon\lt1`$ with loads

```math
\begin{aligned}
h_\varepsilon(x)&=g_0(x,x/\varepsilon)
-\mathrm{mean}_{\partial\Omega}(g_0(\cdot,\cdot/\varepsilon)),\\
h_0(x)&=\langle g_0\rangle(x)
-\mathrm{mean}_{\partial\Omega}\langle g_0\rangle.
\end{aligned}
```

For each $`0\lt\sigma\lt1/2`$ some $`C\gt0`$ independent of scale and
solutions satisfies, for every $`0\lt\varepsilon\lt1`$,

```math
\Vert u_\varepsilon-u_0\Vert_{L^2(\Omega)}\le C\varepsilon^{1/2-\sigma}.
```

```lean
def SZ16.Theorem11.Stmt : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ k : ℕ, 1 ≤ k ∧ ∀ m : ℕ, 0 < m →
    NeumannSobolevEstimate d m k ∧
    ∀ (Ω : Domain d) (ell : ℝ) (A : Coeff d m)
      (g0 : BoundaryInput d (Fin m)) (g : BoundaryInput d (NeumannIndex d m)),
      Elliptic ell A → SmoothCoefficients A → SmoothDatum g0 → SmoothDatum g →
      HasCenteringInputs Ω g0 ∧
      ∃ χ χstar H gbar, HasCells A χ χstar H ∧ NeumannData Ω A H χstar g gbar ∧
        NeumannProblems Ω A H g (centeredOscillatingLoad Ω g0)
          (centeredAverageLoad Ω g0) gbar (Ioo 0 1) ∧
        NeumannRate Ω A H g (centeredOscillatingLoad Ω g0)
          (centeredAverageLoad Ω g0) gbar (1 / 2)
```

The constant test in the Neumann equation requires the total boundary
flux to have integral zero. The tangential fields $`T_{ij}`$ are
surface-divergence free, so the zero-order datum must integrate to zero.
The printed (1.1) need not meet this requirement, and subtracting its
mean and the mean of its fast average gives the centered problems.
The effective array uses the corrected matrix order of (6.9). The
regularity estimate allows domain dependence, and strict convexity
has the curvature meaning above. In particular $`q=1`$ is included.

## 5. SZ16 — compatible original Neumann loads

[`SZ16.Theorem11Compatible.Stmt`](../BoundaryLayers/Statements/Main/SZ16.lean)
(SZ16, Theorem 1.1, solution and rate clauses).

For every $`d\ge3,m\ge1`$ and admissible domain, real ellipticity parameter,
coefficient, vector input $`g_0`$ and array $`g`$, assume

```math
\begin{aligned}
\int_{\partial\Omega}g_0(x,x/\varepsilon)\,d\sigma(x)&=0
&& (0\lt\varepsilon\lt1),\\
\int_{\partial\Omega}\langle g_0\rangle(x)\,d\sigma(x)&=0 .
\end{aligned}
```

The assumption includes integrability of these loads. There exist cells
and a bounded effective array with the Neumann data formula above.
The normalized Neumann problems have unique solutions, in their
respective classes, for the original loads
$`h_\varepsilon=g_0(x,x/\varepsilon)`$ and $`h_0=\langle g_0\rangle`$, at
$`0\lt\varepsilon\lt1`$. For each $`0\lt\sigma\lt1/2`$ a constant
$`C\gt0`$ uniform in scales and solutions satisfies

```math
\Vert u_\varepsilon-u_0\Vert_{L^2(\Omega)}\le C\varepsilon^{1/2-\sigma}
\quad (0\lt\varepsilon\lt1).
```

```lean
def SZ16.Theorem11Compatible.Stmt : Prop :=
  ∀ (d m : ℕ), 3 ≤ d → 0 < m →
  ∀ (Ω : Domain d) (ell : ℝ) (A : Coeff d m)
    (g0 : BoundaryInput d (Fin m)) (g : BoundaryInput d (NeumannIndex d m)),
    Elliptic ell A → SmoothCoefficients A → SmoothDatum g0 → SmoothDatum g →
    CompatibleOscillatingFlux Ω g0 →
    ∃ χ χstar H gbar, HasCells A χ χstar H ∧ NeumannData Ω A H χstar g gbar ∧
      NeumannProblems Ω A H g (diagonalDatum g0) (averageFlux g0) gbar (Ioo 0 1) ∧
      NeumannRate Ω A H g (diagonalDatum g0) (averageFlux g0) gbar (1 / 2)
```

The compatibility hypothesis makes the original problems solvable. The
rate constant is chosen after the input, domain, coefficient, ellipticity
parameter, effective objects and loss.
Their zero-order fluxes agree with the centered loads in the preceding
theorem. The matrix-order and curvature conventions apply. The
separate uniform $`W^{1,q}`$ estimate occurs in `SZ16.Theorem11.Stmt`.

## 6. Combined Neumann rate, including the plane

[`Combined.NeumannRate.Stmt`](../BoundaryLayers/Statements/Main/Combined.lean).

For every $`d\ge2,m\ge1`$, domain, real ellipticity parameter, admissible
coefficient and smooth periodic inputs $`g_0,g`$, the mean-subtraction
inputs in theorem 4 exist. There exist cells, effective Neumann array and
unique normalized solutions for the centered loads of theorem 4 at
$`0\lt\varepsilon\lt1`$.

For each $`0\lt\sigma\lt b(d)`$ there exists $`C\gt0`$ independent of the
scale and the solutions, with

```math
\Vert u_\varepsilon-u_0\Vert_{L^2(\Omega)}
\le C\varepsilon^{b(d)-\sigma}
\quad (0\lt\varepsilon\lt1),\qquad
b(d)=\begin{cases}1/4&d=2,\\1/2&d\ge3.\end{cases}
```

```lean
def Combined.NeumannRate.Stmt : Prop :=
  ∀ (d m : ℕ), 2 ≤ d → 0 < m →
  ∀ (Ω : Domain d) (ell : ℝ) (A : Coeff d m)
    (g0 : BoundaryInput d (Fin m)) (g : BoundaryInput d (NeumannIndex d m)),
    Elliptic ell A → SmoothCoefficients A → SmoothDatum g0 → SmoothDatum g →
    HasCenteringInputs Ω g0 ∧
    ∃ χ χstar H gbar, HasCells A χ χstar H ∧ NeumannData Ω A H χstar g gbar ∧
      NeumannProblems Ω A H g (centeredOscillatingLoad Ω g0)
        (centeredAverageLoad Ω g0) gbar (Ioo 0 1) ∧
      NeumannRate Ω A H g (centeredOscillatingLoad Ω g0)
        (centeredAverageLoad Ω g0) gbar (lowDimensionalBase d)
```

SZ16, Theorem 1.1, covers $`d\ge3`$. The planar rate is additional
([PROOF §6.4](proof.md)). It links the planar data of SZ17, Theorem 1.2,
to the homogenized Neumann problem. The mean subtraction, domain and
effective array conventions are the same as in theorem 4. The rate constant
is chosen after all the domain, coefficient, input and effective data and
the loss.

## 7. SZ16 — higher-order Neumann expansion

[`SZ16.Theorem91.Stmt`](../BoundaryLayers/Statements/Main/SZ16.lean)
(SZ16, Theorem 9.1).

For every $`d\ge3,m\ge1`$, domain, real ellipticity parameter and admissible
coefficient, there exist cells $`\chi,\chi^*,H`$, smooth periodic zero-mean
skew flux potentials $`\Phi`$ and second correctors $`\psi`$ as in
SZ16, (9.5)–(9.7). In the notation $`B_{ik}e_\beta= \sum_j A_{ij}\partial_j(y_k e_\beta+\chi_k^\beta)-H_{ik}e_\beta`$,

```math
B_{ik}=\sum_l\partial_l\Phi_{lik},\qquad
\Phi_{lik}=-\Phi_{ilk},\qquad
L_1\psi_{kl}=B_{kl}+\sum_i\partial_i(A_{il}\chi_k).
```

Here the correctors and potentials are written as matrices of columns.
The coefficient integrands are integrable, and

```math
c_{kil}=\int_{\mathbb T^d}
\left(\Phi_{kil}-A_{il}\chi_k-\sum_j A_{ij}\partial_j\psi_{kl}\right)\,dy.
```

There exist two real-valued rate functions $`C,K`$, chosen together with
these objects **before** the source and boundary input, with
$`C(\sigma)\gt0`$ for $`0\lt\sigma\lt1/2`$ and $`K(q)\gt0`$ for
$`1\lt q\lt d-1`$.

For every vector field $`F`$ smooth near the closure and $`g`$ smooth near
the boundary, assume integrability and compatibility

```math
\int_\Omega F+\int_{\partial\Omega}g=0.
```

For every $`0\lt\varepsilon\lt1`$ there is a unique classical solution
$`u_\varepsilon`$ on the closure, smooth near it, of

```math
L_\varepsilon u_\varepsilon=F,\qquad
\partial_{\nu_\varepsilon}u_\varepsilon=g,\qquad
\int_\Omega u_\varepsilon=0.
```

There exists a unique classical leading solution $`u_0`$ on the closure
for the same problem with $`L_0,\partial_{\nu_0}`$ and zero volume mean.
There also exist an integrable conormal $`g^*`$ and a normalized
variational $`H^1`$ boundary-layer solution $`v^{\mathrm{bl}}`$, unique
volume-almost everywhere, satisfying

```math
\begin{aligned}
L_0v^{\mathrm{bl}}&=-\sum_{k,i,l}c_{kil}\partial_k\partial_i\partial_l u_0,\\
\partial_{\nu_0}v^{\mathrm{bl}}&=g^*,\\
\int_\Omega v^{\mathrm{bl}}&=0.
\end{aligned}
```

The volume source of this weak problem belongs to $`L^2`$.
For every $`1\lt q\lt d-1`$,

```math
\Vert g^*\Vert_{L^q(\partial\Omega)}\le K(q)\Vert u_0\Vert_{W^{2,\infty}(\Omega)}.
```

The leading solution has essentially bounded derivatives through order
three. For every $`0\lt\sigma\lt1/2`$, $`0\lt\varepsilon\lt1`$ and every
microscopic solution as above,

```math
\left\Vert u_\varepsilon-u_0
-\varepsilon\sum_k\chi_k(x/\varepsilon)\partial_k u_0
-\varepsilon v^{\mathrm{bl}}\right\Vert_{L^2(\Omega)}
\le C(\sigma)\varepsilon^{3/2-\sigma}\Vert u_0\Vert_{W^{3,\infty}(\Omega)}.
```

The $`W^{r,\infty}`$ norm here is the sum of the essential suprema of
Fréchet derivatives from order zero through $`r`$.

```lean
def SZ16.Theorem91.Stmt : Prop :=
  ∀ (d m : ℕ), 3 ≤ d → 0 < m → ∀ (Ω : Domain d) (ell : ℝ) (A : Coeff d m),
    Elliptic ell A → SmoothCoefficients A →
    ∃ χ χstar H Φ ψ, ∃ C K : ℝ → ℝ,
      HasCells A χ χstar H ∧ HasFluxPotential A H χ Φ ∧ HasSecondCorrectors A H χ ψ ∧
      (∀ k i l α β, Integrable (thirdOrderIntegrand A χ Φ ψ k i l α β) (torus d)) ∧
      (∀ σ ∈ Ioo (0 : ℝ) (1 / 2), 0 < C σ) ∧
      (∀ q ∈ Ioo (1 : ℝ) ((d : ℝ) - 1), 0 < K q) ∧
      ∀ F g : Field d m,
        SmoothNear (closure Ω.interior) F → SmoothNear (boundary Ω) g →
        NeumannCompatibility Ω F g →
        (∀ ε ∈ Ioo (0 : ℝ) 1, ∃ u, ClassicalNeumann Ω (oscillating A ε) F g u ∧
          ∀ v, ClassicalNeumann Ω (oscillating A ε) F g v → EqOn v u (closure Ω.interior)) ∧
        ∃ u₀ gstar vbl, ClassicalNeumann Ω (fun _ => H) F g u₀ ∧
          (∀ v, ClassicalNeumann Ω (fun _ => H) F g v → EqOn v u₀ (closure Ω.interior)) ∧
          (∀ q ∈ Ioo (1 : ℝ) ((d : ℝ) - 1),
            LpBound q (surface Ω) gstar (K q * smoothWInfty Ω 2 u₀)) ∧
          Integrable gstar (surface Ω) ∧
          WeakNeumann Ω H (higherSource (thirdOrderCoefficient A χ Φ ψ) u₀)
            (fluxPairing Ω gstar) vbl ∧
          (∀ v, WeakNeumann Ω H (higherSource (thirdOrderCoefficient A χ Φ ψ) u₀)
            (fluxPairing Ω gstar) v → v =ᵐ[bulk Ω] vbl) ∧
          HigherRate Ω A χ C F g u₀ vbl
```

The theorem states existence of the conormal $`g^*`$ with the displayed
bounds and the weak solution, as in (9.3)–(9.4). The cell formula in
(9.10) is included explicitly. The compatibility condition and the zero
volume mean of the leading solution and layer are expressed in the
statement. The geometry and domain dependence are explicit, and the
constants are uniform over the smooth compatible pair $`F,g`$.

## 8. SZ17 — all finite Sobolev exponents, Dirichlet data

[`SZ17.Theorem11.Stmt`](../BoundaryLayers/Statements/Main/SZ17.lean)
(SZ17, Theorem 1.1).

For every $`d\ge2`$ and real $`p\gt1`$ there is an integer $`k\gt1`$ depending
only on $`d,p`$, such that for every $`m\ge1`$, domain and real $`\ell,M`$,
there is $`C\gt0`$ with the following property. For every admissible
coefficient with `CoefficientBound k M A`, smooth periodic input $`f`$,
and witnesses for `HasCells` and `DirichletData`,

```math
\Vert\bar f\Vert_{W^{1,p}(\partial\Omega)}\le C R_f .
```

Separately, for every $`d\ge2,m\ge1`$, domain, real ellipticity parameter
and admissible coefficient and input $`f`$, there exist cells, a bounded
effective Dirichlet datum $`\bar f`$ and unique Dirichlet solutions in the classes
above for every $`0\lt\varepsilon\le1`$. The same datum satisfies, for
every real $`p\gt1`$, a finite $`W^{1,p}`$ bound (some real $`B`$, with
membership included).

```lean
def SZ17.Theorem11.Stmt : Prop :=
  (∀ (d : ℕ) (p : ℝ), 2 ≤ d → 1 < p → ∃ k : ℕ, 1 < k ∧
    ∀ m : ℕ, 0 < m → SZ17SobolevEstimate (Fin m) d m (DirichletData) p k) ∧
  ∀ (d m : ℕ), 2 ≤ d → 0 < m →
  ∀ (Ω : Domain d) (ell : ℝ) (A : Coeff d m) (f : BoundaryInput d (Fin m)),
    Elliptic ell A → SmoothCoefficients A → SmoothDatum f →
    ∃ χ χstar H fbar, HasCells A χ χstar H ∧ DirichletData Ω A H χstar f fbar ∧
      DirichletProblems Ω A H f fbar ∧
      ∀ p : ℝ, 1 < p → ∃ B, BoundaryWOneBound Ω p fbar B
```

The quantitative estimate may depend on the domain. This dependence is
necessary already for constant scalar Dirichlet data: on balls of radius
$`R`$ the boundary $`L^p`$ norm of the constant $`1`$ grows as $`R^{(d-1)/p}`$,
while its slow $`C^1`$ norm is $`1`$. The matrix formula uses the primal
normal inverse in place of the adjoint inverse in (2.13). The geometry
and existence and uniqueness clauses are explicit.

## 9. SZ17 — all finite Sobolev exponents, Neumann data

[`SZ17.Theorem12.Stmt`](../BoundaryLayers/Statements/Main/SZ17.lean)
(SZ17, Theorem 1.2).

For every $`d\ge2`$ and real $`p\gt1`$ there exists an integer $`k\gt1`$
depending only on $`d,p`$. For every $`m\ge1`$, domain and real $`\ell,M`$
there exists $`C\gt0`$ such that for every admissible coefficient with
`CoefficientBound k M A`, smooth periodic array $`g`$, and witnesses for
`HasCells` and `NeumannData`,

```math
\Vert\bar g\Vert_{W^{1,p}(\partial\Omega)}\le C R_g .
```

Separately, for every $`d\ge2,m\ge1`$, domain, real ellipticity parameter
and admissible coefficient and array $`g`$, there exist cells, a bounded
effective Neumann array and normalized unique Neumann solutions in the
classes above for every $`0\lt\varepsilon\le1`$, with $`h_\varepsilon=h_0=0`$.
The same array satisfies a finite $`W^{1,p}`$ bound (some real $`B`$)
for each real $`p\gt1`$.

```lean
def SZ17.Theorem12.Stmt : Prop :=
  (∀ (d : ℕ) (p : ℝ), 2 ≤ d → 1 < p → ∃ k : ℕ, 1 < k ∧
    ∀ m : ℕ, 0 < m →
      SZ17SobolevEstimate (NeumannIndex d m) d m NeumannData p k) ∧
  ∀ (d m : ℕ), 2 ≤ d → 0 < m →
  ∀ (Ω : Domain d) (ell : ℝ) (A : Coeff d m) (g : BoundaryInput d (NeumannIndex d m)),
    Elliptic ell A → SmoothCoefficients A → SmoothDatum g →
    ∃ χ χstar H gbar, HasCells A χ χstar H ∧ NeumannData Ω A H χstar g gbar ∧
      NeumannProblems Ω A H g 0 0 gbar (Ioc 0 1) ∧
      ∀ p : ℝ, 1 < p → ∃ B, BoundaryWOneBound Ω p gbar B
```

The constant may depend on the domain and the matrix order in (3.6)
is corrected. The tangential field in SZ17, (1.6), is read as
$`n_i e_j-n_j e_i`$, as used in Section 3. The existence and uniqueness
clauses include the plane. The planar convergence estimate is given
separately by `Combined.NeumannRate` on $`0\lt\varepsilon\lt1`$.

## 10. SZ17 — Hölder representative, Dirichlet data

[`SZ17.HolderDirichlet.Stmt`](../BoundaryLayers/Statements/Main/SZ17.lean)
(consequence following SZ17, Theorem 1.2).

For every $`d\ge2,m\ge1`$, domain, real ellipticity parameter and
admissible coefficient and Dirichlet input $`f`$, there exist cells and
bounded effective Dirichlet datum $`\bar f`$. There exists one representative
$`v=\bar f`$ surface-almost everywhere, such that for every real
$`0\lt\alpha\lt1`$ there exists $`C\gt0`$ with

```math
\Vert v(x)-v(y)\Vert\le C\mathrm{dist}(x,y)^\alpha
\quad(x,y\in\partial\Omega).
```

```lean
def SZ17.HolderDirichlet.Stmt : Prop :=
  ∀ (d m : ℕ), 2 ≤ d → 0 < m →
  ∀ (Ω : Domain d) (ell : ℝ) (A : Coeff d m) (f : BoundaryInput d (Fin m)),
    Elliptic ell A → SmoothCoefficients A → SmoothDatum f →
    ∃ χ χstar H fbar, HasCells A χ χstar H ∧ DirichletData Ω A H χstar f fbar ∧
      HolderRepresentative Ω fbar
```

This makes explicit that one representative works for all Hölder
orders. The corrected Dirichlet data formula and curvature convention
are those of theorem 8. The bound is on the representative on the
boundary.

## 11. SZ17 — Hölder representative, Neumann data

[`SZ17.HolderNeumann.Stmt`](../BoundaryLayers/Statements/Main/SZ17.lean)
(consequence following SZ17, Theorem 1.2).

For every $`d\ge2,m\ge1`$, domain, real ellipticity parameter and
admissible coefficient and Neumann array $`g`$, there exist cells and
bounded effective Neumann array $`\bar g`$. There is one representative
$`v=\bar g`$ surface-almost everywhere, such that for every real
$`0\lt\alpha\lt1`$ some $`C\gt0`$ satisfies

```math
\Vert v(x)-v(y)\Vert\le C\mathrm{dist}(x,y)^\alpha
\quad(x,y\in\partial\Omega).
```

```lean
def SZ17.HolderNeumann.Stmt : Prop :=
  ∀ (d m : ℕ), 2 ≤ d → 0 < m →
  ∀ (Ω : Domain d) (ell : ℝ) (A : Coeff d m) (g : BoundaryInput d (NeumannIndex d m)),
    Elliptic ell A → SmoothCoefficients A → SmoothDatum g →
    ∃ χ χstar H gbar, HasCells A χ χstar H ∧ NeumannData Ω A H χstar g gbar ∧
      HolderRepresentative Ω gbar
```

The representative is common to all Hölder orders and agrees
surface-almost everywhere with the effective array. The corrected
Neumann data formula and curvature convention are those of theorem 9.

The Lean proofs of the data regularity in AKMP and SZ16 use the sharper
regularity estimate of SZ17. The rate proofs use boundary duality estimates
(see [proof.md](proof.md)).

## 12–13. The endpoint — Lipschitz regularity of the Dirichlet and Neumann data

[`Lipschitz.Dirichlet.Stmt`](../BoundaryLayers/Statements/Main/Lipschitz.lean)
and [`Lipschitz.Neumann.Stmt`](../BoundaryLayers/Statements/Main/Lipschitz.lean).
They are Theorem 1 of [the note](../../paper/homogenized-boundary-data.pdf).

The domain, measure, ellipticity, smoothness and cell conventions above
apply in every dimension $`d\ge2`$ and for systems of every size $`m\ge1`$.
No symmetry assumption is made. The inputs have the types
`BoundaryInput d (Fin m)` and `BoundaryInput d (NeumannIndex d m)`,
respectively. These are smooth maps of the slow and fast variables,
periodic in the fast variable (`SmoothDatum`). The data predicates
`DirichletData` and `NeumannData` are the literal phase-average formulas
and include the conditions on layer existence and integrability described
above. The Neumann result concerns the array inside the tangential
derivative.

For each $`d\ge2`$ there is a natural number $`k`$ depending only on $`d`$.
For every $`m\ge1`$, domain $`\Omega`$ and real parameters $`\ell,M`$ there
exists $`C\gt0`$. This constant works for all $`A,g,\chi,\chi^*,H,\bar g`$
satisfying the hypotheses below. The coefficient must satisfy
`Elliptic ell A`, `SmoothCoefficients A` and `CoefficientBound k M A`.
The cell witnesses must satisfy `HasCells A χ χstar H`, and the datum
must satisfy the corresponding data predicate. The order $`k`$ and the
constant $`C`$ may differ between the two theorems. No lower bound on $`k`$
is specified.

Write $`R_g`$ for `rmsC1 Ω g` as in the preceding norm conventions.
The conclusion includes `HasBoundaryC1Sizes Ω g` (the boundary is
nonempty and both slow-variable suprema are finite on each fast cell
slice) and integrability of (`c1Size Ω g y`) squared against `torus d`.
The latter is volume restricted to the half-open unit cell.
The derivative in the slow norm is tangential, using `project`, and
the norm includes the value and derivative suprema.

There exists one map $`v`$ equal to $`\bar g`$ surface-almost everywhere.
For every $`x,y\in\partial\Omega`$ it satisfies

```math
\Vert v(x)\Vert\le CR_g,\qquad
\Vert v(x)-v(y)\Vert\le CR_g\,\mathrm{dist}(x,y).
```

The measure `surface Ω` is the restricted Euclidean-normalized
Hausdorff measure of dimension $`d-1`$. The distance and vector norms
are Euclidean. The same representative has both bounds with the same
constant. It is not required to agree with the given datum at each
boundary point, or to be Lipschitz off the boundary. Neither existence
of the cell objects and data nor solvability of the original boundary
problems is asserted anew here. Those clauses are in the earlier
theorems. The estimates do not assert differentiability at every boundary point.
For Neumann data they give a bound on the array and its Lipschitz constant,
with no separate pointwise estimate for its tangential divergence.

The new definitions in
[`Defs/Main/Lipschitz.lean`](../BoundaryLayers/Defs/Main/Lipschitz.lean)
are as follows.

```lean
def BoundaryLipschitzBound {d : ℕ} {ι : Type*} [Fintype ι] (Ω : Domain d)
    (u : Point d → Vec ι) (B : ℝ) : Prop :=
  ∃ v : Point d → Vec ι, v =ᵐ[surface Ω] u ∧
    (∀ x ∈ boundary Ω, ‖v x‖ ≤ B) ∧
    ∀ x ∈ boundary Ω, ∀ y ∈ boundary Ω, ‖v x - v y‖ ≤ B * dist x y
```

```lean
def LipschitzEstimate (ι : Type*) [Fintype ι] (d m : ℕ)
    (IsData : Domain d → Coeff d m → Tensor d m → Corrector d m →
      BoundaryInput d ι → (Point d → Vec ι) → Prop) (k : ℕ) : Prop :=
  ∀ (Ω : Domain d) (ell M : ℝ), ∃ C > 0,
    ∀ (A : Coeff d m) (g : BoundaryInput d ι) χ χstar H gbar,
      Elliptic ell A → SmoothCoefficients A → CoefficientBound k M A → SmoothDatum g →
      HasCells A χ χstar H → IsData Ω A H χstar g gbar →
      HasBoundaryC1Sizes Ω g ∧ Integrable (fun y => (c1Size Ω g y) ^ 2) (torus d) ∧
        BoundaryLipschitzBound Ω gbar (C * rmsC1 Ω g)
```

```lean
def Lipschitz.Dirichlet.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ k : ℕ, ∀ m : ℕ, 0 < m →
    LipschitzEstimate (Fin m) d m DirichletData k
```

```lean
def Lipschitz.Neumann.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ k : ℕ, ∀ m : ℕ, 0 < m →
    LipschitzEstimate (NeumannIndex d m) d m NeumannData k
```

## 14. The endpoint — an example on the unit ball

[`Lipschitz.Sharp.Stmt`](../BoundaryLayers/Statements/Main/Lipschitz.lean).
This is the scalar example in the note. For every $`d\ge2`$ the statement
first asserts existence of a `Domain d` whose interior is the open unit
ball $`B(0,1)`$. For every such domain, take the coefficient tensor

```math
A_{ij}(y)=\left(1+\frac{\cos(2\pi y_1)}{50}\right)\delta_{ij}.
```

The Dirichlet input is $`g_D(x,y)=\sin(2\pi y_1)`$.
The Neumann input array has sole nonzero entry
$`(g_N)_{12}(x,y)=\sin(2\pi y_1)`$. The indices $`1,2`$ here are the
spatial indices, with one system component. The Lean indices start at
zero. Both inputs are independent of the slow position $`x`$.
The definitions are

```lean
def kinkCoefficient (d : ℕ) (hd : 2 ≤ d) : Coeff d 1 := fun y i j =>
  if i = j then (1 + Real.cos (2 * Real.pi * y ⟨0, by omega⟩) / 50) • 1 else 0
```

```lean
def kinkDirichlet (d : ℕ) (hd : 2 ≤ d) : BoundaryInput d (Fin 1) := fun z =>
  vec fun _ => Real.sin (2 * Real.pi * z.2 ⟨0, by omega⟩)
```

```lean
def kinkNeumann (d : ℕ) (hd : 2 ≤ d) : BoundaryInput d (NeumannIndex d 1) := fun z =>
  vec fun a => if a.1 = ⟨0, by omega⟩ ∧ a.2.1 = ⟨1, by omega⟩ then
    Real.sin (2 * Real.pi * z.2 ⟨0, by omega⟩) else 0
```

The statement includes existence of a positive ellipticity parameter
for this coefficient, smooth periodic coefficients and smooth inputs.
There exist a common pair of correctors and effective tensor, and
two effective data $`\bar g_D,\bar g_N`$ satisfying `HasCells`,
`DirichletData` and `NeumannData` as above.

At $`e_1`$ (the first Euclidean coordinate vector, `basis ⟨0, by omega⟩`),
every map equal to $`\bar g_D`$ surface-almost everywhere fails to be
Fréchet differentiable within the boundary. The same holds for
$`\bar g_N`$, as a vector-valued array. This is differentiation relative
to the boundary as a subset of the ambient Euclidean space.
The statement excludes even changing the representative on a
surface-null set to obtain a derivative there.

```lean
def NoDerivativeAt {d : ℕ} {ι : Type*} [Fintype ι] (Ω : Domain d)
    (u : Point d → Vec ι) (p : Point d) : Prop :=
  ∀ v : Point d → Vec ι, v =ᵐ[surface Ω] u → ¬ DifferentiableWithinAt ℝ v (boundary Ω) p
```

```lean
def Lipschitz.Sharp.Stmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d), (∃ Ω : Domain d, Ω.interior = Metric.ball 0 1) ∧
  ∀ Ω : Domain d, Ω.interior = Metric.ball 0 1 →
    (∃ ell, Elliptic ell (kinkCoefficient d hd)) ∧ SmoothCoefficients (kinkCoefficient d hd) ∧
    SmoothDatum (kinkDirichlet d hd) ∧ SmoothDatum (kinkNeumann d hd) ∧
    ∃ χ χstar H gD gN, HasCells (kinkCoefficient d hd) χ χstar H ∧
      DirichletData Ω (kinkCoefficient d hd) H χstar (kinkDirichlet d hd) gD ∧
      NeumannData Ω (kinkCoefficient d hd) H χstar (kinkNeumann d hd) gN ∧
      NoDerivativeAt Ω gD (basis ⟨0, by omega⟩) ∧ NoDerivativeAt Ω gN (basis ⟨0, by omega⟩)
```

The example has smooth coefficients and inputs, and the preceding
Lipschitz estimates apply to its data. Sharpness is failure of
differentiability at the specified point. The theorem does not describe
the full set of points of nondifferentiability or the shape of the
singularity.

## The expansion: glossary

The statements of the expansion have their own class of domains and their own conventions. We write $`q=\varepsilon^{1/4}`$, $`\delta(x)=\mathrm{dist}(x,\partial\Omega)`$ and $`\Sigma=\partial\Omega`$.

| Paper notion | Lean name | Meaning |
| --- | --- | --- |
| Smooth bounded domain | [`SmoothDomain`, `boundary`, `dist`](../BoundaryLayers/Defs/Expansion/Domain.lean) | Nonempty bounded open set with a smooth defining function and outward unit normal. No convexity, no connectedness. |
| Normal coordinates and cutoffs | [`Collar`, `region`](../BoundaryLayers/Defs/Expansion/Domain.lean) | Radius $`r_0`$, foot point $`\pi`$, signed depth, and the cutoffs $`\eta,\zeta,\kappa`$. `region` is the neighborhood of $`\Sigma`$ of radius $`r_0`$. |
| Pieces of the boundary | [`Patches`, `support`](../BoundaryLayers/Defs/Expansion/Patches.lean) | Finitely many pieces, each with its order `birth`, weight $`\phi_\alpha`$, unit vector $`\nu_\alpha`$ (`ref`) and depth $`T_\alpha`$ (`scale`). |
| Admissible family | [`Admissible`, `AdmissibleTo`, `Extends`](../BoundaryLayers/Defs/Expansion/Patches.lean) | The conditions of Definition 2.1; the same with derivative bounds only up to order $`k`$; restriction of a family to lower orders. |
| Data, solution | [`TwoScale`](../BoundaryLayers/Defs/Expansion/Recursion.lean), [`Solves`, `DataBound`, `BoundaryDataBound`](../BoundaryLayers/Defs/Expansion/Data.lean) | Functions $`f(x,y)`$, the classical solution of the oscillating problem, and $`C^k`$ bounds for the data. |
| One layer problem | [`LayerStep`, `frozenD`, `defect`](../BoundaryLayers/Defs/Expansion/LayerStep.lean) | The half-space problem with the vector $`\nu`$, and the operators $`D`$ and $`R`$. |
| Recursion and terms | [`Fields`, `IsExpansion`, `term`, `approximation`](../BoundaryLayers/Defs/Expansion/Recursion.lean) | All functions $`W,Z,Q,b,K,c,P,F,v`$ of the recursion, the terms $`V_j`$ and the sum $`w_J`$. |
| Norm factor, oscillation, examples | [`loss`, `Oscillates`, `identityCoeff`, `FlatPiece`](../BoundaryLayers/Defs/Expansion/Data.lean) | The factor $`\ell_r`$, a datum which oscillates along the boundary, the Laplacian, a boundary with constant normal near a point. |
| Bounds used in the proof | [`JetBound`, `FrozenPiece`, `LayerBound`, `StepBounds`](../BoundaryLayers/Defs/Expansion/Estimates.lean), [`IsLength`, `InteriorBounds`, `PieceBounds`, `FluxIdentities`](../BoundaryLayers/Defs/Expansion/Stages.lean) | Scaled derivative bounds and the hypotheses of the induction. They occur in the lemmas, not in the main theorems. |

## Conventions of theorems 15 to 27

Theorems 15 to 27 are those of the expansion paper [Boundary layers to all orders in periodic homogenization](../../paper/boundary-layers-to-all-orders.pdf). The numbers of results below are those of this paper. Their statements are in [Statements/Main/Expansion.lean](../BoundaryLayers/Statements/Main/Expansion.lean). The conventions of this section apply to them, and not the conventions of theorems 1 to 14.

**Domain.** A `SmoothDomain d` is a nonempty bounded open set $`\Omega=\{\rho\lt0\}`$, with $`\rho`$ smooth on $`\mathbb R^d`$, such that at every point of $`\Sigma`$ one has $`\rho=0`$, $`\Vert n\Vert=1`$, and the derivative of $`\rho`$ is a positive multiple of $`v\mapsto n\cdot v`$. It need not be convex or connected, and its boundary may contain flat pieces.

**Normal coordinates.** A `Collar Ω` consists of a radius $`r_0\gt0`$, smooth functions `foot` and `depth` on the set of points at distance less than $`2r_0`$ from $`\Sigma`$, with $`x=\pi(x)-s(x)\,n(\pi(x))`$, $`\pi(x)\in\Sigma`$, $`\vert s(x)\vert\lt2r_0`$, inverse to $`(p,s)\mapsto p-s\,n(p)`$, and with $`x\in\Omega`$ exactly if $`s(x)\gt0`$. It also contains the smooth cutoffs: $`\zeta(s)=1`$ for $`\vert s\vert\le r_0/4`$ and $`0`$ for $`\vert s\vert\ge r_0/2`$; $`\kappa(s)=1`$ for $`\vert s\vert\le5r_0/8`$ and $`0`$ for $`\vert s\vert\ge7r_0/8`$; $`\eta(t)=1`$ for $`t\le1`$ and $`0`$ for $`t\ge2`$. No upper bound on $`r_0`$ is imposed. The statements hold for every `Collar`, and theorem 16 says that there is one.

**Coefficients and data.** The coefficients satisfy `Elliptic ell A` (lower bound $`\ell`$ and upper bound $`\ell^{-1}`$ for the quadratic form, no symmetry) and `SmoothCoefficients A`. The data $`f,g`$ are smooth on $`\mathbb R^d\times\mathbb R^d`$ and periodic in the second variable. Only the values of $`g`$ with $`x\in\Sigma`$ are used. `DataBound Ω k N f` bounds all derivatives of $`f`$ in $`(x,y)`$ up to order $`k`$ by $`N`$ for $`x\in\overline\Omega`$. `BoundaryDataBound col k N g` bounds those of $`(x,y)\mapsto g(\pi(x),y)`$ for $`x`$ in `col.region`. A solution is smooth near $`\overline\Omega`$, solves the equation in $`\Omega`$ and takes the boundary values:

```lean
structure Solves (Ω : SmoothDomain d) (A : Coeff d m) (f g : TwoScale d m) (ε : ℝ) (u : Field d m) :
    Prop where
  smooth : SmoothNear (closure Ω.interior) u
  equation : ∀ x ∈ Ω.interior,
    -∑ i, derivCoord i (fun x => act (A (ε⁻¹ • x)) (fun k => derivCoord k u x) i) x = f (x, ε⁻¹ • x)
  trace : ∀ p ∈ Ω.boundary, u p = g (p, ε⁻¹ • p)
```

**Pieces of the boundary.** The choice of the pieces is an argument of the recursion. For each order $`l\le J`$ the weights with `birth` equal to $`l`$ form a partition of unity on $`\Sigma`$.

```lean
structure Admissible {Ω : SmoothDomain d} (col : Collar Ω) (q : ℝ) (J : ℕ)
    (H : ℝ) (Hs : ℕ → ℝ) (σ : ℕ) (P : Patches d) : Prop where
  birth_le : ∀ α, P.birth α ≤ J
  partition : ∀ l ≤ J, ∀ p ∈ Ω.boundary, ∑ α with P.birth α = l, P.weight α p = 1
  overlap : ∀ l ≤ J, ∀ p,
    (Set.ncard {α | P.birth α = l ∧ p ∈ P.support Ω α} : ℝ) ≤ H
  ref_unit : ∀ α, ‖P.ref α‖ = 1
  scale_mem : ∀ α, 1 ≤ P.scale α ∧ P.scale α ≤ q⁻¹
  ref_close : ∀ α, ∀ p ∈ P.support Ω α, ‖Ω.normal p - P.ref α‖ ≤ H * q / P.scale α
  weight_smooth : ∀ α, ContDiffOn ℝ ∞ (P.weight α ∘ col.foot) col.region
  weight_bound : ∀ α (i : ℕ), ∀ p ∈ col.region,
    (q ^ 3 * P.scale α) ^ i * ‖iteratedFDeriv ℝ i (P.weight α ∘ col.foot) p‖ ≤ Hs i
  gap : ∀ α (k : Fin d → ℤ), project (P.ref α) (lattice k) ≠ 0 →
    (H * P.scale α * ‖lattice k‖ ^ σ)⁻¹ ≤ ‖project (P.ref α) (lattice k)‖
  later_shorter : ∀ α β, P.birth α < P.birth β →
    (∃ p ∈ P.support Ω α, ∃ p' ∈ P.support Ω β, Dist.dist p p' ≤ q ^ 2) →
    P.scale β ≤ H * P.scale α
```

```lean
def Extends (J : ℕ) (P P' : Patches d) : Prop :=
  ∃ e : Fin P.card ↪ Fin P'.card, (∀ α, P'.birth (e α) = P.birth α ∧ P'.weight (e α) = P.weight α ∧
    P'.ref (e α) = P.ref α ∧ P'.scale (e α) = P.scale α) ∧ ∀ β, P'.birth β ≤ J → β ∈ Set.range e

def AdmissibleTo {Ω : SmoothDomain d} (col : Collar Ω) (q : ℝ) (J k : ℕ) (H : ℝ) (Hs : ℕ → ℝ) (σ : ℕ)
    (P : Patches d) : Prop :=
  ∃ Hs' : ℕ → ℝ, (∀ i ≤ k, Hs' i ≤ Hs i) ∧ Admissible col q J H Hs' σ P
```

In words: at most $`H`$ supports of one order contain a given point; $`1\le T_\alpha\le q^{-1}`$; $`\Vert n-\nu_\alpha\Vert\le Hq/T_\alpha`$ on the support $`S_\alpha`$; $`(q^3T_\alpha)^i\Vert\nabla^i(\phi_\alpha\circ\pi)\Vert\le H_i`$ on `col.region`; $`\Vert P_{\nu_\alpha}k\Vert\ge(HT_\alpha\vert k\vert^\sigma)^{-1}`$ for $`k\in\mathbb Z^d`$ with $`P_{\nu_\alpha}k\ne0`$; and $`T_\beta\le HT_\alpha`$ if $`\beta`$ has a higher order than $`\alpha`$ and two points of $`S_\alpha`$, $`S_\beta`$ have distance at most $`q^2`$. `AdmissibleTo ... k` asks for the bounds $`H_i`$ only for $`i\le k`$.

**The recursion.** `IsExpansion col A χ f g ε J P E` says that the functions in `E` satisfy the three steps of Section 2.3 for $`j=0,\dots,J`$. Here $`\chi`$ is the cell corrector, $`D=\nabla_y-\nu_\alpha\partial_t`$ (`frozenD`), and $`R=-(n(p)-\nu_\alpha)\partial_t+\varepsilon\kappa(\varepsilon t)\,d\pi(p-\varepsilon t\,n(p))^{\mathsf T}\nabla_p`$ (`defect`). The slow variable $`p`$ of the layers runs through `col.region`, and the layers are determined by the values at $`\pi(p)`$.

1. For every piece $`\alpha`$ with `birth` $`l\le j`$, `LayerStep` gives a smooth $`W_j`$, periodic in $`y`$, with $`DW_j\in L^2`$, which solves $`D\cdot Q_j=-R\cdot Q_{j-1}`$ with $`Q_j=A(y)(DW_j+RZ_{j-1})`$ for $`t\gt0`$, with the boundary values $`\phi_\alpha(\mathbf 1_{j=0}\,g-K_j)`$ if $`j=l`$ and zero if $`j\gt l`$. The functions of order $`j-1`$ are zero if $`j=l`$. The limit $`b_j(p,\theta)`$ of $`W_j(p,\theta-t\nu_\alpha,t)`$ exists, and $`Z_j=W_j-b_j(p,y+t\nu_\alpha)`$.
2. $`K_0=0`$, and $`c_j(x,\cdot)`$ is periodic with mean zero with $`\mathrm{div}_yP_j=-\varepsilon(\mathrm{div}_xF_{j-1}+\mathbf 1_{j=1}f)`$, where $`P_j=A(\nabla_xK_j+\nabla_yc_j)`$ and $`F_{-1}=0`$.
3. $`v_j`$ solves $`-\mathrm{div}(\widehat A\nabla v_j+\overline{P_j})=\mathbf 1_{j=0}\bar f`$ in $`\Omega`$ with $`v_j(p)=\sum_{\mathrm{birth}\le j}b_{j\alpha}(p,p/\varepsilon)`$ on $`\Sigma`$. Then $`K_{j+1}=\varepsilon(c_j+\chi\nabla v_j)`$ and $`F_j=P_j+A(\nabla v_j+\nabla_y(\chi\nabla v_j))`$.

The term $`V_j`$ is `term`, the sum $`w_J`$ is `approximation`:

```math
V_j=v_j+\eta(\tfrac\delta\varepsilon)K_j+(1-\eta(\tfrac\delta\varepsilon))K_{j+1}
+\zeta(\delta)\sum_{\mathrm{birth}\le j}Z_{j\alpha}\big(\pi(x),\tfrac x\varepsilon,\tfrac\delta\varepsilon\big),
\qquad w_J=\sum_{j=0}^JV_j ,
```

where $`K_j,K_{j+1}`$ are evaluated at $`(x,x/\varepsilon)`$.

**Total functions.** Lean functions are defined everywhere, and the following values carry no information.

- `Ω.normal` away from $`\Sigma`$, `foot` and `depth` away from the neighborhood of radius $`2r_0`$, and the functions of `E` outside the sets on which `IsExpansion` constrains them. In `term` the layers are multiplied by $`\zeta(\delta)`$, which vanishes where $`\delta\ge r_0/2`$, so the foot point is used only near $`\Sigma`$.
- The derivative of a function which is not differentiable is zero, and the integral of a function which is not integrable is zero. The statements require smoothness of solutions and of the functions of the recursion, and integrability of the correctors. In theorem 22 every term agrees on $`\overline\Omega`$ with a function smooth near $`\overline\Omega`$, so the derivatives in the estimates at interior points are the true ones.
- The inverse of zero is zero. So the lower bound for $`\Vert P_\nu k\Vert`$ in `Admissible` would be empty for $`H=0`$. The structure has no clause $`H\ge1`$, but its conditions imply it: at every point of $`\Sigma`$ some weight of order $`0`$ is not zero, so the point belongs to at least one support, and `overlap` gives $`1\le H`$.
- If $`r=\infty`$ then `r.toReal` and its inverse are zero, so that $`\varepsilon^{1/r-i}=\varepsilon^{-i}`$.

## 15. The expansion to all orders

[`Expansion.AllOrders.Stmt`](../BoundaryLayers/Statements/Main/Expansion.lean)
(expansion paper, Theorem 1.1).

Let $`\Omega`$ be a smooth bounded domain in dimension $`d\ge2`$, and let $`A,f,g`$ be smooth, and periodic in the fast variable. The only assumption of ellipticity is the lower bound with a constant $`c\gt0`$. Then there are normal coordinates, the cell correctors, and for every order $`J`$ and all small $`\varepsilon`$ an admissible choice of the pieces of the boundary with rational $`\nu_\alpha`$, with $`\sigma=1`$ and with constants $`H,H_i`$ which do not depend on $`\varepsilon`$, a solution of the recursion and the solution $`u_\varepsilon`$ of the oscillating problem, with the following property. None of them depends on $`a`$. For every $`a`$ there are $`C\gt0`$ and $`\varepsilon_0\gt0`$ such that for all $`\varepsilon\in(0,\varepsilon_0)`$ the sum $`w_J`$ equals $`u_\varepsilon`$ on $`\Sigma`$, and for all $`x\in\Omega`$ and $`1\le i\le a`$,

```math
\Vert u_\varepsilon-w_J\Vert\le C\varepsilon^{(J+1)/4}\min\{1,\tfrac\delta\varepsilon\},
\qquad \Vert\nabla^i(u_\varepsilon-w_J)\Vert\le C\varepsilon^{(J+1)/4}\,\frac{\varepsilon^{1-i}}{\varepsilon+\delta} .
```

This is the whole theorem in one statement, for given coefficients and data. Theorems 16 to 23 say more: which choices are allowed, on what the constants depend, and that the functions are unique.

```lean
def Expansion.AllOrders.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (A : Coeff d m) (c : ℝ),
    2 ≤ d → SmoothCoefficients A → 0 < c → (∀ y ξ, c * gradientNormSq ξ ≤ energyForm A y ξ) →
    ∀ (f g : TwoScale d m), SmoothDatum f → SmoothDatum g →
    ∃ (col : Collar Ω) (χ : Corrector d m), IsCorrector A χ ∧
    ∀ (J : ℕ),
    ∃ (H : ℝ) (Hs : ℕ → ℝ) (P : ℝ → Patches d) (E : ∀ ε, Fields d m (P ε)) (u : ℝ → Field d m),
    ∃ ε₁ > 0,
      (∀ ε ∈ Ioo 0 ε₁, Admissible col (ε ^ (1 / 4 : ℝ)) J H Hs 1 (P ε) ∧
        (∀ α, ∃ (k : Fin d → ℤ) (r : ℝ), (P ε).ref α = r • lattice k) ∧
        IsExpansion col A χ f g ε J (P ε) (E ε) ∧ Solves Ω A f g ε (u ε)) ∧
      ∀ (a : ℕ), ∃ C > 0, ∃ ε₀ ∈ Ioc 0 ε₁, ∀ ε ∈ Ioo 0 ε₀,
        let w := approximation col ε J (P ε) (E ε)
        (∀ p ∈ Ω.boundary, w p = u ε p) ∧
        ∀ x ∈ Ω.interior,
          ‖u ε x - w x‖ ≤ C * ε ^ ((J + 1) / 4 : ℝ) * min 1 (Ω.dist x / ε) ∧
          ∀ i : ℕ, 1 ≤ i → i ≤ a → ‖iteratedFDeriv ℝ i (fun x => u ε x - w x) x‖ ≤
            C * ε ^ ((J + 1) / 4 : ℝ) * (ε ^ (1 - i : ℝ) / (ε + Ω.dist x))
```

## 16. Normal coordinates

[`Expansion.CollarExists.Stmt`](../BoundaryLayers/Statements/Main/Expansion.lean)
(expansion paper, Section 2.1).

Every `SmoothDomain d` with $`d\ge2`$ has a `Collar`: a radius, normal coordinates and cutoffs with the properties listed above. The paper fixes these once for the given domain.

```lean
def Expansion.CollarExists.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : SmoothDomain d),
    2 ≤ d →
    Nonempty (Collar Ω)
```

## 17. Cell correctors

[`Expansion.CorrectorExists.Stmt`](../BoundaryLayers/Statements/Main/Expansion.lean)
(expansion paper, Section 2.1).

For elliptic smooth periodic coefficients there is exactly one family $`\chi`$ of smooth periodic correctors with mean zero. No condition on $`d`$ is made.

```lean
def Expansion.CorrectorExists.Stmt : Prop :=
  ∀ {d m : ℕ} (ell : ℝ) (A : Coeff d m),
    Elliptic ell A → SmoothCoefficients A →
    ∃! χ : Corrector d m, IsCorrector A χ
```

## 18. The oscillating problem

[`Expansion.SolutionExists.Stmt`](../BoundaryLayers/Statements/Main/Expansion.lean)
(expansion paper, the problem (1.2)).

For every smooth domain with $`d\ge2`$, coefficients, data $`f,g`$ and every $`\varepsilon\gt0`$ there is a solution of $`-\mathrm{div}(A(x/\varepsilon)\nabla u)=f(x,x/\varepsilon)`$ in $`\Omega`$, $`u=g(x,x/\varepsilon)`$ on $`\Sigma`$, smooth near $`\overline\Omega`$. Every other such solution agrees with it on $`\overline\Omega`$.

```lean
def Expansion.SolutionExists.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (ell : ℝ) (A : Coeff d m),
    2 ≤ d → Elliptic ell A → SmoothCoefficients A →
    ∀ (f g : TwoScale d m),
    SmoothDatum f → SmoothDatum g →
    ∀ (ε : ℝ),
    0 < ε →
    ∃ u, Solves Ω A f g ε u ∧ ∀ u', Solves Ω A f g ε u' → EqOn u' u (closure Ω.interior)
```

## 19. Admissible choices of the pieces

[`Expansion.AdmissibleExists.Stmt`](../BoundaryLayers/Statements/Main/Expansion.lean)
(expansion paper, Proposition 2.2, first part).

Given $`\Omega`$, its normal coordinates and an order $`J`$, there are constants $`H`$, $`H_i`$ and $`\varepsilon_0\gt0`$, chosen before $`\varepsilon`$, such that for every $`\varepsilon\in(0,\varepsilon_0)`$ there is an admissible family up to order $`J`$ with $`\sigma=1`$ at $`q=\varepsilon^{1/4}`$. Its weights are nonnegative on $`\Sigma`$, and every $`\nu_\alpha`$ is a multiple of a vector of $`\mathbb Z^d`$. The family depends on $`\varepsilon`$, the constants do not. They do not depend on coefficients or data.

```lean
def Expansion.AdmissibleExists.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : SmoothDomain d) (col : Collar Ω),
    2 ≤ d →
    ∀ (J : ℕ),
    ∃ (H : ℝ) (Hs : ℕ → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∃ P : Patches d,
      Admissible col (ε ^ (1 / 4 : ℝ)) J H Hs 1 P ∧
      ∀ α, (∀ p ∈ Ω.boundary, 0 ≤ P.weight α p) ∧ ∃ (k : Fin d → ℤ) (r : ℝ), P.ref α = r • lattice k
```

## 20. Extension of the choice to higher orders

[`Expansion.AdmissibleExtend.Stmt`](../BoundaryLayers/Statements/Main/Expansion.lean)
(expansion paper, Proposition 2.2, second part).

Given $`\Omega`$ and its normal coordinates, there is a sequence $`C_i`$, and for all orders $`J\le B`$ and every constant $`H`$ there is a constant $`H'`$ with the following property. For every $`\varepsilon\in(0,1]`$, every sequence $`H_i`$, every $`\sigma`$ and every family which is admissible up to order $`J`$ with the constants $`H,H_i,\sigma`$, there is a family which is admissible up to order $`B`$ with the constants $`H'`$, $`\max\{H_i,C_i\}`$ and the same $`\sigma`$, and whose pieces of order at most $`J`$ are those of the given family. So $`C_i`$ depends only on $`i`$ and the domain with its normal coordinates, and $`H'`$ in addition on $`J,B,H`$.

```lean
def Expansion.AdmissibleExtend.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : SmoothDomain d) (col : Collar Ω),
    2 ≤ d →
    ∃ Cs : ℕ → ℝ, ∀ (J B : ℕ), J ≤ B → ∀ H : ℝ, ∃ H' : ℝ,
    ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (Hs : ℕ → ℝ) (σ : ℕ) (P : Patches d),
      Admissible col (ε ^ (1 / 4 : ℝ)) J H Hs σ P →
      ∃ P', Admissible col (ε ^ (1 / 4 : ℝ)) B H' (fun i => max (Hs i) (Cs i)) σ P' ∧ Extends J P P'
```

## 21. The recursion is solvable and determined by the choice

[`Expansion.Solvable.Stmt`](../BoundaryLayers/Statements/Main/Expansion.lean)
(expansion paper, Theorem 2.3, existence and uniqueness).

For every $`\varepsilon\in(0,1)`$, all smooth elliptic coefficients with their correctors, every admissible family up to order $`J`$ and all smooth data, there are functions `E` satisfying the recursion. For every order $`j\le J`$ and every piece born at an order $`\le j`$ the layer $`Z_j`$, the flux $`Q_j`$ and the limit $`b_j`$ are smooth, and every derivative of $`Z_j`$ decays faster than every power of $`t`$. For any other such `E'` and every $`j\le J`$, the functions $`V_j`$, $`v_j`$ and $`K_{j+1}`$ agree on $`\overline\Omega`$ (times $`\mathbb R^d`$ for $`K_{j+1}`$), and for every piece born at an order $`\le j`$ the functions $`W_{j}`$ agree for $`p`$ in `col.region` and $`t\ge0`$, and $`b_j`$ for $`p`$ in `col.region`.

```lean
def Expansion.Solvable.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (col : Collar Ω) (ell : ℝ) (A : Coeff d m) (χ : Corrector d m),
    2 ≤ d → Elliptic ell A → SmoothCoefficients A → IsCorrector A χ →
    ∀ (J : ℕ) (H : ℝ) (Hs : ℕ → ℝ) (σ : ℕ),
    ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ P, Admissible col (ε ^ (1 / 4 : ℝ)) J H Hs σ P →
    ∀ f g, SmoothDatum f → SmoothDatum g →
      ∃ E, IsExpansion col A χ f g ε J P E ∧
        (∀ j ≤ J, ∀ α, P.birth α ≤ j →
          SmoothNear (layerSet col) (E.Z α j) ∧ (∀ i, SmoothNear (layerSet col) (E.Q α j i)) ∧
          SmoothNear (col.region ×ˢ univ) (E.b α j) ∧
          ∀ i M : ℕ, ∃ B : ℝ, ∀ z ∈ layerSet col, ‖iteratedFDeriv ℝ i (E.Z α j) z‖ ≤ B * ((1 + z.2.2) ^ M)⁻¹) ∧
        ∀ E', IsExpansion col A χ f g ε J P E' → ∀ j ≤ J,
          EqOn (term col ε P E' j) (term col ε P E j) (closure Ω.interior) ∧
          EqOn (E'.v j) (E.v j) (closure Ω.interior) ∧
          EqOn (E'.K (j + 1)) (E.K (j + 1)) (closure Ω.interior ×ˢ univ) ∧
          ∀ α, P.birth α ≤ j →
            EqOn (E'.W α j) (E.W α j) (layerSet col) ∧ EqOn (E'.b α j) (E.b α j) (col.region ×ˢ univ)
```

## 22. The estimates, with uniform constants

[`Expansion.Bounds.Stmt`](../BoundaryLayers/Statements/Main/Expansion.lean)
(expansion paper, Theorems 1.1 and 2.3).

Fix $`\Omega`$ with $`d\ge2`$, its normal coordinates, $`\ell`$, the order $`J`$, the number $`a`$ of derivatives in the estimates and $`\sigma`$. There is $`k`$, chosen before the bounds $`M,H,H_i`$, and then there are $`C\gt0`$ and $`\varepsilon_0\gt0`$. They work for all coefficients with `CoefficientBound k M A`, all smooth data with `DataBound` and `BoundaryDataBound` of order $`k`$ and size $`N`$, all $`\varepsilon\in(0,\varepsilon_0)`$, every family which is admissible up to order $`J`$ with derivative bounds $`H_i`$ for $`i\le k`$, every solution `E` of the recursion and every solution $`u`$. Then:

- $`w_J=g(p,p/\varepsilon)`$ on $`\Sigma`$, so $`u-w_J`$ vanishes there;
- every $`V_j`$, $`j\le J`$, agrees on $`\overline\Omega`$ with a function which is smooth near $`\overline\Omega`$;
- at every $`x\in\Omega`$, with $`\delta=\delta(x)`$,

```math
\Vert u-w_J\Vert\le CN\varepsilon^{(J+1)/4}\min\{1,\tfrac\delta\varepsilon\},
\qquad (\varepsilon+\delta)\,\varepsilon^{i-1}\Vert\nabla^i(u-w_J)\Vert\le CN\varepsilon^{(J+1)/4}
\quad(1\le i\le a),
```

```math
\Vert V_j\Vert\le CN\varepsilon^{j/4},\qquad (\varepsilon+\delta)\,\varepsilon^{i-1}\Vert\nabla^iV_j\Vert\le CN\varepsilon^{j/4}
\quad(j\le J,\ 1\le i\le a).
```

$`\nabla^i`$ is the $`i`$th Fréchet derivative with its operator norm. The estimates are stated in the open domain. Since $`u`$ and the $`V_j`$ are smooth up to the boundary, they extend to $`\overline\Omega`$ by continuity; this step is not part of the statement.

The statement does not assert that a family, functions `E` or a solution exist. These are theorems 19, 21 and 18. Theorem 15 follows from theorems 16 to 19, 21 and 22 together: theorem 19 gives constants $`H,H_i`$ and rational $`\nu_\alpha`$, and theorem 22 applies to them.

```lean
def Expansion.Bounds.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (col : Collar Ω) (ell : ℝ),
    2 ≤ d →
    ∀ (J a σ : ℕ),
    ∃ k : ℕ, ∀ (M H : ℝ) (Hs : ℕ → ℝ),
    ∃ (C ε₀ : ℝ), 0 < C ∧ 0 < ε₀ ∧
    ∀ (A : Coeff d m) (χ : Corrector d m),
    Elliptic ell A → SmoothCoefficients A → CoefficientBound k M A → IsCorrector A χ →
    ∀ f g (N : ℝ), SmoothDatum f → SmoothDatum g → DataBound Ω k N f → BoundaryDataBound col k N g →
    ∀ ε ∈ Ioo 0 ε₀, ∀ P, AdmissibleTo col (ε ^ (1 / 4 : ℝ)) J k H Hs σ P →
    ∀ E, IsExpansion col A χ f g ε J P E → ∀ u, Solves Ω A f g ε u →
      let w := approximation col ε J P E
      let error := C * N * ε ^ ((J + 1) / 4 : ℝ)
      (∀ p ∈ Ω.boundary, w p = g (p, ε⁻¹ • p)) ∧
      (∀ j ≤ J, ∃ V : Field d m, SmoothNear (closure Ω.interior) V ∧
        EqOn V (term col ε P E j) (closure Ω.interior)) ∧
      ∀ x ∈ Ω.interior,
        ‖u x - w x‖ ≤ error * min 1 (Ω.dist x / ε) ∧
        (∀ i, 1 ≤ i → i ≤ a →
          (ε + Ω.dist x) * ε ^ (i - 1) * ‖iteratedFDeriv ℝ i (fun x => u x - w x) x‖ ≤ error) ∧
        ∀ j ≤ J, ‖term col ε P E j x‖ ≤ C * N * ε ^ (j / 4 : ℝ) ∧
          ∀ i, 1 ≤ i → i ≤ a →
            (ε + Ω.dist x) * ε ^ (i - 1) * ‖iteratedFDeriv ℝ i (term col ε P E j) x‖ ≤
              C * N * ε ^ (j / 4 : ℝ)
```

## 23. The error in all $`L^r`$ norms

[`Expansion.LrBounds.Stmt`](../BoundaryLayers/Statements/Main/Expansion.lean)
(expansion paper, Corollary 1.2).

The hypotheses and the order of the choices are those of theorem 22, and $`r\in[1,\infty]`$ is chosen last, so $`C`$ does not depend on $`r`$. In the norms of $`L^r(\Omega)`$,

```math
\Vert u-w_J\Vert_{L^r}\le CN\varepsilon^{(J+1)/4},\qquad
\Vert\nabla^i(u-w_J)\Vert_{L^r}\le CN\ell_r\,\varepsilon^{(J+1)/4}\,\varepsilon^{1/r-i}\quad(1\le i\le a),
```

where $`\ell_\infty=1`$, $`\ell_1=1+\log\frac1\varepsilon`$ and $`\ell_r=\min\{1+\log\frac1\varepsilon,(r-1)^{-1}\}^{1/r}`$ otherwise (`loss`).

```lean
def loss (ε : ℝ) (r : ℝ≥0∞) : ℝ :=
  if r = ⊤ then 1 else if r = 1 then 1 + Real.log ε⁻¹
    else min (1 + Real.log ε⁻¹) (r.toReal - 1)⁻¹ ^ r.toReal⁻¹
```

```lean
def Expansion.LrBounds.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (col : Collar Ω) (ell : ℝ),
    2 ≤ d →
    ∀ (J a σ : ℕ),
    ∃ k : ℕ, ∀ (M H : ℝ) (Hs : ℕ → ℝ),
    ∃ (C ε₀ : ℝ), 0 < C ∧ 0 < ε₀ ∧
    ∀ (A : Coeff d m) (χ : Corrector d m),
    Elliptic ell A → SmoothCoefficients A → CoefficientBound k M A → IsCorrector A χ →
    ∀ f g (N : ℝ), SmoothDatum f → SmoothDatum g → DataBound Ω k N f → BoundaryDataBound col k N g →
    ∀ ε ∈ Ioo 0 ε₀, ∀ P, AdmissibleTo col (ε ^ (1 / 4 : ℝ)) J k H Hs σ P →
    ∀ E, IsExpansion col A χ f g ε J P E → ∀ u, Solves Ω A f g ε u → ∀ r : ℝ≥0∞, 1 ≤ r →
      let error := fun x => u x - approximation col ε J P E x
      let μ := volume.restrict Ω.interior
      eLpNorm error r μ ≤ ENNReal.ofReal (C * N * ε ^ ((J + 1) / 4 : ℝ)) ∧
      ∀ i, 1 ≤ i → i ≤ a → eLpNorm (iteratedFDeriv ℝ i error) r μ ≤
        ENNReal.ofReal (C * N * loss ε r * ε ^ ((J + 1) / 4 : ℝ) * ε ^ (r.toReal⁻¹ - i : ℝ))
```

## 24. The size of the gradient from below

[`Expansion.GradientLower.Stmt`](../BoundaryLayers/Statements/Main/Expansion.lean)
(expansion paper, Proposition 1.3, first estimate).

The datum $`g`$ oscillates along the boundary if at one point $`p_0\in\Sigma`$, for every $`y`$, the function $`v\mapsto g(p_0,y+v)`$ is not constant on the plane orthogonal to $`n(p_0)`$:

```lean
def Oscillates (Ω : SmoothDomain d) (g : TwoScale d m) : Prop :=
  ∃ p₀ ∈ Ω.boundary, ∀ y, ∃ v, inner ℝ (Ω.normal p₀) v = 0 ∧ g (p₀, y + v) ≠ g (p₀, y)
```

Then there are $`c_0\gt0`$ and $`\varepsilon_0\gt0`$, chosen after the domain, $`A`$, $`f`$ and $`g`$, such that for $`\varepsilon\in(0,\varepsilon_0)`$, every solution $`u`$ and every $`r\in[1,\infty]`$,

```math
c_0\,\varepsilon^{1/r-1}\le\Vert\nabla u\Vert_{L^r(\Omega)} .
```

The statement involves neither normal coordinates nor pieces of the boundary.

```lean
def Expansion.GradientLower.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (ell : ℝ) (A : Coeff d m),
    2 ≤ d → Elliptic ell A → SmoothCoefficients A →
    ∀ (f g : TwoScale d m),
    SmoothDatum f → SmoothDatum g → Oscillates Ω g →
    ∃ c₀ > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ u, Solves Ω A f g ε u → ∀ r : ℝ≥0∞, 1 ≤ r →
      ENNReal.ofReal (c₀ * ε ^ (r.toReal⁻¹ - 1 : ℝ)) ≤
        eLpNorm (fderiv ℝ u) r (volume.restrict Ω.interior)
```

## 25. The relative error of the gradient

[`Expansion.RelativeError.Stmt`](../BoundaryLayers/Statements/Main/Expansion.lean)
(expansion paper, Proposition 1.3, second estimate).

The hypotheses are those of theorem 22. The constants $`C`$ and $`\varepsilon_0`$ are chosen before the coefficients and the data. They depend on the coefficients only through $`\ell`$ and the bound $`M`$ of order $`k`$, and not on the data, whose size enters through the factor $`N`$. For every $`\varepsilon\in(0,\varepsilon_0)`$, every admissible family with these constants, every `E`, every solution $`u`$, every $`r\in[1,\infty]`$ and every $`c_0\gt0`$,

```math
\Vert\nabla u\Vert_{L^r(\Omega)}\ge c_0\,\varepsilon^{1/r-1}\qquad\text{implies}\qquad
\Vert\nabla(u-w_J)\Vert_{L^r(\Omega)}\le \frac{CN}{c_0}\,\ell_r\,\varepsilon^{(J+1)/4}\,\Vert\nabla u\Vert_{L^r(\Omega)} .
```

If $`g`$ oscillates along the boundary, then theorem 24 gives a constant $`c_0`$ for all small $`\varepsilon`$ and all $`r`$. Only the first derivative occurs.

```lean
def Expansion.RelativeError.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (col : Collar Ω) (ell : ℝ),
    2 ≤ d →
    ∀ (J σ : ℕ),
    ∃ k : ℕ, ∀ (M H : ℝ) (Hs : ℕ → ℝ),
    ∃ (C ε₀ : ℝ), 0 < C ∧ 0 < ε₀ ∧
    ∀ (A : Coeff d m) (χ : Corrector d m),
    Elliptic ell A → SmoothCoefficients A → CoefficientBound k M A → IsCorrector A χ →
    ∀ f g (N : ℝ), SmoothDatum f → SmoothDatum g → DataBound Ω k N f → BoundaryDataBound col k N g →
    ∀ ε ∈ Ioo 0 ε₀, ∀ P, AdmissibleTo col (ε ^ (1 / 4 : ℝ)) J k H Hs σ P →
    ∀ E, IsExpansion col A χ f g ε J P E → ∀ u, Solves Ω A f g ε u → ∀ r : ℝ≥0∞, 1 ≤ r →
    ∀ c₀ > 0,
      ENNReal.ofReal (c₀ * ε ^ (r.toReal⁻¹ - 1 : ℝ)) ≤ eLpNorm (fderiv ℝ u) r (volume.restrict Ω.interior) →
      eLpNorm (fderiv ℝ fun x => u x - approximation col ε J P E x) r (volume.restrict Ω.interior) ≤
        ENNReal.ofReal (C * N / c₀ * loss ε r * ε ^ ((J + 1) / 4 : ℝ)) *
          eLpNorm (fderiv ℝ u) r (volume.restrict Ω.interior)
```

## 26. A flat piece with a rational normal: no limit

[`Expansion.FlatNoLimit.Stmt`](../BoundaryLayers/Statements/Main/Expansion.lean)
(expansion paper, Proposition 1.4 (i)).

There are a smooth domain in the plane whose normal is $`e_1`$ near one boundary point, a smooth scalar datum $`g`$ and a point $`x_0\in\Omega`$, such that for every family of solutions $`u_\varepsilon`$, $`\varepsilon\gt0`$, of $`-\Delta u_\varepsilon=0`$ in $`\Omega`$, $`u_\varepsilon=g(x,x/\varepsilon)`$ on $`\Sigma`$, the value $`u_\varepsilon(x_0)`$ has no limit as $`\varepsilon\to0`$. Such families exist by theorem 18. In Lean $`e_1`$ is `basis 0`.

```lean
def FlatPiece (Ω : SmoothDomain d) (ν : Point d) : Prop :=
  ∃ p₀ ∈ Ω.boundary, ∃ s > 0, ∀ p ∈ Ω.boundary, Dist.dist p p₀ < s → Ω.normal p = ν

def identityCoeff (d m : ℕ) : Coeff d m := fun _ i j => if i = j then 1 else 0
```

```lean
def Expansion.FlatNoLimit.Stmt : Prop :=
  ∃ (Ω : SmoothDomain 2) (g : TwoScale 2 1) (x₀ : Point 2),
    FlatPiece Ω (basis 0) ∧ SmoothDatum g ∧ x₀ ∈ Ω.interior ∧
    ∀ u : ℝ → Field 2 1, (∀ ε > 0, Solves Ω (identityCoeff 2 1) 0 g ε (u ε)) →
      ¬ ∃ L, Tendsto (fun ε => u ε x₀) (𝓝[>] 0) (𝓝 L)
```

## 27. A flat piece with an irrational normal: no rate

[`Expansion.FlatNoRate.Stmt`](../BoundaryLayers/Statements/Main/Expansion.lean)
(expansion paper, Proposition 1.4 (ii)).

There are a smooth domain in the plane with normal $`\nu`$ near one boundary point, where no nonzero $`k\in\mathbb Z^2`$ is parallel to $`\nu`$, a smooth datum $`g`$ and $`x_0\in\Omega`$, such that for every family of solutions $`u_\varepsilon(x_0)\to0`$, and for every $`\gamma\gt0`$ and every number $`M`$ there are arbitrarily small $`\varepsilon`$ with $`\varepsilon^{-\gamma}\vert u_\varepsilon(x_0)\vert\ge M`$.

```lean
def Expansion.FlatNoRate.Stmt : Prop :=
  ∃ (Ω : SmoothDomain 2) (ν : Point 2) (g : TwoScale 2 1) (x₀ : Point 2),
    FlatPiece Ω ν ∧ (∀ k : Fin 2 → ℤ, k ≠ 0 → project ν (lattice k) ≠ 0) ∧
    SmoothDatum g ∧ x₀ ∈ Ω.interior ∧
    ∀ u : ℝ → Field 2 1, (∀ ε > 0, Solves Ω (identityCoeff 2 1) 0 g ε (u ε)) →
      Tendsto (fun ε => u ε x₀) (𝓝[>] 0) (𝓝 0) ∧
      ∀ γ > 0, ∀ M : ℝ, ∃ᶠ ε in 𝓝[>] 0, M ≤ ε ^ (-γ : ℝ) * ‖u ε x₀‖
```

## The structure: glossary

Theorems 28 to 50 use the domains, coefficients, cell correctors, layers and homogenized data of theorems 1 to 14. We write $`D=d-1`$ for the dimension of $`\partial\Omega`$. For a primitive vector $`k\in\mathbb Z^d`$ let $`\nu=k/\vert k\vert`$ be its rational direction and $`N_\nu=\vert k\vert`$ the height of $`\nu`$. A *kink* of $`\bar g`$ is a point of $`\partial\Omega`$ at which $`\bar g`$ is not differentiable along the boundary.

| Paper notion | Lean name | Meaning |
| --- | --- | --- |
| Rational directions | [`PrimitiveVector`, `direction`](../BoundaryLayers/Defs/Regularity/Sphere.lean), [`RationalNormal`](../BoundaryLayers/Defs/Main/Structure.lean) | Nonzero integer vectors without a common factor, the unit vector $`\nu`$ of such a vector, and the boundary points with a normal of this form. The height is `‖lattice k‖`. |
| Polar coordinates at $`\nu`$ | [`nearPoint`](../BoundaryLayers/Defs/Regularity/Tail.lean), [`polarDomain`](../BoundaryLayers/Defs/Regularity/Abstract.lean), [`IsFrame`](../BoundaryLayers/Defs/Regularity/Sphere.lean) | The point $`\sqrt{1-r^2}\nu+r\omega`$ of the sphere, the set of pairs (radius, direction), and a choice of orthonormal coordinates in every hyperplane $`\nu^\perp`$. |
| Conical term | [`cone`, `ConeProfile`](../BoundaryLayers/Defs/Regularity/Abstract.lean), [`capCone`](../BoundaryLayers/Defs/Regularity/Sphere.lean) | The function $`rB(r,\omega)`$ in $`\mathbb R^D`$, and its counterpart on the sphere, which is zero on the half $`n\cdot\nu\le0`$. |
| Kernel | [`KernelSeries`, `kernelMean`](../BoundaryLayers/Defs/Regularity/Kernel.lean), [`StructureEstimate`](../BoundaryLayers/Defs/Main/Structure.lean) | The series of conical terms with its bounds, and the mean of the kernel against the datum. |
| Homogenized data | [`DirichletData`, `NeumannData`](../BoundaryLayers/Defs/Main/Layers.lean), [`ContinuousDatum`](../BoundaryLayers/Defs/Main/Structure.lean) | The formulas with adjoint layers, and the continuous representative. |
| Local coordinates, norm of the datum | [`BoundaryChart`, `chartNorm`](../BoundaryLayers/Defs/Regularity/Kernel.lean), [`LocalEstimate`](../BoundaryLayers/Defs/Main/Structure.lean) | Coordinates $`\psi`$ on an open set of $`\mathbb R^D`$, the $`C^jL^2`$ norm of $`g`$ in these coordinates, and the form of all estimates for $`\bar g`$. |
| Function spaces | [`BesovBound`, `WeakDeriv`, `SobolevBound`](../BoundaryLayers/Defs/Regularity/Spaces.lean) | Bounds in $`B^s_{p,\infty}(\mathbb R^D)`$ and $`W^{k+\theta,p}(\mathbb R^D)`$. |
| Regularity statements | [`RegularityEstimate`, `JumpEstimate`, `SharpnessEstimate`, `NoKinkEstimate`, `DifferentiabilityEstimate`](../BoundaryLayers/Defs/Main/Structure.lean) | The statements of theorems 30 to 35 for one of the two problems. |
| Derivatives of order $`d`$ | [`PrincipalSeries`](../BoundaryLayers/Defs/Regularity/Principal.lean) | A function in weak $`L^{D/(D-1)}`$, a series of point masses and a series of principal values. |
| Expansions of $`\bar g`$, the set $`\mathcal E_{\kappa,\sigma}`$ | [`RationalEstimate`, `DiophantineEstimate`, `diophantineSet`](../BoundaryLayers/Defs/Main/Points.lean) | The statements of theorems 37 and 38, and the set of points whose normal has the distance $`\ge\kappa N_\nu^{-\sigma}`$ from every $`\nu`$. |
| Good normal | [`Diophantine`](../BoundaryLayers/Defs/Main/Layers.lean) | $`\vert P_nz\vert\ge\kappa\vert z\vert^{-2}`$ for all $`z\in\mathbb Z^d\setminus\{0\}`$, for some $`\kappa\gt0`$. The word *Diophantine* has another meaning in the paper, see the conventions. |
| Tail of a layer, current | [`PlaneFunction`, `LayerLimit`, `boundaryCurrent`, `LayerCurrent`](../BoundaryLayers/Defs/Main/Cones.lean) | The limit $`\varphi`$ of the layer at $`\nu`$ far from the boundary, and the total current $`J`$ along the boundary for a prescribed flux. Both are functions of $`\nu\cdot\theta`$. |
| Slowly varying solutions | [`SlowSolution`, `slowValue`, `slowFlux`, `slowMean`, `ValueEnergy`, `FluxEnergy`](../BoundaryLayers/Defs/Main/Cones.lean) | Bounded solutions $`w`$ of the homogenized equation in $`\{x\cdot\nu\lt0\}`$ which vary only in the directions $`\nu`$ and $`\omega`$, and their mean energies. |
| Dirichlet-to-Neumann matrix $`\Lambda_\pm(\omega)`$ | [`symbol`, `tensorMap`, `slowFreq`](../BoundaryLayers/Defs/Regularity/Tail.lean) | The matrix of the homogenized operator in the half-space for one frequency. |
| Cone of $`\bar g`$ at a point | [`ConeExpansion`](../BoundaryLayers/Defs/Main/Cones.lean) | The expansion of first order with a linear part and a function $`E`$ of $`\omega`$. |
| Kinks at every rational normal | [`denseCoefficient`, `denseDirichlet`, `denseNeumann`, `WeakTangentialDatum`](../BoundaryLayers/Defs/Main/Points.lean), [`NoDerivativeAt`](../BoundaryLayers/Defs/Main/Lipschitz.lean) | The coefficient $`(1+\eta a)I`$, the two data, the homogenized Neumann datum $`\sum T_{il}\cdot\nabla\bar g_{il}`$ in the weak sense, and the absence of a differentiable representative. |
| Terms of the cone formula | [`layerGreen`, `valueTerm`, `fluxMode`, `traceMode`, `fluxTerm`](../BoundaryLayers/Defs/Main/ConeTerms.lean) | The form in Green's identity for two layers, and the terms of the series for the energies. |
| Expansions with derivatives in $`y`$ | [`PhaseDifferentiableAt`, `PhaseExpansion`, `KernelPhaseEstimate`](../BoundaryLayers/Defs/Main/Phase.lean) | Expansions of functions of $`(n,y)`$ at every rational direction, for all derivatives in $`y`$. |
| The same for layers | [`LayerPhaseEstimate`](../BoundaryLayers/Defs/Main/Phase.lean) | The statement of theorem 48. |
| Laminate | [`laminate`, `axisDistance`](../BoundaryLayers/Defs/Main/Phase.lean), [`kinkDirichlet`, `kinkNeumann`](../BoundaryLayers/Defs/Main/Lipschitz.lean) | The coefficient $`(1+\eta\cos(2\pi y_1))I`$, the distance from the axis $`\mathbb Re_1`$, and the data of theorem 14. |

## Conventions of theorems 28 to 50

Theorems 28 to 50 are those of the structure paper [The structure of homogenized boundary data](../../paper/homogenized-boundary-data-structure.pdf). The numbers of results below are those of this paper. Their statements are in [Statements/Main/Structure.lean](../BoundaryLayers/Statements/Main/Structure.lean), [Principal.lean](../BoundaryLayers/Statements/Main/Principal.lean), [Points.lean](../BoundaryLayers/Statements/Main/Points.lean) and [Cones.lean](../BoundaryLayers/Statements/Main/Cones.lean).

**Dimension and data.** The dimension is written as `D + 1` with $`D\ge1`$, and systems have any size $`m\ge1`$. The coefficients are elliptic, smooth and periodic, and need not be symmetric. The domain is smooth, bounded and uniformly convex. The homogenized data are defined by the formulas in `DirichletData` and `NeumannData`, as in theorems 1 to 14. In the Neumann problem this is the array $`(\bar g_{il})`$ before the tangential differentiation. Most statements are predicates with an argument `IsData`, which are used once with `DirichletData` and once with `NeumannData`. The definitions do not mention the oscillating problem. That its solutions converge to the solutions with these data is part of theorems 3 and 6.

**Two conditions on the normal.** The formula in `NeumannData` is required at the points with `Diophantine (Ω.normal x)`, which are almost all points of $`\partial\Omega`$. The paper calls these normals *good*. The Diophantine normals of the paper are different. They belong to the sets $`\mathcal E_{\kappa,\sigma}`$, which are `diophantineSet Ω κ σ` in Lean.

**The continuous representative.** The formulas determine $`\bar g`$ almost everywhere. The theorems on regularity concern the continuous function which is equal to it almost everywhere.

```lean
def RationalNormal {d : ℕ} (Ω : Domain d) (x : Point d) : Prop :=
  ∃ k : Fin d → ℤ, PrimitiveVector k ∧ Ω.normal x = direction k

def ContinuousDatum {d : ℕ} {ι : Type*} [Fintype ι] (Ω : Domain d) (gbar v : Point d → Vec ι) : Prop :=
  ContinuousOn v (boundary Ω) ∧ v =ᵐ[surface Ω] gbar
```

**Series of cones.** A frame `e` contains for each $`k`$ an isometry $`e_k`$ of $`\mathbb R^D`$ onto $`\nu^\perp`$. So the direction $`\omega`$ can be replaced by a vector in $`\mathbb R^D`$. The statements hold for every frame, with the same constants.

```lean
def cone (a : E) (B : ℝ × E → V) (x : E) : V :=
  ‖x - a‖ • B (‖x - a‖, ‖x - a‖⁻¹ • (x - a))

def capCone (ν : Point (D + 1)) (e : Point D →ₗᵢ[ℝ] Point (D + 1)) (B : ℝ × Point D → V) (n : Point (D + 1)) : V :=
  open Classical in
  if 0 < inner ℝ ν n then cone 0 B (ContinuousLinearMap.adjoint e.toContinuousLinearMap n) else 0
```

```lean
structure KernelSeries (C : ℕ → ℕ → ℝ) (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1))
    (K₀ : Point (D + 1) × Point (D + 1) → W) (B : (Fin (D + 1) → ℤ) → (ℝ × Point D) × Point (D + 1) → W)
    (K : Point (D + 1) → Point (D + 1) → W) : Prop where
  smooth : ContDiffOn ℝ ∞ K₀ (shell (D + 1) ×ˢ univ)
  bound : ∀ j, ∀ z ∈ shell (D + 1) ×ˢ univ, ‖iteratedFDeriv ℝ j K₀ z‖ ≤ C j 0
  periodic : ∀ x, Periodic fun y => K₀ (x, y)
  profile : ∀ k, PrimitiveVector k → ContDiffOn ℝ ∞ (B k) (polarDomain (Point D) ×ˢ univ)
  profile_bound : ∀ k, PrimitiveVector k → ∀ j N, ∀ z ∈ polarDomain (Point D) ×ˢ univ,
    ‖iteratedFDeriv ℝ j (B k) z‖ ≤ C j N * (‖lattice k‖ ^ N)⁻¹
  profile_periodic : ∀ k z, Periodic fun y => B k (z, y)
  support : ∀ k, PrimitiveVector k → ∀ z ∈ polarDomain (Point D), 1 / 2 ≤ z.1 → ∀ y, B k (z, y) = 0
  hasSum : ∀ x, ‖x‖ = 1 → ∀ y, HasSum (fun k : {k : Fin (D + 1) → ℤ // PrimitiveVector k} =>
    capCone (direction k.1) (e k.1) (fun z => B k.1 (z, y)) x) (K x y - K₀ (x, y))
```

In words: $`K(n,y)=K_0(n,y)+\sum_\nu\rho_\nu B_\nu(\rho_\nu,\omega_\nu,y)`$ for unit vectors $`n`$ and all $`y`$, with one term for each primitive vector. The functions $`K_0`$ and $`B_\nu`$ are smooth in all variables together and periodic in $`y`$. The derivatives of order $`j`$ of $`K_0`$ are at most $`C(j,0)`$, and those of $`B_\nu`$ are at most $`C(j,q)N_\nu^{-q}`$, for every $`q\ge0`$. $`K_0`$ is a function on the shell $`1/2\lt\vert x\vert\lt2`$, and $`B_\nu`$ one of the radius $`\rho\gt0`$ and of a direction in the shell. Bounded derivatives for $`\rho\gt0`$ mean that $`B_\nu`$ is smooth up to $`\rho=0`$. The profiles vanish for $`\rho\ge1/2`$.

**Local coordinates and cutoff functions.** The function spaces are defined in local coordinates.

```lean
structure BoundaryChart (Ω : Domain d) (U : Set (Point D)) (ψ : Point D → Point d) : Prop where
  isOpen : IsOpen U
  smooth : ContDiffOn ℝ ∞ ψ U
  mapsTo : ∀ y ∈ U, ψ y ∈ boundary Ω
  injOn : InjOn ψ U
  immersion : ∀ y ∈ U, Function.Injective (fderiv ℝ ψ y)

def chartNorm {ι : Type} [Fintype ι] (ψ : Point D → Point d) (S : Set (Point D)) (g : BoundaryInput d ι) (j : ℕ) : ℝ :=
  ⨆ y : S, ∑ i ∈ Finset.range (j + 1), √(∫ θ, ‖iteratedFDeriv ℝ i (fun z => g (ψ z, θ)) y.1‖ ^ 2 ∂torus d)
```

```lean
def LocalEstimate (ι : Type) [Fintype ι] (D m : ℕ)
    (IsData : Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
      BoundaryInput (D + 1) ι → (Point (D + 1) → Vec ι) → Prop)
    (j : ℕ) (P : Domain (D + 1) → Set (Point D) → (Point D → Point (D + 1)) → ℝ → (Point D → Vec ι) → Prop) :
    Prop :=
  ∃ k : ℕ, ∀ (Ω : Domain (D + 1)) (U : Set (Point D)) (ψ : Point D → Point (D + 1)) (φ : Point D → ℝ) (ell M : ℝ),
    BoundaryChart Ω U ψ → ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Coeff (D + 1) m) (g : BoundaryInput (D + 1) ι) χ χstar H gbar,
      Elliptic ell A → SmoothCoefficients A → CoefficientBound k M A → SmoothDatum g → HasCells A χ χstar H →
      IsData Ω A H χstar g gbar →
      ∃ v, ContinuousDatum Ω gbar v ∧ P Ω U ψ (C * chartNorm ψ (tsupport φ) g j) fun y => φ y • v (ψ y)
```

In words: let $`\psi`$ be coordinates on the open set $`U\subset\mathbb R^D`$, and let $`\varphi`$ be a smooth function with compact support in $`U`$. The estimates concern the function $`F=\varphi\cdot(\bar g\circ\psi)`$ on $`\mathbb R^D`$, which is zero outside of $`U`$, where $`\bar g`$ is the continuous representative. They have the form of a property $`P`$ with the number

```math
N=C\Vert g\Vert_{C^jL^2},\qquad
\Vert g\Vert_{C^jL^2}=\sup_{z\in\mathrm{supp}(\varphi)}\sum_{i\le j}\Big(\int_{\mathbb T^d}\Vert\nabla_z^ig(\psi(z),\theta)\Vert^2d\theta\Big)^{1/2} .
```

The constant $`C`$ depends on $`\Omega`$, $`U`$, $`\psi`$, $`\varphi`$, on the ellipticity $`\ell`$ and on a bound $`M`$ for the derivatives of the coefficient through the order $`k`$. The order $`k`$ is chosen before all of these. It depends only on $`d`$, $`m`$, $`j`$ and the property, for instance on the exponents. The background theorem [`RegCharts.Stmt`](../BoundaryLayers/Statements/Regularity/Charts.lean) says that every boundary point has such coordinates, that the continuous representative is unique, and that differentiability along the boundary is differentiability in the coordinates. Finitely many coordinates and a partition of unity give the estimates on $`\partial\Omega`$ in the paper. This last step is not part of the statements.

**Function spaces.**

```lean
def BesovBound (s : ℝ) (p : ℝ≥0∞) (J : ℕ) (N : ℝ) (F : Point D → V) : Prop :=
  AEStronglyMeasurable F volume ∧ eLpNorm F p volume ≤ ENNReal.ofReal N ∧
  ∀ h, ‖h‖ ≤ 1 → eLpNorm ((fwdDiff h)^[J] F) p volume ≤ ENNReal.ofReal (N * ‖h‖ ^ s)

def WeakDeriv (k : ℕ) (F : Point D → V) (G : Point D → Point D [×k]→L[ℝ] V) : Prop :=
  LocallyIntegrable F volume ∧ LocallyIntegrable G volume ∧
  ∀ φ : Point D → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ v : Fin k → Point D,
    ∫ x, iteratedFDeriv ℝ k φ x v • F x = (-1 : ℝ) ^ k • ∫ x, φ x • G x v

def SobolevBound (k : ℕ) (θ p N : ℝ) (F : Point D → V) : Prop :=
  ∃ G : (j : ℕ) → Point D → Point D [×j]→L[ℝ] V,
    (∀ j ≤ k, WeakDeriv j F (G j) ∧ eLpNorm (G j) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal N) ∧
    (0 < θ → ∫⁻ h : Point D, ENNReal.ofReal (‖h‖ ^ (-(D + θ * p))) *
      eLpNorm (fun x => G k (x + h) - G k x) (ENNReal.ofReal p) volume ^ p ≤ ENNReal.ofReal (N ^ p))
```

`BesovBound s p J N F` says that $`\Vert F\Vert_{L^p}\le N`$ and $`\Vert\Delta_h^JF\Vert_{L^p}\le N\vert h\vert^s`$ for $`\vert h\vert\le1`$. `SobolevBound k θ p N F` bounds the weak derivatives through order $`k`$ in $`L^p`$, and for $`\theta\gt0`$ also the Gagliardo seminorm of order $`\theta`$ of the last one. For $`p=\infty`$ the Lean number `D / p.toReal` is zero.

**Layers at a rational direction.** The lifted layers of theorems 1 to 14 are functions of the phase $`\theta`$ and the depth $`t`$, with the coefficient at $`\theta-t\nu`$. At a rational direction the solution far from the boundary depends on the position $`s=\nu\cdot\theta`$ of the boundary. `LayerLimit` is this limit for given boundary values. For a prescribed flux $`\sum T_{ij}\cdot\nabla w_{ij}`$, `LayerCurrent` is the total current along the boundary: the mean over each plane $`\{\nu\cdot\theta=s\}`$ of $`\sum T_{ij}w_{ij}+\int_0^\infty A\nabla vdt`$.

```lean
def PlaneFunction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ν : Point d) (φ : Point d → F) : Prop :=
  TorusSmooth φ ∧ ∀ θ θ', inner ℝ ν θ = inner ℝ ν θ' → φ θ = φ θ'

def LayerLimit (A : Coeff d m) (ν : Point d) (f φ : Field d m) : Prop :=
  PlaneFunction ν φ ∧ ∃ v, DirichletLift A ν f v ∧ ∀ θ, Tendsto (fun t => v (θ, t)) atTop (𝓝 (φ θ))

def boundaryCurrent (ν : Point d) (w : Fin d → Fin d → Field d m) (θ : Point d) : Vec (Fin d × Fin m) :=
  vec fun a => ∑ i, ∑ j, tangent ν i j a.1 * w i j θ a.2

def LayerCurrent (A : Coeff d m) (ν : Point d) (w : Fin d → Fin d → Field d m) (J : Point d → Vec (Fin d × Fin m)) :
    Prop :=
  PlaneFunction ν J ∧ ∃ v, NeumannLift A ν (liftTangentDatum ν w) v ∧
    (∀ θ i, IntegrableOn (fun t => liftFlux A ν v i (θ, t)) (Ioi 0)) ∧
    ∀ ψ : Point d → ℝ, PlaneFunction ν ψ →
      average (fun θ => ψ θ • J θ) = average fun θ => ψ θ • (boundaryCurrent ν w θ +
        vec fun a : Fin d × Fin m => ∫ t in Ioi (0 : ℝ), liftFlux A ν v a.1 (θ, t) a.2)
```

**Mean energies.** Let $`\omega`$ be a unit vector orthogonal to $`\nu`$. For a normal near $`\nu`$ in the direction $`\omega`$ the position varies slowly along the boundary. A `SlowSolution` is a bounded solution $`w`$ of $`-\mathrm{div}(\widehat A\nabla w)=0`$ in the half-space $`\{x\cdot\nu\lt0\}`$ which depends only on $`x\cdot\nu`$ and $`x\cdot\omega`$ and has the period $`1/N_\nu`$ in the direction $`\omega`$.

```lean
structure SlowSolution (H : Tensor d m) (k : Fin d → ℤ) (ω : Point d) (w : Field d m) : Prop where
  smooth : SmoothNear {x | inner ℝ (direction k) x ≤ 0} w
  bounded : ∃ C, ∀ x, inner ℝ (direction k) x ≤ 0 → ‖w x‖ ≤ C
  equation : ∀ x, inner ℝ (direction k) x < 0 → ellipticOp (fun _ => H) w x = 0
  invariant : ∀ x z, inner ℝ (direction k) x ≤ 0 → inner ℝ (direction k) z = 0 → inner ℝ ω z = 0 → w (x + z) = w x
  periodic : ∀ x, inner ℝ (direction k) x ≤ 0 → w (x + ‖lattice k‖⁻¹ • ω) = w x
```

```lean
def slowValue {F : Type*} (ν ω : Point d) (φ : Point d → F) (x : Point d) : F := φ (-(inner ℝ ω x) • ν)

def slowFlux (ν ω : Point d) (J : Point d → Vec (Fin d × Fin m)) (x : Point d) : Value m :=
  vec fun α => ∑ i, ω i * fderiv ℝ (fun y => slowValue ν ω J y (i, α)) x ω

def slowMean (k : Fin d → ℤ) (ω : Point d) (F : Point d → ℝ) : ℝ :=
  ‖lattice k‖ * ∫ s in (0 : ℝ)..‖lattice k‖⁻¹, F (s • ω)

def ValueEnergy (H : Tensor d m) (k : Fin d → ℤ) (φ ψ : Field d m) (ω : Point d) (N : ℝ) : Prop :=
  ∃ w, SlowSolution H k ω w ∧ (∀ x, inner ℝ (direction k) x = 0 → w x = slowValue (direction k) ω φ x) ∧
    N = slowMean k ω fun x => inner ℝ (slowValue (direction k) ω ψ x) (conormal (fun _ => H) (direction k) w x)

def FluxEnergy (H : Tensor d m) (k : Fin d → ℤ) (J J' : Point d → Vec (Fin d × Fin m)) (ω : Point d) (N : ℝ) : Prop :=
  ∃ w, SlowSolution H k ω w ∧
    (∀ x, inner ℝ (direction k) x = 0 → conormal (fun _ => H) (direction k) w x = slowFlux (direction k) ω J x) ∧
    N = slowMean k ω fun x => inner ℝ (slowFlux (direction k) ω J' x) (w x)
```

`ValueEnergy H k φ ψ ω N` says: if $`w(x)=\varphi(-x\cdot\omega)`$ on the boundary, then $`N`$ is the mean over a period of $`\psi(-x\cdot\omega)\cdot(\nu\cdot\widehat A\nabla w)(x)`$. This is $`\langle\psi^{\mathsf T}\mathcal N_\omega\varphi\rangle`$ in the notation of the paper. `FluxEnergy H k J J' ω N` says the same for the solution whose flux through the boundary is the divergence of the current $`J(-x\cdot\omega)`$, tested with the divergence of $`J'(-x\cdot\omega)`$. By the background theorem [`RegSlowSolution.Stmt`](../BoundaryLayers/Statements/Regularity/Cones.lean) these solutions exist, and the energies are determined.

## 28–29. The structure of the kernels

[`Structure.Dirichlet.Stmt`](../BoundaryLayers/Statements/Main/Structure.lean)
and [`Structure.Neumann.Stmt`](../BoundaryLayers/Statements/Main/Structure.lean)
(structure paper, Theorem 1.1).

Let $`d\ge2`$ and $`m\ge1`$. There are orders $`r(j,q)`$, and for every $`\ell`$ there are constants $`C(j,q,M)`$, with the following property. Let $`A`$ be an elliptic smooth coefficient with the constant $`\ell`$, whose derivatives through order $`i`$ are bounded by $`M_i`$ for every $`i`$. For every frame there are a function $`K_0`$, profiles $`B_\nu`$ and a kernel $`K`$ such that $`K`$ is continuous on $`\mathbb S^{d-1}\times\mathbb R^d`$,

```math
K(n,y)=K_0(n,y)+\sum_{\nu}\rho_\nu B_\nu(\rho_\nu,\omega_\nu,y),\qquad
\Vert\nabla^jK_0\Vert\le C(j,0),\qquad
\Vert\nabla^jB_\nu\Vert\le C(j,q)N_\nu^{-q}
```

for all $`j,q\ge0`$, where $`C(j,q)=C(j,q,M_{r(j,q)})`$, and for every domain, every datum $`g`$ and the homogenized datum $`\bar g`$

```math
\bar g(x)=\int_{\mathbb T^d}K(n(x),y)g(x,y)dy\qquad\text{for almost every }x\in\partial\Omega .
```

The sum is over all rational directions. The kernel depends only on the coefficient and on the problem, so one kernel serves for all domains and all data. Its values are matrices, with rows and columns indexed by the components of the data. The derivatives are taken in all variables together. The bounds for all $`q`$ contain the sum over $`\nu`$ in (1.7) of the paper, since $`\sum_\nu N_\nu^{-d-1}`$ is finite, and the bounds for all derivatives in $`y`$ contain the norms of $`H^s(\mathbb T^d)`$.

```lean
def StructureEstimate (ι : Type) [Fintype ι] (D m : ℕ)
    (IsData : Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
      BoundaryInput (D + 1) ι → (Point (D + 1) → Vec ι) → Prop) : Prop :=
  ∃ r : ℕ → ℕ → ℕ, ∀ ell : ℝ, ∃ C : ℕ → ℕ → ℝ → ℝ,
    ∀ (M : ℕ → ℝ) (A : Coeff (D + 1) m) χ χstar H (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)),
      Elliptic ell A → SmoothCoefficients A → (∀ i, CoefficientBound i (M i) A) → HasCells A χ χstar H → IsFrame e →
      ∃ K₀ B K,
        ContinuousOn (fun z : Point (D + 1) × Point (D + 1) => K z.1 z.2) (Metric.sphere 0 1 ×ˢ Set.univ) ∧
        KernelSeries (fun j N => C j N (M (r j N))) e K₀ B K ∧
        ∀ (Ω : Domain (D + 1)) (g : BoundaryInput (D + 1) ι) gbar, SmoothDatum g → IsData Ω A H χstar g gbar →
          gbar =ᵐ[surface Ω] fun x => kernelMean K g (Ω.normal x) x
```

```lean
def Structure.Dirichlet.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → StructureEstimate (Fin m) D m DirichletData
```

```lean
def Structure.Neumann.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → StructureEstimate (NeumannIndex (D + 1) m) D m NeumannData
```

## 30–31. Regularity in Besov and Sobolev spaces

[`Regularity.Dirichlet.Stmt`](../BoundaryLayers/Statements/Main/Structure.lean)
and [`Regularity.Neumann.Stmt`](../BoundaryLayers/Statements/Main/Structure.lean)
(structure paper, Theorem 1.2, and the estimate for single derivatives after it).

Let $`D=d-1\ge1`$, and let $`F=\varphi\cdot(\bar g\circ\psi)`$ be the homogenized datum in local coordinates with a cutoff function, as in the conventions. There are three estimates. The first one, for $`1\le p\le\infty`$ and integers $`J\gt1+D/p`$, is the bound in $`B^{1+D/p}_{p,\infty}`$:

```math
\Vert F\Vert_{L^p}\le C\Vert g\Vert_{C^JL^2},\qquad
\Vert\Delta_h^JF\Vert_{L^p}\le C\Vert g\Vert_{C^JL^2}\vert h\vert^{1+D/p}\quad\text{for }\vert h\vert\le1 .
```

The second one, for $`1\le p\lt\infty`$, integers $`k\ge0`$ and $`0\le\theta\lt1`$ with $`s=k+\theta\lt1+D/p`$, is the bound in $`W^{s,p}`$ by $`C\Vert g\Vert_{C^{\lceil s\rceil}L^2}`$. The third one, for integers $`2\le j\le D`$, says that the weak derivative of order $`j`$ exists and satisfies

```math
\vert\{\Vert\nabla^jF\Vert\gt t\}\vert\le\Big(\frac Nt\Big)^{D/(j-1)}\quad\text{for all }t\gt0,\qquad N=C\Vert g\Vert_{C^jL^2} .
```

The exponents are those of a single cone. The constants are as in `LocalEstimate`.

```lean
def RegularityEstimate (ι : Type) [Fintype ι] (D m : ℕ)
    (IsData : Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
      BoundaryInput (D + 1) ι → (Point (D + 1) → Vec ι) → Prop) : Prop :=
  (∀ (J : ℕ) (p : ℝ≥0∞), 1 ≤ p → 1 + D / p.toReal < J →
    LocalEstimate ι D m IsData J fun _ _ _ => BesovBound (1 + D / p.toReal) p J) ∧
  (∀ (k : ℕ) (θ p : ℝ), 1 ≤ p → 0 ≤ θ → θ < 1 → k + θ < 1 + D / p →
    LocalEstimate ι D m IsData ⌈k + θ⌉₊ fun _ _ _ => SobolevBound k θ p) ∧
  ∀ j : ℕ, 2 ≤ j → j ≤ D → LocalEstimate ι D m IsData j fun _ _ _ N F =>
    ∃ G : Point D → Point D [×j]→L[ℝ] Vec ι, WeakDeriv j F G ∧
      ∀ t > 0, volume {x | t < ‖G x‖} ≤ ENNReal.ofReal ((N / t) ^ ((D : ℝ) / (j - 1)))
```

```lean
def Regularity.Dirichlet.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → RegularityEstimate (Fin m) D m DirichletData
```

```lean
def Regularity.Neumann.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → RegularityEstimate (NeumannIndex (D + 1) m) D m NeumannData
```

## 32. Dimension two: the derivative and its jumps

[`Regularity.Jumps.Stmt`](../BoundaryLayers/Statements/Main/Structure.lean)
(structure paper, Section 1.3, the case $`d=2`$ after Theorem 1.2).

Let $`d=2`$. Then $`F`$ is a function on the line. There are a Lipschitz function $`G`$ with the constant $`N`$, countably many points $`a_i`$ in the domain of the coordinates at which the normal is rational, and vectors $`w_i`$ with $`\sum_i\Vert w_i\Vert\le N`$, such that for all $`s,t`$

```math
F(t)-F(s)=\int_s^t\Big(G(\tau)+\sum_{i:a_i\lt\tau}w_i\Big)d\tau,\qquad N=C\Vert g\Vert_{C^2L^2} .
```

So $`F'`$ has bounded variation, and $`F''`$ is the sum of a bounded function and of the point masses $`w_i`$ at $`a_i`$. The statement contains both problems. In Lean the points are $`a_ie_1`$ in `Point 1`.

```lean
def JumpEstimate (ι : Type) [Fintype ι] (m : ℕ)
    (IsData : Domain 2 → Coeff 2 m → Tensor 2 m → Corrector 2 m →
      BoundaryInput 2 ι → (Point 2 → Vec ι) → Prop) : Prop :=
  LocalEstimate ι 1 m IsData 2 fun Ω U ψ N F =>
    ∃ (I : Type) (_ : Countable I) (a : I → ℝ) (w : I → Vec ι) (G : ℝ → Vec ι),
      (∀ i, a i • basis 0 ∈ U ∧ RationalNormal Ω (ψ (a i • basis 0))) ∧ (∀ s t, ‖G s - G t‖ ≤ N * |s - t|) ∧
      Summable (fun i => ‖w i‖) ∧ ∑' i, ‖w i‖ ≤ N ∧
      ∀ s t : ℝ, F (t • basis 0) - F (s • basis 0) = ∫ τ in s..t, (G τ + ∑' i, if a i < τ then w i else 0)
```

```lean
def Regularity.Jumps.Stmt : Prop :=
  ∀ m : ℕ, 0 < m → JumpEstimate (Fin m) m DirichletData ∧ JumpEstimate (NeumannIndex 2 m) m NeumannData
```

## 33. The effect of one kink

[`Regularity.Sharp.Stmt`](../BoundaryLayers/Statements/Main/Structure.lean)
(structure paper, Theorem 1.3, first part, its version for Besov spaces, and the last sentence of Proposition 9.3).

Let the continuous representative $`v`$ of $`\bar g`$ have a kink at the point $`\psi(y_0)`$, and let the cutoff function satisfy $`\varphi(y_0)\ne0`$. Then the function $`F=\varphi\cdot(v\circ\psi)`$ has the following properties, for both problems.

First, for $`1\le p\le\infty`$, $`0\lt q\lt\infty`$ and integers $`J\gt1+D/p`$

```math
\int_0^1\Big(\sup_{\vert h\vert\le t}\frac{\Vert\Delta_h^JF\Vert_{L^p}}{t^{1+D/p}}\Big)^q\frac{dt}t=\infty ,
```

so $`F`$ is not in $`B^{1+D/p}_{p,q}`$. Second, for $`1\le p\lt\infty`$ the function $`F`$ is not in $`W^{1+D/p,p}`$. If $`1+D/p`$ is an integer, then this concerns the weak derivatives, and otherwise the Gagliardo seminorm. Third, if $`d\ge3`$, then the derivatives of order $`d`$ of $`F`$ are not all measures near $`y_0`$: for every $`r\gt0`$ their pairings with the smooth functions $`\eta`$, $`\vert\eta\vert\le1`$, with support in the ball of radius $`r`$ around $`y_0`$ are unbounded.

No condition is imposed on the other kinks.

```lean
def SharpnessEstimate (ι : Type) [Fintype ι] (D m : ℕ)
    (IsData : Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
      BoundaryInput (D + 1) ι → (Point (D + 1) → Vec ι) → Prop) : Prop :=
  ∀ (Ω : Domain (D + 1)) (U : Set (Point D)) (ψ : Point D → Point (D + 1)) (φ : Point D → ℝ) (y₀ : Point D) (ell : ℝ)
    (A : Coeff (D + 1) m) (g : BoundaryInput (D + 1) ι) χ χstar H gbar v,
    BoundaryChart Ω U ψ → ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U → φ y₀ ≠ 0 →
    Elliptic ell A → SmoothCoefficients A → SmoothDatum g → HasCells A χ χstar H → IsData Ω A H χstar g gbar →
    ContinuousDatum Ω gbar v → ¬ DifferentiableWithinAt ℝ v (boundary Ω) (ψ y₀) →
    (∀ (J : ℕ) (p : ℝ≥0∞) (q : ℝ), 1 ≤ p → 1 + D / p.toReal < J → 0 < q →
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal t⁻¹ * (⨆ h ∈ Metric.closedBall (0 : Point D) t,
        eLpNorm ((fwdDiff h)^[J] fun y => φ y • v (ψ y)) p volume /
          ENNReal.ofReal (t ^ (1 + D / p.toReal))) ^ q = ⊤) ∧
    (∀ (k : ℕ) (θ p N : ℝ), 1 ≤ p → 0 ≤ θ → θ < 1 → k + θ = 1 + D / p →
      ¬ SobolevBound k θ p N fun y => φ y • v (ψ y)) ∧
    (2 ≤ D → ∀ r > 0, ∀ N : ℝ, ∃ (η : Point D → ℝ) (w : Fin (D + 1) → Point D),
      ContDiff ℝ ∞ η ∧ tsupport η ⊆ Metric.ball y₀ r ∧ (∀ x, |η x| ≤ 1) ∧ (∀ i, ‖w i‖ ≤ 1) ∧
      N < ‖∫ y, iteratedFDeriv ℝ (D + 1) η y w • φ y • v (ψ y)‖)
```

```lean
def Regularity.Sharp.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → SharpnessEstimate (Fin m) D m DirichletData ∧
    SharpnessEstimate (NeumannIndex (D + 1) m) D m NeumannData
```

## 34. The data without kinks

[`Regularity.NoKink.Stmt`](../BoundaryLayers/Statements/Main/Structure.lean)
(structure paper, Theorem 1.3, second part, and the two estimates after it).

Suppose that $`F=\varphi\cdot(\bar g\circ\psi)`$ is differentiable everywhere. This is the case if $`\bar g`$ has no kink in the support of $`\varphi`$. Then $`F`$ is of class $`C^{1,1}`$, and the estimates of theorems 30 and 31 hold with one more derivative of $`F`$ and of $`g`$:

```math
\Vert\nabla F(x)-\nabla F(y)\Vert\le C\Vert g\Vert_{C^3L^2}\vert x-y\vert,\qquad
\Vert F\Vert_{B^{2+D/p}_{p,\infty}}\le C\Vert g\Vert_{C^{J+1}L^2},\qquad
\Vert F\Vert_{W^{s,p}}\le C\Vert g\Vert_{C^{\lceil s\rceil+1}L^2}
```

for $`1\le p\le\infty`$ and integers $`J\gt2+D/p`$ in the second estimate, and for $`1\le p\lt\infty`$ and $`0\le s\lt2+D/p`$ in the third one. For $`d\ge3`$ the third estimate with $`p=1`$ and $`s=d`$ says that the derivatives of order $`d`$ are integrable functions, which is part of Proposition 9.3 of the paper.

```lean
def NoKinkEstimate (ι : Type) [Fintype ι] (D m : ℕ)
    (IsData : Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
      BoundaryInput (D + 1) ι → (Point (D + 1) → Vec ι) → Prop) : Prop :=
  (LocalEstimate ι D m IsData 3 fun _ _ _ N F => Differentiable ℝ F →
    ContDiff ℝ 1 F ∧ ∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ N * ‖x - y‖) ∧
  (∀ (J : ℕ) (p : ℝ≥0∞), 1 ≤ p → 2 + D / p.toReal < J →
    LocalEstimate ι D m IsData (J + 1) fun _ _ _ N F => Differentiable ℝ F → BesovBound (2 + D / p.toReal) p J N F) ∧
  ∀ (k : ℕ) (θ p : ℝ), 1 ≤ p → 0 ≤ θ → θ < 1 → k + θ < 2 + D / p →
    LocalEstimate ι D m IsData (⌈k + θ⌉₊ + 1) fun _ _ _ N F => Differentiable ℝ F → SobolevBound k θ p N F
```

```lean
def Regularity.NoKink.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → NoKinkEstimate (Fin m) D m DirichletData ∧
    NoKinkEstimate (NeumannIndex (D + 1) m) D m NeumannData
```

## 35. Differentiability at irrational normals

[`Regularity.Differentiable.Stmt`](../BoundaryLayers/Statements/Main/Structure.lean)
(structure paper, Section 1.2, after Theorem 1.1, and Proposition 6.2).

The continuous representative of $`\bar g`$ is differentiable along $`\partial\Omega`$ at every point whose normal is not a rational direction. So all kinks are at points with rational normal. The statement contains both problems and has no quantitative part.

```lean
def DifferentiabilityEstimate (ι : Type) [Fintype ι] (D m : ℕ)
    (IsData : Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
      BoundaryInput (D + 1) ι → (Point (D + 1) → Vec ι) → Prop) : Prop :=
  ∀ (Ω : Domain (D + 1)) (ell : ℝ) (A : Coeff (D + 1) m) (g : BoundaryInput (D + 1) ι) χ χstar H gbar,
    Elliptic ell A → SmoothCoefficients A → SmoothDatum g → HasCells A χ χstar H → IsData Ω A H χstar g gbar →
    ∃ v, ContinuousDatum Ω gbar v ∧
      ∀ x ∈ boundary Ω, ¬ RationalNormal Ω x → DifferentiableWithinAt ℝ v (boundary Ω) x
```

```lean
def Regularity.Differentiable.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → DifferentiabilityEstimate (Fin m) D m DirichletData ∧
    DifferentiabilityEstimate (NeumannIndex (D + 1) m) D m NeumannData
```

## 36. The derivatives of order d

[`Regularity.Principal.Stmt`](../BoundaryLayers/Statements/Main/Principal.lean)
(structure paper, Proposition 9.3).

Let $`d\ge3`$, so that $`D\ge2`$. In the sense of distributions the derivatives of order $`d=D+1`$ of $`F=\varphi\cdot(\bar g\circ\psi)`$ are

```math
\nabla^{D+1}F=G+\sum_iw_i\delta_{a_i}+\sum_i\mathrm{p.v.}\frac{\Theta_i(\sigma_i)}{r_i^D},\qquad
r_i=\vert x-a_i\vert,\quad\sigma_i=\frac{x-a_i}{r_i} .
```

The points $`a_i`$ are countably many points with rational normal. The function $`G`$ is in weak $`L^{D/(D-1)}`$, the functions $`\Theta_i`$ are continuous on the unit sphere and have mean zero there, and

```math
\sup_{t\gt0}t\vert\{\Vert G\Vert\gt t\}\vert^{(D-1)/D}\le N,\qquad\sum_i\Vert w_i\Vert\le N,\qquad\sum_i\sup_{\vert\sigma\vert=1}\Vert\Theta_i(\sigma)\Vert\le N,\qquad N=C\Vert g\Vert_{C^{D+2}L^2} .
```

`PrincipalSeries` states the formula for the pairing with every test function. The principal values are the limits of the integrals over $`\{\vert x-a_i\vert\gt\varepsilon\}`$ as $`\varepsilon\to0`$, and their sum converges absolutely.

```lean
structure PrincipalSeries {ι : Type} (N : ℝ) (a : ι → Point D) (G : Point D → Point D [×(D + 1)]→L[ℝ] V)
    (w : ι → Point D [×(D + 1)]→L[ℝ] V) (Θ : ι → Point D → Point D [×(D + 1)]→L[ℝ] V) (F : Point D → V) : Prop where
  locallyIntegrable : LocallyIntegrable G volume
  weak : ∀ t > 0, volume {x | t < ‖G x‖} ≤ ENNReal.ofReal ((N / t) ^ ((D : ℝ) / (D - 1)))
  masses : Summable fun i => ‖w i‖
  masses_le : ∑' i, ‖w i‖ ≤ N
  continuous : ∀ i, ContinuousOn (Θ i) (Metric.sphere 0 1)
  bound : ∃ S : ι → ℝ, Summable S ∧ ∑' i, S i ≤ N ∧ ∀ i σ, ‖σ‖ = 1 → ‖Θ i σ‖ ≤ S i
  mean_zero : ∀ i, ∫ σ, Θ i (σ : Metric.sphere (0 : Point D) 1) ∂(volume : Measure (Point D)).toSphere = 0
  pairing : ∀ φ : Point D → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ v : Fin (D + 1) → Point D, ∃ p : ι → V,
    (Summable fun i => ‖p i‖) ∧
    (∀ i, Tendsto (fun ε : ℝ => ∫ x in {x | ε < ‖x - a i‖},
      φ x • (‖x - a i‖ ^ D)⁻¹ • Θ i (‖x - a i‖⁻¹ • (x - a i)) v) (𝓝[>] 0) (𝓝 (p i))) ∧
    (-1 : ℝ) ^ (D + 1) • ∫ x, iteratedFDeriv ℝ (D + 1) φ x v • F x =
      (∫ x, φ x • G x v) + (∑' i, φ (a i) • w i v) + ∑' i, p i
```

```lean
def Regularity.Principal.Stmt : Prop :=
  ∀ D m : ℕ, 2 ≤ D → 0 < m →
    (LocalEstimate (Fin m) D m DirichletData (D + 2) fun Ω U ψ N F =>
      ∃ (I : Type) (_ : Countable I) (a : I → Point D) (G : _) (w : _) (Θ : _),
        (∀ i, a i ∈ U ∧ RationalNormal Ω (ψ (a i))) ∧ PrincipalSeries N a G w Θ F) ∧
    LocalEstimate (NeumannIndex (D + 1) m) D m NeumannData (D + 2) fun Ω U ψ N F =>
      ∃ (I : Type) (_ : Countable I) (a : I → Point D) (G : _) (w : _) (Θ : _),
        (∀ i, a i ∈ U ∧ RationalNormal Ω (ψ (a i))) ∧ PrincipalSeries N a G w Θ F
```

## 37. Expansions at rational normals

[`PointExpansion.Rational.Stmt`](../BoundaryLayers/Statements/Main/Points.lean)
(structure paper, Proposition 6.2).

Let $`x_0\in\partial\Omega`$ have the rational normal $`\nu`$. There are smooth functions $`\beta_0,\beta_1,\dots`$ of $`\omega\ne0`$ with $`\beta_0=\bar g(x_0)`$ such that for every $`l\ge0`$

```math
\Big\Vert\bar g(x)-\sum_{i=0}^lr^i\beta_i(\omega)\Big\Vert\le C\Vert g\Vert_{C^{l+1}L^2}N_\nu^lr^{l+1}
```

at the points $`x`$ with normal $`\sqrt{1-r^2}\nu+r\omega`$, where $`\omega`$ is a unit vector orthogonal to $`\nu`$ and $`0\lt r\le1/2`$. The data are differentiable at $`x_0`$ if and only if $`\beta_1`$ is on these unit vectors the restriction of a linear function. One family $`\beta_i`$ serves for all orders $`l`$.

In Lean the points $`x_0`$ and $`x`$ belong to $`\psi(S)`$ for local coordinates $`\psi`$ on $`U`$ and a compact set $`S\subset U`$, and the norm of $`g`$ is taken over a compact neighborhood $`S'\subset U`$ of $`S`$. The constant $`C`$ depends on $`l`$, $`\Omega`$, $`\psi`$, $`S`$, $`S'`$, $`\ell`$ and on a bound for the derivatives of $`A`$ through the order $`o(l)`$, but not on $`x_0`$ and $`\nu`$.

```lean
def RationalEstimate (ι : Type) [Fintype ι] (D m : ℕ)
    (IsData : Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
      BoundaryInput (D + 1) ι → (Point (D + 1) → Vec ι) → Prop) : Prop :=
  ∃ o : ℕ → ℕ, ∀ (Ω : Domain (D + 1)) (U S S' : Set (Point D)) (ψ : Point D → Point (D + 1)) (ell : ℝ),
    BoundaryChart Ω U ψ → IsCompact S → IsCompact S' → S' ⊆ U → S ⊆ interior S' →
    ∃ C : ℕ → ℝ → ℝ, ∀ (A : Coeff (D + 1) m) (g : BoundaryInput (D + 1) ι) χ χstar H gbar v,
      Elliptic ell A → SmoothCoefficients A → SmoothDatum g →
      HasCells A χ χstar H → IsData Ω A H χstar g gbar → ContinuousDatum Ω gbar v →
      ∀ (k : Fin (D + 1) → ℤ), ∀ y₀ ∈ S, PrimitiveVector k → Ω.normal (ψ y₀) = direction k →
        ∃ β : ℕ → Point (D + 1) → Vec ι, (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (β i) {ω | ω ≠ 0}) ∧ (∀ ω, β 0 ω = v (ψ y₀)) ∧
          (∀ (l : ℕ) (M : ℝ), CoefficientBound (o l) M A →
            ∀ ω r, ∀ y ∈ S, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → 0 < r → r ≤ 1 / 2 →
            Ω.normal (ψ y) = nearPoint (direction k) ω r →
            ‖v (ψ y) - ∑ i ∈ Finset.range (l + 1), r ^ i • β i ω‖ ≤
              C l M * chartNorm ψ S' g (l + 1) * ‖lattice k‖ ^ l * r ^ (l + 1)) ∧
          (DifferentiableWithinAt ℝ v (boundary Ω) (ψ y₀) ↔
            ∃ L : Point (D + 1) →L[ℝ] Vec ι, ∀ ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → β 1 ω = L ω)
```

```lean
def PointExpansion.Rational.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → RationalEstimate (Fin m) D m DirichletData ∧
    RationalEstimate (NeumannIndex (D + 1) m) D m NeumannData
```

## 38. Expansions at Diophantine normals

[`PointExpansion.Diophantine.Stmt`](../BoundaryLayers/Statements/Main/Points.lean)
(structure paper, Theorem 1.4 with (1.12) and (1.13)).

Let $`\sigma\gt0`$ and $`0\lt\kappa\le1`$, and let $`\mathcal E_{\kappa,\sigma}`$ be the set of all $`x_0\in\partial\Omega`$ with $`\vert n(x_0)-\nu\vert\ge\kappa N_\nu^{-\sigma}`$ for all rational directions $`\nu`$. There is one function $`G`$ on $`\partial\Omega`$, smooth in all local coordinates, such that for all $`l\ge0`$, all $`x_0\in\mathcal E_{\kappa,\sigma}`$ and all $`x\in\partial\Omega`$

```math
\Vert\bar g(x)-G(x)\Vert\le C\kappa^{-l}\vert x-x_0\vert^{l+1}\Big(\int_{\mathbb T^d}\Vert g(x,\theta)\Vert^2d\theta\Big)^{1/2} .
```

In local coordinates $`\psi`$ on a compact set $`S`$ the derivatives of $`G\circ\psi`$ through order $`l+1`$ are at most $`C'\kappa^{-l}\Vert g\Vert_{C^{l+1}L^2}`$. If $`S`$ is convex, then the Taylor polynomial $`P_l`$ of order $`l`$ of $`G\circ\psi`$ at a point $`y_0\in S`$ with $`\psi(y_0)\in\mathcal E_{\kappa,\sigma}`$ satisfies

```math
\Vert\bar g(\psi(y))-P_l(y)\Vert\le C'\kappa^{-l}\vert y-y_0\vert^{l+1}\Vert g\Vert_{C^{l+1}L^2}\qquad\text{for }y\in S .
```

The function $`G`$ does not depend on $`l`$, on the point $`x_0`$ and on the coordinates. The constants do not depend on $`\kappa`$, $`x_0`$ and $`g`$, and they use only finitely many derivatives of $`A`$.

```lean
def diophantineSet {d : ℕ} (Ω : Domain d) (κ σ : ℝ) : Set (Point d) :=
  {x | x ∈ boundary Ω ∧ ∀ k, PrimitiveVector k → κ * ‖lattice k‖ ^ (-σ) ≤ ‖Ω.normal x - direction k‖}

def DiophantineEstimate (ι : Type) [Fintype ι] (D m : ℕ)
    (IsData : Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
      BoundaryInput (D + 1) ι → (Point (D + 1) → Vec ι) → Prop) : Prop :=
  ∀ σ : ℝ, 0 < σ → ∃ r : ℕ → ℕ, ∀ (Ω : Domain (D + 1)) (ell : ℝ),
    ∃ (C : ℕ → ℝ → ℝ) (C' : Set (Point D) → (Point D → Point (D + 1)) → ℕ → ℝ → ℝ),
    ∀ (κ : ℝ) (A : Coeff (D + 1) m) (g : BoundaryInput (D + 1) ι) χ χstar H gbar v, 0 < κ → κ ≤ 1 →
      Elliptic ell A → SmoothCoefficients A → SmoothDatum g → HasCells A χ χstar H → IsData Ω A H χstar g gbar →
      ContinuousDatum Ω gbar v →
      ∃ G : Point (D + 1) → Vec ι, (∀ U ψ, BoundaryChart (D := D) Ω U ψ → ContDiffOn ℝ (⊤ : ℕ∞) (G ∘ ψ) U) ∧
        ∀ (l : ℕ) (M : ℝ), CoefficientBound (r l) M A →
          (∀ x₀ ∈ diophantineSet Ω κ σ, ∀ x ∈ boundary Ω,
            ‖v x - G x‖ ≤ C l M * (κ ^ l)⁻¹ * ‖x - x₀‖ ^ (l + 1) * √(∫ θ, ‖g (x, θ)‖ ^ 2 ∂torus (D + 1))) ∧
          ∀ U S ψ, BoundaryChart (D := D) Ω U ψ → IsCompact S → S ⊆ U →
            (∀ j ≤ l + 1, ∀ y ∈ S,
              ‖iteratedFDeriv ℝ j (G ∘ ψ) y‖ ≤ C' S ψ l M * (κ ^ l)⁻¹ * chartNorm ψ S g (l + 1)) ∧
            (Convex ℝ S → ∀ y₀ ∈ S, ψ y₀ ∈ diophantineSet Ω κ σ → ∀ y ∈ S,
              ‖v (ψ y) - ∑ i ∈ Finset.range (l + 1),
                  ((Nat.factorial i : ℝ))⁻¹ • iteratedFDeriv ℝ i (G ∘ ψ) y₀ (fun _ => y - y₀)‖ ≤
                C' S ψ l M * (κ ^ l)⁻¹ * ‖y - y₀‖ ^ (l + 1) * chartNorm ψ S g (l + 1))
```

```lean
def PointExpansion.Diophantine.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → DiophantineEstimate (Fin m) D m DirichletData ∧
    DiophantineEstimate (NeumannIndex (D + 1) m) D m NeumannData
```

## 39. Almost every normal is Diophantine

[`PointExpansion.Measure.Stmt`](../BoundaryLayers/Statements/Main/Points.lean)
(structure paper, Section 1.4, after (1.10)).

For $`\sigma\gt d/D`$ there is a constant $`C`$, which depends on $`\Omega`$ and $`\sigma`$, such that the surface measure of $`\partial\Omega\setminus\mathcal E_{\kappa,\sigma}`$ is at most $`C\kappa^D`$ for $`0\lt\kappa\le1`$. Hence almost every point of $`\partial\Omega`$ belongs to one of the sets $`\mathcal E_{\kappa,\sigma}`$.

```lean
def PointExpansion.Measure.Stmt : Prop :=
  ∀ (D : ℕ) (Ω : Domain (D + 1)) (σ : ℝ), 1 ≤ D → ((D : ℝ) + 1) / D < σ →
    (∃ C : ℝ, ∀ κ, 0 < κ → κ ≤ 1 →
      surface Ω (boundary Ω \ diophantineSet Ω κ σ) ≤ ENNReal.ofReal (C * κ ^ D)) ∧
    ∀ᵐ x ∂surface Ω, ∃ κ, 0 < κ ∧ κ ≤ 1 ∧ x ∈ diophantineSet Ω κ σ
```

## 40. The cone formula for the Dirichlet layers

[`ConeFormula.Dirichlet.Stmt`](../BoundaryLayers/Statements/Main/Cones.lean)
(structure paper, Theorem 7.1, Dirichlet problem).

Let $`f,f'`$ be smooth periodic functions, and for a good normal $`n`$ let $`v`$ be the layer with the boundary values $`f`$. The mean

```math
h(n)=\langle f'\cdot(n\cdot A\nabla v)\rangle
```

of its boundary flux against $`f'`$ has a continuous extension to all $`n\in\mathbb S^{d-1}`$. Let $`\nu`$ be a rational direction, let $`\varphi`$ be the limit of the layer at $`\nu`$ with the boundary values $`f`$, and let $`\varphi'`$ be the one for the adjoint coefficient and $`f'`$. Then there are a linear function $`L`$ and a constant $`C`$ such that for all unit vectors $`\omega`$ orthogonal to $`\nu`$ and $`0\lt r\le1/2`$

```math
\vert h(\sqrt{1-r^2}\nu+r\omega)-h(\nu)-r(L\omega+E(\omega))\vert\le Cr^2,\qquad
E(\omega)=\langle\varphi'\cdot\mathcal N_\omega\varphi\rangle .
```

Here $`E(\omega)`$ is the mean energy `ValueEnergy` for the boundary values $`\varphi`$ and $`\varphi'`$.

The statement also gives the other terms of the theorem in the paper. The linear part is the form in Green's identity for the two layers $`v,v'`$ at the direction $`\nu`$,

```math
L\omega=-\int_0^\infty\langle\partial_\tau v'\cdot(\omega\cdot A\nabla v)+(\omega\cdot A^*\nabla v')\cdot\partial_\tau v\rangle dt ,
```

where $`\partial_\tau`$ is the derivative in the depth at a fixed point of the coefficient, that is, in the direction $`(\nu,1)`$ of the variables $`(\theta,t)`$. The energy is the sum of the energies of the modes $`ck`$, $`c\in\mathbb Z`$,

```math
E(\omega)=\sum_{c\in\mathbb Z}2\pi\vert ck\vert\overline{\varphi'_c}\cdot\Lambda_c(\omega)\varphi_c ,
```

where $`\varphi_c`$ and $`\varphi'_c`$ are the Fourier coefficients and $`\Lambda_c(\omega)`$ is the Dirichlet-to-Neumann matrix `symbol` for the frequency $`-\mathrm{sgn}(c)\omega`$. `HasSum` for complex numbers contains the absolute convergence.

```lean
def layerGreen (A : Coeff d m) (ν ω : Point d) (v v' : LiftFunction d m) : ℝ :=
  -∫ t in Ioi (0 : ℝ), average fun θ =>
    inner ℝ (fderiv ℝ v' (θ, t) (ν, 1)) (∑ i, ω i • liftFlux A ν v i (θ, t)) +
    inner ℝ (∑ i, ω i • liftFlux (adjoint A) ν v' i (θ, t)) (fderiv ℝ v (θ, t) (ν, 1))

def valueTerm (H : Tensor d m) (k : Fin d → ℤ) (φ ψ : Field d m) (ω : Point d) (c : ℤ) : ℂ :=
  ‖phaseFreq (c • k)‖ * inner ℂ (phaseSlice ψ (c • k))
    (symbol (tensorMap H) (direction k) (slowFreq c ω) (phaseSlice φ (c • k)))
```

```lean
def ConeFormula.Dirichlet.Stmt : Prop :=
  ∀ (D m : ℕ) (ell : ℝ) (A : Coeff (D + 1) m) (χ χstar : Corrector (D + 1) m) (H : Tensor (D + 1) m)
    (f f' : Field (D + 1) m), 1 ≤ D → Elliptic ell A → SmoothCoefficients A →
    HasCells A χ χstar H → TorusSmooth f → TorusSmooth f' →
    ∃ h : Point (D + 1) → ℝ, ContinuousOn h (Metric.sphere 0 1) ∧
      (∀ n v, Diophantine n → DirichletLift A n f v → h n = average fun θ => inner ℝ (f' θ) (traceFlux A n v θ)) ∧
      ∀ k : Fin (D + 1) → ℤ, PrimitiveVector k →
      ∃ φ φ', LayerLimit A (direction k) f φ ∧ LayerLimit (adjoint A) (direction k) f' φ' ∧
      ∃ (E : Point (D + 1) → ℝ) (L : Point (D + 1) →L[ℝ] ℝ) (C : ℝ),
        (∀ v v', DirichletLift A (direction k) f v → DirichletLift (adjoint A) (direction k) f' v' →
          ∀ ω, L ω = layerGreen A (direction k) ω v v') ∧
        ∀ ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → ValueEnergy H k φ φ' ω (E ω) ∧
          HasSum (valueTerm H k φ φ' ω) (E ω : ℂ) ∧
          ∀ r, 0 < r → r ≤ 1 / 2 →
            |h (nearPoint (direction k) ω r) - (h (direction k) + r * (L ω + E ω))| ≤ C * r ^ 2
```

## 41. The cone formula for the Neumann layers

[`ConeFormula.Neumann.Stmt`](../BoundaryLayers/Statements/Main/Cones.lean)
(structure paper, Theorem 7.1, Neumann problem).

Now let $`g=(g_{ij})`$ and $`g'=(g'_{ij})`$ be smooth periodic arrays, and for a good normal $`n`$ let $`v`$ be the layer with mean zero on the boundary and with the flux $`\sum T_{ij}(n)\cdot\nabla g_{ij}`$. The function

```math
h(n)=\Big\langle\Big(\sum_{i,j}T_{ij}(n)\cdot\nabla g'_{ij}\Big)\cdot v(\cdot,0)\Big\rangle
```

has the same properties as the one of theorem 40. In the energy $`E(\omega)`$ the solution of the homogenized equation is determined by its flux. This flux is the divergence along the boundary of the total current $`J`$ of the layer at $`\nu`$, evaluated at the slowly varying position. The test is the divergence of the current $`J'`$ of the layer for the adjoint coefficient and $`g'`$. Thus $`E(\omega)`$ is `FluxEnergy H k J J' ω`.

The statement also gives the other terms of the theorem in the paper. Let $`v,v'`$ be the two layers at the direction $`\nu`$. Then

```math
L\omega=\Big\langle\Big(\sum_{i,j}T_{ij}(\omega)\cdot\nabla g'_{ij}\Big)\cdot v(\cdot,0)\Big\rangle
+\Big\langle v'(\cdot,0)\cdot\Big(\sum_{i,j}T_{ij}(\omega)\cdot\nabla g_{ij}\Big)\Big\rangle-\mathcal G_\omega(v,v') ,
```

where $`\mathcal G_\omega`$ is the form `layerGreen` of theorem 40, and $`T_{ij}(\omega)=\omega_ie_j-\omega_je_i`$. The energy is the sum of the absolutely convergent series with the terms

```math
2\pi\vert ck\vert\overline{q'_c}\cdot\Lambda_c(\omega)^{-1}q_c,\qquad q_c=i\xi_c\cdot J_c,\quad\xi_c=-\mathrm{sgn}(c)\omega ,
```

where $`J_c`$ are the Fourier coefficients of the current.

```lean
def fluxMode (k : Fin d → ℤ) (J : Point d → Vec (Fin d × Fin m)) (ω : Point d) (c : ℤ) : PhaseVec (Fin m) :=
  Complex.I • phaseContract (slowFreq c ω) (phaseSlice J (c • k))

def traceMode (H : Tensor d m) (k : Fin d → ℤ) (J : Point d → Vec (Fin d × Fin m)) (ω : Point d) (c : ℤ) :
    PhaseVec (Fin m) :=
  ContinuousLinearMap.inverse (symbol (tensorMap H) (direction k) (slowFreq c ω)) (fluxMode k J ω c)

def fluxTerm (H : Tensor d m) (k : Fin d → ℤ) (J J' : Point d → Vec (Fin d × Fin m)) (ω : Point d) (c : ℤ) : ℂ :=
  ‖phaseFreq (c • k)‖ * inner ℂ (fluxMode k J' ω c) (traceMode H k J ω c)
```

```lean
def ConeFormula.Neumann.Stmt : Prop :=
  ∀ (D m : ℕ) (ell : ℝ) (A : Coeff (D + 1) m) (χ χstar : Corrector (D + 1) m) (H : Tensor (D + 1) m)
    (g g' : Fin (D + 1) → Fin (D + 1) → Field (D + 1) m), 1 ≤ D → Elliptic ell A → SmoothCoefficients A →
    HasCells A χ χstar H → (∀ i j, TorusSmooth (g i j)) → (∀ i j, TorusSmooth (g' i j)) →
    ∃ h : Point (D + 1) → ℝ, ContinuousOn h (Metric.sphere 0 1) ∧
      (∀ n v, Diophantine n → NeumannLift A n (liftTangentDatum n g) v →
        h n = average fun θ => inner ℝ (liftTangentDatum n g' θ) (v (θ, 0))) ∧
      ∀ k : Fin (D + 1) → ℤ, PrimitiveVector k →
      ∃ J J', LayerCurrent A (direction k) g J ∧ LayerCurrent (adjoint A) (direction k) g' J' ∧
      ∃ (E : Point (D + 1) → ℝ) (L : Point (D + 1) →L[ℝ] ℝ) (C : ℝ),
        (∀ v v', NeumannLift A (direction k) (liftTangentDatum (direction k) g) v →
          NeumannLift (adjoint A) (direction k) (liftTangentDatum (direction k) g') v' →
          ∀ ω, L ω = average (fun θ => inner ℝ (liftTangentDatum ω g' θ) (v (θ, 0))) +
            average (fun θ => inner ℝ (v' (θ, 0)) (liftTangentDatum ω g θ)) - layerGreen A (direction k) ω v v') ∧
        ∀ ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → FluxEnergy H k J J' ω (E ω) ∧
          HasSum (fluxTerm H k J J' ω) (E ω : ℂ) ∧
          ∀ r, 0 < r → r ≤ 1 / 2 →
            |h (nearPoint (direction k) ω r) - (h (direction k) + r * (L ω + E ω))| ≤ C * r ^ 2
```

## 42. The cones of the homogenized Dirichlet data

[`ConeData.Dirichlet.Stmt`](../BoundaryLayers/Statements/Main/Cones.lean)
(structure paper, Theorem 1.5).

Let $`x_0\in\partial\Omega`$ have the rational normal $`\nu`$. Let $`\varphi`$ be the limit of the layer at $`\nu`$ with the boundary values $`g(x_0,\cdot)`$, and for $`\beta=1,\dots,m`$ let $`\varphi'_\beta`$ be the limit of the layer for the adjoint coefficient with the boundary values $`-\sum_l\nu_l\chi^*_{l\beta}`$, where $`\chi^*`$ are the adjoint correctors. Then

```math
\bar g(x)=\bar g(x_0)+r(L\omega+E(\omega))+O(r^2),\qquad
E(\omega)=\widehat A_{\nu\nu}^{-1}\big(\langle\varphi'_\beta\cdot\mathcal N_\omega\varphi\rangle\big)_{\beta=1,\dots,m}
```

at the points $`x`$ with normal $`\sqrt{1-r^2}\nu+r\omega`$, uniformly for $`0\lt r\le1/2`$, with a linear function $`L`$. The means are the energies `ValueEnergy`. The data have a kink at $`x_0`$ if and only if $`E`$ is not the restriction of a linear function to the unit vectors orthogonal to $`\nu`$. For a scalar equation with a symmetric coefficient there is a kink if and only if $`E(\omega)\ne0`$ for some $`\omega`$. The first two assertions about $`E`$ are `ConeExpansion`:

```lean
def ConeExpansion {ι : Type*} [Fintype ι] (Ω : Domain d) (v : Point d → Vec ι) (k : Fin d → ℤ) (x₀ : Point d)
    (E : Point d → Vec ι) : Prop :=
  (∃ (L : Point d →L[ℝ] Vec ι) (C : ℝ), ∀ ω r, ∀ x ∈ boundary Ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → 0 < r →
    r ≤ 1 / 2 → Ω.normal x = nearPoint (direction k) ω r → ‖v x - v x₀ - r • (L ω + E ω)‖ ≤ C * r ^ 2) ∧
  (DifferentiableWithinAt ℝ v (boundary Ω) x₀ ↔
    ∃ L : Point d →L[ℝ] Vec ι, ∀ ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → E ω = L ω)
```

```lean
def ConeData.Dirichlet.Stmt : Prop :=
  ∀ (D m : ℕ) (Ω : Domain (D + 1)) (ell : ℝ) (A : Coeff (D + 1) m) (g : BoundaryInput (D + 1) (Fin m)) χ χstar H gbar v
    (k : Fin (D + 1) → ℤ) (x₀ : Point (D + 1)), 1 ≤ D → Elliptic ell A → SmoothCoefficients A → SmoothDatum g →
    HasCells A χ χstar H → DirichletData Ω A H χstar g gbar → ContinuousDatum Ω gbar v → PrimitiveVector k →
    x₀ ∈ boundary Ω → Ω.normal x₀ = direction k →
    ∃ (φ : Field (D + 1) m) (φ' : Fin m → Field (D + 1) m) (E₀ E : Point (D + 1) → Value m),
      LayerLimit A (direction k) (fun θ => g (x₀, θ)) φ ∧
      (∀ β, LayerLimit (adjoint A) (direction k) (fun θ => -∑ l, direction k l • χstar l β θ) (φ' β)) ∧
      (∀ ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → (∀ β, ValueEnergy H k φ (φ' β) ω (E₀ ω β)) ∧
        E ω = vec ((normalBlock H (direction k))⁻¹.mulVec (E₀ ω))) ∧
      ConeExpansion Ω v k x₀ E ∧
      (m = 1 → adjoint A = A → (DifferentiableWithinAt ℝ v (boundary Ω) x₀ ↔
        ∀ ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → E ω = 0))
```

## 43. The cones of the homogenized Neumann data

[`ConeData.Neumann.Stmt`](../BoundaryLayers/Statements/Main/Cones.lean)
(structure paper, Section 7, (7.6)).

The entries of the array $`\bar g`$ are $`\bar g_{jl}\in\mathbb R^m`$. The assertions of theorem 42 hold with

```math
E(\omega)_{jl}=-\Big(\sum_i\nu_i\widehat A_{ji}\Big)\widehat A_{\nu\nu}^{-1}\big(E_0(\omega)_{l\beta}\big)_{\beta=1,\dots,m} ,
```

where $`E_0(\omega)_{l\beta}`$ is the energy `FluxEnergy` for two currents at $`\nu`$. The first one belongs to the layer with the flux $`\sum T_{ij}\cdot\nabla g_{ij}(x_0,\cdot)`$. The second one belongs to the adjoint layer in the definition of the data, whose flux is the column $`\beta`$ of $`\sum_i\nu_i\widehat A_{li}^{\mathsf T}-\nu\cdot A^*\nabla(P_l+\chi^*_l)`$. The current is defined for a flux which is written as $`\sum T_{ij}\cdot\nabla b_{ij}`$. The statement gives smooth periodic functions $`b`$ for which this holds at every normal.

```lean
def ConeData.Neumann.Stmt : Prop :=
  ∀ (D m : ℕ) (Ω : Domain (D + 1)) (ell : ℝ) (A : Coeff (D + 1) m) (g : BoundaryInput (D + 1) (NeumannIndex (D + 1) m))
    χ χstar H gbar v (k : Fin (D + 1) → ℤ) (x₀ : Point (D + 1)), 1 ≤ D → Elliptic ell A → SmoothCoefficients A →
    SmoothDatum g → HasCells A χ χstar H → NeumannData Ω A H χstar g gbar → ContinuousDatum Ω gbar v →
    PrimitiveVector k → x₀ ∈ boundary Ω → Ω.normal x₀ = direction k →
    ∃ (b : Fin (D + 1) → Fin m → Fin (D + 1) → Fin (D + 1) → Field (D + 1) m)
      (J : Point (D + 1) → Vec (Fin (D + 1) × Fin m))
      (J' : Fin (D + 1) → Fin m → Point (D + 1) → Vec (Fin (D + 1) × Fin m))
      (E₀ : Point (D + 1) → Fin (D + 1) → Value m) (E : Point (D + 1) → Vec (NeumannIndex (D + 1) m)),
      (∀ l β i j, TorusSmooth (b l β i j)) ∧
      (∀ l β n θ, ‖n‖ = 1 → liftTangentDatum n (b l β) θ = neumannLiftDatum A H χstar n l β θ) ∧
      LayerCurrent A (direction k) (fun i j θ => vec fun α => g (x₀, θ) (i, j, α)) J ∧
      (∀ l β, LayerCurrent (adjoint A) (direction k) (b l β) (J' l β)) ∧
      (∀ ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → (∀ l β, FluxEnergy H k J (J' l β) ω (E₀ ω l β)) ∧
        E ω = vec fun a => -(neumannPrefactor H (direction k) a.1).mulVec (E₀ ω a.2.1) a.2.2) ∧
      ConeExpansion Ω v k x₀ E ∧
      (m = 1 → adjoint A = A → (DifferentiableWithinAt ℝ v (boundary Ω) x₀ ↔
        ∀ ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → E ω = 0))
```

## 44. The Dirichlet-to-Neumann matrix for a scalar equation

[`SymbolScalar.Stmt`](../BoundaryLayers/Statements/Main/Cones.lean)
(structure paper, (1.16)).

Let $`m=1`$, let the constant matrix $`H`$ be elliptic and symmetric, and let $`n`$ and $`\xi`$ be orthogonal unit vectors. The Dirichlet-to-Neumann matrix for the frequency $`\xi`$ in a half-space with outer normal $`n`$ is the number

```math
\Lambda=\sqrt{(n\cdot Hn)(\xi\cdot H\xi)-(n\cdot H\xi)^2} .
```

It is an even function of $`\xi`$. In Lean `symbol` is defined by the decaying solutions of the equation in the depth, for systems of any size.

```lean
def SymbolScalar.Stmt : Prop :=
  ∀ (d : ℕ) (ell : ℝ) (H : Tensor d 1) (n ξ : Point d), Elliptic ell (fun _ : Point d => H) → (∀ i j, H i j = H j i) →
    ‖n‖ = 1 → ‖ξ‖ = 1 → inner ℝ n ξ = 0 →
    symbol (tensorMap H) n ξ = ((√((∑ i, ∑ j, n i * H i j 0 0 * n j) * (∑ i, ∑ j, ξ i * H i j 0 0 * ξ j) -
      (∑ i, ∑ j, n i * H i j 0 0 * ξ j) ^ 2) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (PhaseVec (Fin 1))
```

## 45. Kinks at every rational normal

[`KinksEverywhere.Stmt`](../BoundaryLayers/Statements/Main/Points.lean)
(structure paper, Theorem 1.6).

Let $`\Omega`$ be the unit ball in dimension $`d\ge2`$ and $`m=1`$. Let $`a`$ be a smooth periodic function with $`\vert a\vert\le S`$, all of whose Fourier coefficients of nonzero frequency are different from zero, and let $`u\in\mathbb R^d`$ be orthogonal to no nonzero lattice vector. Consider

```math
A=(1+\eta a)I,\qquad g=-u\cdot\nabla a,\qquad g_{il}=-u_l\partial_ia ,
```

where $`g`$ is the Dirichlet datum and $`(g_{il})`$ is the array of the Neumann data. There is a countable set $`Z\subset\mathbb R`$ such that the following holds for all $`\eta\notin Z`$ with $`\vert\eta\vert S\lt1/2`$. The coefficient is elliptic and smooth, and the correctors and both homogenized data exist. At every rational direction, which is a point of the unit sphere, neither of the two data has a representative which is differentiable along the sphere. There is a bounded function $`h`$ which is the homogenized Neumann datum $`\sum T_{il}\cdot\nabla\bar g_{il}`$ in the weak sense, and no function equal to $`h`$ almost everywhere is continuous at a rational direction.

The set $`Z`$ is the same for both problems and for all rational directions. The statement also asserts that there is a `Domain` whose interior is the unit ball, and that the data are smooth.

```lean
def denseCoefficient {d : ℕ} (a : Point d → ℝ) (η : ℝ) : Coeff d 1 := Kink.isotropic fun y => 1 + η * a y

def denseDirichlet {d : ℕ} (a : Point d → ℝ) (u : Point d) : BoundaryInput d (Fin 1) := fun z =>
  vec fun _ => -fderiv ℝ a z.2 u

def denseNeumann {d : ℕ} (a : Point d → ℝ) (u : Point d) : BoundaryInput d (NeumannIndex d 1) := fun z =>
  vec fun b => -(u b.2.1 * fderiv ℝ a z.2 (basis b.1))

def WeakTangentialDatum {d m : ℕ} (Ω : Domain d) (gbar : Point d → Vec (NeumannIndex d m)) (h : Field d m) : Prop :=
  MemLp h ⊤ (surface Ω) ∧ ∀ φ : Field d m, ContDiff ℝ (⊤ : ℕ∞) φ →
    ∫ x, inner ℝ (h x) (φ x) ∂surface Ω = neumannBoundary Ω 0 gbar φ

def NoDerivativeAt {d : ℕ} {ι : Type*} [Fintype ι] (Ω : Domain d)
    (u : Point d → Vec ι) (p : Point d) : Prop :=
  ∀ v : Point d → Vec ι, v =ᵐ[surface Ω] u → ¬ DifferentiableWithinAt ℝ v (boundary Ω) p
```

```lean
def KinksEverywhere.Stmt : Prop :=
  ∀ (D : ℕ) (a : Point (D + 1) → ℝ) (u : Point (D + 1)) (S : ℝ), 1 ≤ D → TorusSmooth a → (∀ y, |a y| ≤ S) →
    (∀ j : Fin (D + 1) → ℤ, j ≠ 0 → cellCoeff (fun y => (a y : ℂ)) j ≠ 0) →
    (∀ j : Fin (D + 1) → ℤ, j ≠ 0 → inner ℝ u (lattice j) ≠ 0) →
    (∃ Ω : Domain (D + 1), Ω.interior = Metric.ball 0 1) ∧ SmoothDatum (denseDirichlet a u) ∧
    SmoothDatum (denseNeumann a u) ∧ ∃ Z : Set ℝ, Z.Countable ∧ ∀ η ∉ Z, |η| * S < 1 / 2 →
      (∃ ell, Elliptic ell (denseCoefficient a η)) ∧ SmoothCoefficients (denseCoefficient a η) ∧
      ∃ χ χstar H, HasCells (denseCoefficient a η) χ χstar H ∧
        ∀ Ω : Domain (D + 1), Ω.interior = Metric.ball 0 1 → ∃ gD gN h,
          DirichletData Ω (denseCoefficient a η) H χstar (denseDirichlet a u) gD ∧
          NeumannData Ω (denseCoefficient a η) H χstar (denseNeumann a u) gN ∧ WeakTangentialDatum Ω gN h ∧
          ∀ k, PrimitiveVector k → NoDerivativeAt Ω gD (direction k) ∧ NoDerivativeAt Ω gN (direction k) ∧
            ∀ h', h' =ᵐ[surface Ω] h → ¬ ContinuousWithinAt h' (boundary Ω) (direction k)
```

## 46. The boundary values of the Neumann layers near a rational direction

[`ConeTrace.Neumann.Stmt`](../BoundaryLayers/Statements/Main/Cones.lean)
(structure paper, Proposition 7.2).

Let $`g=(g_{ij})`$ be a smooth periodic array and $`\nu`$ a rational direction. For a good normal $`n=\sqrt{1-r^2}\nu+r\omega`$ let $`v_n`$ be the layer with the flux $`\sum T_{ij}(n)\cdot\nabla g_{ij}`$, and let $`v_0`$ be the one at $`\nu`$. Let $`J`$ be the total current of $`v_0`$. For every $`s\ge0`$ there is a constant $`C`$ such that for $`j\le s`$ and all unit vectors $`\omega`$ orthogonal to $`\nu`$ and $`0\lt r\le1/2`$

```math
\Vert\nabla_\theta^j\big(v_n(\theta,0)-v_0(\theta,0)-\Phi_\omega(\theta)\big)\Vert\le Cr,\qquad
\Phi_\omega(\theta)=\sum_{c\in\mathbb Z}\Lambda_c(\omega)^{-1}q_c(\omega)e^{2\pi ick\cdot\theta} .
```

So the boundary values of the layers in general do not tend to those of the layer at $`\nu`$. The difference $`\Phi_\omega`$ is a function of $`\nu\cdot\theta`$, and it depends on the direction from which the normal tends to $`\nu`$. It is the boundary value of the slowly varying solution whose energy occurs in theorem 41. The terms are `traceMode`, with $`q_c=i\xi_c\cdot J_c`$ as in theorem 41, and the series converges absolutely. All layers have mean zero on the boundary, so there is no additive constant.

```lean
def ConeTrace.Neumann.Stmt : Prop :=
  ∀ (D m : ℕ) (ell : ℝ) (A : Coeff (D + 1) m) (χ χstar : Corrector (D + 1) m) (H : Tensor (D + 1) m)
    (g : Fin (D + 1) → Fin (D + 1) → Field (D + 1) m) (k : Fin (D + 1) → ℤ), 1 ≤ D → Elliptic ell A →
    SmoothCoefficients A → HasCells A χ χstar H → (∀ i j, TorusSmooth (g i j)) → PrimitiveVector k →
    ∃ J v₀, LayerCurrent A (direction k) g J ∧ NeumannLift A (direction k) (liftTangentDatum (direction k) g) v₀ ∧
    ∃ Φ : Point (D + 1) → Field (D + 1) m,
      (∀ ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → PlaneFunction (direction k) (Φ ω) ∧
        ∀ θ, HasSum (fun c : ℤ => Complex.exp ((inner ℝ (phaseFreq (c • k)) θ : ℝ) * Complex.I) • traceMode H k J ω c)
          (WithLp.toLp 2 fun α => (Φ ω θ α : ℂ))) ∧
      ∀ s : ℕ, ∃ C : ℝ, ∀ ω r v, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → 0 < r → r ≤ 1 / 2 →
        Diophantine (nearPoint (direction k) ω r) →
        NeumannLift A (nearPoint (direction k) ω r) (liftTangentDatum (nearPoint (direction k) ω r) g) v →
        ∀ j ≤ s, ∀ θ, ‖iteratedFDeriv ℝ j (fun y => v (y, 0) - (v₀ (y, 0) + Φ ω y)) θ‖ ≤ C * r
```

## 47. Expansions of the kernels

[`PointExpansion.Kernels.Stmt`](../BoundaryLayers/Statements/Main/Points.lean)
(structure paper, Section 6, after Proposition 6.2).

The kernel $`K(n,y)`$ of each of the two problems has at every rational direction $`\nu`$ expansions of every order,

```math
\Big\Vert\nabla_y^s\Big(K(\sqrt{1-r^2}\nu+r\omega,y)-\sum_{i=0}^lr^i\beta_i(\omega,y)\Big)\Big\Vert\le C(l,s)N_\nu^lr^{l+1}
```

for all $`l,s\ge0`$, all $`y`$, all unit vectors $`\omega`$ orthogonal to $`\nu`$ and $`0\lt r\le1/2`$. The functions $`\beta_i`$ are smooth in $`\omega\ne0`$ and $`y`$ and periodic in $`y`$, and $`\beta_0=K(\nu,\cdot)`$. One family $`\beta_i`$ serves for all $`l`$ and $`s`$. The kernel is differentiable in $`n`$ at every unit vector which is not a rational direction, and at $`\nu`$ if and only if $`\beta_1`$ is linear in $`\omega`$. Differentiability is meant with all derivatives in $`y`$, uniformly in $`y`$. The constants depend on the coefficient only through $`\ell`$ and a bound for finitely many derivatives. The kernel is continuous and represents the homogenized data of all domains and all data, as in theorems 28 and 29.

```lean
def PhaseDifferentiableAt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (K : Point d → Point d → W)
    (n₀ : Point d) : Prop :=
  ∃ L : Point d →ₗ[ℝ] (Point d → W), (∀ w, TorusSmooth (L w)) ∧
    ∀ (s : ℕ) (ε : ℝ), 0 < ε → ∃ δ > 0, ∀ n, ‖n‖ = 1 → ‖n - n₀‖ ≤ δ → ∀ y,
      ‖iteratedFDeriv ℝ s (fun y => K n y - K n₀ y - L (n - n₀) y) y‖ ≤ ε * ‖n - n₀‖

def PhaseExpansion {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (C : ℕ → ℕ → ℝ)
    (K : Point d → Point d → W) : Prop :=
  (∀ n, ‖n‖ = 1 → TorusSmooth (K n)) ∧
  (∀ k, PrimitiveVector k → ∃ β : ℕ → Point d → Point d → W,
    (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Point d × Point d => β i z.1 z.2) ({ω | ω ≠ 0} ×ˢ univ)) ∧
    (∀ i ω, Periodic (β i ω)) ∧ (∀ ω, β 0 ω = K (direction k)) ∧
    (∀ l s ω r y, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → 0 < r → r ≤ 1 / 2 →
      ‖iteratedFDeriv ℝ s
          (fun y => K (nearPoint (direction k) ω r) y - ∑ i ∈ Finset.range (l + 1), r ^ i • β i ω y) y‖ ≤
        C l s * ‖lattice k‖ ^ l * r ^ (l + 1)) ∧
    (PhaseDifferentiableAt K (direction k) ↔
      ∃ L : Point d →ₗ[ℝ] (Point d → W), ∀ ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → β 1 ω = L ω)) ∧
  ∀ n, ‖n‖ = 1 → (∀ k, PrimitiveVector k → n ≠ direction k) → PhaseDifferentiableAt K n
```

```lean
def KernelPhaseEstimate (ι : Type) [Fintype ι] (D m : ℕ)
    (IsData : Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
      BoundaryInput (D + 1) ι → (Point (D + 1) → Vec ι) → Prop) : Prop :=
  ∃ o : ℕ → ℕ → ℕ, ∀ ell : ℝ, ∃ C : ℕ → ℕ → ℝ → ℝ, ∀ (M : ℕ → ℝ) (A : Coeff (D + 1) m) χ χstar H,
    Elliptic ell A → SmoothCoefficients A → (∀ i, CoefficientBound i (M i) A) → HasCells A χ χstar H →
    ∃ K : Point (D + 1) → Point (D + 1) → Vec (ι × ι),
      ContinuousOn (fun z : Point (D + 1) × Point (D + 1) => K z.1 z.2) (Metric.sphere 0 1 ×ˢ univ) ∧
      PhaseExpansion (fun l s => C l s (M (o l s))) K ∧
      ∀ (Ω : Domain (D + 1)) (g : BoundaryInput (D + 1) ι) gbar, SmoothDatum g → IsData Ω A H χstar g gbar →
        gbar =ᵐ[surface Ω] fun x => kernelMean K g (Ω.normal x) x
```

```lean
def PointExpansion.Kernels.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → KernelPhaseEstimate (Fin m) D m DirichletData ∧
    KernelPhaseEstimate (NeumannIndex (D + 1) m) D m NeumannData
```

## 48. Expansions of the layers

[`PointExpansion.Layers.Stmt`](../BoundaryLayers/Statements/Main/Points.lean)
(structure paper, Section 6, after Proposition 6.2).

For fixed inputs the boundary quantities of the layers have the expansions of theorem 47, as functions of the normal. In the Dirichlet problem the quantities are the boundary flux $`n\cdot A\nabla v`$ of the layer with the boundary values $`f`$, and its mean against a second function $`f'`$. In the Neumann problem they are the tangential derivatives $`T_{ij}\cdot\nabla v(\cdot,0)`$ of the boundary values of the layer with the flux $`\sum T_{ij}\cdot\nabla g_{ij}`$, and the mean of $`v(\cdot,0)`$ against $`\sum T_{ij}\cdot\nabla g'_{ij}`$. They are defined at the good normals, and the statement gives functions of all unit vectors which are equal to them there. The means do not depend on the phase. The numbers $`M_i`$ bound the derivatives of the coefficient and of the inputs through order $`i`$.

```lean
def LayerPhaseEstimate (D m : ℕ) : Prop :=
  ∃ o : ℕ → ℕ → ℕ, ∀ ell : ℝ, ∃ C : ℕ → ℕ → ℝ → ℝ, ∀ (M : ℕ → ℝ) (A : Coeff (D + 1) m),
    Elliptic ell A → SmoothCoefficients A → (∀ i, CoefficientBound i (M i) A) →
    (∀ f f' : Field (D + 1) m, TorusSmooth f → TorusSmooth f' →
      (∀ i, CellJetBound i (M i) f ∧ CellJetBound i (M i) f') →
      ∃ (K : Point (D + 1) → Field (D + 1) m) (h : Point (D + 1) → ℝ),
        PhaseExpansion (fun l s => C l s (M (o l s))) K ∧
        PhaseExpansion (fun l s => C l s (M (o l s))) (fun n (_ : Point (D + 1)) => h n) ∧
        ∀ n v, Diophantine n → DirichletLift A n f v → K n = traceFlux A n v ∧
          h n = average fun θ => inner ℝ (f' θ) (traceFlux A n v θ)) ∧
    ∀ g g' : Fin (D + 1) → Fin (D + 1) → Field (D + 1) m,
      (∀ i j, TorusSmooth (g i j)) → (∀ i j, TorusSmooth (g' i j)) →
      (∀ a i j, CellJetBound a (M a) (g i j) ∧ CellJetBound a (M a) (g' i j)) →
      ∃ (K : Point (D + 1) → Point (D + 1) → Vec (NeumannIndex (D + 1) m)) (h : Point (D + 1) → ℝ),
        PhaseExpansion (fun l s => C l s (M (o l s))) K ∧
        PhaseExpansion (fun l s => C l s (M (o l s))) (fun n (_ : Point (D + 1)) => h n) ∧
        ∀ n v, Diophantine n → NeumannLift A n (liftTangentDatum n g) v → K n = traceTangents n v ∧
          h n = average fun θ => inner ℝ (liftTangentDatum n g' θ) (v (θ, 0))
```

```lean
def PointExpansion.Layers.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → LayerPhaseEstimate D m
```

## 49. A laminate: the Dirichlet datum

[`Laminate.Dirichlet.Stmt`](../BoundaryLayers/Statements/Main/Points.lean)
(structure paper, Section 8, *A laminate*).

Let $`\Omega`$ be the unit ball in dimension $`d\ge2`$, $`m=1`$ and $`0\lt\vert\eta\vert\lt1`$. Consider the coefficient $`(1+\eta\cos(2\pi y_1))I`$ and the Dirichlet datum $`\sin(2\pi y_1)`$. Put $`\bar a=\sqrt{1-\eta^2}`$, which is the first entry of the homogenized matrix, and let $`\rho(x)=\vert x-x_1e_1\vert`$. The continuous representative of the homogenized datum satisfies

```math
\Big\vert\bar g(x)-\frac{1-\bar a}{\eta\sqrt{\bar a}}\rho(x)\Big\vert\le C\rho(x)^2\qquad\text{for }x\in\partial\Omega,\quad x_1\gt0 ,
```

with a constant $`C`$ which depends on $`d`$ and $`\eta`$. So $`\bar g`$ has a cone at $`e_1`$. The statement contains the existence of the domain, the correctors and the homogenized datum. Theorem 14 concerns the same example with $`\eta=1/50`$.

```lean
def laminate (d : ℕ) (hd : 2 ≤ d) (η : ℝ) : Coeff d 1 :=
  denseCoefficient (fun y => Real.cos (2 * Real.pi * y ⟨0, by omega⟩)) η

def axisDistance {d : ℕ} (hd : 2 ≤ d) (x : Point d) : ℝ := ‖x - x ⟨0, by omega⟩ • basis ⟨0, by omega⟩‖
```

```lean
def Laminate.Dirichlet.Stmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (η : ℝ), 0 < |η| → |η| < 1 → (∃ Ω : Domain d, Ω.interior = Metric.ball 0 1) ∧
    (∃ ell, Elliptic ell (laminate d hd η)) ∧ SmoothCoefficients (laminate d hd η) ∧ SmoothDatum (kinkDirichlet d hd) ∧
    ∃ χ χstar H, HasCells (laminate d hd η) χ χstar H ∧ ∀ Ω : Domain d, Ω.interior = Metric.ball 0 1 →
      ∃ gbar v, DirichletData Ω (laminate d hd η) H χstar (kinkDirichlet d hd) gbar ∧ ContinuousDatum Ω gbar v ∧
        ∃ C, ∀ x ∈ boundary Ω, 0 < x ⟨0, by omega⟩ →
          |v x 0 - (1 - √(1 - η ^ 2)) / (η * √√(1 - η ^ 2)) * axisDistance hd x| ≤ C * axisDistance hd x ^ 2
```

## 50. A laminate: the Neumann data

[`Laminate.Neumann.Stmt`](../BoundaryLayers/Statements/Main/Points.lean)
(structure paper, Section 8, *A laminate*).

For the same domain and coefficient let $`g_{12}=\sin(2\pi y_1)`$ be the only nonzero entry of the Neumann data. With $`\bar a`$ and $`\rho(x)`$ as in theorem 49, the homogenized data satisfy for $`x\in\partial\Omega`$, $`x_1\gt0`$

```math
\bar g_{1k}(x)=-\frac{\eta}{2\sqrt{\bar a}}\frac{x_2x_k}{\rho(x)}+O(\rho(x)^2)\quad(k\ge2),\qquad
\sum_{i,l}T_{il}\cdot\nabla\bar g_{il}(x)=-\frac{\eta(d-1)}{2\sqrt{\bar a}}\frac{x_2}{\rho(x)}+O(\rho(x)) ,
```

and all other entries of $`\bar g`$ are $`O(\rho(x)^2)`$. The homogenized Neumann datum on the right is the function $`h`$ in `WeakTangentialDatum`. It is defined almost everywhere, and its formula holds almost everywhere. By this formula it has no limit at $`e_1`$.

```lean
def Laminate.Neumann.Stmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (η : ℝ), 0 < |η| → |η| < 1 → (∃ Ω : Domain d, Ω.interior = Metric.ball 0 1) ∧
    (∃ ell, Elliptic ell (laminate d hd η)) ∧ SmoothCoefficients (laminate d hd η) ∧ SmoothDatum (kinkNeumann d hd) ∧
    ∃ χ χstar H, HasCells (laminate d hd η) χ χstar H ∧ ∀ Ω : Domain d, Ω.interior = Metric.ball 0 1 →
      ∃ gbar v h, NeumannData Ω (laminate d hd η) H χstar (kinkNeumann d hd) gbar ∧ ContinuousDatum Ω gbar v ∧
        WeakTangentialDatum Ω gbar h ∧
        ∃ C, (∀ x ∈ boundary Ω, 0 < x ⟨0, by omega⟩ → ∀ l k,
          |v x (l, k, 0) + (if l = ⟨0, by omega⟩ ∧ k ≠ ⟨0, by omega⟩ then
            η / (2 * √√(1 - η ^ 2)) * (x ⟨1, by omega⟩ * x k / axisDistance hd x) else 0)| ≤
              C * axisDistance hd x ^ 2) ∧
          ∀ᵐ x ∂surface Ω, 0 < x ⟨0, by omega⟩ →
            |h x 0 + η * (d - 1) / (2 * √√(1 - η ^ 2)) * (x ⟨1, by omega⟩ / axisDistance hd x)| ≤
              C * axisDistance hd x
```
