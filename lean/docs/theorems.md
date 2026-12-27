# The main theorems in Lean

[Lean formalization](../README.md)

The statements below are in the namespace `BoundaryLayers`. Each displayed
`def X.Stmt : Prop` is a proposition. The proved theorem is
`BoundaryLayers.X.proof : BoundaryLayers.X.Stmt`. Importing `BoundaryLayers`
makes all proofs available. Theorems 1 to 11 are those of the papers and their
consequences. Theorems 12 to 14 are those of the note
[Homogenized boundary data are Lipschitz](../../paper/homogenized-boundary-data.pdf), and theorems 15 to 27 are those of the paper
[Boundary layers to all orders in periodic homogenization](../../paper/boundary-layers-to-all-orders.pdf). The paper keys AKMP, SZ16 and SZ17 refer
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
