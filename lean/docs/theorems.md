# The main theorems in Lean

[Lean formalization](../README.md)

The statements below are in the namespace `BoundaryLayers`. Each displayed
`def X.Stmt : Prop` is a proposition. The proved theorem is
`BoundaryLayers.X.proof : BoundaryLayers.X.Stmt`. Importing `BoundaryLayers`
makes all proofs available. Theorems 1 to 11 are those of the papers and their
consequences. The last three are those of the note
[Homogenized boundary data are Lipschitz](../../paper/homogenized-boundary-data.pdf). The paper keys AKMP, SZ16 and SZ17 refer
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

## Conventions shared by the statements

All theorems use $`m\ge1`$ and the geometry in `Domain`. The sharpness example has $`m=1`$. In particular, the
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

In every statement, the asserted cell objects satisfy `HasCells`.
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
