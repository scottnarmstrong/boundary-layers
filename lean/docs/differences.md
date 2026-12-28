# Errata and deviations

[Lean formalization](../README.md)

This record concerns the main theorems and the definitions of the problems and homogenized data in AKMP (arXiv:1607.06716v2), SZ16 (arXiv:1610.05273v2) and SZ17 (arXiv:1707.03160v1). Errata are defects in the printed text, including editorial misprints. Deviations are choices of convention, interpretations, reformulations and additional conclusions in the formalization. A missing argument for a true assertion is a proof deviation. Locations use the printed numbers and pages of the specified arXiv versions. The published versions were not compared, and may differ. The table counts entries, including editorial misprints, and groups repeated occurrences of the same defect. Common conventions and results involving more than one paper are counted where they are first discussed. The separate section on proofs is outside these counts. No erratum changes a rate or a regularity exponent in a main theorem. The examples below are mathematical checks outside Lean. The linked Lean declarations state the corrected formulas and their consequences.

The note with the Lipschitz theorem and its example is not a printed source and is not part of this record. The [expansion paper](#the-expansion-paper) and the [structure paper](#the-structure-paper) have sections of their own at the end, which are not counted either.

| Source | Errata | Deviations |
|---|---:|---:|
| AKMP | 3 | 6 |
| SZ16 | 1 | 8 |
| SZ17 | 3 | 4 |
| Total | 7 | 18 |

## AKMP

### Errata

| # | Location | Kind | Lean statement |
|---|---|---|---|
| 1 | (1.1), (1.3) | Index order | `AKMP.Theorem11.Stmt` |
| 2 | §1.1, (1.4) | Typo | `SmoothDatum` |
| 3 | §1.2, Definition 6.2 | Orientation of the normal | `DirichletData` |

1. **p. 1, coordinate form of (1.1) and (1.3).** Index order. The coordinate expression for the operator contains $`-\partial_\beta(a^{\alpha\beta}_{ij}(\cdot/\varepsilon)\partial_\alpha u_j^\varepsilon)`$, while (1.3) bounds the quadratic form $`a_{ij}^{\alpha\beta}\xi_i^\alpha\xi_j^\beta`$. The two orders of spatial indices can give different quadratic forms on system gradients.

   For example, let $`d=L=2`$ and

   ```math
   a_{ij}^{\alpha\beta}=\delta_{ij}\delta_{\alpha\beta}
   +2\delta_{i\alpha}\delta_{j\beta}.
   ```

   For a matrix $`X_{i\alpha}=\xi_i^\alpha`$, the form in (1.3) is $`\lVert X\rVert^2+2(\mathrm{tr}X)^2`$, where $`\lVert\cdot\rVert`$ is the Frobenius norm. It lies between $`\lVert X\rVert^2`$ and $`5\lVert X\rVert^2`$. The form of the printed operator is $`\lVert X\rVert^2+2\mathrm{tr}(X^2)`$, which equals $`-2`$ at $`X=\begin{pmatrix}0&1\\-1&0\end{pmatrix}`$. Read literally, (1.3) therefore does not give coercivity of the operator printed in coordinates. This is a slip of notation in that display.

   The correction is $`-\partial_\alpha(a^{\alpha\beta}_{ij}\partial_\beta u_j^\varepsilon)`$, in agreement with the cell equation and the formula for the homogenized tensor in §1.2. In [Cells.lean](../BoundaryLayers/Defs/Main/Cells.lean), `flux`, `ellipticOp`, `energyForm`, `adjoint` and `effective` use this order. It applies to [`AKMP.Theorem11.Stmt`](../BoundaryLayers/Statements/Main/AKMP.lean) and the combined Dirichlet rate.

2. **p. 1, text preceding (1.4).** Typo. The boundary datum is declared as "$`g:\partial\Omega\times\mathbb R^d\to\mathbb R`$". The unknown is $`\mathbb R^L`$-valued, so (1.1) requires $`g`$ to have values in $`\mathbb R^L`$. The formal theorem is for systems of arbitrary size $`m\ge 1`$, with `BoundaryInput d (Fin m)` and `SmoothDatum` in [BoundaryNorms.lean](../BoundaryLayers/Defs/Main/BoundaryNorms.lean).

3. **p. 7, §1.2, and pp. 31–32, Definition 6.2, (6.13).** Orientation of the normal. The paper defines $`n(x)`$ as "the unit outer normal" and $`D_n(a)`$ as the half-space "$`\{y\cdot n\gt a\}`$". Definition 6.2 uses this half-space through (4.3) and contains the term $`+\partial_t\widetilde{\mathcal V}^*(\theta,0)\cdot n(x)`$.

   At $`p\in\partial\Omega`$, the domain is on the side $`y\cdot n(p)\lt p\cdot n(p)`$ of its supporting plane. On the unit ball at $`p=e_d`$, the printed tangent half-space has $`y_d\gt1`$, while every point of the ball has $`y_d\lt1`$. In particular the layer in (5.6), used to identify the datum, is defined on the wrong side.

   The side and the sign in (6.13) agree with each other if $`n(x)`$ is read there as the inner unit normal. The definition of the Poisson kernel on p. 7 needs the outer normal, so one of the two conventions has to be changed. The formalization keeps the outer normal and uses the inward depth $`t=a-y\cdot n`$. The coefficient in phase coordinates is evaluated at $`\theta-tn`$ and the spatial derivative is $`(I-n\otimes n)\nabla_\theta-n\partial_t`$. With this depth the term in (6.13) becomes $`-\partial_t\widetilde{\mathcal V}^*(\theta,0)\cdot n(x)`$. The normal used for the conormal remains the outward one.

   The choice of side can affect the datum. For a scalar example in dimension two, set

   ```math
   A=I+b(y_1)(e_1\otimes e_2-e_2\otimes e_1),\qquad b(y_1)=\sin(2\pi y_1).
   ```

   For a Diophantine normal $`n`$ with $`n_2\ne0`$, the contracted adjoint cell corrector $`\chi_n^*=n_k\chi_k^*`$ has $`\partial_1\chi_n^*=n_2b`$. Use the trace $`\varphi=-\chi_n^*`$ as the datum. Integration by parts on the phase-depth cylinder gives the pairing of $`\varphi`$ with the adjoint layer's conormal in direction $`n`$. It is the energy $`\int\lVert D_n V\rVert^2`$ on the interior side and minus the energy on the exterior side. Here $`D_n`$ is the projected phase and depth derivative for the chosen side. Both energies are positive because the trace is nonconstant and the normal is Diophantine. The boundary term at infinite depth vanishes by the decay of the lifted gradients for Diophantine normals. The weight in (6.13) is the full adjoint conormal of the sum of the affine field, the cell corrector and the layer, because this sum vanishes on the boundary plane. The affine and cell parts are the same on both sides. Hence the averaged weights tested against $`\varphi`$ differ. One may use the smooth boundary input $`g(x,\theta)=-\chi_{n(x)}^*(\theta)`$ on a ball.

   The corrected half-space is `halfSpace` in [Geometry.lean](../BoundaryLayers/Defs/Main/Geometry.lean). The corrected data in Theorem 1 and the combined rate are given by `liftDeriv`, `liftFlux`, `normalSlope`, `dirichletMultiplier` and `DirichletData` in [Layers.lean](../BoundaryLayers/Defs/Main/Layers.lean). The rate exponents are those printed in Theorem 1.

### Deviations

1. **§1.1, (1.2), (1.4)–(1.5). Smooth domains and inputs.** The domain is nonempty, bounded and convex, with a smooth defining function, a smooth extension of the unit outer normal and a uniform quadratic supporting-plane inequality

   ```math
   n(x)\cdot(x-y)\ge c\lVert x-y\rVert^2\quad
   (x\in\partial\Omega,\ y\in\overline\Omega),\qquad c\gt0.
   ```

   Smooth functions on the closure of a domain are expressed by smoothness on an open neighborhood. Boundary inputs have a smooth ambient extension, periodic in the fast variable. This implements the smooth, uniformly convex setting in (1.2). Smooth boundary inputs on such a compact boundary admit such extensions, by extending in a tubular neighborhood and using a cutoff in the slow variable. The convention applies to all three papers. See `Domain`, `SmoothNear` in [Geometry.lean](../BoundaryLayers/Defs/Main/Geometry.lean) and `SmoothDatum` in [BoundaryNorms.lean](../BoundaryLayers/Defs/Main/BoundaryNorms.lean). The statements explicitly require $`m\ge1`$ and $`d\ge2`$, or $`d\ge3`$ for SZ16, Theorems 1.1 and 9.1, as printed. The ellipticity parameter is positive in every theorem and less than one in the AKMP statement, as in (1.3).

2. **§1.2, cell problems, and Definition 6.2. Correctors and layers.** All three papers use cell correctors and the homogenized tensor as known objects. The formal conclusions give existence and uniqueness of the mean-zero primal and adjoint cell correctors, the cell formula for the effective tensor, its adjoint identity, ellipticity and invertibility of its normal block. The period cell is $`[0,1)^d`$, with Lebesgue measure. Diophantine normals use the allowed exponent $`2`$ in the lattice inequality (2.2) of AKMP. The Dirichlet layers are characterized by smoothness, periodicity in phase, the lifted equation, the trace and square integrability of the projected derivatives and their derivatives. Their uniqueness is on the closed cylinder. As in Definition 6.2, the formula for the Dirichlet datum holds at every boundary point, including rational normals. The matrix in parentheses in (6.13) enters transposed. This is what the index form in (5.3) and (5.8) says, where the product is $`h_{ik}(\cdot)_{lk}a_{lj}`$. As a matrix product it is $`h(\cdot)^Tb^{dd}`$. There is no difference for $`m=1`$. See `HasCells` in [Cells.lean](../BoundaryLayers/Defs/Main/Cells.lean), and `Diophantine`, `LiftClass`, `DirichletLayers`, `DirichletData` in [Layers.lean](../BoundaryLayers/Defs/Main/Layers.lean).

3. **Theorem 1, (1.1) and (1.7). Solution classes.** Existence and uniqueness of both solutions are conclusions of the theorem. The oscillating problem is classical with smoothness on a neighborhood of the closure, and uniqueness there is expressed by equality on the closure. The homogenized problem has a bounded solution defined by transposition against smooth adjoint Dirichlet tests, with uniqueness almost everywhere in the domain. This makes sense for bounded measurable boundary data. Both claims concern restrictions to the regions on which the equations and norms are defined. These choices also apply in SZ16 and SZ17. See `ClassicalDirichlet`, `BoundedDirichlet` in [Problems.lean](../BoundaryLayers/Defs/Main/Problems.lean) and `DirichletProblems` in [Convergence.lean](../BoundaryLayers/Defs/Main/Convergence.lean).

4. **Theorem 1. Sobolev conventions.** In dimension two the fractional order is explicitly $`0\lt s\lt2/3`$. The inhomogeneous $`W^{s,1}`$ space is defined by integrability of the datum and of

   ```math
   \frac{\lVert g(x)-g(y)\rVert}{\lVert x-y\rVert^{d-1+s}}
   ```

   on the product of the boundary with itself. The quotient is zero on the diagonal by Lean's convention for division by zero. The codimension-one exponent is the usual surface Sobolev convention. Outside the main errata count, the proof of Proposition 6.4 (p. 35, Step 2) prints $`d+s`$ in the double integral, whereas $`d-1+s`$ is consistent with the integrability argument there. In higher dimensions the tangential weak gradient is given by surface integration by parts against smooth projected test fields, and weak $`L^p`$ by its distribution function. These definitions give the regularity in [AKMP.lean](../BoundaryLayers/Statements/Main/AKMP.lean). See `BoundaryWsOne`, `TangentialGradient`, `WeakLp` in [BoundaryNorms.lean](../BoundaryLayers/Defs/Main/BoundaryNorms.lean).

5. **Theorem 1. Rates and integrability.** The formal rate uses the $`q`$-th power of the norm, $`2\le q\lt\infty`$, all $`\delta\gt0`$ and $`0\lt\varepsilon\le1`$, as printed, with bases $`1/3,2/3,1`$ in dimensions $`2,3,\ge4`$. The constant is positive and fixed after the domain, the coefficients, the input, $`q`$ and $`\delta`$ and before the scale and solutions. Each real norm bound includes membership in the corresponding Lebesgue space. Integrability of all cell averages and of the integrands in the solution identities, essential boundedness of the effective data, and finiteness of the suprema used in norm estimates are also explicit conclusions or parts of the defining properties. This convention for total integrals, norms and suprema applies throughout the formalization. See `DirichletRate`, `akmpBase` in [Convergence.lean](../BoundaryLayers/Defs/Main/Convergence.lean), `LpBound`, `HasBoundaryC1Sizes` in [BoundaryNorms.lean](../BoundaryLayers/Defs/Main/BoundaryNorms.lean), and the definitions in deviations 2 and 3.

6. **Remark 1.1, (1.9), and SZ16 Theorem 1.2, (1.18). Combined Dirichlet rate.** One additional theorem gives the improved estimate in every dimension:

   ```math
   \lVert u_\varepsilon-\bar u\rVert_{L^q(\Omega)}^q
   \le C\varepsilon^{b-\delta},\qquad
   b=\begin{cases}1/2&d=2,\\1&d\ge3.\end{cases}
   ```

   The range of $`q,\delta,\varepsilon`$ is that of Theorem 1. It combines Theorem 1 in dimensions at least four with the improvement printed in Remark 1.1 in dimensions two and three. SZ16 prints the corresponding $`L^2`$ improvement. The original Theorem 1 is also proved with its original bases and regularity. See `Combined.DirichletRate.Stmt` in [Combined.lean](../BoundaryLayers/Statements/Main/Combined.lean) and `optimalBase` in [Convergence.lean](../BoundaryLayers/Defs/Main/Convergence.lean).

## SZ16

### Errata

| # | Location | Kind | Lean statement |
|---|---|---|---|
| 1 | (6.7)–(6.9) | Matrix index order | `NeumannData` |

1. **p. 33, (6.7)–(6.9).** Matrix index order. Equation (6.9) prints

   ```math
   \bar g_{jk}^\gamma=n_i\widehat a_{ij}^{\gamma\alpha}h^{\alpha\beta}\widetilde g_k^\beta,
   ```

   where $`h`$ is the inverse of the primal homogenized normal block. The first integral of (6.7) contains the adjoint tensor. Transposing its system indices to pair with the datum requires exchanging the spatial indices too.

   Write $`H_{ij}=\widehat A_{ij}`$ for the system blocks, $`B=n_i n_j H_{ij}`$, and $`C_j=\sum_i n_i H_{ji}^T`$. Equation (6.5) for a test function $`w`$ with zero adjoint conormal gives

   ```math
   B^T\partial_k w=\sum_j C_j(T_{jk}\cdot\nabla w).
   ```

   Pair this equation with the torus mean $`M_k=\widetilde g_k`$ of (6.2) after solving for $`\partial_k w`$. The required coefficient of $`M_k`$ is

   ```math
   R_j=C_j^T B^{-1}=\sum_i n_i H_{ji}B^{-1}.
   ```

   Thus $`\widehat a_{ij}^{\gamma\alpha}`$ in (6.9) must be $`\widehat a_{ji}^{\gamma\alpha}`$, with the same change in the last line of (6.7) and in (6.8). Equations (6.5), (6.6) and the first integral of (6.7) are correct. The printed and the corrected formula agree when $`\widehat A_{ij}=\widehat A_{ji}`$, for instance for a scalar equation with a symmetric matrix.

   As an algebraic check, take $`m=1`$, $`n=e_2`$ and the constant spatial matrix $`H=\begin{pmatrix}1&c\\-c&1\end{pmatrix}`$ with $`c\ne0`$. Then $`B=1`$, $`R_1=c`$ and the printed prefactor is $`-c`$. The test gradient $`(1,-c)`$ has zero adjoint conormal, since $`H^T(1,-c)^T`$ has second component zero. For $`M_2=1`$, $`M_1=0`$, the left pairing $`\sum_k M_k\partial_k w`$ is $`-c`$, while the printed tangential pairing is $`c`$. This disproves the coefficient identity that produces the data.

   The following layered example tests the tangential flux for actual microscopic inputs. It will also be used for SZ17. Take $`d=3`$, $`m=2`$, $`n=(0,1,\sqrt2)/\sqrt3`$, $`Q=I+J`$ with $`J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}`$, and

   ```math
   A_{ij}(y)=\big[\delta_{ij}+b(y_1)n_i n_j\big]I
       +c(n_i\delta_{j1}-\delta_{i1}n_j)Q,
   \qquad b(y_1)=\tfrac12\sin(2\pi y_1).
   ```

   Take $`0\lt c\lt1/8`$. The first term has coercivity at least $`1/2`$ and the second has operator norm at most $`c\sqrt2`$, hence the tensor is coercive. The normal is Diophantine. For a nonzero integer vector with first coordinate zero, the nonzero integer $`2k_2^2-k_3^2`$ gives $`\lvert\sqrt2 k_2-k_3\rvert\ge c_0/\lVert k\rVert`$. If the first coordinate is nonzero, the projected length is at least one. All cell correctors vanish, since the columns of the coefficient have zero divergence. Consequently $`H`$ is the cell average and $`B=I`$.

   The adjoint Neumann layer contracted in the affine direction $`n`$ has conormal datum $`-b(\theta_1)I`$. Its normalized solution depends on $`\theta_1,t`$ alone by translation invariance and uniqueness. Its trace is nonconstant, since pairing a constant trace with this mean-zero conormal would give zero energy and contradict the nonzero datum. Thus some component $`\partial_{\theta_1}U^{\nu\beta}`$ of the contracted trace is nonzero. Choose just one microscopic component $`g_{21}^\nu=\partial_{\theta_1}U^{\nu\beta}(\cdot,0)`$. In (6.2) the affine terms disappear on contraction with $`n`$ because $`T_{21}\cdot n=0`$. The vector $`v=\sum_k n_k M_k`$ has component

   ```math
   v^\beta=n_2\int_{\mathbb T^3}
   (\partial_{\theta_1}U^{\nu\beta})^2\gt0.
   ```

   Both prefactors have $`\sum_j n_jR_j=I`$. Therefore the change in the tangential flux $`\sum_{jk}(R_jM_k)T_{jk}`$ is $`-\sum_j e_j(R_j^{\rm corrected}-R_j^{\rm printed})v`$. Here the only differing block is at $`j=1`$, where the corrected block is $`-cQ`$ and the printed block $`cQ`$. The flux difference is $`2cQv`$ in spatial direction $`e_1`$, which is nonzero since $`Q`$ is invertible.

   This also distinguishes the two boundary functionals on a ball. With the tensor just constructed held fixed, vary the boundary normal near $`n`$. The layers still depend only on $`\theta_1,t`$ and the reduced two-variable form is uniformly coercive, since $`\lVert(I-n'\otimes n')e_1\rVert`$ is bounded below near $`n`$. Its coefficients converge pointwise to those at $`n`$. Subtract the two energy equations, test with the layer difference and apply dominated convergence to the coefficient difference times the fixed layer gradient. This gives convergence in the gradient norm and convergence of the trace modulo constants. The torus pairings with the fixed smooth input therefore converge, by tangential integration by parts. Multiply the input by a nonnegative smooth slow cutoff supported near the point of the sphere with normal $`n`$. Pair the flux difference against a smooth test whose tangential gradient there points along $`e_1`$, in a system direction pairing positively with $`Qv`$. For a sufficiently small support the integral is nonzero.

   In Lean, `neumannPrefactor`, `neumannMeanIntegrand` and `NeumannData` in [Layers.lean](../BoundaryLayers/Defs/Main/Layers.lean) specify the corrected data for Theorem 1.1, including its use in the higher-order construction. The transposed pairing identity is `DataNeumannPairing.Stmt` in [Pairing.lean](../BoundaryLayers/Statements/Data/Pairing.lean). The convergence exponents are preserved.

### Deviations

1. **Theorems 1.1, 1.2 and 9.1. Meaning of strictly convex.** The formal domain class has a uniform positive lower curvature bound, expressed by the quadratic supporting-plane inequality in AKMP deviation 1. We read "strictly convex" in SZ16 in this differential-geometric sense. In fact, §7 uses the weak $`L^{d-1}`$ bound (7.2) for the inverse Diophantine constant, quoted from Gérard-Varet and Masmoudi (reference [16] there). AKMP derives this bound in §2, (2.6), from the Gauss map, with principal curvatures bounded below. Lemma 2.4 of SZ16 itself says "uniformly convex domain".

   Strict convexity in the sense of sets alone permits flat points. For instance, $`\sum_i x_i^4\lt1`$ is smooth and strictly convex as a set. Near its north pole, $`\lVert(I-n\otimes n)e_d\rVert\le C\lVert x'\rVert^3`$. The Diophantine constant in (3.3) is therefore at most this quantity. A cap of surface measure comparable to $`s^{(d-1)/3}`$ has $`\kappa\le s`$, which is incompatible with (7.2) as $`s\to0`$. This is why positive curvature is the convention used for the main theorems. See `Domain` in [Geometry.lean](../BoundaryLayers/Defs/Main/Geometry.lean).

2. **(1.1), (1.6), §3 and §6. Neumann solution and layer classes.** As for Dirichlet, existence and uniqueness are explicit. The oscillating solution is smooth on a neighborhood of the closure. The homogenized solution is in the variational $`H^1`$ class. Its weak interior gradient is in $`L^2`$ and the conormal identity holds against smooth tests up to the boundary. Both solutions have zero volume mean as in Theorem 1.1. The effective conormal is expressed by tangential integration by parts, so derivatives of the array are weak derivatives. The array is given pointwise by the corrected formula at every Diophantine normal, and the full-measure property of those normals is a conclusion. Values at other normals are irrelevant to the weak conormal. The lifted Neumann corrector is chosen with zero trace mean, with the boundedness and full-phase gradient integrability conditions for uniqueness in addition to the projected derivative energy conditions. These choices also apply to SZ17's Neumann problem. See `ClassicalNeumann`, `HasWeakGradient`, `WeakNeumann`, `neumannBoundary` in [Problems.lean](../BoundaryLayers/Defs/Main/Problems.lean), `NeumannLift`, `NeumannLayers`, `NeumannData` in [Layers.lean](../BoundaryLayers/Defs/Main/Layers.lean) and `NeumannProblems` in [Convergence.lean](../BoundaryLayers/Defs/Main/Convergence.lean).

3. **(1.9), (1.17). Quantifiers and norms in the regularity bounds.** The derivative order $`k\ge1`$ depends only on $`d`$, as printed, and one integer is chosen before $`m`$, the geometry, the coefficient bound and the Sobolev exponent. The constant is allowed to depend on $`q`$, the geometry, $`m`$, the ellipticity parameter and an upper bound on the $`C^k`$ norm of the coefficient. The lists of parameters after (1.9) and (1.17) do not name $`\Omega`$. The general convention on p. 6 lets constants depend on it, and the dependence is needed. For $`A=I`$ and $`g=1`$ on a ball of radius $`R`$ the left side of (1.17) is $`\lvert\partial B_R\rvert^{1/q}`$ and the supremum on the right is $`1`$. The coefficient norm is expressed using a common bound on the ambient derivatives of every entry through order $`k`$, which is equivalent to a $`C^k`$ bound in these dimensions. The estimates use the inhomogeneous Sobolev norm (the sum of the datum and gradient norms) and $`1\le q\lt d-1`$. The endpoint $`q=1`$ follows from any admissible exponent greater than one on the finite boundary. The slow $`C^1`$ norm uses tangential derivatives, with a supremum over the fast variable. For the Neumann estimate its input norm is that of the array $`g_{ij}`$ alone, since $`g_0`$ enters only the separate zeroth-order load in (1.6). This sharpens the displayed bound with the full input norm. The same estimate applies to every datum satisfying the corrected formula, and all suprema and averages used in the estimates are justified by explicit finiteness or integrability clauses. See `CoefficientBound`, `c1Size`, `supC1`, `BoundaryWOneBound` in [BoundaryNorms.lean](../BoundaryLayers/Defs/Main/BoundaryNorms.lean) and `NeumannSobolevEstimate`, `DirichletSobolevEstimate` in [Convergence.lean](../BoundaryLayers/Defs/Main/Convergence.lean).

4. **Theorem 1.2, (1.17), and AKMP Remark 1.1. Quantitative planar regularity.** For $`d=2`$ the range $`q\lt d-1`$ in (1.17) contains no exponent $`q\ge1`$, so the formal $`W^{1,q}`$ estimate concerns $`d\ge3`$. It is supplemented in dimension two by

   ```math
   \lVert\bar g\rVert_{W^{s,1}(\partial\Omega)}
   \le C_s\sup_{y\in\mathbb T^2}\lVert g(\cdot,y)\rVert_{C^1(\partial\Omega)}
   \quad(0\lt s\lt1).
   ```

   A quantitative estimate for all these fractional orders is additional to the printed results. The same $`k(d)`$ as in deviation 3 controls the coefficient norm for this estimate. See `DirichletFractionalEstimate` in [Convergence.lean](../BoundaryLayers/Defs/Main/Convergence.lean) and `SZ16.Theorem12.Stmt` in [SZ16.lean](../BoundaryLayers/Statements/Main/SZ16.lean).

5. **(1.8), (1.18), (9.2). Parameter windows and constants.** Theorem 1.1 and its compatible-load version use $`0\lt\sigma\lt1/2`$, $`0\lt\varepsilon\lt1`$ as in (1.8). Theorem 1.2 specifies all $`\sigma\gt0`$, $`0\lt\varepsilon\lt1`$ for its $`L^2`$ rates in dimensions two and three, making the implicit range in (1.18) explicit. The oscillating Dirichlet problems exist also at $`\varepsilon=1`$. Theorem 9.1 uses $`0\lt\sigma\lt1/2`$, $`0\lt\varepsilon\lt1`$. Its constants are fixed after the coefficient and domain and before the smooth volume and boundary inputs, the scale and the solutions. In particular the dependence on $`u_0`$ in (9.2) and (9.4) is the displayed linear factor in the derivative norms. See `LowDimensionalRate`, `NeumannRate`, `HigherRate` in [Convergence.lean](../BoundaryLayers/Defs/Main/Convergence.lean) and the four statements in [SZ16.lean](../BoundaryLayers/Statements/Main/SZ16.lean). The compatible-load version states the solution and rate clauses. The array estimate is given in `SZ16.Theorem11.Stmt` and applies to its data too.

6. **Theorem 9.1, (9.3)–(9.7) and the construction in §9. Higher-order problem.** The formal statement gives existence of the first and second cell correctors and a smooth periodic skew flux potential chosen with zero mean. It fixes these before the input data. The constants $`c_{ki\ell}`$ in the source term of (9.3) are specified by the average of the third-order cell expression in (9.10). Integrability of that expression is explicit. Smoothness of $`F`$ on the closure and of $`g`$ on the boundary is expressed by `SmoothNear`. Existence and uniqueness of the normalized microscopic and leading homogenized solutions are conclusions. The single function $`v^{bl}`$, independent of $`\varepsilon`$, is the unique normalized variational $`H^1`$ solution with the specified interior third-derivative source and an integrable flux $`g_*`$ satisfying (9.4) for all $`1\lt q\lt d-1`$. The $`W^{r,\infty}`$ norms of the smooth leading solution are expressed by sums of essential suprema through order $`r`$, with membership through order three explicit. See `HasFluxPotential`, `HasSecondCorrectors`, `thirdOrderIntegrand`, `thirdOrderCoefficient`, `higherSource`, `smoothWInfty` in [HigherOrder.lean](../BoundaryLayers/Defs/Main/HigherOrder.lean), `HigherRate` in [Convergence.lean](../BoundaryLayers/Defs/Main/Convergence.lean) and `SZ16.Theorem91.Stmt` in [SZ16.lean](../BoundaryLayers/Statements/Main/SZ16.lean).

7. **Theorem 1.1, (1.8), and SZ17 (1.6)–(1.7). Combined Neumann rate.** The additional centered-load theorem covers all dimensions $`d\ge2`$ with

   ```math
   \lVert u_\varepsilon-u_0\rVert_{L^2(\Omega)}
   \le C_\sigma\varepsilon^{b-\sigma},\qquad
   b=\begin{cases}1/4&d=2,\\1/2&d\ge3,\end{cases}
   ```

   for $`0\lt\sigma\lt b`$, $`0\lt\varepsilon\lt1`$. The planar case is not among the printed theorems. It links the Neumann data of SZ17 to the oscillating problem in dimension two. The paper explicitly reserves the two-dimensional Neumann problem for separate work at the end of §1. See `Combined.NeumannRate.Stmt` in [Combined.lean](../BoundaryLayers/Statements/Main/Combined.lean) and `lowDimensionalBase` in [Convergence.lean](../BoundaryLayers/Defs/Main/Convergence.lean).

8. **(1.1), (1.6), (9.1), Theorems 1.1 and 9.1. Compatibility and normalization.** The theorems speak of the solutions of Neumann problems, so the usual compatibility condition on the data is understood. The formal statements assert existence and therefore state the condition. Each field $`T_{ij}=n_i e_j-n_j e_i`$ is tangential and has zero surface divergence. For (1.1) and (1.6) the condition is thus

   ```math
   \int_{\partial\Omega}g_0(x,x/\varepsilon)\,d\sigma=0,\qquad
   \int_{\partial\Omega}\langle g_0\rangle\,d\sigma=0.
   ```

   The formal Theorem 1.1 allows arbitrary smooth input and subtracts the surface mean of each zeroth-order load, at the oscillating scale and in the homogenized problem. The Neumann function in (2.1), with its constant conormal term, gives the same projection. A second version keeps the original loads and assumes both displayed conditions. In Theorem 9.1 the condition is $`\int_\Omega F+\int_{\partial\Omega}g=0`$. There the solution $`u_0`$ has zero volume mean, like $`u_\varepsilon`$. The theorem says this only for $`u_\varepsilon`$, and the last paragraph of the proof, p. 52, uses it for both. The boundary layer solution $`v^{bl}`$ is also chosen with zero volume mean. See `centeredOscillatingLoad`, `centeredAverageLoad`, `CompatibleOscillatingFlux`, `NeumannCompatibility` in [Convergence.lean](../BoundaryLayers/Defs/Main/Convergence.lean), `ClassicalNeumann`, `WeakNeumann` in [Problems.lean](../BoundaryLayers/Defs/Main/Problems.lean), and `SZ16.Theorem11.Stmt`, `SZ16.Theorem11Compatible.Stmt`, `SZ16.Theorem91.Stmt` in [SZ16.lean](../BoundaryLayers/Statements/Main/SZ16.lean).

## SZ17

### Errata

| # | Location | Kind | Lean statement |
|---|---|---|---|
| 1 | (1.6) | Typo | `TangentialDatum` |
| 2 | (2.13) | Wrong inverse | `DirichletData` |
| 3 | (3.6) | Matrix index order | `NeumannData` |

1. **p. 2, text following (1.6).** Typo. The field is printed as "$`T_{ij}=n_i e_j-n_j e_j`$ is a tangential vector field on $`\partial\Omega`$". Its normal component is $`(n_i-n_j)n_j`$, which is nonzero for $`n=e_j`$ and $`i\ne j`$. For instance on a unit sphere at this point, the formula gives $`-e_j`$. The second basis vector must be $`e_i`$, as in SZ16 and in SZ17 just after (3.7). The corrected field has zero normal component and zero surface divergence. In Lean, `tangent` in [Geometry.lean](../BoundaryLayers/Defs/Main/Geometry.lean) and `TangentialDatum`, `neumannBoundary` in [Problems.lean](../BoundaryLayers/Defs/Main/Problems.lean) use this expression for both microscopic and homogenized conormals in [`SZ17.Theorem12.Stmt`](../BoundaryLayers/Statements/Main/SZ17.lean).

2. **p. 8, Theorem 2.5, (2.13).** Wrong inverse in the Dirichlet formula. The text says "$`h=(h^{\alpha\beta})`$ denotes the inverse matrix of the $`m\times m`$ matrix $`(\widehat a_{ij}^{*\alpha\beta}n_i n_j)`$". The adjoint flux has already been transposed in the pairing with the boundary value. Its normalization on the left must use the primal normal block. AKMP, cited there for the proof, defines $`h`$ on p. 20 as the inverse of the primal block. The printed formula is correct for $`m=1`$ and for $`A^*=A`$.

   To see the error, take constant coefficients $`A_{ij}=\delta_{ij}M`$, with

   ```math
   M=\begin{pmatrix}2&1\\0&2\end{pmatrix}.
   ```

   The symmetric part of $`M`$ has eigenvalues $`3/2`$ and $`5/2`$, so the tensor is strongly elliptic. The cell and layer corrections vanish. For the constant datum $`f=e_1`$, all microscopic solutions are $`e_1`$. The printed formula gives

   ```math
   M^{-T}M e_1=\begin{pmatrix}1\\-1/2\end{pmatrix}.
   ```

   Use $`h=(\widehat A_{nn})^{-1}`$, where $`A_{nn}=n_i n_j A_{ij}`$. With $`S`$ the matrix of normal slopes of the corrected adjoint affine functions, the multiplier is $`h S^T A_{nn}`$. This follows by transposing the full adjoint conormal $`A_{nn}^*S`$ in Green's identity. The minus sign on the inward depth derivative in (2.13) is correct. See `dirichletMultiplier`, `normalSlope`, `DirichletData` in [Layers.lean](../BoundaryLayers/Defs/Main/Layers.lean) and `DataDirichletPairing.Stmt` in [Pairing.lean](../BoundaryLayers/Statements/Data/Pairing.lean). This corrects the datum of `SZ17.Theorem11.Stmt` and its Hölder consequence.

3. **p. 17, Theorem 3.3, (3.6).** Matrix index order in the Neumann formula. The printed prefactor is "$`n_i\widehat a_{ji}^{\alpha\gamma}h^{\alpha\beta}`$", with $`h`$ described as the inverse of the adjoint normal block. In the notation of SZ16 erratum 1, this is $`C_j(B^T)^{-1}`$. The adjoint test derivative has coefficient $`(B^T)^{-1}C_j`$. Its transpose, when paired with the torus mean, is $`C_j^TB^{-1}`$. The correction is

   ```math
   n_i\widehat a_{ji}^{\gamma\alpha}(B^{-1})^{\alpha\beta}.
   ```

   The printed formula is correct for $`m=1`$.

   For a constant-block check use $`n=e_2`$, $`H_{11}=H_{22}=I`$, $`H_{12}=cQ`$, $`H_{21}=-cQ`$, where $`Q=I+J`$ as in SZ16 erratum 1. The printed coefficient for $`j=1`$ is $`cQ^T`$ and the required coefficient is $`cQ`$. They differ, for example, on $`e_1`$. The test derivative in direction two is $`-cQ^T X_1`$ for zero adjoint conormal and derivative $`X_1`$ in direction one. Pairing this with an arbitrary $`M_2`$ gives $`-X_1^TcQ M_2`$ as required.

   In the layered example of SZ16 erratum 1 the sign of $`H_{12}`$ relative to $`cQ`$ is reversed. The same computation with $`B=I`$ gives the actual torus mean $`v\ne0`$ and a flux change $`c(Q-Q^T)v`$ in direction $`e_1`$. It is nonzero because $`Q-Q^T=2J`$ is invertible. The same slow cutoff and boundary test argument as in SZ16 erratum 1 gives different boundary functionals, with the system direction chosen along $`(Q-Q^T)v`$.

   The improved regularity theorem and its Hölder consequence use `neumannPrefactor` and `NeumannData` in [Layers.lean](../BoundaryLayers/Defs/Main/Layers.lean) with the corrected prefactor. The identity is `DataNeumannPairing.Stmt` in [Pairing.lean](../BoundaryLayers/Statements/Data/Pairing.lean).

### Deviations

1. **Theorems 1.1 and 1.2, (1.4)–(1.7). Domain and input scope.** Smooth and strictly convex has the positive-curvature meaning in SZ16 deviation 1. The paper's paragraph following the theorems allows more general domains with $`\kappa(n(\cdot))^{-1}\in L^q(\partial\Omega)`$ for some $`q\gt0`$, including domains of finite type. The formal theorems use the common bounded, uniformly convex domain class. Ordinary strict convexity can even allow all positive inverse moments to diverge. For example, in dimension two take $`\psi(x_1)+x_2^2\lt1`$, where $`\psi(0)=\psi'(0)=0`$ and $`\psi''(s)=e^{-1/s^2}`$ for $`s\ne0`$, extended smoothly by zero at zero. The function is strictly convex and grows unboundedly at infinity. Near the north pole, an arc of length comparable to $`r`$ with $`\lvert x_1\rvert\le r`$ has $`\kappa\le C r e^{-1/r^2}`$ by testing the Diophantine condition with $`e_2`$. Hence the inverse moment of any positive order diverges. The moment assumption in the paper explains the positive-curvature convention. The dimension and system size are explicitly $`d\ge2`$ and $`m\ge1`$. Smoothness and fast periodicity of the input are made explicit, as used in the data formula theorems in §§2–3 and in the preceding papers. See `Domain` in [Geometry.lean](../BoundaryLayers/Defs/Main/Geometry.lean), `SmoothDatum` in [BoundaryNorms.lean](../BoundaryLayers/Defs/Main/BoundaryNorms.lean), `SZ17.Theorem11.Stmt` and `SZ17.Theorem12.Stmt` in [SZ17.lean](../BoundaryLayers/Statements/Main/SZ17.lean).

2. **(1.8)–(1.9), Theorems 2.5 and 3.3. Uniform estimates and data.** The printed $`k=k(d,p)\gt1`$ is an integer selected before the system size and other parameters. For each $`1\lt p\lt\infty`$, the constant is fixed after these parameters and an upper bound on the coefficient norm, and before the coefficient and the input. The list of parameters after (1.8) and (1.9) does not name $`\Omega`$. The formal constant may depend on it, by the convention of SZ16, p. 6, and the dependence is needed: for $`A=I`$ and $`f=1`$ on a ball of radius $`R`$ the left side of (1.8) is $`\lvert\partial B_R\rvert^{1/p}`$ and the integral on the right is $`1`$. The right-hand norm is the root mean square over the fast cell of the slow $`C^1`$ norm. The left norm is the intrinsic inhomogeneous $`W^{1,p}`$ norm. Its weak gradient and all needed integrability properties are explicit. In addition to the uniform bounds for every admissible effective datum, the statements assert existence of a single effective datum for each smooth input which has the stated regularity for every $`p`$ in the range. The Neumann formula holds at every Diophantine normal, and the Dirichlet formula is given at every normal as in AKMP Definition 6.2. See `SZ17SobolevEstimate` in [Convergence.lean](../BoundaryLayers/Defs/Main/Convergence.lean), `rmsC1`, `BoundaryWOneBound` in [BoundaryNorms.lean](../BoundaryLayers/Defs/Main/BoundaryNorms.lean) and `DirichletData`, `NeumannData` in [Layers.lean](../BoundaryLayers/Defs/Main/Layers.lean).

3. **Theorems 1.1 and 1.2, (1.4)–(1.7). Solvability.** As in the earlier theorems, existence and uniqueness of classical oscillating solutions and bounded Dirichlet or normalized weak Neumann homogenized solutions are conclusions. The scale window for oscillating problems is $`0\lt\varepsilon\le1`$, specified at the start of §1. The zeroth-order Neumann load is zero, as printed, so that the conormal has zero integral. The additional combined rates establish convergence to the solutions with these data, including the planar Neumann problem. See `DirichletProblems`, `NeumannProblems` in [Convergence.lean](../BoundaryLayers/Defs/Main/Convergence.lean), the two main statements in [SZ17.lean](../BoundaryLayers/Statements/Main/SZ17.lean) and [Combined.lean](../BoundaryLayers/Statements/Main/Combined.lean).

4. **p. 3, paragraph following (1.9). Hölder representatives.** The statement that the data are Hölder continuous for every order $`0\lt\alpha\lt1`$ is formulated as two theorems, one for each boundary condition. They give one representative equal to the effective datum almost everywhere on the boundary, with a Hölder bound for every such $`\alpha`$. Only values on the boundary enter the bound. The continuous representative is defined on the entire boundary, including the exceptional normals. The quantitative regularity argument also gives equality with the pointwise Dirichlet formula at every boundary point and with the Neumann formula at every point with a Diophantine normal. See `DataQuantitativeHolder.Stmt` in [Regularity.lean](../BoundaryLayers/Statements/Data/Regularity.lean). See `HolderRepresentative` in [BoundaryNorms.lean](../BoundaryLayers/Defs/Main/BoundaryNorms.lean), `SZ17.HolderDirichlet.Stmt` and `SZ17.HolderNeumann.Stmt` in [SZ17.lean](../BoundaryLayers/Statements/Main/SZ17.lean).

## Proofs

The main changes to the proofs concern the rate estimates in AKMP §§3–7 and SZ16 §§2–8, and the regularity of the homogenized data in all three papers.

- **Energy estimates and duality.** The rate arguments avoid Green, Poisson and Neumann functions for the heterogeneous and homogenized elliptic systems and their pointwise expansions. Fixed-scale solvability, local regularity and a first-order energy approximation with a boundary cutoff give an $`O(\varepsilon^{1/2})`$ comparison at a fixed scale. Rescaling and affine approximation yield uniform Lipschitz estimates for homogeneous solutions. Localized volume duality gives the boundary estimates that would otherwise come from the kernels. A boundary-corrector energy expansion and a trace estimate for the adjoint solution then reduce the rate to boundary integrals against smooth tests. The Neumann energy expansion uses a skew potential of the extended divergence-free flux, constructed from the fundamental solution of the scalar Laplacian. See `LipCutoffRate.Stmt` in [Lip/Rate.lean](../BoundaryLayers/Statements/Lip/Rate.lean), `LipPatchLipschitz.Stmt` in [Iteration.lean](../BoundaryLayers/Statements/Lip/Iteration.lean), `LipDirichletOffSource.Stmt`, `LipDipoleGradient.Stmt` in [Dual.lean](../BoundaryLayers/Statements/Lip/Dual.lean), `BdryExpansionEnergy.Stmt` and `BdryExpansionTrace.Stmt` in [Expansion.lean](../BoundaryLayers/Statements/Bdry/Expansion.lean), and `BdrySkewIdentity.Stmt` in [Potential.lean](../BoundaryLayers/Statements/Bdry/Potential.lean). This uses energy and trace estimates sufficient for convergence in volume norms and dispenses with the matrix kernel construction and its pointwise asymptotics, especially in dimension two.

- **Boundary approximation and averaging.** A cover by boundary-centered balls of varying radii replaces the triadic decomposition of AKMP §3 and the partition of SZ16 §7. A Lipschitz scale function built from the Diophantine constant controls the size of each patch and the volume of its interior collar. Off the collar, compare the boundary corrector with the inward flat layer, replace the graph by its tangent plane and perform periodic Fourier averaging there. Sum against adjoint tests and use the continuity of the effective data. On the collar, boundedness for Dirichlet and logarithmic growth bounds for Neumann control the volume error. The argument gives the $`L^2`$ rate with base $`1/4`$ in the plane and $`1/2`$ above it for both problems. The uniform boundedness in the Dirichlet case gives the finite-$`q`$ rates by interpolation. See `DioRateCover.Stmt` in [RateCover.lean](../BoundaryLayers/Statements/Dio/RateCover.lean), `RatePatchSum.Stmt` and `RateMeanIdentification.Stmt` in [BoundaryAverage.lean](../BoundaryLayers/Statements/Rate/BoundaryAverage.lean), and `RateDirichletL2.Stmt`, `RateNeumannL2.Stmt`, `RateDirichletPower.Stmt` in [Rate/Convergence.lean](../BoundaryLayers/Statements/Rate/Convergence.lean).

- **One regularity argument for both data at finite exponents.** For the Lipschitz bound see the separate proof in the note. The lifted equations are solved by regularization of the phase energy, control of differentiated energies and recovery of the normal derivatives from the uniformly invertible normal block. The weighted estimate for powers of depth uses dyadic slabs, uniform homogeneous estimates and duality. In comparing layers at two Diophantine normals, the formal proof uses projected spatial derivatives at a common boundary phase. The difference has both coefficient and direction terms. For the Neumann equation the extra mean-zero conormal is extended by divergence-free Fourier modes. This gives, for every $`\gamma\gt0`$, a trace difference bounded by $`C_\gamma\lVert n_1-n_2\rVert\min(\kappa(n_1),\kappa(n_2))^{-\gamma}`$. Both small divisors therefore enter the modulus. The resulting two-point bound for the homogenized data is of the form

  ```math
  \lVert\bar g(x)-\bar g(y)\rVert
  \le C\lVert x-y\rVert
  (\kappa(n(x))^{-\gamma}+\kappa(n(y))^{-\gamma}).
  ```

  The inverse Diophantine moment and mollification in surface charts imply $`W^{1,p}`$ for every finite $`p`$, taking $`\gamma p\lt d-1`$. Morrey's inequality gives the Hölder estimates. This proves the weaker regularity conclusions of AKMP and SZ16 from the stronger regularity of both data, including the quantitative planar fractional estimate, by the same argument. See `LiftPowerEstimate.Stmt` in [Weight.lean](../BoundaryLayers/Statements/Lift/Weight.lean), `DataConormalExtension.Stmt` and `DataLayerTrace.Stmt` in [Comparison.lean](../BoundaryLayers/Statements/Data/Comparison.lean), `DataChartMollify.Stmt`, `DataFractionalFromSmooth.Stmt` in [Surface.lean](../BoundaryLayers/Statements/Data/Surface.lean), and `DataQuantitativeSobolev.Stmt`, `DataSZ16Sobolev.Stmt` in [Regularity.lean](../BoundaryLayers/Statements/Data/Regularity.lean).

- **Higher-order expansion.** The proof of SZ16 Theorem 9.1 retains the first and second periodic cell equations and separates the residual into four compatible Neumann problems. The order-$`\varepsilon`$ tangential load uses the combined convergence theorem with a bound linear in the input. For the fixed-data flux, the suboptimal first-order energy rate suffices because of the prefactor $`\varepsilon`$. The mean-zero third-order flux is estimated with a cutoff of an $`\varepsilon`$-strip and its periodic skew potential. The remaining flux is controlled by energy. Periodic integration by parts bounds the volume mean of the first corrector term at order $`\varepsilon^2`$ after multiplication by $`\varepsilon`$. These estimates give the stated order $`\varepsilon^{3/2-\sigma}`$ with the specified normalization. See `RateHigherSplit.Stmt`, `RateHigherMean.Stmt`, `RateHigherOscFluxError.Stmt` in [HigherResidual.lean](../BoundaryLayers/Statements/Rate/HigherResidual.lean) and `RateHigherExpansion.Stmt` in [HigherExpansion.lean](../BoundaryLayers/Statements/Rate/HigherExpansion.lean).

## Scope and references

The formal proofs do not follow the papers' auxiliary statements. Apart from the formulas for the homogenized data and the fractional-integral display noted above, this record does not assess those statements or individual proof steps. For the three papers the domain class is the smooth bounded uniformly convex one. Other domain classes, the additional pointwise boundary-layer estimates in the papers, convergence rates in other volume norms for the Neumann problem, and separate results about physical boundary layer tails on the sphere are outside the main statements covered here.

Three further arXiv texts serve as background references for the analysis.

- Z. Shen, *Lectures on periodic homogenization of elliptic systems*, arXiv:1710.11257 (SLN).
- C. Kenig, F. Lin and Z. Shen, *Periodic homogenization of Green and Neumann functions*, arXiv:1201.1440 (KLS).
- C. Prange, *Asymptotic analysis of boundary layer correctors in periodic homogenization*, arXiv:1205.1472 (PRA).

## The expansion paper

This section lists the differences between [Boundary layers to all orders in periodic homogenization](../../paper/boundary-layers-to-all-orders.pdf) and the statements in [Statements/Main/Expansion.lean](../BoundaryLayers/Statements/Main/Expansion.lean). It is not part of the record of errata and deviations above, and its entries are not counted in the table. The paper was revised after the formalization, and its proofs follow the formal ones. What remains are conventions and formulations.

1. **Normal coordinates and cutoffs.** The paper fixes $`r_0\in(0,1]`$ and the cutoffs once for the domain. In Lean they are a structure `Collar`, which is an argument of the statements, and `Expansion.CollarExists.Stmt` asserts that there is one. No upper bound on $`r_0`$ is imposed.

2. **Ellipticity.** `Expansion.AllOrders.Stmt` assumes the lower bound $`A E\cdot E\ge c\vert E\vert^2`$, as the paper does. The other statements use `Elliptic ell A`, which asks for the lower bound $`\ell`$ and the upper bound $`\ell^{-1}`$ for the quadratic form. For a smooth periodic coefficient with the lower bound $`c`$ there is such an $`\ell`$, which depends on $`c`$ and a bound for $`A`$.

3. **Domain of the data.** In the paper $`f`$ is defined on $`\overline\Omega\times\mathbb R^d`$ and $`g`$ on $`\Sigma\times\mathbb R^d`$. In Lean both are smooth on $`\mathbb R^d\times\mathbb R^d`$ and periodic in the second variable (`SmoothDatum`). No extension theorem is part of the statements.

4. **Size of the data.** The paper assumes that $`C^N`$ norms of $`f,g`$ are at most one. The Lean estimates have a factor $`N`$ with `DataBound` and `BoundaryDataBound` of order $`k`$. The second one bounds the derivatives of $`(x,y)\mapsto g(\pi(x),y)`$ on the neighborhood of $`\Sigma`$ of radius $`r_0`$.

5. **Estimates in the open domain.** The paper states the estimates on $`\overline\Omega`$. `Expansion.Bounds.Stmt` states them at points of $`\Omega`$. It also states that each $`V_j`$ is smooth up to the boundary; with the smoothness of $`u`$, the estimates extend to $`\overline\Omega`$ by continuity, which is not a clause of the statement. The $`L^r`$ estimates are over $`\Omega`$.

6. **Theorems 1.1 and 2.3 in several statements.** `Expansion.AllOrders.Stmt` is Theorem 1.1 for given coefficients and data. Its constant depends on them. That it depends only on bounds for finitely many derivatives is part of `Expansion.Bounds.Stmt`, which holds for every admissible family, every solution of the recursion and every solution $`u`$. The existence, smoothness and uniqueness in Theorem 2.3 are `Expansion.Solvable.Stmt`.

7. **Dependence of the constants.** The paper fixes $`r_0`$ and the cutoff functions once for the given domain. In Lean they are part of the normal coordinates `col`, so a constant which depends on $`\Omega`$ in the paper depends on $`\Omega`$ and `col` in Lean. In the other direction, the recursion is solved for every $`\varepsilon\in(0,1)`$ in `Expansion.Solvable.Stmt`, and Theorem 2.3 states this for small $`\varepsilon`$.

8. **Norms of derivatives.** $`\nabla^i`$ is measured by the operator norm of the $`i`$th Fréchet derivative. This changes constants by factors depending on $`d`$ and $`i`$.

9. **Relative error.** The two estimates of Proposition 1.3 are two statements. `Expansion.GradientLower.Stmt` gives the constant $`c_0`$. `Expansion.RelativeError.Stmt` holds for every $`c_0`$ for which the lower bound is true. The constant is written as $`CN/c_0`$, where $`C`$ does not depend on $`c_0`$, and the estimate as a product, without division by $`\Vert\nabla u\Vert_{L^r}`$.

10. **Constants of an admissible family.** The paper assumes $`H\ge1`$. `Admissible` has no such clause, but its conditions imply it, because every boundary point belongs to at least one support.

11. **Layers off the boundary.** The paper defines the layers for $`p\in\Sigma`$ and extends them along the normals. In Lean the slow variable runs through the neighborhood of radius $`r_0`$, the data of each layer problem are taken at $`\pi(p)`$, and the recursion constrains its functions only on the sets named in `IsExpansion`. Uniqueness in `Expansion.Solvable.Stmt` is stated on those sets.

12. **Background facts.** Some known facts are proved in the form in which they are used. `Expansion.DomainEnergy.Stmt` is the energy inequality for functions with zero boundary values, with the estimates which follow from it; the version for sources in divergence form is not part of it. No surface measure occurs: the estimates of Section 5 use the volume of thin boundary strips (`Expansion.StripVolume.Stmt`).

13. **Not formalized.** The numerical example of the figure, the remark that one more term removes the logarithm for $`r=1`$, and the discussion of the expansion in the two examples at the end of the paper have no Lean statement. The domains in Proposition 1.4 are connected by construction, but the formal statement does not say so.

## The structure paper

This section lists the differences between [The structure of homogenized boundary data](../../paper/homogenized-boundary-data-structure.pdf) and the formal statements and proofs. The statements are in [Statements/Main/Structure.lean](../BoundaryLayers/Statements/Main/Structure.lean), [Principal.lean](../BoundaryLayers/Statements/Main/Principal.lean), [Points.lean](../BoundaryLayers/Statements/Main/Points.lean) and [Cones.lean](../BoundaryLayers/Statements/Main/Cones.lean). It is not part of the record of errata and deviations above, and its entries are not counted in the table.

### Statements

1. **The homogenized data.** In the paper they are the data of the limit problem as $`\varepsilon\to0`$, and Section 2 recalls the formulas (2.5) and (2.6) for them. In Lean the formulas are the definition (`DirichletData`, `NeumannData`), and they are written with the layers of the adjoint coefficient. By (2.4) they are equivalent to (2.5) and (2.6). In the Dirichlet formula of Lean only the normal derivatives occur, because the tangential derivatives of the corrector and of the layer cancel at the boundary. The definitions are the formulas of the first three papers with the corrections listed above, and the Neumann formula is required at the good normals. That the solutions of the oscillating problems converge to the solutions with these data is a separate theorem, for the Dirichlet problem `Combined.DirichletRate.Stmt` and for the Neumann problem `Combined.NeumannRate.Stmt`.

2. **The continuous representative.** The paper denotes it by $`\bar g`$ from Theorem 1.1 on. The Lean statements name it: `ContinuousDatum Ω gbar v` says that `v` is continuous on $`\partial\Omega`$ and equal to the homogenized datum almost everywhere. That it is unique is a background theorem, `RegCharts.Stmt`.

3. **Good and Diophantine normals.** The predicate `Diophantine n` was introduced for the first three papers. It is the condition which this paper calls *good*. The Diophantine normals of the paper are those of the points in the sets $`\mathcal E_{\kappa,\sigma}`$, which are called `diophantineSet Ω κ σ`.

4. **Constants.** `Elliptic ell A` contains the first inequality of (1.1) and the bound $`A\Xi\cdot\Xi\le\ell^{-1}\vert\Xi\vert^2`$ for the quadratic form, with one number $`\ell`$. Both follow from (1.1) for $`\ell=\min(\lambda,1/M)`$. The second one is weaker than the bound for $`\vert A\Xi\vert`$ in (1.1), since $`A`$ need not be symmetric. A bound for $`A`$ itself is contained in `CoefficientBound k M A`, which bounds the entries of $`A`$ and their derivatives through order $`k`$. The order $`k`$ is chosen before the domain, the ellipticity and $`M`$, and the constant before the coefficient and the data. For the kernels there is one order $`r(j,q)`$ for each estimate.

5. **Norms in the fast variable.** The paper takes the values of the kernels in the spaces $`H^s(\mathbb T^d)`$. Lean has bounds for all derivatives in the normal and in the phase together, in the maximum norm. For all $`s`$ and all orders together these are equivalent conditions.

6. **The series.** The paper bounds the sum over all rational directions of $`N_\nu^q\Vert B_\nu\Vert`$. Lean bounds each term by $`C(j,q)N_\nu^{-q}`$ for every $`q`$. In Lean the vector $`\omega`$ is expressed in orthonormal coordinates of $`\nu^\perp`$, the frame `e`, the smooth function $`K_0`$ is defined in a shell around the sphere, and the profile $`B_\nu`$ in a neighborhood of the unit sphere for all $`\rho\gt0`$. It is zero for $`\rho\ge1/2`$. In the paper it vanishes near $`\rho=1/2`$.

7. **Local coordinates and cutoff functions.** The paper states the regularity theorems on $`\partial\Omega`$. In Lean they are statements about the product $`\varphi\cdot(\bar g\circ\psi)`$ on $`\mathbb R^D`$, for local coordinates $`\psi`$ and a cutoff function $`\varphi`$, with the norm of $`g`$ over the support of $`\varphi`$. This is the function which the paper calls a localization in Section 9. The norms on $`\partial\Omega`$ and the partition of unity are not defined in Lean. Theorem 1.3 is local as well. Its first part holds for every cutoff function which is not zero at the kink. Its second part needs only that the localized function has no kink.

8. **Function spaces.** `BesovBound` uses the differences of order $`J`$ with $`\vert h\vert\le1`$. `SobolevBound` uses weak derivatives and, for $`s=k+\theta`$ with $`\theta\gt0`$, the Gagliardo seminorm of the derivative of order $`k`$. The paper defines $`W^{s,p}`$ for such $`s`$ as the space $`B^s_{p,p}`$, which is the same space. The estimate in weak $`L^{D/(j-1)}`$ is written with the measure of the sets $`\{\Vert G\Vert\gt t\}`$.

9. **Expansions at points.** All expansions at a rational direction hold in Lean for $`0\lt r\le1/2`$, with one constant. Theorem 1.5 of the paper has $`O(\rho^2)`$ as $`x\to x_0`$. In `PointExpansion.Rational.Stmt` the points are in a compact set $`S`$ in the domain of local coordinates, and the norm of $`g`$ is taken over a compact neighborhood of $`S`$. In `PointExpansion.Diophantine.Stmt` the right side of (1.11) has the norm of $`g(x,\cdot)`$ in $`L^2(\mathbb T^d)`$ at the same point $`x`$, which is smaller than the norm in the paper.

10. **Mean energies.** The cones are given by the numbers `ValueEnergy` and `FluxEnergy`, which are defined with the bounded solutions of the homogenized equation in the half-space. This is the form of Theorem 1.5. The paper proves its equality with the series in Theorem 7.1 in (7.3). In Lean this is contained in the background theorem `RegSlowSolution.Stmt`. The lifted layers have the phase at the nearest boundary point as variable, so the coefficient is $`A(\theta-t\nu)`$. The paper uses the phase $`y=\theta-t\nu`$ at the point itself.

11. **The cones of the Neumann data.** The paper writes the flux of the test as $`L_nw^{*,l}`$ with explicit arrays $`w^{*,l}`$. `ConeData.Neumann.Stmt` says that there are smooth periodic arrays with this property, for all normals at once. They are the arrays `b`.

12. **The cone formula.** `ConeFormula.Dirichlet.Stmt` and `ConeFormula.Neumann.Stmt` contain the continuous extension of the means from the good normals to all normals, and a bound $`Cr^2`$ for the error in place of the right derivative. In the Dirichlet problem the linear part is `layerGreen`, which is the form in Green's identity of the paper, written in the variables $`(\theta,t)`$. In the Neumann problem it is the sum of the two means of boundary values in (7.2), minus `layerGreen`. The convergence of the series is `HasSum` in $`\mathbb C`$, which for these series means absolute convergence.

13. **The boundary values in the Neumann problem.** Proposition 7.2 fixes the additive constant by the mean of the layer at $`\nu`$. In `ConeTrace.Neumann.Stmt` all layers have mean zero on the boundary. The error is at most $`Cr`$ for $`0\lt r\le1/2`$, for all derivatives up to a given order.

14. **The kernels with all derivatives.** The paragraph after Proposition 6.2 concerns the kernels, the outputs and the pairings with values in $`H^s(\mathbb T^d)`$. `PointExpansion.Kernels.Stmt` is the statement for the kernels, with the maximum norm of all derivatives in $`y`$. `PhaseDifferentiableAt` is differentiability in $`n`$ along the sphere in this sense.

15. **The outputs and the pairings.** `PointExpansion.Layers.Stmt` is the statement for them. The output of the Neumann problem is the array of all $`T_{ij}\cdot\nabla v`$. The inputs are bounded by the same numbers $`M_i`$ as the coefficient.

16. **The laminate.** The statements about the laminate hold on the half sphere $`x_1\gt0`$ and not only near $`e_1`$, with a constant which depends on $`\eta`$ and $`d`$. The homogenized Neumann datum is a bounded function $`h`$ with $`\int h\varphi=-\int\sum\bar g_{il}T_{il}\cdot\nabla\varphi`$ for all smooth $`\varphi`$, and its formula holds almost everywhere.

17. **Kinks at every rational normal.** `KinksEverywhere.Stmt` has any upper bound $`S`$ for $`\vert a\vert`$ in place of the maximum. The homogenized Neumann datum $`h`$ is defined in the weak sense. Its discontinuity is stated for all functions which are equal to $`h`$ almost everywhere. A kink is stated in the same way (`NoDerivativeAt`): no function equal to the homogenized datum almost everywhere is differentiable there.

18. **The outputs near a rational direction.** Proposition 4.4 is not one statement in Lean. It follows by Taylor's formula from two background theorems, and this step is not formal. `RegBallPole.Stmt` says that the outputs are smooth in polar coordinates, with bounds which are powers of $`R`$, and gives their values at $`\rho=0`$. `RegSlowBlock.Stmt` identifies the coefficients in (4.10), with constants which depend on $`R`$ in an unspecified way.

19. **Not formalized.** The figures and the numerical computation in the example. The remark that there are kinks in every neighborhood of every point in the example is not stated separately; it follows from `KinksEverywhere.Stmt`, because the rational directions are dense. The form of the localized data as a series of cones is a background theorem, `RegLocalForm.Stmt`. The following remarks have no Lean statement: that a cone which is not linear belongs to $`W^{s,p}`$ near its vertex if and only if $`s\lt1+D/p`$; that (1.10) is equivalent to a bound for the distances of the lattice points from a line, and that $`\mathcal E_{\kappa,\sigma}`$ is empty for $`\sigma\lt d/D`$; and that the homogenized Dirichlet data at a point with rational normal are the mean of the tail. In the example of the laminate Lean says nothing about the cone at $`-e_1`$ and the other points with $`x_1\le0`$.

### Proofs

The formal proofs follow the plan of the paper: finitely many modes, polar coordinates near a rational direction, interpolation between the cutoffs, and the series. Most of the lemmas of Sections 3 to 9 have counterparts in Lean, which are listed in the [correspondence](correspondence.md#by-section-of-the-structure-paper) and are often not literally the same. The main differences are these.

1. **Decaying solutions (Lemma 3.1).** `RegGraphSplit.Stmt` concerns a system of ordinary differential equations with a decreasing energy, without reference to layers. It assumes that no frequency is small, and its constants are powers of one large number $`K`$. The bounds which are uniform in the normal are a separate theorem, `RegBallBound.Stmt`. The formal proof of the splitting uses a correction to the energy which gives coercivity directly.

2. **Green's identity (Lemma 3.2).** There is no separate statement of the lemma. The proofs of the background theorems use it for two layers with the same normal, often for one mode at a time. In `RegConeDirichlet.Stmt` and `RegConeNeumann.Stmt` the first terms on the right are only said to be linear, because they are derivatives of smooth functions of the normal. The form in Green's identity enters through the theorems 40 and 41.

3. **Continuation (Lemmas 3.3 and 3.4).** `RegContinuation.Stmt` contains the existence of the smooth solution and its bounds. It does not contain the uniqueness, nor that the solution is holomorphic in parameters. Lemma 3.4 has no separate counterpart. The equation for the invariant space is solved in the proofs of `RegGraphFamily.Stmt`, `RegFastContinuation.Stmt` and `RegSlowColumns.Stmt`, for the fast solutions by substitution in a triangular system.

4. **The limit of the cutoff (Section 5).** `RegBallExact.Stmt` gives the convergence at a good normal for each Fourier coefficient. The layers at a rational direction are not constructed as limits of the finite ones. They exist by the energy estimate for the lifted problem, which was proved for the first papers at every normal, and `RegRationalLimit.Stmt` says that the tails and the currents converge to theirs. That the fields converge with all derivatives (Lemma 5.2) is not a formal statement.

5. **Dependence on finitely many derivatives.** The kernels are first constructed for a coefficient with bounds for all derivatives (`RegKernelDirichlet.Stmt`, `RegKernelNeumann.Stmt`). A second construction keeps track of the orders and gives constants with finitely many of them (`RegDirichletKernel.Stmt`, `RegNeumannKernel.Stmt`). Theorems 28 to 38 use the second one.

6. **Analyticity in the parameter (Lemma 8.1).** The paper uses complex parameters $`\eta`$. The formal proof uses real analytic functions with values in spaces of Fourier coefficients. The correctors are given by an analytic family of invertible operators, and the layers with finitely many modes by the implicit function theorem. The limit of the cutoff uses uniform bounds for the Taylor coefficients.

7. **Theorem 1.6.** The formal proof counts the zeros of analytic functions as the paper does. It constructs the homogenized Neumann datum by integration by parts along rotations of the sphere, and obtains the discontinuity by a test with an odd function in the rescaled weak formulation.

8. **Cones in function spaces (Section 9).** To exclude the critical Besov spaces, one needs that a Lipschitz function which is homogeneous of degree one and whose differences of order $`J\ge2`$ vanish is linear. The formal proof goes down from the order $`J`$ to the order two along arithmetic progressions. The paper regularizes the function and differentiates. That the derivatives of order $`d`$ are not all measures is proved with a sum of rescaled test functions with disjoint supports.
