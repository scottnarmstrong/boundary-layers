# The proof

[Lean formalization](../README.md)

We prove homogenization for elliptic systems with smooth periodic coefficients and oscillating Dirichlet or Neumann data on a smooth bounded uniformly convex domain in dimension $`d\ge2`$. The errors in $`L^2`$ are $`O(\varepsilon^{1/2-\sigma})`$ for $`d\ge3`$ and $`O(\varepsilon^{1/4-\sigma})`$ for $`d=2`$, for every positive loss $`\sigma`$. In the Dirichlet problem the solutions are uniformly bounded, so the estimates also give rates for the $`q`$-th power of the $`L^q`$ norm, $`2\le q\lt\infty`$. Both effective boundary data (the trace and the Neumann tangential primitives) belong to $`W^{1,p}`$ for every finite $`p\gt1`$. We also prove the expansion with an order-$`\varepsilon`$ boundary layer term for the Neumann problem with fixed data in $`d\ge3`$.

These conclusions give AKMP Theorem 1, SZ16 Theorems 1.1, 1.2 and 9.1, SZ17 Theorems 1.1 and 1.2 and their Hölder consequences. The combined Dirichlet rate improves the powers $`1/3`$ and $`2/3`$ of the original AKMP estimate in dimensions two and three to $`1/2`$ and $`1`$. The centered Neumann rate also covers the plane. See [the sources](sources.md) for the papers. The boundary averaging argument comes from AKMP Sections 2–4, 6–7 and SZ16 Sections 3–8. In place of the Poisson kernel expansion in AKMP Section 5 and the Neumann function estimates in SZ16 Section 2, §§3–5 establish localized dual estimates and an expansion of adjoint boundary traces. The decomposition into second cell correctors and an effective boundary layer in §8 comes from SZ16 Section 9. The weighted estimate and comparison of layers in §7 use the ideas of SZ17 Sections 2–3. The comparison here uses the smaller Diophantine constant in place of the larger one in SZ17 (1.19). The required trace estimate follows from a solenoidal extension with a small divisor loss in place of the uniform boundary-flux estimate SZ17 (3.27), together with a dyadic energy estimate. It gives a two-point Sobolev estimate. We use a Lipschitz scale and balls for the boundary covering. The constants in the Sobolev estimates depend on the domain, as is necessary even for constant Dirichlet data. We use positive boundary curvature, the domain side of the supporting plane and the coercive operator convention. The order-zero Neumann load is centered to ensure compatibility. The adjoint identity determines the order of matrix factors in the effective data, including the inverses in SZ17 (2.13) and (3.6). In dimension two we give the fractional regularity estimate in place of the empty Sobolev range of SZ16 (1.17). See [Errata and deviations](differences.md).

The background energy expansion and affine excess iteration in §§1–2 use the methods in Shen's [lecture notes](https://arxiv.org/abs/1710.11257), Chapters 1–3 and Sections 4.5, 5.1, 5.4 and 6.1. The boundary correctors and expansions in §§4–5 play the role of those in Kenig–Lin–Shen ([arXiv:1201.1440](https://arxiv.org/abs/1201.1440), Sections 2–4). The proof uses no Green, Poisson or Neumann functions for the elliptic boundary value problems. The only free-space potential used is the explicit scalar Laplace potential in §5.2. All the needed boundary estimates follow by testing localized volume problems against each other and using an all-scale homogeneous Lipschitz estimate. The convergence assertions concern volume $`L^2`$ norms. It suffices to bound the pairing of the error with arbitrary $`L^2`$ sources by their norm, including in dimension two. This replaces estimates of expansions of the Poisson and Neumann functions by estimates of the boundary traces of adjoint solutions. The weighted estimate on the lifted cylinder is proved by an energy argument on slabs. The fixed-data rate needed in §8 is only of order $`\varepsilon^{1/2}`$ before multiplication by $`\varepsilon`$.

## Conventions

Let $`A=(A_{ij})`$ act on gradients with $`m`$ system components and $`d`$ spatial components, with $`A_{ij}`$ real $`m\times m`$ matrices. It is smooth and $`1`$-periodic in every coordinate, with $`m\ge1`$. The ellipticity inequalities are $`\lambda\lvert E\rvert^2\le A E\cdot E\le\lambda^{-1}\lvert E\rvert^2`$ for all gradient matrices $`E`$, $`\lambda\gt0`$. Smooth periodicity gives a separate full operator norm bound, including the skew part. The adjoint has blocks $`A^*_{ij}=A_{ji}^{\mathsf T}`$. Write $`A^\varepsilon(x)=A(x/\varepsilon)`$, $`L_\varepsilon=-\mathrm{div}(A^\varepsilon\nabla)`$, $`L_0=-\mathrm{div}(\widehat A\nabla)`$, where $`\widehat A`$ is defined in §2. A star on an operator or corrector denotes the corresponding construction for $`A^*`$. Repeated spatial and system indices are summed. A corrector with spatial index $`k`$ is a matrix of columns, one for each affine input $`P_k(x)=x_k e^\beta`$ (the system index $`\beta`$ is often suppressed). Products always act on the system vector on their right.

The normal $`n`$ is outward, $`\Sigma=\partial\Omega`$, $`\delta(x)=\mathrm{dist}(x,\Sigma)`$, $`T_{ij}(n)=n_i e_j-n_j e_i`$ and $`P_n=I-n\otimes n`$. Haar measure on $`\mathbb T^d=\mathbb R^d/\mathbb Z^d`$ has mass one and $`\langle\cdot\rangle`$ denotes its integral. Surface and volume measures are ordinary measures. Write $`\mathrm{avg}_U(f)=\frac{1}{\lvert U\rvert}\int_U f`$ for the average on $`U`$, where the measure is volume or surface measure according to the region. For a smooth slow-fast input $`g(x,\theta)`$ periodic in $`\theta`$ write $`g^\varepsilon(x)=g(x,x/\varepsilon)`$. In the rate proof use the norm
```math
\mathcal G_k(g)=\sup_{x\in\Sigma,\theta\in\mathbb T^d}\lvert\nabla_x g(x,\theta)\rvert
+\max_{0\le j\le k}\sup_{x\in\Sigma,\theta\in\mathbb T^d}\lvert\nabla_\theta^j g(x,\theta)\rvert.
```
These are separate slow and fast derivatives, as in the rate statements. The slow derivative here is the ambient first derivative of the smooth input. The $`C^1(\Sigma)`$ norms in the data regularity estimates below use only tangential slow derivatives.

Unless specified $`0\lt\varepsilon\le1`$, $`\ell_\varepsilon=\log(2+1/\varepsilon)`$, and $`C`$ denotes a constant depending on $`d,m,\lambda`$, finitely many coefficient seminorms and the fixed geometry. Constants may also depend on regularity orders and specified losses, chosen first. They are uniform in the microscopic scale, normal, plane offset and phase. Dependence on a small divisor is stated explicitly. All unmarked $`L^2`$ norms on a fixed domain are volume norms.

For the estimates on variable domains use the class of dilated translates $`s\Omega+z`$, $`s\ge1`$, all half-spaces, and the whole space. These domains are convex and admit charts of a common size with common derivative bounds. At radii at most one their caps have volume comparable to $`r^d`$. On flat domains this holds at all radii. Uniform constants on the variable domains use the chart bounds and local geometry. On the fixed $`\Omega`$ one can enlarge constants to treat radii up to its diameter. The boundary is covered by graph charts and a collar $`y-tn(y)`$ whose Jacobians are bounded above and below. In inward tangent coordinates at $`p\in\Sigma`$ the graph is $`t=h(z)`$, with $`h(0)=Dh(0)=0`$, $`0\le h(z)\le C\lvert z\rvert^2`$. Convexity gives $`\Omega\subset\{(x-p)\cdot n(p)\lt0\}`$ globally. The graph area element is $`J\,dz`$, $`J=(1+\lvert Dh\rvert^2)^{1/2}`$. Surface balls centered on $`\Sigma`$ have measure comparable to $`r^{d-1}`$ for small $`r`$, and the upper area bound holds for arbitrary centers. All these claims follow by the inverse function theorem in the fixed charts, compactness and scaling.

The two homogeneous boundary conditions are zero trace (D) and zero outward conormal (N). Neumann potentials are taken modulo constants when using gradients, and have volume mean zero when solving on $`\Omega`$ unless a different normalization is stated. Whole space estimates use the gradient space with free tests. Smoothness up to a face is understood locally in ambient coordinates.

## §1. Fixed-scale theory

### §1.1. Integration, Poincaré, trace and extension

**Statement.** The divergence theorem and Green's integration-by-parts identity hold for smooth fields on the bounded domains of the class. On unbounded members use a compactly supported smooth flux for the divergence theorem, and at least one compactly supported smooth test or solution factor for Green's identity. Further extensions require a cutoff argument controlling the term at infinity. For smooth tests on the closed surface,
```math
\int_\Sigma v\cdot T_{ij}\nabla f=-\int_\Sigma f\cdot T_{ij}\nabla v.
```
On a convex cap $`U=D\cap B_r(p)`$ one has $`\Vert v-\overline v_U\Vert_2\le Cr\Vert\nabla v\Vert_2`$. For a boundary-centered cap and zero physical trace one can omit the mean. Uniform charts give
```math
\Vert v\Vert_{L^2(\partial D)}^2\le C(\Vert v\Vert_2\Vert\nabla v\Vert_2+\Vert v\Vert_2^2),\qquad
\Vert v\Vert_{L^2(\mathrm{dist}(x,\partial D)\lt a)}\le C\sqrt a\Vert v\Vert_{H^1(D)}
```
for $`0\lt a\le1`$. The corresponding local scaled trace estimates hold on smaller caps. On $`\Omega`$ there is a bounded $`H^1`$ extension to the whole space, and $`\Vert v/\delta\Vert_2\le C\Vert\nabla v\Vert_2`$ for zero trace.

**Proof.** Flattening the face gives surface measure by the Gram determinant of the graph map. The divergence theorem follows by the product rule and one-dimensional integration in the graph coordinate, with a partition of unity. The surface divergence of $`T_{ij}`$ vanishes by extending $`n`$ as the gradient of signed distance and contracting its symmetric derivative with the antisymmetric coordinate pair. Surface integration by parts gives the displayed identity.

On a convex set write $`v(x)-v(y)`$ as the integral of its gradient on the segment. Square, integrate over both endpoints, split the segment parameter at $`1/2`$ and change the endpoint whose coefficient is at least $`1/2`$. This bounds the double integral by $`C_d\lvert U\rvert\mathrm{diam}(U)^2\int_U\lvert\nabla v\rvert^2`$. For zero trace extend by zero to the ball. The supporting plane leaves at least half the ball outside $`D`$, so the mean is controlled by the same oscillation estimate.

On the flattened collar, integrate the derivative of a cutoff times $`\lvert v\rvert^2`$ in depth and apply Cauchy–Schwarz. This proves the multiplicative trace bound. The same integration bounds the depth-integrated strip mass by $`Ca\Vert v\Vert_{H^1}^2`$. Rescaling gives the cap trace version. In particular
```math
\int_\Sigma\sup_{0\lt t\lt t_0}\lvert v(y-tn)\rvert^2\,d\sigma\le C\Vert v\Vert_{H^1(\Omega)}^2
```
with essential supremum for Sobolev functions. Extend by reflection in graph coordinates and patch with a finite partition. Hardy's inequality follows by integrating $`\lvert v\rvert^2/t^2`$ by parts for zero initial value in the collar, using Cauchy–Schwarz, and bounding the rest by Poincaré. Reflection and convolution give smooth approximations. For zero trace a cutoff vanishing for $`\delta\lt a`$ costs at most $`C\Vert v/\delta\Vert_{L^2(\delta\lt2a)}`$ in the gradient norm, tending to zero. The local chart proofs use cutoffs of bounded overlap and uniform derivative bounds, also on unbounded domains.

### §1.2. Energy and smooth solvability

**Statement.** On a bounded smooth convex domain the Dirichlet problem with smooth data and the Neumann problem with smooth data $`F,g`$ satisfying $`\int_D F+\int_{\partial D}g=0`$ have unique smooth solutions (with a fixed mean in N). On a domain in the variable class there is a homogeneous energy solution for each smooth compact volume source, mean-free in the free-trace case. Its norm is bounded by the gradient dual norm of the source. A weak flux load $`-\int G\cdot\nabla v`$ for $`G\in L^2`$ is always admissible. On the domain this represents $`Lu=\mathrm{div}G`$, with matched outward conormal $`-n\cdot G`$ in N when a boundary normal flux is defined. Equivalently, in the positive-pairing convention used for the natural fluxes in §8 and by Lean's `volumeLoad`, put $`G_+=-G`$. The load $`+\int G_+\cdot\nabla v`$ represents $`Lu=-\mathrm{div}G_+`$ with matched outward conormal $`n\cdot G_+`$ in N. The same assertions apply to adjoints.

**Proof.** Complete the gradients of compact smooth tests with zero trace in D, or restrictions of ambient compact smooth tests in N, in the $`L^2`$ norm. This is a closed Hilbert subspace. The coefficient pairing is bounded and coercive on it. On a planar unbounded free-trace domain a nonzero total scalar source fails to be continuous on this space. Indeed, cutoffs equal to one on a radius-$`R`$ ball and tapering linearly in logarithmic radius to zero at $`R^2`$ have squared gradient norm $`O(1/\log R)`$. In every dimension the flux loads and mean-zero compact sources used here are continuous. A compact source of mean zero is bounded on gradients by subtracting the mean on a convex patch containing its support and applying §1.1. For D use a larger boundary-centered patch and zero trace. On bounded domains, arbitrary compatible bulk and boundary loads are bounded by Poincaré and trace after subtraction of a mean. A nonzero Dirichlet trace is lifted first and its energy pairing subtracted. Lax–Milgram gives a unique gradient with norm at most $`\lambda^{-1}`$ times the dual norm. Local potentials are reconstructed by anchoring the mean on a fixed interior ball in N and using Poincaré on increasing convex caps, or by using zero trace on a boundary cap in D. The reconstructed functions are locally $`H^1`$ and satisfy the equation. There need be no global $`L^2`$ norm of the potential on an unbounded domain. Smooth data give smoothness by §1.3. The same argument with weak $`L^2`$ sources gives the energy solutions and approximation by smooth solutions used below. A useful special case is a mean-zero $`F\in L^2(U)`$ on a convex cap of radius $`a`$. Solve the gradient variational problem with the identity tensor on $`U`$ and source $`F`$, obtaining a gradient $`W`$ with $`\int_U F\cdot v=\int_U W\cdot\nabla v`$. Extend $`-W`$ by zero to obtain a flux $`G`$ such that $`\int_U F\cdot v=-\int_U G\cdot\nabla v`$ and $`\Vert G\Vert_2\le Ca\Vert F\Vert_2`$. There is no flux term on the artificial cap boundary in this weak identity.

### §1.3. Local smooth estimates and the global second derivative estimate

**Statement.** Let $`B`$ be smooth and uniformly elliptic with bounded jets on a patch of radius 2. A solution with volume source $`f`$ and smooth trace or conormal $`g`$ on the physical face has, on the patch of radius 1, its $`C^j`$ norm bounded by
```math
 C_j(\Vert u\Vert_{L^2(D\cap B_2)}+\Vert f\Vert_{C^k}+\Vert g\Vert_{C^k})
```
for a sufficiently large finite $`k`$ and coefficient and chart orders. Interior estimates omit $`g`$. The constant in the homogeneous gradient estimate can use $`u-c`$ in N. On domains with uniform charts, with zero trace or conormal $`n\cdot G`$, the global estimate for finite gradients is
```math
\Vert\nabla^2u\Vert_2\le C(\Vert f\Vert_2+\Vert\nabla G\Vert_2+a^{-1}\Vert G\Vert_2+a^{-1}\Vert\nabla u\Vert_2)
```
when $`Lu=f`$ and coefficient and chart norms at scale $`a\le1`$ are bounded. We may take $`G=0`$ in D.

**Proof.** Flatten the face in the weak equation, incorporating the Jacobian in the coefficients and source. The normal block is uniformly invertible by coercivity. Lift smooth Dirichlet data in the normal coordinate. For conormal use the flux lifting identity $`\int_{\partial D} v\cdot nG=\int_D v\cdot\mathrm{div}G+G\cdot\nabla v`$. Test with a squared cutoff times the solution, or its mean-free part, for the energy estimate. Test next with a backward tangential difference of the squared cutoff times a forward tangential difference of the solution. This preserves the zero trace in D and is admissible in N. Moving the difference off the test controls coefficient differences by bounded first derivatives, and the bulk $`L^2`$ source by the first derivative of the test difference. Absorption bounds all second derivatives with a tangential index. Isolate the remaining second normal derivative using the normal block of the equation. Repeat on nested charts, differentiating tangentially and recovering higher normal derivatives in increasing normal order. Interior differences work in every coordinate. Sobolev embedding on the smaller patch follows by reflection matching the necessary jets, extension and Fourier Cauchy–Schwarz. This proves the smooth estimates and bootstraps weak solutions. Summing squares of the second derivative bound over fixed-size patches of bounded overlap, then changing length units to $`a`$, gives the global estimate. The detailed flat estimates are `FlatWeakCaccioppoli`, `FlatTangentialDerivative`, `FlatNormalRecovery`, `FlatHigherJet`, `SupportedJetEmbed` and `WeakPatchSmooth`.

In Lean: [domain class](../BoundaryLayers/Statements/Found/Class.lean), [surface](../BoundaryLayers/Statements/Found/Surface.lean), [integration](../BoundaryLayers/Statements/Found/Integration.lean), [Poincaré](../BoundaryLayers/Statements/Found/Poincare.lean), [trace](../BoundaryLayers/Statements/Found/Trace.lean), [density](../BoundaryLayers/Statements/Found/Density.lean), [energy](../BoundaryLayers/Statements/Found/EnergyCore.lean), [loads](../BoundaryLayers/Statements/Found/Loads.lean), [solvability](../BoundaryLayers/Statements/Found/Solvability.lean), [flat regularity](../BoundaryLayers/Statements/Found/FlatRegularity.lean), [estimates](../BoundaryLayers/Statements/Found/Estimates.lean), [weak regularity](../BoundaryLayers/Statements/Found/WeakRegularity.lean), [Sobolev](../BoundaryLayers/Statements/Found/Sobolev.lean), [shared statements](../BoundaryLayers/Statements/Found/Shared.lean).

## §2. Periodic cells and uniform Lipschitz estimates

For a constant gradient $`E`$, solve the cell equation $`-\mathrm{div}(A(E+\nabla\chi_E))=0`$ with mean-zero periodic $`\chi_E`$. Use torus characters $`e^{2\pi i k\cdot\theta}`$ for $`k\in\mathbb Z^d`$. A directional derivative in $`v`$ has symbol $`2\pi i k\cdot v`$. Orthogonality and density of the characters give Parseval and Fourier synthesis. Repeated integration by parts gives rapid coefficient decay for smooth periodic functions. The mean-free torus Poincaré inequality follows from Parseval on nonzero lattice frequencies. Galerkin approximation in real trigonometric polynomials, coercivity, periodic difference quotients and the same derivative bounds as in §1.3 give a smooth normalized solution with all finite jets bounded by coefficient seminorms and $`\lvert E\rvert`$. More explicitly the trigonometric spaces are invariant under differentiation. Differentiate their finite-dimensional equations and absorb the lower-order commutators. The uniform high Sobolev norms give a subsequence converging in every fixed smooth norm. Density of trigonometric tests gives the equation. These are `TorusGalerkinExists`, `TorusVariationalBounds`, `TorusSmoothCompact`, `TorusGalerkinLimit` and `TorusPeriodicSolve`.

Set $`\widehat A E=\langle A(E+\nabla\chi_E)\rangle`$. Testing by the cell corrector gives coercivity with the same lower bound, since the gradient has zero mean. Testing primal and adjoint cell equations with each other's cell correctors gives $`\widehat{A^*}=\widehat A^*`$. For each affine column define
```math
b_{ik}=A_{ij}(I_{jk}+\partial_j\chi_k)-\widehat A_{ik},
\qquad b_{ik}=\partial_l\phi_{lik},\qquad \phi_{lik}=-\phi_{ilk},
```
where $`I_{jk}=\delta_{jk}I_m`$. Indeed $`b`$ is mean-free and divergence-free. Solve $`\Delta w_{ik}=b_{ik}`$ on the mean-free torus by Fourier inversion. Then $`\partial_i w_{ik}=0`$ and $`\phi_{lik}=\partial_lw_{ik}-\partial_iw_{lk}`$ has the asserted divergence. Fourier inversion likewise gives a smooth periodic divergence primitive for every smooth mean-free field. The cell identities hold for the adjoint as well.

### §2.1. A cutoff expansion

**Statement.** Let $`F`$ be an $`L^2`$ load supported in a unit cap, touching the physical face if necessary, with its integral zero in N. The cap is boundary-centered in D. Let $`\varphi_\varepsilon,\varphi_0`$ solve the homogeneous problems for the same $`F`$. Then
```math
\Vert\nabla(\varphi_\varepsilon-\varphi_0-\varepsilon\chi_k^\varepsilon\zeta\partial_k\varphi_0)\Vert_2\le C\sqrt\varepsilon\Vert F\Vert_2,
```
where $`0\le\zeta\le1`$, $`\zeta=0`$ on the physical face and the strip of depth less than $`\kappa\varepsilon`$, $`\zeta=1`$ beyond depth $`2\kappa\varepsilon`$, and $`\lvert\nabla\zeta\rvert\le C/\varepsilon`$ (one in whole space). Here $`0\lt\kappa\le1`$ is a fixed geometric constant chosen so that $`2\kappa\varepsilon`$ stays in the common smooth collar throughout $`0\lt\varepsilon\le1`$. Compose a smooth one-dimensional cutoff with the signed collar depth. The local $`L^2`$ error of $`\varphi_\varepsilon-\varphi_0`$ on the unit cap obeys the same bound, with a suitable constant removed in N. On fixed $`\Omega`$ the estimate is global for any compatible $`L^2`$ source and yields the same boundary $`L^2`$ estimate of the difference for normalized solutions. The gradient and value estimate also holds for the fixed-domain problem with a common weak flux load $`\int G\cdot\nabla v`$, $`G\in H^1`$, with $`C\Vert G\Vert_{H^1}`$ as input bound.

**Proof.** Energy and local Poincaré give $`\Vert\nabla\varphi_\varepsilon\Vert_2+\Vert\nabla\varphi_0\Vert_2\le C\Vert F\Vert_2`$. Section 1.3 controls $`\Vert\nabla^2\varphi_0\Vert_2`$. On $`\Omega`$ use global Poincaré. For $`w=\varphi_\varepsilon-\varphi_0-\varepsilon\chi_k^\varepsilon a_k`$, $`a_k=\zeta\partial_k\varphi_0`$, the exact weak identity is
```math
\int A^\varepsilon\nabla w\cdot\nabla v
=\int (\widehat A-A^\varepsilon)(1-\zeta)\nabla\varphi_0\cdot\nabla v
-\int b_k^\varepsilon a_k\cdot\nabla v
-\varepsilon\int A^\varepsilon\chi_k^\varepsilon\nabla a_k\cdot\nabla v.
```
Replace the middle term by $`\varepsilon\int\phi_{lik}^\varepsilon\partial_l a_k\cdot\partial_i v`$. Skewness cancels the test Hessian and $`a`$ vanishes near the face. First use compact smooth tests and pass in the gradient space. Section 1.1 gives $`\Vert(1-\zeta)\nabla\varphi_0\Vert_2+\varepsilon\Vert\nabla a\Vert_2\le C\sqrt\varepsilon\Vert F\Vert_2`$. Coercivity proves the gradient assertion. Adding back the cell term, whose $`L^2`$ norm is $`O(\varepsilon\Vert F\Vert_2)`$, and using Poincaré proves the value estimate. In fixed-domain N the remainder's mean is of this latter order. The trace bound follows since the cell term vanishes on the face and the remainder has small $`H^1`$ norm. The weak flux version has exactly the same expansion because the two loads cancel, and §1.3 bounds the homogenized $`H^2`$ norm by $`C\Vert G\Vert_{H^1}`$. These arguments extend from smooth data by energy and trace convergence.

### §2.2. Local comparison

**Statement.** Let $`K_r=D\cap B_r(p)`$, with $`p\in\partial D`$ or $`B_r(p)\subset D`$. In the latter case use the free-test whole-space comparison. Suppose $`r`$ is in the radius range of §2.3 ($`0\lt r\le1`$ on curved domains and every $`r\gt0`$ on flat domains) and $`0\lt\varepsilon\le r/2`$. If $`L_\varepsilon u=f_0`$ on $`K_r`$, with constant $`f_0`$ and homogeneous physical condition, there is a solution $`v_0`$ of $`L_0 v_0=f_0`$ on $`K_{r/4}`$ with the same homogeneous physical condition, such that
```math
\Vert u-v_0\Vert_{L^2(K_{r/4})}
\le C(\varepsilon/r)^{1/2}
(\Vert u-c\Vert_{L^2(K_r)}+r^{2+d/2}\lvert f_0\rvert).
```
Here $`c=0`$ at a Dirichlet boundary center. In N and full interior balls $`c`$ may be any constant and the comparison may be shifted by a constant. In the coordinates of the unit-scale proof below, $`r`$ is rescaled to $`2`$ and the smaller cap has radius $`1/2`$.

**Proof.** First dilate by the length $`r/2`$ to the coordinates with outer radius $`2`$, keeping the same notation for the rescaled quantities. On a full interior ball use the whole-space domain. Subtract $`c`$ from the input in N or the interior and denote this shifted solution by $`u`$ in the following calculation. Let $`\eta`$ be supported in $`B_1`$, one on $`B_{1/2}`$, and $`q=A^\varepsilon\nabla u`$. Write $`P=\eta f_0-q\cdot\nabla\eta`$. Define $`v_0`$ by the gradient form with tensor $`\widehat A`$ and load
```math
\int \widehat A(u\otimes\nabla\eta)\cdot\nabla\psi+\int\psi\cdot P.
```
Here $`(u\otimes\nabla\eta)_j=u\partial_j\eta`$. The load is bounded on gradients by local Poincaré. In N $`\int P=0`$ by testing the equation with $`\eta`$ times a constant. The equation of $`\eta u`$ has the same form with $`A^\varepsilon`$ in the first summand. Where $`\eta=1`$, the equation for $`\eta u`$ is $`L_\varepsilon(\eta u)=f_0`$ and that for $`v_0`$ is $`L_0v_0=f_0`$. Test these two forms by adjoint solutions $`\varphi_\varepsilon^*,\varphi_0^*`$ of §2.1 for a source $`F`$ on $`B_{1/2}`$ (mean zero in N). Subtract to get
```math
\int(\eta u-v_0)\cdot F
=\int (u\otimes\nabla\eta)\cdot(A^{\varepsilon*}\nabla\varphi_\varepsilon^*-\widehat A^*\nabla\varphi_0^*)
+\int(\varphi_\varepsilon^*-\varphi_0^*)\cdot P.
```
The flux difference is $`b_k^{*\varepsilon}a_k+O_{L^2}(\sqrt\varepsilon\Vert F\Vert_2)`$ by §2.1. Integrating the skew potential of $`b^*`$ once, differentiating $`a`$, $`u`$ and the cutoff, costs $`C\sqrt\varepsilon\Vert F\Vert_2\Vert u\Vert_{H^1(B_1\cap D)}`$. The local value estimate controls the last integral, as its coefficient has zero mean in N. Caccioppoli bounds the local $`H^1`$ norm of the shifted input by $`C(\Vert u\Vert_2+\lvert f_0\rvert)`$. Duality gives the estimate, modulo a constant in N and the interior. Choose the additive constant of the comparison accordingly and restore the initial shift $`c`$. Mean-free smooth compact tests are dense in the mean-free space by subtracting a fixed smooth bump of integral one. In the dilation the original period becomes $`2\varepsilon/r`$ and the original source becomes $`(r/2)^2 f_0`$. Undoing the $`L^2`$ volume factor gives the stated estimate.

### §2.3. The all-scale Lipschitz estimate

**Statement.** For a homogeneous solution on $`K_r=D\cap B_r(p)`$ with homogeneous physical condition,
```math
\sup_{K_{r/2}}\lvert\nabla u\rvert\le Cr^{-1}(\mathrm{avg}_{K_r}(\lvert u\rvert^2))^{1/2},
```
with $`u-c`$ in N and interior caps, for $`0\lt r\le1`$ and for every $`r\gt0`$ on flat domains. For a constant source add $`Cr\lvert f_0\rvert`$. By Poincaré the homogeneous gradient version has right side $`Cr^{-d/2}\Vert\nabla u\Vert_{L^2(K_r)}`$. All assertions hold for $`A^*`$.

**Proof.** At a boundary center minimize $`H(r)=r^{-1}(\mathrm{avg}_{K_r}(\lvert u-P\rvert^2))^{1/2}`$ over affine $`P=b\,n(p)\cdot(x-p)`$ in D, or $`P=c+Q(x-p)`$ with $`n(p)\cdot\widehat A Q=0`$ in N. In an interior ball allow all affine functions. Let $`s(r)=\lvert\nabla P_r\rvert`$ for the least-squares fit. An inscribed ball of comparable radius controls the slope and intercept norms by the affine average, and restriction gives
```math
\lvert\nabla P_{\theta r}-\nabla P_r\rvert\le C_\theta H(r)
```
for a fixed $`0\lt\theta\lt1/16`$. Rescale §2.2 to the outer radius $`r\ge2\varepsilon`$. Its homogeneous comparison error in the smaller cap divided by $`r`$ is $`C(\varepsilon/r)^{1/2}(H(r)+s(r))`$, with an additional $`Cr\lvert f_0\rvert`$ for a constant source. Apply the constant-coefficient estimate of §1.3 to $`v_0-P_r`$. In the rescaled chart the trace of $`P_r/r`$ in D, or conormal of $`P_r`$ in N, is bounded in each fixed chart norm by $`Cr s(r)`$, by the tangent-plane constraint and the graph estimates. The Taylor affine function of $`v_0`$ is admissible at the center. Its second derivative bound gives, by choosing $`\theta`$ small,
```math
H(\theta r)\le\tfrac12 H(r)+C_\theta[(\varepsilon/r)^{1/2}+r](H(r)+s(r))+C_\theta r\lvert f_0\rvert .
```
In flat and interior patches omit the curvature term $`r`$. This uses the comparison on $`u`$ itself. The Taylor estimate is applied after subtracting the affine fit from the homogenized solution.

For $`r_j=\theta^j r_0`$ sum the recurrence down to a radius comparable to $`\varepsilon`$. Both $`\sum r_j`$ and $`\sum(\varepsilon/r_j)^{1/2}`$ are bounded on this range (omit the first on flat domains). For large fixed $`M`$, the slope increment estimate absorbs into the contraction for $`H`$ in $`H+s/M`$. The latter grows by a factor at most $`1+C_\theta[(\varepsilon/r_j)^{1/2}+r_j]`$ at each step, plus the summable source terms. Multiplying gives the bound at the terminal radius by the initial average divided by $`r_0`$, plus $`Cr_0\lvert f_0\rvert`$. For any intermediate scale $`t\ge\varepsilon`$ comparable to an iteration radius, restriction and the affine fit give
```math
\Vert u-c\Vert_{L^2(K_t)}
\le Ct^{1+d/2}(r_0^{-1-d/2}\Vert u-c_0\Vert_{L^2(K_{r_0})}+r_0\lvert f_0\rvert)
```
where $`c`$ is a suitable constant in N or the interior and $`c=c_0=0`$ in D. The initial constant $`c_0`$ in N or the interior may be chosen arbitrarily. At the terminal radius apply §1.3 to $`u`$, with bounded rescaled coefficients. If the starting radius is already microscopic use §1.3 directly. For a point at small positive depth start at its nearest boundary point and stop the boundary iteration at a radius comparable to its depth or $`\varepsilon`$, whichever is larger. Use the interior iteration in a ball about the point in the first case and the microscopic boundary estimate in the second. At depth comparable to the initial radius use the interior estimate directly. This proves the stated inner-cap bound.

In Lean: [cell solve](../BoundaryLayers/Statements/Cell/Solve.lean), [Galerkin](../BoundaryLayers/Statements/Cell/Galerkin.lean), [trial spaces](../BoundaryLayers/Statements/Cell/Trial.lean), [torus](../BoundaryLayers/Statements/Cell/Torus.lean), [Fourier](../BoundaryLayers/Statements/Cell/Fourier.lean), [cells](../BoundaryLayers/Statements/Cell/Correctors.lean), [potentials](../BoundaryLayers/Statements/Cell/Potentials.lean), [rescaling](../BoundaryLayers/Statements/Cell/Rescale.lean), [cutoff rate](../BoundaryLayers/Statements/Lip/Rate.lean), [comparison](../BoundaryLayers/Statements/Lip/Comparison.lean), [iteration](../BoundaryLayers/Statements/Lip/Iteration.lean), [uniform inputs](../BoundaryLayers/Statements/Lip/UniformInputs.lean).

## §3. Localized duality

### §3.1. Dirichlet adjoints away from a source

**Statement.** Let $`x_0\in D`$, $`\delta=\mathrm{dist}(x_0,\partial D)`$ and $`F`$ smooth supported in $`B(x_0,\delta/4)`$. Let $`L_\varepsilon^*\varphi=F`$ with zero trace. For $`y\in\overline D`$, $`r=\lvert x_0-y\rvert\ge\delta/2`$, in the radius range of §2.3 (or on fixed $`\Omega`$),
```math
\lvert\nabla\varphi(y)\rvert\le C\delta r^{-d}\Vert F\Vert_1,
\qquad \lvert\varphi(y)\rvert\le C\delta r^{1-d}\Vert F\Vert_1.
```

**Proof.** Take a smooth scalar or system test $`H`$ supported in a cap or ball about $`y`$ of radius $`cr`$ disjoint from the source, with $`c`$ fixed sufficiently small. Solve $`L_\varepsilon\psi=H`$ with zero trace. Energy and Poincaré give $`\Vert\nabla\psi\Vert_2\le Cr\Vert H\Vert_2`$ if the target is within $`Cr`$ of the boundary. This is the case since $`\delta\le2r`$. If $`\delta`$ is small relative to $`r`$, use §2.3 at a boundary point near $`x_0`$ and integrate to the zero trace along a segment of length $`O(\delta)`$. It gives $`\sup_{B(x_0,\delta/4)}\lvert\psi\rvert\le C\delta r^{-d/2}\Vert\nabla\psi\Vert_2`$. If $`\delta`$ is comparable to $`r`$, use the interior value and gradient estimate and Poincaré on a larger boundary-centered cap to get the same bound. Reciprocity $`\int\varphi\cdot H=\int F\cdot\psi`$ bounds the local $`L^2`$ norm of $`\varphi`$ near $`y`$ by $`C\delta r^{1-d/2}\Vert F\Vert_1`$. Applying §2.3 and the corresponding value estimate there gives both inequalities. If the target is close to the physical face, center the homogeneous estimate on a nearest boundary point. Otherwise use an interior ball. The enlarged caps can be chosen disjoint from the sources. This also proves the interior estimates on large half-space annuli needed in §7.2, without a boundary condition at infinity beyond the adjoint energy construction.

### §3.2. Dirichlet boundary estimates

**Statement.** For a homogeneous Dirichlet solution on $`\Omega`$ with smooth boundary value $`g`$, for every constant $`c`$,
```math
\lvert u(x)\rvert\le C\int_\Sigma\frac{\delta(x)\lvert g(y)\rvert}{\lvert x-y\rvert^d}d\sigma(y)
\le C\Vert g\Vert_\infty,\qquad
\lvert\nabla u(x)\rvert\le C\int_\Sigma\frac{\lvert g(y)-c\rvert}{\lvert x-y\rvert^d}d\sigma(y).
```

**Proof.** The adjoint identity for the test of §3.1 is $`\int u\cdot F=-\int_\Sigma g\cdot nA^{\varepsilon*}\nabla\varphi`$. Indeed the adjoint trace is zero, so the volume energy pairing vanishes by the primal equation. Take unit-mass smooth mollifiers tending to a component test at $`x`$. Section 3.1 bounds the resulting boundary integral. Its weight has bounded integral, by summing surface annuli of radii $`2^j\delta(x)`$. Apply the value estimate to $`u-c`$ throughout $`B(x,\delta(x)/4)`$ and use the interior gradient estimate §2.3 there. Distances and depths on this ball are comparable to those from $`x`$, giving the stated gradient bound. For fixed-coefficient continuous Sobolev trace data the same value bound follows by smooth approximation. More generally a bounded Dirichlet solution by transposition is constructed by the bounded linear functional $`F\mapsto-\int g\cdot n\widehat A^*\nabla\varphi_0`$ on volume $`L^2`$, using §1.3 and the trace estimate. Smooth approximation with bounded data and the bound above give boundedness and uniqueness follows by testing every $`F`$.

### §3.3. Neumann adjoints, boundary estimates and microscopic tests

**Statement.** Let $`p\in\overline D`$, $`a\gt0`$, and let $`G\in L^2(D)`$ be supported in $`D\cap B(p,a)`$. Consider the adjoint weak source $`\mathrm{div}G`$ with matched conormal $`-n\cdot G`$, interpreted by the weak pairing of §1.2. The gradient energy solution has an off-support smooth representative. For $`y\in\overline D`$ and $`r=\lvert y-p\rvert\ge4a`$ in the radius range of §2.3 (or on fixed $`\Omega`$),
```math
\lvert\nabla\psi(y)\rvert\le Cr^{-d}\Vert G\Vert_1.
```
On flat domains and on fixed $`\Omega`$ for a sufficiently small source radius, a single constant $`c`$ can be removed so that $`\lvert\psi(y)-c\rvert\le Cr^{1-d}\Vert G\Vert_1`$ for $`r\ge Ka`$ with fixed $`K`$. For $`L_\varepsilon^*\psi=F-\mathrm{avg}_\Omega(F)`$ with zero conormal on $`\Omega`$, $`F`$ supported in $`B(p,a)`$, the estimate is $`\lvert\nabla\psi(y)\rvert\le Cr^{1-d}\Vert F\Vert_1`$ for $`r\ge4a`$.

For normalized homogeneous Neumann solutions with datum $`\sum_{ij}T_{ij}\nabla f_{ij}+q`$, where $`\int_\Sigma q=0`$, one has
```math
\lvert\nabla u(x)\rvert\le C\int_\Sigma\left(\frac{\lvert f(y)-c\rvert}{\lvert x-y\rvert^d}+\frac{\lvert q(y)\rvert}{\lvert x-y\rvert^{d-1}}\right)d\sigma(y),
```
and $`\lvert u(x)\rvert\le C(\Vert f\Vert_\infty+\Vert q\Vert_\infty)(1+\log(2+1/\delta(x)))`$. The value bound also holds for the weak constant-coefficient problem with bounded primitives of sufficient Sobolev regularity.

**Proof.** Let $`\xi`$ solve the primal problem for the flux test $`\mathrm{div}G_2`$ on a cap or ball of radius $`cr`$ near $`y`$. Energy gives $`\Vert\nabla\xi\Vert_2\le C\Vert G_2\Vert_2`$. On the source patch, homogeneous interior or boundary estimates bound $`\lvert\nabla\xi\rvert\le Cr^{-d/2}\Vert G_2\Vert_2`$. Reciprocity gives $`\int G_2\cdot\nabla\psi=\int G\cdot\nabla\xi`$. Duality and §2.3 at $`y`$ give the result, also for $`L^2`$ fluxes touching the face, since only the off-support estimates use smoothness. Integrate the gradient along successive full or flattened half-annuli of radii $`r,2r,\ldots`$, with paths of length $`O(r)`$ at each radius. The sum of $`r^{1-d}`$ converges. On a flat domain this gives a common limiting constant at infinity. On the fixed convex domain stop at a fixed chart scale and join to an interior reference point away from the source using bounded paths. The paths can be constructed by the collar and segments to an interior ball, detouring around a small source ball in a full or flattened half-annulus. The reference depends on the source center and works at every target. This proves the value estimate with one normalization.

For the scalar-source estimate, take primal dipoles with smooth flux of unit mass in a ball of radius $`b`$ about an interior point tending to $`y`$, with $`b`$ smaller than its depth and tending to zero. Their $`L^2`$ flux norms are $`O(b^{-d/2})`$. The preceding value bound after removing a constant gives $`C\lvert x-y\rvert^{1-d}`$ outside a ball of radius $`Cb`$ about the dipole center. The volume mean of this representative is bounded uniformly. Outside the ball integrate the pointwise bound. Inside, compare to an adjacent annulus using cap Poincaré and the gradient energy bound. Its $`L^1`$ mass costs at most $`C b^{d/2} b\Vert\nabla\xi\Vert_2+Cb\le Cb`$. Subtracting the volume mean thus preserves the far bound up to a fixed constant. Test the compensated scalar source against these normalized dipoles. Reciprocity and passage to the smooth off-source gradient at $`y`$ give $`Cr^{1-d}\Vert F\Vert_1`$. Approximation in $`L^2`$ also gives this for cap sources reaching the face. The equation in the exterior region retains the constant source $`-\mathrm{avg}_\Omega(F)`$.

For the boundary estimate take $`G`$ to approximate a component gradient test at $`x`$. The adjoint identity is $`-\int G\cdot\nabla u=\int_\Sigma\psi\cdot(\sum T_{ij}\nabla f_{ij}+q)`$. The constant in $`\psi`$ cancels by compatibility. Section 1.1 moves the surface derivatives to $`\psi`$ and allows a separate constant in each primitive. Use the gradient and value estimates just proved, then shrink the test support. By surface annuli the two weights cost $`C/\delta(x)`$ and $`C(1+\log(2+1/\delta(x)))`$ respectively. Integrate along inward collar normals and through a fixed inner convex region to obtain the logarithmic oscillation relative to an interior value. Subtract the volume mean, since the logarithm is volume-integrable. For the weak constant-coefficient problem use the compensated scalar-source adjoint just proved. The weak solution has a smooth interior representative by §1.3. Test against a smooth mean-centered adjoint for a shrinking unit-mass volume source at $`x`$. The identity relating the weak gradient pairing to the volume pairing follows by cutting off the smooth adjoint flux in a collar. Its normal component vanishes at the face, so the term differentiated on the cutoff is bounded by $`C`$ times the $`L^1`$ mass of the solution in the vanishing strip. The other terms converge by $`L^2`$ control. The boundary functional then pairs the primitives with the adjoint tangential gradient, of size at most $`C\lvert x-y\rvert^{1-d}`$, and the compatible raw datum against the adjoint value minus a fixed anchor constant. Integrating the scalar gradient bound along the annulus paths gives a value bound $`C(1+\log(2+1/r))`$ for $`d=2`$ and $`C(1+r^{2-d})`$ for $`d\gt2`$ at $`r=\lvert x-y\rvert`$. These latter bounds have uniformly bounded surface integrals by area summation. The primitive gradient weight has surface mass at most $`C(1+\log(2+1/\delta(x)))`$. Pass to the point value using the interior smoothness and the volume mean zero. This proves the logarithmic bound for the genuinely weak problem with bounded primitives, as in `LipWeakNeumannLog`.

We also need the following microscopic test estimate. For sufficiently small $`a=\varepsilon`$ and mean-zero $`F\in L^2`$ supported in a boundary cap of radius $`Ka`$ at $`p`$, write $`\mu=a^{1+d/2}\Vert F\Vert_2`$. The adjoint with source $`F`$ and zero conormal satisfies $`\Vert\nabla\psi\Vert_2\le Ca\Vert F\Vert_2`$. Represent $`F`$ by the zero-extended cap flux of §1.2, of $`L^1`$ norm at most $`C\mu`$. The preceding estimates, for one constant removed, give $`C\mu r^{1-d}`$ and $`C\mu r^{-d}`$ for value and gradient at $`r\ge C_Ka`$. On a fixed enlarged microscopic cap §1.3 gives the second derivative norm $`C\Vert F\Vert_2`$. Comparing to a reference annulus, Poincaré gives the value norm $`Ca^2\Vert F\Vert_2`$. The scaled trace bound yields
```math
\Vert\psi-c\Vert_{L^2(\Sigma\cap B(p,C_Ka))}\le Ca^{3/2}\Vert F\Vert_2,
\qquad\Vert\nabla\psi\Vert_{L^2(\Sigma\cap B(p,C_Ka))}\le C a^{1/2}\Vert F\Vert_2 .
```
The representation by a flux and the trace approximation hold also for $`F`$ reaching the face. Surface integration by parts for the traces follows by approximation. Thus compatible scalar tests up to the boundary can be used without any singular source on the edge of the cap.

In Lean: [off-support estimates](../BoundaryLayers/Statements/Lip/Dual.lean), [smooth tests and paths](../BoundaryLayers/Statements/Lip/Bridge.lean), [boundary and microscopic estimates](../BoundaryLayers/Statements/Lip/Boundary.lean).

## §4. Boundary correctors

### §4.1. Dirichlet columns

**Statement.** The affine Dirichlet corrector $`\Phi_k`$ solves $`L_\varepsilon\Phi_k=0`$ on $`\Omega`$, $`\Phi_k=P_k`$ on $`\Sigma`$. Its remainder $`Y_k=\Phi_k-P_k-\varepsilon\chi_k^\varepsilon`$ satisfies
```math
\Vert Y_k\Vert_\infty\le C\varepsilon,\qquad
\lvert\nabla Y_k(x)\rvert\le C\min(1,\varepsilon/\delta(x)).
```

**Proof.** Existence follows from §1.2. The affine cell solution is homogeneous by the cell equation, so $`Y_k`$ solves the homogeneous problem with trace $`-\varepsilon\chi_k^\varepsilon`$. Section 3.2 gives the value bound. At depth at least $`\varepsilon`$ use the interior estimate §2.3 at radius comparable to depth. Near the face rescale a cap at length $`\varepsilon`$ and divide the amplitude by $`\varepsilon`$. The rescaled coefficient jets and trace jets are bounded and so is the solution value. Apply §1.3 there. For scales above a fixed chart radius shrink the cap by a fixed factor.

### §4.2. Neumann columns

**Statement.** The affine Neumann corrector $`\Psi_k`$ solves $`L_\varepsilon\Psi_k=0`$, $`nA^\varepsilon\nabla\Psi_k=n\widehat A e_k`$ (as a system column). Normalize $`Y_k=\Psi_k-P_k-\varepsilon\chi_k^\varepsilon`$ to have mean zero. Then
```math
\lvert\nabla Y_k(x)\rvert\le C\min(1,\varepsilon/\delta(x)),\qquad
\Vert Y_k\Vert_\infty\le C\varepsilon\ell_\varepsilon .
```

**Proof.** The affine effective flux is compatible by the divergence theorem. The conormal of $`Y_k`$ is
```math
-n_i b_{ik}^\varepsilon=-\tfrac\varepsilon2 T_{il}(n)\cdot\nabla\phi_{lik}^\varepsilon.
```
Skewness gives the equality, with the physical derivative of the composed function. The primitive is $`O(\varepsilon)`$, so §3.3 and surface annuli give $`C\varepsilon/\delta`$ for the gradient.

For the upgrade to the face we use a fixed-scale estimate for smooth solutions with homogeneous volume equation and smooth conormal. In a cap $`K_a=\Omega\cap B(q,a)`$ of radius $`a\le\varepsilon`$ centered at $`q\in\Sigma`$, the gradient supremum on the half-cap is at most
```math
C\left[(\mathrm{avg}_{K_a}(\lvert\nabla u\rvert^{1/2}))^2 + G\right],
```
where $`G`$ bounds the necessary scaled conormal jets. To prove it, subtract a local mean, apply §1.3 and Poincaré on nested caps of fractional radii $`b\lt b'`$ to bound the gradient supremum $`S(b)`$ by $`C(b'-b)^{-d/2}a^{-d/2}\Vert\nabla u\Vert_{L^2(K_{b'a})}+CG`$. Let $`D=(\mathrm{avg}_{K_a}(\lvert\nabla u\rvert^{1/2}))^2`$. Interpolating the integral with $`S(b')`$ and applying Young's inequality gives $`S(b)\le\tau S(b')+C_\tau(b'-b)^{-2d}D+CG`$. Choose dyadic gaps and $`\tau\lt2^{-2d-1}`$ and sum. Smoothness makes the final supremum term vanish. This is the cap estimate also used in §6.3. In the cap of radius $`\varepsilon`$, the collar area estimate gives $`\mathrm{avg}_{K_\varepsilon}(\sqrt{\varepsilon/\delta})\le C`$ by summing depth bands, and the scaled conormal jets are bounded. Thus the gradient is bounded down to the face. Integrate the minimum bound along normals and join the inner collar to a fixed interior point through the convex set of points of depth at least a fixed positive radius. This gives oscillation $`C\varepsilon\ell_\varepsilon`$. The chosen mean fixes the constant.

In Lean: [boundary correctors](../BoundaryLayers/Statements/Bdry/Correctors.lean), [cell tangential flux](../BoundaryLayers/Statements/Cell/Rescale.lean).

## §5. The expansion and its trace

Let $`F\in L^2(\Omega)`$ (mean zero in N), and $`u_\varepsilon,u_0`$ be the zero-data solutions with source $`F`$. Let $`U_k=\Phi_k`$ or $`\Psi_k`$, $`K_k=U_k-P_k`$, $`B_k=A^\varepsilon\nabla U_k-\widehat A e_k`$. Then $`\mathrm{div}B_k=0`$, with $`nB_k=0`$ in N, and $`B_k=b_k^\varepsilon+A^\varepsilon\nabla Y_k`$. Set $`g=\nabla u_0`$, $`f=S_\varepsilon Eg`$ with $`E`$ an $`H^1`$ extension and $`S_\varepsilon`$ convolution with a compact smooth averaging kernel of radius $`\varepsilon`$. The fundamental theorem on segments and Young's inequality give
```math
\Vert g-f\Vert_2\le C\varepsilon\Vert F\Vert_2,\qquad
\Vert f\Vert_{H^1(\mathbb R^d)}+\varepsilon\Vert\nabla^2f\Vert_2\le C\Vert F\Vert_2
```
by §1.3 and energy. Put $`w=u_\varepsilon-u_0-K_k f_k`$. By expansion of the gradient,
```math
\int A^\varepsilon\nabla w\cdot\nabla v=\int(R-B_k f_k)\cdot\nabla v,\qquad
R=(\widehat A-A^\varepsilon)(g-f)-A^\varepsilon K_k\nabla f_k .
```
The remainder has zero trace in D and can be tested modulo constants in N. By §4, $`\Vert R\Vert_2\le C\varepsilon\ell_\varepsilon\Vert F\Vert_2`$, with no logarithm in D.

### §5.1. Dirichlet energy error

**Statement.** In D, $`\Vert\nabla w\Vert_2\le C\varepsilon\Vert F\Vert_2`$.

**Proof.** Use $`\mathrm{div}B=0`$ and the zero test trace to write $`-\int B_k f_k\cdot\nabla v=\int v\cdot B_k\nabla f_k`$. The part with $`b`$ is $`-\varepsilon\int\partial_l v\cdot\phi_{lik}^\varepsilon\partial_i f_k`$ by skewness, with no boundary term since $`v=0`$. The layer part costs $`C\varepsilon\Vert v/\delta\Vert_2\Vert\nabla f\Vert_2`$ by §4.1. Hardy's inequality and the smoothing bound control both terms by $`C\varepsilon\Vert F\Vert_2\Vert\nabla v\Vert_2`$. Test by $`w`$ and use coercivity.

### §5.2. Neumann energy error

**Statement.** In N, the total flux defect has a skew potential on the whole space, $`1_\Omega B_{ik}=\partial_l S_{lik}`$, $`S_{lik}=-S_{ilk}`$, with $`\Vert S\Vert_\infty\le C\varepsilon\ell_\varepsilon^2`$. Consequently $`\Vert\nabla w\Vert_2\le C\varepsilon\ell_\varepsilon^2\Vert F\Vert_2`$.

**Proof.** The zero extension $`J_i=1_\Omega B_{ik}`$ has zero distributional divergence by $`nB_k=0`$. Use the explicit kernel $`K(x)=x/(\lvert S^{d-1}\rvert\lvert x\rvert^d)`$, the gradient of the scalar fundamental solution $`\Gamma`$ for $`\Delta`$ with $`\Delta\Gamma=\delta_0`$. It is locally integrable and satisfies $`\lvert K\rvert\le C\lvert x\rvert^{1-d}`$, $`\lvert\nabla K\rvert\le C\lvert x\rvert^{-d}`$. In polar coordinates $`\int K\cdot\nabla v=-v(0)`$ for compact smooth $`v`$. Define
```math
S_{lik}=K_l*J_i-K_i*J_l.
```
The convolution and the zero divergence identity give $`\partial_l S_{lik}=J_i`$ in distributions. All terms use the total zero-extended flux. For the bound split the integrand into the cell defect and the layer gradient. The integral within radius $`2\varepsilon`$ costs $`C\varepsilon`$. Outside, use $`b_{ik}^\varepsilon=\varepsilon\partial_j\phi_{jik}^\varepsilon`$ and integrate by parts with a radial cutoff. The cutoff term costs $`C\varepsilon`$, the kernel derivative $`C\varepsilon\ell_\varepsilon`$, and the true boundary term costs at most
```math
C\varepsilon\int_{\Sigma\setminus B(x,\varepsilon)}\lvert x-y\rvert^{1-d}d\sigma(y)\le C\varepsilon\ell_\varepsilon .
```
For the layer, the weighted mass of $`\min(1,\varepsilon/\delta)`$ in a ball of radius $`s\ge\varepsilon`$ is $`C\varepsilon s^{d-1}(1+\log(s/\varepsilon))`$ up to fixed radius. Indeed the part at depths below $`s`$ is bounded by collar slicing, and the rest by the volume bound times $`\varepsilon/s`$. Multiply by $`s^{1-d}`$ and sum over dyadic shells. This costs $`C\varepsilon\ell_\varepsilon^2`$. Large distances use the fixed-domain total mass and kernel decay. These estimates hold for every center, including the boundary.

For a mean-free test extend to $`\widetilde v`$ in $`H^1(\mathbb R^d)`$ with $`\Vert\nabla\widetilde v\Vert_2\le C\Vert\nabla v\Vert_2`$. Testing the distribution with $`f_k\partial_i\widetilde v`$ for smooth compact approximants gives
```math
\int_\Omega B_{ik} f_k\cdot\partial_i v=-\int_{\mathbb R^d} S_{lik}\partial_l f_k\cdot\partial_i\widetilde v .
```
The Hessian term cancels by skewness. The bounded skew potential and $`L^2`$ gradients allow passage to the extension. This bounds the flux term by $`C\varepsilon\ell_\varepsilon^2\Vert F\Vert_2\Vert\nabla v\Vert_2`$. Coercivity gives the energy estimate.

### §5.3. Boundary gradient expansion

**Statement.** In both problems
```math
\Vert\nabla u_\varepsilon-\nabla U_k\partial_k u_0\Vert_{L^2(\Sigma)}
\le C\sqrt\varepsilon\ell_\varepsilon^2\Vert F\Vert_2.
```
The gradient estimate includes the tangential traces required in N.

**Proof.** For smooth $`F`$, the exact differentiated residual is
```math
 L_\varepsilon w=-\mathrm{div} R+B_{ik}\partial_i f_k,\qquad nA^\varepsilon\nabla w=nR\quad\text{in N}.
```
The conormal identity uses $`nB_k=0`$. The derivative of $`A^\varepsilon`$ costs $`C/\varepsilon`$ and is paired with $`g-f`$ or $`K`$. The derivative of $`K`$ is bounded, and the second derivative of $`f`$ costs $`C/\varepsilon`$ times $`\Vert F\Vert_2`$. Thus
```math
\Vert\nabla R\Vert_2+\varepsilon^{-1}\Vert R\Vert_2+\Vert B_k\nabla f_k\Vert_2\le C\ell_\varepsilon\Vert F\Vert_2.
```
Apply the global estimate of §1.3 at scale $`\varepsilon`$ with the lifting $`R`$ in N. The term $`\varepsilon^{-1}\Vert\nabla w\Vert_2`$ is at most $`C\ell_\varepsilon^2\Vert F\Vert_2`$, by §§5.1–5.2. It follows that $`\Vert\nabla^2w\Vert_2\le C\ell_\varepsilon^2\Vert F\Vert_2`$ and §1.1 gives $`\Vert\nabla w\Vert_{L^2(\Sigma)}\le C\sqrt\varepsilon\ell_\varepsilon^2\Vert F\Vert_2`$. The same trace bound applied to $`f-g`$ and to $`\nabla f`$ gives $`C\sqrt\varepsilon\Vert F\Vert_2`$ and $`C\varepsilon^{-1/2}\Vert F\Vert_2`$ respectively. In the product rule
```math
\nabla u_\varepsilon-\nabla U_k g_k=\nabla w+\nabla K_k(f_k-g_k)+K_k\nabla f_k
```
these bounds give the result. Fixed-$`\varepsilon`$ $`H^2`$ convergence extends the conclusion to $`L^2`$ sources.

In Lean: [explicit potential](../BoundaryLayers/Statements/Bdry/Potential.lean), [expansion](../BoundaryLayers/Statements/Bdry/Expansion.lean).

## §6. Reduction and the boundary average

The problems in this section have zero bulk source. For Neumann let $`q_\varepsilon=g_0^\varepsilon-\mathrm{avg}_\Sigma(g_0^\varepsilon)`$ and $`q_0=\langle g_0\rangle-\mathrm{avg}_\Sigma(\langle g_0\rangle)`$. The microscopic conormal is $`\sum_{ij}T_{ij}\nabla g_{ij}^\varepsilon+q_\varepsilon`$, including the derivative of the entire slow-fast composition. Surface integration gives compatibility. For data with the requisite zero means this is the original problem. Both Neumann solutions have volume mean zero. The effective data are defined in §6.5, using the existence and regularity proved in §7.

### §6.1. Dirichlet pairing

**Statement.** Let $`u_\varepsilon`$ have trace $`g^\varepsilon`$. For smooth $`F`$, let $`\varphi_\varepsilon,\varphi_0`$ solve $`L_\varepsilon^*\varphi_\varepsilon=L_0^*\varphi_0=F`$ with zero trace. Define the matrix $`Q_\varepsilon^*`$ by taking the conormal of the adjoint affine Dirichlet corrector on normal affine inputs $`n_k P_k`$. Then
```math
\int_\Omega u_\varepsilon\cdot F=-\int_\Sigma (Q_\varepsilon^*)^{\mathsf T}g^\varepsilon\cdot\partial_n\varphi_0
+O(\sqrt\varepsilon\ell_\varepsilon^2\Vert g\Vert_\infty\Vert F\Vert_2).
```

**Proof.** Use the two equations to obtain $`\int u_\varepsilon\cdot F=-\int_\Sigma g^\varepsilon\cdot nA^{\varepsilon*}\nabla\varphi_\varepsilon`$. Apply §5.3 for the adjoint. Since $`\varphi_0`$ has zero trace its boundary derivatives are $`\partial_k\varphi_0=n_k\partial_n\varphi_0`$. Contracting and transposing the entire microscopic flux matrix gives the stated pairing.

### §6.2. Neumann pairing

**Statement.** For any smooth $`F`$, choose the zero-conormal normalized adjoints with common source $`F-\mathrm{avg}_\Omega(F)`$. Then, with $`\Psi_k^*`$ the adjoint Neumann correctors,
```math
\begin{aligned}
\int_\Omega u_\varepsilon\cdot F
={}&-\sum_{ijk}\int_\Sigma
  [T_{ij}\nabla\Psi_k^*]^{\mathsf T}g_{ij}^\varepsilon\cdot\partial_k\varphi_0\,d\sigma\\
&+\int_\Sigma g_0^\varepsilon\cdot(\varphi_0-\mathrm{avg}_\Sigma(\varphi_0))\,d\sigma
+O(\sqrt\varepsilon\ell_\varepsilon^2(\Vert g\Vert_\infty+\Vert g_0\Vert_\infty)\Vert F\Vert_2).
\end{aligned}
```

**Proof.** The centering of the volume source cancels against the mean of $`u_\varepsilon`$. By the adjoint identity and surface integration by parts the exact pairing is
```math
-\int_\Sigma g_{ij}^\varepsilon\cdot T_{ij}\nabla\varphi_\varepsilon
+\int_\Sigma g_0^\varepsilon\cdot(\varphi_\varepsilon-\mathrm{avg}_\Sigma(\varphi_\varepsilon)).
```
Apply §5.3 to the differentiated trace and §2.1 on fixed $`\Omega`$ to the undifferentiated trace. The surface mean subtraction is bounded in $`L^2(\Sigma)`$ and the volume-centered source has $`L^2`$ norm at most $`2\Vert F\Vert_2`$. This proves the formula. For the weak effective Neumann solution, the same identity with constant-coefficient adjoint and effective primitives follows by the energy pairing and approximation in the surface integration identity.

### §6.3. Comparison with a supporting half-space

**Statement.** Fix $`p\in\Sigma`$, put $`n=n(p)`$ and $`t(x)=(p-x)\cdot n`$. For a column profile $`V`$ of §7.1 let
```math
v(x)=\varepsilon V\left(\frac{x+t(x)n}{\varepsilon},\frac{t(x)}{\varepsilon}\right)
```
on the supporting half-space, with the first argument understood modulo $`\mathbb Z^d`$. This is the physical layer remainder with zero additional phase shift in the convention of §7.2. Use the homogeneous cell profiles of §7.1. In N take a good normal. Its D trace is $`-\varepsilon\chi_k^\varepsilon`$ and its N conormal is $`-n(p)\cdot b_k^\varepsilon`$. The cell trace and the tangential primitives supplied in §7.1 satisfy the hypotheses of §7.2. Together these sections give bounded D values $`C\varepsilon`$, bounded gradient jets $`\lvert\nabla^j v\rvert\le C_j\varepsilon^{1-j}`$ for $`j\ge1`$, and $`\lvert\nabla v\rvert\le C\min(1,\varepsilon/t)`$ at plane depth $`t`$. For $`\varepsilon\le r`$ and $`y\in\Sigma\cap B(p,r)`$ let $`y_p`$ be its tangent projection. The difference of the curved normal-affine conormal factor in D and its flat counterpart at $`y_p`$ is bounded by
```math
 C(\sqrt\varepsilon+\min(1,r^2/\varepsilon)).
```
For N the corresponding difference of tangential derivatives of the corrected affine columns is bounded by $`C(\sqrt\varepsilon\ell_\varepsilon+\min(1,r^2/\varepsilon))`$. The constants are independent of the Diophantine constant.

**Proof (D).** It suffices to treat $`\varepsilon\le r\le\sqrt\varepsilon`$ and sufficiently small $`\varepsilon`$. Otherwise use the bounded gradients. The affine and cell terms cancel in the difference $`z=Y_k-v`$, a homogeneous solution on $`\Omega`$ by global tangent inclusion. On $`\Sigma`$ its trace is bounded by $`C\min(\varepsilon,\lvert y-p\rvert^2)`$, using the bounded value and the vertical segment between the plane and graph. In a cap of radius $`C\varepsilon`$ about $`q\in\Sigma\cap B(p,r)`$, the trace value bound §3.2 gives $`\lvert z\rvert\le C(r^2+\varepsilon^{3/2})`$. Indeed split the boundary mismatch as $`Cr^2+C\min(\varepsilon,\lvert x-y\rvert^2)`$ and sum surface annuli below and above $`\sqrt\varepsilon`$ with the weight $`\delta(x)\lvert x-y\rvert^{-d}`$. The second sum is $`C\delta(x)\sqrt\varepsilon`$. The trace on the cap is the graph height times an average of the first derivative of the flat trace mismatch along the vertical segment. Its derivatives in rescaled graph coordinates through any fixed order cost $`Cr^2`$, since the height and its scaled derivatives are $`O(r^2)`$ and the scaled gradient jets are bounded. By §1.3 at scale $`\varepsilon`$, $`\lvert\nabla z(q)\rvert\le C(\sqrt\varepsilon+r^2/\varepsilon)`$. To compare the factors at $`y`$ and $`y_p`$ also move the gradient and coefficient by the graph height, at cost $`Cr^2/\varepsilon`$, and the normal by $`Cr`$. This proves the asserted factor estimate.

**Proof (N).** Let $`z=Y_k-v`$ and $`Q=b_k^\varepsilon+A^\varepsilon\nabla v`$. The conormal of $`z`$ is $`-n(y)\cdot Q`$, where $`Q`$ is divergence-free and has zero normal component on the supporting plane. Write in inward tangent coordinates $`y=(z',h(z'))`$ and put $`S_a(z')=\int_0^{h(z')}Q_a(z',t)\,dt`$ for tangential indices $`a`$. The exact graph identity is
```math
J n(y)\cdot Q(y)=\sum_{a=1}^{d-1}\partial_a S_a(z').
```
Indeed $`\int_0^h\partial_a Q_a=Q_t(z',0)-Q_t(z',h)`$ after summing, and differentiation of the upper endpoint adds $`\partial_a h\,Q_a(z',h)`$. In particular $`\lvert S\rvert\le C\lvert y-p\rvert^2`$.

Take $`R=K\sqrt\varepsilon`$ with fixed large $`K`$, and a cutoff $`\eta`$ equal to one in $`B(p,R)`$, supported in $`B(p,2R)`$, with $`\lvert\nabla\eta\rvert\le C/R`$. For small enough $`\varepsilon`$ this lies in the graph chart. For an interior point $`x`$ within $`\varepsilon`$ of $`q\in\Sigma\cap B(p,r)`$ choose a smooth unit-mass adjoint flux test supported in a ball of radius much smaller than $`\delta(x)`$ about $`x`$. Let $`\psi`$ be the solution from §3.3, with its common far constant subtracted. On the entire face the gradient and value of $`\psi`$ are bounded by $`C\lvert x-y\rvert^{-d}`$ and $`C\lvert x-y\rvert^{1-d}`$, respectively. The same bounds hold in the cutoff shell. The signed pairing of the flux test with $`\nabla z`$ equals the pairing of $`\psi`$ with the full conormal, up to sign. This conormal has zero integral, so the constant choice works for the entire identity.

On the near part integrate the graph identity against $`\eta\psi`$. The derivative on $`\psi`$ contributes at most
```math
 C\int_{\Sigma\cap B(p,2R)}(r^2+\lvert x-y\rvert^2)\lvert x-y\rvert^{-d}d\sigma(y)
 \le C(r^2/\delta(x)+R).
```
The cutoff derivative contributes $`CR`$ by the value bound at separation $`R`$. There is no graph edge term. For the far part write $`\alpha=1-\eta`$. The conormal of $`Y_k`$ is the tangential derivative of an $`O(\varepsilon)`$ primitive. Surface integration by parts gives $`C\varepsilon/R`$ including the derivative on $`\alpha`$.

For the conormal of $`v`$ use two volume identities. With $`E`$ any constant,
```math
\int_\Sigma\alpha\psi\cdot nA^\varepsilon\nabla v
=\int_\Omega\psi\cdot (\nabla\alpha\cdot A^\varepsilon\nabla v)
-\int_\Omega (v-E)\cdot(\nabla\alpha\cdot A^{\varepsilon*}\nabla\psi).
```
The first integration uses the homogeneous equation for $`v`$. In the second, use the adjoint with test $`\alpha(v-E)`$, whose flux source pairing vanishes by support separation. Both right-hand integrals are on the cutoff shell. Choose $`E`$ the mean of $`v`$ on the supporting half-ball of radius $`2R`$. Convex segment integration gives the $`L^1`$ Poincaré bound there by $`CR\int\lvert\nabla v\rvert`$. Integrating $`\min(1,\varepsilon/t)`$ over this half-ball gives $`CR^{d-1}\varepsilon\log(2+R/\varepsilon)`$. The shell bounds for $`\psi,\nabla\psi`$ and $`\nabla\alpha`$ now give $`C(\varepsilon/R)\log(2+R/\varepsilon)`$ for the two terms. This step uses inclusion of the whole domain in the supporting half-space. Shrinking the flux test to $`x`$ yields
```math
\lvert\nabla z(x)\rvert\le C(\sqrt\varepsilon\ell_\varepsilon+r^2/\delta(x)).
```

To transfer this estimate to the face, average its square root on an $`\varepsilon`$-cap at $`q`$ and square, using $`\mathrm{avg}_{\Omega\cap B(q,\varepsilon)}(\delta^{-1/2})\le C\varepsilon^{-1/2}`$ as in §4.2. The conormal of $`z`$ has scaled smooth jets bounded by $`C(r+r^2/\varepsilon)`$ on the cap. Comparing $`n(y)Q(y)`$ with $`n(p)Q(y_p)=0`$ splits the conormal into two differences. The normal difference has scaled jets $`O(r)`$ and the vertical segment term has height jets $`O(r^2)`$ times $`O(1/\varepsilon)`$ derivative jets of $`Q`$. The cap estimate of §4.2 therefore gives $`C(\sqrt\varepsilon\ell_\varepsilon+r^2/\varepsilon)`$ for the boundary gradient. Moving to $`y_p`$ and contracting the tangents costs $`Cr^2/\varepsilon+Cr`$. For larger $`r`$ and scales outside the small chart range the separate gradient bounds suffice. This proves the claimed saturated estimate.

### §6.4. Adaptive averaging and the rates

**Statement.** For every $`\sigma\gt0`$ there are a finite fast derivative order $`k`$ and a constant $`C_\sigma`$ such that, with the data of §6.5,
```math
 \Vert u_\varepsilon-u_0\Vert_{L^2(\Omega)}\le C_\sigma\varepsilon^{\gamma_d-\sigma}
  (\mathcal G_k(g)+\mathcal G_k(g_0)),\qquad
 \gamma_d=\begin{cases}1/4&d=2,\\1/2&d\ge3.\end{cases}
```
Omit the $`g_0`$ term in D. The constants and order are chosen before the data. For D the $`q`$-th power rate for every finite $`q\ge2`$ has exponent $`2\gamma_d`$ with arbitrary positive loss.

**Proof.** Put $`b=d-1`$, and let
```math
\kappa(n)=\inf_{k\in\mathbb Z^d\setminus\{0\}}\lvert P_n k\rvert\lvert k\rvert^2\in[0,1].
```
A normal is good if $`\kappa(n)\gt0`$. A bad direction for one lattice vector at threshold $`s`$ lies in two spherical caps of radius $`Cs\lvert k\rvert^{-3}`$. Their total measure, summed over lattice vectors, is at most $`Cs^b`$ since $`3b\gt d`$. The Gauss map is a smooth bijection to the sphere. Support and strict convexity give existence and uniqueness of the support point, and the positive curvature bound gives an invertible derivative with bounded inverse Jacobian. Thus $`\sigma\{x:\kappa(n(x))\lt s\}\le Cs^b`$. This implies goodness almost everywhere and the inverse moments $`\int_\Sigma\kappa^{-q}\le C_q`$ for $`0\le q\lt b`$. It also gives a good point with $`\kappa\ge c r`$ in any small surface ball of radius $`r`$, even after removal of any null set, by the lower surface area bound.

Choose $`0\lt\eta\lt1/4`$, set $`h=\varepsilon^{1-\eta}`$, and define on $`\Sigma`$
```math
a(x)=\inf_{z\ \mathrm{good}}\big(h/\kappa(n(z))+\lvert x-z\rvert\big).
```
If a particular full-surface-measure subset of the good locus is prescribed, define $`a`$ by the same infimum over that subset. The following arguments apply to any such choice. This scale is 1-Lipschitz and $`a\ge h`$. The good-point sampling estimate with radius $`C\sqrt h`$ gives $`a\le C\sqrt h`$. Moreover $`\sigma(a\gt s)\le C(h/s)^b`$ since $`a(x)\le h/\kappa(n(x))`$ almost everywhere. Select disjoint boundary-centered balls of radii $`a_i/100`$ with $`a_i=a(x_i)`$, by selecting a remaining radius at least half the largest remaining radius and removing intersecting balls. There are finitely many since $`a_i\ge h`$. The balls of radius $`a_i/25`$ cover the boundary. If the balls of radius $`a_i/5`$ intersect their radii are comparable by the Lipschitz property. Euclidean packing gives bounded overlap of these enlarged balls. Smooth nonnegative cutoffs on the radius-$`a_i/20`$ balls, equal to one on the covering balls, divided near the boundary by their sum, give a partition $`\psi_i`$ with $`\lvert\nabla^j\psi_i\rvert\le C_j a_i^{-j}`$. A smooth reciprocal away from zero extends this construction to ambient compact cutoffs. Pick good witnesses $`p_i`$ with $`\lvert p_i-x_i\rvert\le2a_i`$ and $`a_i\kappa(n(p_i))\ge h/2`$ by the definition of the infimum.

By disjointness and lower area on the small balls, where the scale is comparable to $`a_i`$, the size tail satisfies
```math
\sum_{a_i\ge s}a_i^b\le C\min(1,(h/s)^b).
```
Define the excluded region $`\Gamma=\Omega\cap\bigcup_i B(p_i,3a_i)`$. Dyadic summation of $`\sum_i a_i^{b+1}`$ gives $`\lvert\Gamma\rvert\le Ch(1+\lvert\log h\rvert)`$. For the comparison weight $`w_i=\min(1,a_i^2/\varepsilon)`$, split the sum of $`w_i^2 a_i^b`$ at $`a_i=\sqrt\varepsilon`$. The larger sizes cost $`Ch^b\varepsilon^{-b/2}`$. The smaller sizes cost a dyadic sum of $`Ch^b\varepsilon^{-2}s^{4-b}`$ for $`h\le s\le\sqrt\varepsilon`$. When $`b\lt4`$ the upper end dominates, when $`b\gt4`$ the lower end dominates, and when $`b=4`$ there is a logarithm. In particular
```math
\sum_i w_i^2 a_i^b\le C_\eta\varepsilon^{\min(1,b/2)-3\eta}.
```
For this weaker displayed bound one may also integrate the size tail using its moments through order $`b`$. It holds for the whole range $`0\lt\varepsilon\le1`$ after increasing the constant.

Take $`F`$ smooth compactly supported in $`\Omega`$ outside the closed excluded balls. In N the source of the adjoint is centered by subtracting its volume mean, and the pairing on the left still uses $`F`$. The constant source on the enlarged patch is therefore $`-\mathrm{avg}_\Omega(F)`$ in N and zero in D. The $`H^2`$ norm of the normalized homogenized adjoint is bounded by $`C\Vert F\Vert_2`$. For the test amplitude $`b_0=\partial_n\varphi_0`$ in D or $`\nabla\varphi_0`$ in N, §1.3 gives on the cutoff support and its small enlargement
```math
 a_i^j\sup\lvert\nabla_\Sigma^j b_0\rvert\le C_j M_i,\qquad
 M_i=a_i^{-d/2}\Vert\nabla\varphi_0\Vert_{L^2(\Omega\cap B(x_i,a_i/10))}
 +a_i\lvert\mathrm{avg}_\Omega(F)\rvert
```
in N and with the constant term omitted in D. Use zero trace Poincaré or subtract a local volume mean for the derivatives. For the zero-order N term include in $`M_i`$ also the analogous value bound of $`\varphi_0-\mathrm{avg}_\Sigma(\varphi_0)`$ with source contribution $`a_i^2\lvert\mathrm{avg}_\Omega(F)\rvert`$. The $`H^1`$ norm of this centered potential is bounded by the energy, Poincaré and trace. All derivatives of the test amplitudes needed on the chart are covered by these estimates. Project the caps of radius $`a_i/10`$ into surface footprints of radius $`a_i/5`$ and thickness $`O(a_i)`$. These footprints have bounded overlap. Using the ray estimate of §1.1 on $`\nabla\varphi_0`$ and the centered value gives
```math
\sum_i a_i^b M_i^2\le C\Vert F\Vert_2^2 .
```

We now estimate the five replacements in each localized boundary integral of §§6.1–6.2, with test amplitude multiplied by $`\psi_i`$. The factors to be averaged are the transposed normal conormal times $`g`$ in D and the transposed differentiated affine column times $`g_{ij}`$ in N (summed over $`ij`$). The frozen averaged factors are $`H_*^{\mathsf T}\bar g_D`$ and $`M_k`$ of §6.5, respectively, where $`H_*=n_i\widehat A^*_{ij}n_j`$.

1. Replace the curved corrector factor by the supporting-plane factor at $`p_i`$, evaluated at the projection of the running point. Section 6.3 gives an integrated error bounded by $`C a_i^b M_i\mathcal G_k(g)(\sqrt\varepsilon\ell_\varepsilon+w_i)`$, with fixed enlargements of comparison radii allowed.
2. Freeze the slow variable at $`p_i`$ and evaluate the fast data and all remaining microscopic factors on the plane. Their fast derivative costs $`C/\varepsilon`$ in physical coordinates, and the graph displacement is $`O(a_i^2)`$. The slow change in $`g`$ and the geometric factors costs $`Ca_i`$. The surface Jacobian differs from one by $`Ca_i^2`$. With the cap at a uniform bound this error costs $`Ca_i^b M_i\mathcal G_k(g)w_i`$, since $`a_i\ge\varepsilon`$. The cutoff and the test amplitude are pulled back together via the graph map.
3. For the resulting periodic phase factor $`K(\theta)`$ use its absolutely convergent Fourier series. For a nonzero $`k'\in\mathbb Z^d`$ integrate by parts $`J_0`$ times on the tangent plane in the direction $`P_{n(p_i)}k'`$, with no edge term by compact support. Each differentiation of the pulled-back amplitude costs $`C/a_i`$, and each integration yields $`\varepsilon/\lvert P_{n(p_i)}k'\rvert`$. With fast jets through order $`2J_0+d+2`$ the sum of Fourier coefficients times $`\lvert k'\rvert^{2J_0}`$ is bounded, by periodic integration by parts and shell counting. The needed layer gradients have bounded phase jets by §7.1. Therefore replacing $`K`$ by $`\langle K\rangle`$ costs $`Ca_i^b M_i\mathcal G_k(g)(\varepsilon/(a_i\kappa(n(p_i))))^{J_0}\le C a_i^b M_i\mathcal G_k(g)\varepsilon^{J_0\eta}`$. The phase offset only multiplies Fourier coefficients by unit complex numbers.
4. Return the frozen mean to the surface, restoring the area element. The Jacobian error costs $`C a_i^b M_i\mathcal G_k(g)a_i^2`$.
5. Replace the mean at $`p_i`$ by its value at the running surface point. By §7.6 the averaged factors themselves have an $`\alpha`$-Hölder representative for every $`0\lt\alpha\lt1`$, agreeing with the formula at every good point. This costs $`Ca_i^b M_i\mathcal G_k(g)a_i^\alpha`$. The sum of cutoffs restores the full limiting integral. There is no further partition derivative since the surface differentiation was performed before localization.

For the order-zero N term, use the same replacements with no corrector factor, the periodic function $`g_0`$ and the centered value test. This averages $`g_0^\varepsilon`$ against $`\varphi_0-\mathrm{avg}_\Sigma(\varphi_0)`$ and hence gives exactly the centered limiting load. Also apply this averaging with amplitude one to see convergence of the surface averages themselves.

Sum all the errors by Cauchy–Schwarz with $`\sum a_i^b M_i^2`$. The weight moment gives loss $`3\eta/2`$ from exponent $`\gamma_d`$. The separate terms cost $`C\sqrt\varepsilon\ell_\varepsilon^2`$, $`C\varepsilon^{J_0\eta}`$ and at most $`C h^{\alpha/2}`$ for the Hölder contribution. Given $`\sigma\gt0`$, choose $`\eta`$ small, $`\alpha`$ close to one and $`J_0`$ large to bound these by $`C_\sigma\varepsilon^{\gamma_d-\sigma}`$. The limiting integral equals the adjoint pairing for $`u_0`$ by §6.5. This gives the off-$`\Gamma`$ $`L^2`$ error by density of compact tests off the closed balls (sphere boundaries have zero volume). The value bounds of §3 give on $`\Gamma`$ a uniform bound in D and a bound $`C(1+\log(2+1/\delta))`$ in N times the input norm. For a set of measure $`v`$, the integral of this squared logarithm is at most $`Cv(1+\lvert\log v\rvert)^2`$, by $`\lvert\{\delta\lt t\}\rvert\le Ct`$ and splitting the integral at depth $`v`$. Thus the collar estimate costs at most $`C\sqrt h(1+\lvert\log h\rvert)^{3/2}`$. Shrinking the loss parameter as needed proves the rate. Scales above the fixed small chart threshold are bounded by the same a priori value estimates with enlarged constants. Finally in D, $`\Vert e\Vert_q^q\le\Vert e\Vert_\infty^{q-2}\Vert e\Vert_2^2`$ for $`e=u_\varepsilon-u_0`$. The asserted power estimate follows by choosing the $`L^2`$ loss half as large.

### §6.5. Effective data and identification of the limit

**Statement.** Write $`H_*=n_i\widehat A^*_{ij}n_j`$ and let $`V_{n,k}^*`$ be the adjoint lifted columns of §7.1, with the D or N data as appropriate. In D let $`Q_n^*(\theta)`$ be the outward normal flux matrix of the flat adjoint affine corrector on normal affine inputs at the plane. Then the effective trace at every boundary point is
```math
\bar g_D(x)=H_*^{-\mathsf T}\langle (Q_n^*)^{\mathsf T}g(x,\cdot)\rangle .
```
In N put
```math
M_k(x)=\sum_{ij}\left\langle
[(T_{ij}(n))_k I_m+T_{ij}(n)\cdot\nabla_\theta(\chi_k^*(\theta)+V_{n,k}^*(\theta,0))]^{\mathsf T}
g_{ij}(x,\theta)
\right\rangle ,
\qquad
\bar g_{jk}(x)=\sum_i n_i\widehat A_{ji} H_*^{-\mathsf T}M_k(x).
```
The N formula is prescribed at all good points. The effective operator is $`L_0`$ with trace $`\bar g_D`$ or conormal $`\sum_{jk}T_{jk}\nabla\bar g_{jk}+q_0`$. The effective Dirichlet solution is bounded and satisfies the transposition identity of §3.2. The effective Neumann solution is the volume-mean-zero variational $`H^1(\Omega)`$ solution, with the tangential derivatives of the primitives understood weakly on $`\Sigma`$. Each is unique up to volume-almost-everywhere equality in its stated class.

**Proof.** The uniform coercivity of the normal blocks makes their inverses bounded. At the plane the adjoint Dirichlet affine normal combination has constant trace zero after choosing the affine intercept on the plane. Its tangential derivatives vanish, and the normal slope is
```math
 S_n^*(\theta)=I+\sum_k n_k(\partial_n\chi_k^*(\theta)-\partial_t V_{n,k}^*(\theta,0)).
```
In particular $`Q_n^*=(n_i A_{ij}^*(\theta)n_j)S_n^*`$. This evaluates the planar factor in §6.4, including the physical rescaling, whose amplitude and derivative factors cancel. The formula for $`\bar g_D`$ comes from transposing this full product in the pairing. Consequently $`\int_\Omega u_0\cdot F=-\int_\Sigma (H_*^{\mathsf T}\bar g_D)\cdot\partial_n\varphi_0`$ is the effective Dirichlet identity. At good normals §7.3 also identifies $`\bar g_D`$ with the tail of the original Dirichlet layer.

For N, tangential differentiation on the physical plane differentiates the phase at depth zero. Thus the flat factors in §6.4 average to the covectors $`M_k`$. The homogenized adjoint boundary gradient has $`n_i\widehat A^*_{ij}\partial_j\varphi_0=0`$. Expanding $`T_{jk}=n_j e_k-n_k e_j`$ gives
```math
 H_*\partial_k\varphi_0=\sum_{ij} n_i\widehat A^*_{ij} T_{jk}\cdot\nabla\varphi_0 .
```
Multiplying by $`H_*^{-1}`$ and transposing the whole product against $`M_k`$ gives exactly $`\bar g_{jk}`$ above. Hence the effective pairing is $`-\int_\Sigma\bar g_{jk}\cdot T_{jk}\nabla\varphi_0+\int_\Sigma q_0\cdot\varphi_0`$. This algebra is valid also for nonsymmetric systems.

Section 7.1 supplies the normalized adjoint layers for D at every unit normal and N at good normals. Their smooth phase factors are integrable and uniformly bounded by §7.2, since the Neumann cell conormal has the tangential-primitive representation of §7.1. Section 7.6 gives measurable data with $`W^{1,p}`$ bounds for each finite $`p\gt1`$. In D their continuous representative agrees with the formula everywhere. In N one may extend the formula measurably by zero on the null complement, or use the continuous representative for integration. For D an extension of the trace into $`H^1(\Omega)`$ is obtained by extending along the collar with a cutoff since $`W^{1,2}(\Sigma)`$ suffices. Energy, or transposition as in §3.2, gives the bounded limit. The effective N conormal belongs to $`L^2(\Sigma)`$ by the surface weak derivative bound and has zero integral by surface integration and centering. Its boundary functional is bounded on $`H^1`$ by trace and gives the normalized energy solution. Density gives the weak pairing above and uniqueness up to volume-almost-everywhere equality by energy. These identities and §6.4 prove convergence also for the planar Neumann problem. If the uncentered order-zero inputs are compatible, both mean subtractions vanish. The same conclusion gives the compatible-data version of SZ16 Theorem 1.1.

In Lean: [boundary duality](../BoundaryLayers/Statements/Bdry/Duality.lean), [trace test](../BoundaryLayers/Statements/Lip/TraceTest.lean), [tangent comparison](../BoundaryLayers/Statements/Bdry/Comparison.lean), [far comparison](../BoundaryLayers/Statements/Bdry/Far.lean), [normals](../BoundaryLayers/Statements/Dio/Normals.lean), [cover](../BoundaryLayers/Statements/Dio/Cover.lean), [partition](../BoundaryLayers/Statements/Dio/Partition.lean), [moments](../BoundaryLayers/Statements/Dio/Moments.lean), [rate cover](../BoundaryLayers/Statements/Dio/RateCover.lean), [graphs](../BoundaryLayers/Statements/Dio/Graph.lean), [oscillation](../BoundaryLayers/Statements/Dio/Oscillation.lean), [formula](../BoundaryLayers/Statements/Data/Formula.lean), [pairings](../BoundaryLayers/Statements/Data/Pairing.lean), [problems](../BoundaryLayers/Statements/Rate/Problems.lean), [patch tests](../BoundaryLayers/Statements/Rate/PatchTests.lean), [patch errors](../BoundaryLayers/Statements/Rate/PatchErrors.lean), [averaging](../BoundaryLayers/Statements/Rate/BoundaryAverage.lean), [convergence](../BoundaryLayers/Statements/Rate/Convergence.lean), [AKMP](../BoundaryLayers/Statements/Main/AKMP.lean), [SZ16](../BoundaryLayers/Statements/Main/SZ16.lean), [combined results](../BoundaryLayers/Statements/Main/Combined.lean).

## §7. Half-space layers and effective data regularity

Use the common boundary phase $`\theta\in\mathbb T^d`$ and inward depth $`t\ge0`$. Let
```math
D_n=P_n\nabla_\theta-n\partial_t,\qquad A_n(\theta,t)=A(\theta-tn),\qquad
F_n(V)=A_n D_n V.
```
All fluxes here are in ambient spatial slots. The outward face component is $`n\cdot F_n(V)`$. The projected gradient equation is $`D_n\cdot F_n(V)=0`$. Integrals are with normalized phase measure times Lebesgue depth. The lifted gradient energy is finite. On a physical half-space the layer generally has infinite energy.

### §7.1. Smooth lifted solutions

**Statement.** For each unit $`n`$ and smooth periodic trace $`f`$, there is a unique smooth periodic D profile $`V`$ with trace $`f`$ and all derivatives of $`D_n V`$ in cylinder $`L^2`$. For a good normal there is a unique normalized N profile for smooth tangential conormal $`h=\sum T_{ij}(n)\cdot\nabla_\theta f_{ij}`$, with zero phase mean at $`t=0`$, and the same energy membership. For each order $`r`$ the energy through order $`r`$ of the projected gradient is bounded by a constant times the appropriate trace or primitive jet through $`r+1`$. This bound is uniform in $`n`$. A smooth volume flux of finite all-orders $`L^2`$ norm in the equation $`D_n\cdot(F_n(V)-G)=0`$ with matched boundary condition is also admissible. At good normals a smooth mean-free excess conormal can be included by the extension of §7.5. The adjoint cell layer families exist with trace $`-\chi_k^*`$ in D and conormal $`-n\cdot b_k^*`$ in N.

**Proof.** Work in the $`L^2`$ closure of projected gradients of smooth phase-periodic tests of compact depth support, with zero trace for D. The form with $`A_n`$ is bounded and coercive. For D subtract a smooth lift $`\zeta(t)f(\theta)`$, supported in depth at most one. For N represent the datum by a compact-depth solenoidal flux $`Z=n\zeta(t)h+\zeta'(t)\sum_{ij}T_{ij} f_{ij}`$. Indeed $`D_n\cdot Z=0`$ and $`n\cdot Z(\theta,0)=h`$ if $`\zeta(0)=1`$. Integration gives $`\int h\cdot v(0)=\int Z\cdot D_nv`$. These lifts and the volume flux are bounded in the energy form. Lax–Milgram gives the projected gradient.

Phase differences preserve the test-gradient closure. Test differentiated equations successively and bound the coefficient commutators by lower-order gradient norms. Normal derivatives are recovered from the equation by contracting $`D_n V`$ with $`-n`$ to get $`\partial_t V`$, and isolating $`\partial_t^2 V`$ using $`n_i A_{n,ij}n_j`$, a uniformly invertible block. This gives all mixed derivative energies inductively, with the stated finite-order bounds. Fourier Sobolev estimates on phase and on unit depth slabs, with extension at the bottom, give all local smooth jets of the gradient. Smoothness across the flat face is obtained by extension matching all normal jets (`LiftSmoothExtension`). In particular
```math
\sup_{\theta,t}\lvert\partial^\alpha D_n V\rvert\le C_\alpha,\qquad
\int_0^\infty\sup_\theta\lvert\partial^\alpha D_n V(\theta,t)\rvert^2dt\le C_\alpha .
```
Here $`C_\alpha`$ uses the appropriate finite datum norm. The solve, reconstruction and extension arguments are formalized by `LiftProjectedStructure`, `LiftGradientRecover`, `LiftEnergyStrong`, `LiftForcedSolve` and `LiftGradSlab`.

For the gradient in the closure, projected curl vanishes, the horizontal projection has zero phase average, and in D the horizontal bottom trace vanishes after subtracting the lift. These identities first hold distributionally by the gradient tests, then classically. In D recover the potential by integrating its depth derivative from the prescribed trace. In N at a good normal use Fourier inversion of the horizontal derivative on each nonzero mode, since $`\lvert P_n k\rvert\ge\kappa\lvert k\rvert^{-2}`$, and integrate the zero-mode depth derivative from zero. The mixed curl identities give back exactly the original projected gradient. Thus the full potential is smooth on finite slabs. On a possibly resonant conormal direction the projected gradient still has physical potentials on each half-space by the curl identities and integration along segments. This last observation suffices for the gradient energy estimate of §7.4. The strong equation and face flux follow by integration with compact depth tests. Conversely a smooth profile of finite projected energy and appropriate trace belongs to the gradient closure. Its value at finite depth is the initial trace plus the integral of the depth derivative, so $`\Vert V(\cdot,t)\Vert_2=o(\sqrt t)`$ as $`t\to\infty`$ by splitting the integral at a fixed large depth and using the small energy tail. Multiplication by a depth cutoff supported below $`2R`$, equal to one below $`R`$, gives convergence in gradient norm. Test the difference of two profiles with this closure and use coercivity. In D zero depth derivative and zero trace fix the potential. At a good N normal, zero projected gradient implies all nonzero Fourier modes vanish, and the mean normalization fixes the constant. For homogeneous N profiles with tangential-primitive data, the additional boundedness and full phase-gradient energy follow in §7.3.

The adjoint cell conormal $`-n_i b_{ik}^*`$ is a tangential derivative of $`-\phi_{lik}^*/2`$ contracted with $`T_{il}`$, so the same uniform energy applies. This proves all the layer existence assertions used in §6.

### §7.2. Uniform physical bounds

**Statement.** For a homogeneous Dirichlet layer with smooth periodic trace $`f`$ at every unit normal,
```math
\Vert V\Vert_\infty\le C\Vert f\Vert_\infty .
```
For these Dirichlet layers and for homogeneous Neumann layers at good normals with conormal $`h=\sum_{ij}T_{ij}(n)\cdot\nabla_\theta f_{ij}`$, the projected gradient is bounded by $`C/(1+t)`$ times the trace or tangential-primitive jet norm through order $`d+4`$, respectively. A coefficient bound through order $`2d+6`$ suffices. The constants are uniform in the normal, phase and offset.

**Proof.** Evaluate the profile on the physical half-space $`x\cdot n\lt a`$ by
```math
u(x)=V(x+t n+s,t),\qquad t=a-x\cdot n ,
```
where $`s`$ is an arbitrary phase shift. The physical coefficient is $`A(x+s)`$. The chain rule gives $`\partial_i u=(D_n)_i V`$ at the corresponding phase and depth, hence the physical equation and boundary condition. Every cylinder point is attained by choosing the phase. The bounds of §7.1 initially give, for each fixed profile, $`\lvert u(x)\rvert\le C_V(1+\sqrt t)`$ by time integration and compactness of the bottom phase. This auxiliary constant may depend on the particular N normal.

Fix an interior test with compact support about a point of depth $`\delta`$. In D use the localized adjoint $`\varphi`$ of §3.1 for source $`F`$. In N use the adjoint $`\psi`$ of §3.3 for source $`\mathrm{div}G`$ with small support and zero far constant. Take a spatial cutoff $`\eta_R`$ which is one on the radius-$`R`$ half-ball about the plane projection of the test point, zero outside radius $`2R`$, and gradient $`C/R`$. Pair the primal equation against the cutoff adjoint and the adjoint equation against the cutoff primal. In D the identity gives $`-\int_{\mathrm{plane}}\eta_R f\cdot n A^*\nabla\varphi`$ and two bulk commutators with one cutoff derivative. In N the identity is
```math
-\int G\cdot\nabla u=\int_{\mathrm{plane}}\eta_R\psi\cdot h
+\int u\cdot(\nabla\eta_R\cdot A^*\nabla\psi)
-\int\psi\cdot(\nabla\eta_R\cdot A\nabla u).
```
The volume integrals are shell integrals, with the phase shift understood in the coefficients. The adjoint shell bounds from §3 are $`CR^{1-d}`$ for value and $`CR^{-d}`$ for gradient. The first commutator is $`O(R^{-1/2})`$ by the volume and the growth of $`u`$. For the second use the shell's horizontal slice area $`CR^{d-1}`$ and $`\int_0^{2R}\sup_\theta\lvert D_n V\rvert dt\le C_V\sqrt R`$. It is also $`O(R^{-1/2})`$. In N integrate the tangential derivative on the plane onto $`\psi`$. The derivative of the cutoff costs $`O(R^{-1})`$ from the value bound and plane area. Pass to infinity. These are compact-patch tests throughout. Integrability of the boundary integrals follows from the off-source bounds.

In D the surface weight $`C\delta\lvert x-y\rvert^{-d}`$ has bounded plane integral by scaling. In N the corresponding gradient weight $`C\lvert x-y\rvert^{-d}`$ has integral $`C/\delta`$. Use shrinking interior tests of unit mass to obtain the D value bound or the N gradient bound $`C/t`$. In D the interior uniform Lipschitz estimate in a ball of radius $`t/2`$ gives the same gradient bound. For $`t\le1`$ the gradient jet bound in §7.1 suffices. The cutoff errors disappear in the limit, so the constants in the final estimates depend only on the datum norms and the coefficient bounds. For uniqueness among physical solutions of sublinear growth on half-balls, apply §2.3 to the zero-data difference with radii tending to infinity. Its gradient vanishes. The D trace fixes the constant, and the N gradient is unique.

### §7.3. Decay and Dirichlet tail formula

**Statement.** Let $`V`$ be a homogeneous Dirichlet layer with smooth periodic trace or a homogeneous Neumann layer with smooth tangential-primitive datum as in §7.1. At a good normal with $`\kappa=\kappa(n)`$ it has a phase-independent tail $`c`$. The uniform gradient estimate of §7.2 is used in the following bounds. For any $`0\lt\nu\lt1`$, integer derivative order $`r`$ and power $`P`$,
```math
\begin{aligned}
\lvert\partial^\alpha D_n V(\theta,t)\rvert&\le C(1+t)^{-1+\nu}(1+\kappa t)^{-P},\\
\lvert\partial^\alpha(V-c)(\theta,t)\rvert&\le C\kappa^{-\nu}(1+\kappa t)^{-P}
\end{aligned}
```
for $`\lvert\alpha\rvert\le r`$, with constants uniform in $`n`$ and with the necessary finite input norms. The homogeneous Neumann profiles with tangential-primitive data in §7.1 thus have bounded values for each good normal and full phase-gradient energy. For a primal D profile with trace $`g(x,\theta)`$ its tail is the datum in §6.5 at that normal.

**Proof.** Fourier inversion of the projected derivative first gives
```math
\Vert V-\langle V\rangle\Vert_{H^{-2}_\theta}\le C\kappa^{-1}\Vert P_n\nabla_\theta V\Vert_{L^2_\theta}
```
by bounding each nonzero mode. Applying the same bound to phase derivatives, or using the multiplier directly with two more derivatives, gives
```math
\Vert V-\langle V\rangle\Vert_{L^2_\theta}\le C\kappa^{-1}\Vert D_n V\Vert_{H^2_\theta}.
```
Integrating the equation in phase shows the mean of $`n\cdot F_n(V)`$ is independent of $`t`$ and is zero by finite energy. Let $`E(T)=\int_{t\gt T}\int\lvert D_n V\rvert^2`$. Integrate the equation against $`V`$ between $`T`$ and $`S`$, subtracting the slice mean at each end in the boundary pairing. The end at $`S`$ tends to zero along a sequence with $`\Vert D_n V(S)\Vert_2\to0`$ because the mean-free factor is uniformly bounded for fixed $`\kappa`$ by the slice Fourier bound and the uniform gradient jets. Coercivity then gives
```math
E(T)\le C\kappa^{-1}\Vert D_n V(T)\Vert_2\Vert D_n V(T)\Vert_{H^2_\theta}.
```
Integrate over $`T\in[R,2R]`$, use monotonicity of $`E`$, Cauchy–Schwarz and interpolation between the $`L^2`$ energy above $`R`$ and an arbitrarily high uniform gradient jet norm. For arbitrary small $`\gamma\gt0`$ choose the order large enough to give
```math
E(2R)\le C_\gamma(\kappa R)^{-1}E(R)^{1-\gamma}.
```
Starting at $`R=1/\kappa`$, induction at doubled radii gives $`E(R)\le C_q(1+\kappa R)^{-q}`$ for each $`q`$, by choosing $`q\gamma\le1`$ and the induction constant sufficiently large. On unit depth slabs interpolate arbitrarily high derivative energies against the small local $`L^2`$ norm and use Sobolev embedding (one-sided at zero). This gives arbitrary polynomial decay in $`1+\kappa t`$ of every fixed projected gradient jet. Interpolation of the $`C/(1+t)`$ bound from §7.2 with high uniform derivative norms gives derivative bounds $`C(1+t)^{-1+\nu/2}`$. For example Taylor interpolation on a mesh of size $`h\le1`$ bounds a derivative of order $`j`$ by $`C(h^{-j}\Vert f\Vert_\infty+h^{K-j}\Vert f\Vert_{C^K})`$, and $`K`$ can be large. Taking a sufficiently small power of the arbitrary polynomial decay and the complementary power of this depth bound proves the first displayed assertion (with any given $`P`$). The mean-free Fourier bound and energy decay show all nonzero phase modes tend to zero uniformly in every fixed derivative order. The depth derivative of the zero mode is integrable. Thus $`V\to c`$. Integrating $`\partial_t V=-n\cdot D_n V`$ and its phase derivatives from infinity gives the second estimate since
```math
\int_t^\infty (1+s)^{-1+\nu}(1+\kappa s)^{-P'}ds
\le C_\nu\kappa^{-\nu}(1+\kappa t)^{-P}
```
for $`P'`$ large enough. The mixed derivatives involving depth already follow from the projected derivative bound. This is the tail and slab interpolation argument in `LiftTailEnergy`, `LiftSlabInterpolation` and `LiftDecay`. It gives full phase-gradient square integrability and boundedness at each good normal.

For the D tail pair the primal profile $`U`$ of trace $`g`$ with the adjoint affine normal profile $`W=-tI+\sum_k n_k(\chi_k^*(\theta-tn)+V_{n,k}^*(\theta,t))`$. It has zero bottom trace, and its derivative includes the affine unit normal input. Integrate the two equations against each other between depths zero and $`S`$. Equality of the adjoint bulk pairings makes the slice bilinear flux
```math
\left\langle W^{\mathsf T} n\cdot F_n(U)-(n\cdot F_n^*(W))^{\mathsf T} U\right\rangle
```
constant. At zero it is $`-\langle (Q_n^*)^{\mathsf T}g\rangle`$. At $`S\to\infty`$ the affine term in the first pairing vanishes exactly by the zero mean primal flux. The bounded correction times $`D_n U`$ tends to zero. The mean outward adjoint flux of $`W`$ is $`H_*`$, since the cell flux has that average and the layer gradient decays. Thus the constant is $`-H_*^{\mathsf T}c`$, proving the identity. This uses a good normal and is independent of the offset.

### §7.4. Power-weighted energy

**Statement.** For the homogeneous trace or matched conormal gradient problem $`D_n\cdot(A_n D_n U-G)=0`$ on the cylinder, with $`G\in L^2`$ and finite weighted norm, one has
```math
\int\lvert D_n U\rvert^2 t^\beta\,d\theta\,dt
\le C_\beta\int\lvert G\rvert^2 t^\beta\,d\theta\,dt,\qquad -1\lt\beta\lt1 .
```
The estimate holds uniformly over all unit normals on the projected gradient space.

**Proof.** The energy solution defines a bounded operator $`\mathcal T_{A_n}`$ from fluxes to gradients with adjoint $`\mathcal T_{A_n^*}`$, by testing the two forms. Partition source and target into dyadic slabs $`(R,2R)`$, $`R=2^j`$, $`j\in\mathbb Z`$. Suppose the source is in the slab at $`R`$ and the target in a slab at $`r\lt R/16`$. Pull back the gradient solution to physical half-spaces with arbitrary phase using the coordinate map of §7.2, or use the curl reconstruction of §7.1 on resonant conormal directions. The equation is homogeneous with homogeneous physical condition below depth $`R`$. At target depth use §2.3 in a half-ball of radius comparable to $`R`$. The squared pointwise bound is $`CR^{-d}`$ times the energy on that half-ball. Integrate over phase and use translation invariance of Haar measure in each horizontal slice, whose area is at most $`CR^{d-1}`$. Integrate the result over the target depth interval of length $`r`$. This shows that the block mapping the source slab to the target slab has operator norm $`C(r/R)^{1/2}`$. For $`r\gt16R`$ the adjoint relation gives the transposed estimate $`C(R/r)^{1/2}`$. For neighboring slabs use the unweighted operator norm. The argument can first be made with smooth compact-depth fluxes in the source slab, for which the projected gradient regularity and physical reconstruction hold, then passed to $`L^2`$ by density. This gives the off-diagonal estimates even when no smooth periodic N potential is recovered.

On multiplying slab norms by the weight square roots, the block estimates gain the ratio $`(r/R)^{\beta/2}`$. Off the diagonal the resulting geometric tails have exponents $`(1+\beta)/2`$ and $`(1-\beta)/2`$, both positive. Their convolution kernel on the integer scale indices is summable. The triangle inequality in the space of square-summable sequences bounds the output sequence norm by its kernel sum times the input sequence norm. Apply first to finite slab sums and pass by completeness in both unweighted and weighted norms. This proves the statement without a weighted singular integral theorem.

### §7.5. Comparing two good normals

**Statement.** Fix the smooth coefficient and the trace or tangential primitives associated with an adjoint cell column. The primitive functions are fixed, and the Neumann conormal changes smoothly with $`n`$ through $`T_{ij}(n)`$. For two good normals $`n_1,n_2`$ let $`V_1,V_2`$ denote the corresponding homogeneous cell profiles in common boundary phase and $`\kappa=\min(\kappa(n_1),\kappa(n_2))`$. For every $`\gamma\gt0`$,
```math
\Vert D_{n_1}V_1(\cdot,0)-D_{n_2}V_2(\cdot,0)\Vert_{L^2_\theta}
\le C_\gamma\lvert n_1-n_2\rvert\kappa^{-\gamma}.
```
The coefficient seminorm order can be chosen in terms of $`d,\gamma`$ and the constant then depends on $`m`$, ellipticity and that seminorm bound.

**Proof.** Use ambient flux coordinates and put $`D_i=D_{n_i}`$, $`A_i=A(\theta-tn_i)`$ (here $`i=1,2`$ labels the two normals), $`F_i(U)=A_i D_i U`$. Write $`W=V_1-V_2`$, $`e=\lvert n_1-n_2\rvert`$ and
```math
G=F_1(V_1)-F_2(V_1)=(A_1-A_2)D_1 V_1+A_2(D_1-D_2)V_1,
\qquad H=(D_1-D_2)\cdot F_1(V_1).
```
Both the phase and the depth direction change in $`D_1-D_2`$. In particular $`D_2\cdot F_2(W)=-D_2\cdot G-H`$. Define $`K(\theta,t)=-\int_t^\infty H(\theta,u)du`$, and $`X=G-n_2 K`$. Since $`D_2\cdot(-n_2 K)=\partial_t K=H`$,
```math
D_2\cdot(F_2(W)+X)=0.
```
In D the trace of $`W`$ is zero since the cell trace is common. In N write $`h_i=n_i\cdot F_i(V_i)(\cdot,0)`$. The natural excess face flux of $`F_2(W)+X`$ is
```math
q=h_1-h_2+(n_2-n_1)\cdot F_1(V_1)(\cdot,0)-K(\cdot,0).
```
Its phase mean vanishes. Integrating the divergence equation in phase shows that the mean outward flux of the entire field $`F_2(W)+X`$ is constant in depth, and finite energy makes this constant zero. This is important in ambient coordinates, where $`H`$ includes a depth derivative.

To estimate the perturbations note that coefficient differences and their fixed derivatives are bounded by $`Ce(1+t)`$ by the segment estimate in phase and the chain rule in depth. The direction difference is $`O(e)`$. By §7.3, for any small $`0\lt\nu\lt1`$ and arbitrarily large $`P`$, the flux difference $`G`$ and its required derivatives cost $`Ce\kappa^{-\nu}(1+\kappa t)^{-P}`$. $`H`$ and its first few phase derivatives satisfy the stronger $`Ce(1+t)^{-1+\nu}(1+\kappa t)^{-P}`$. Integrating this latter bound gives the same bound as for $`G`$ for $`K`$ and its phase derivatives (after reducing $`P`$), and $`\partial_t K=H`$. The difference in the original cell conormal $`h_1-h_2`$ has all fixed phase jets $`O(e)`$ since it is $`-n\cdot b_k`$ for the same periodic flux. Hence the excess $`q`$ has its phase jets through order two bounded by $`Ce\kappa^{-\nu}`$. For $`0\lt s\lt1`$ the weighted norms in $`L^2(t^{s-1})`$ of $`X`$ and each first derivative are bounded by $`Ce\kappa^{-\nu-s/2}`$, by the change of variables $`v=\kappa t`$.

For the excess datum on the receiving normal $`n_2`$ construct a solenoidal extension. For any good $`n`$ and smooth mean-free $`q`$, put $`p_k=P_n k`$, $`\lambda_k=2\pi\lvert p_k\rvert`$, and use the Fourier coefficients
```math
Z_k(t)=(n+i p_k/\lvert p_k\rvert)q_k e^{-\lambda_k t},\qquad k\ne0 .
```
The normal piece contributes $`+\lambda_k q_k e^{-\lambda_k t}`$ to $`D_n\cdot Z`$, and the tangential piece contributes its negative. Thus $`D_n\cdot Z=0`$, $`n\cdot Z(0)=q`$. Opposite modes are conjugate, giving a real smooth field. All depth and phase jets have finite unweighted energy for a fixed good normal by rapid Fourier decay. For the weighted norms of the field and its first derivatives, Parseval and substitution $`v=\lambda_k t`$ give a squared bound
```math
 C_s\sum_{k\ne0}(1+\lvert k\rvert)^2\lambda_k^{-s}\lvert q_k\rvert^2
 \le C_s\kappa(n)^{-s}\Vert q\Vert_{H^2_\theta}^2 .
```
Here $`\lambda_k\ge 2\pi\kappa(n)\lvert k\rvert^{-2}`$ and $`s\lt1`$. This also proves the qualitative arbitrary-order extension used in §7.1. Use the extension with $`n=n_2`$. In N the matched divergence-free flux is $`F_2(W)+X-Z`$, so apply §7.4 to source flux $`Z-X`$. In D use $`-X`$. The resulting gradient estimate costs $`Ce\kappa^{-\nu-s/2}`$. Both profiles are admissible in the receiving energy space for the difference, by §7.3 and the gradient closure argument of §7.1. In N both bottom means vanish.

Differentiate the equation once in phase. The differentiated source has its original derivative and the coefficient commutator $`-(\partial_\theta A_2)D_2W`$, with the same matched conormal. The weighted estimate gives the same bound for the differentiated gradient. The weight is at least one on $`0\lt t\lt1`$. On this strip the depth derivative of the tangential gradient is controlled via the phase derivatives of $`\partial_t W=-n_2\cdot D_2 W`$. Recover $`\partial_t^2 W`$ from the invertible normal block of the equation, using the first derivatives of the source flux, the differentiated gradients and bounded coefficient derivatives. Thus the entire depth derivative of $`D_2W`$ has unweighted $`L^2`$ norm on the unit strip bounded by $`Ce\kappa^{-\nu-s/2}`$. The one-dimensional $`H^1`$ trace estimate gives that bound for $`D_2W(\cdot,0)`$. Finally
```math
D_1 V_1-D_2 V_2=D_2W+(D_1-D_2)V_1 .
```
The additional bottom term costs $`Ce\kappa^{-\nu}`$ by §7.3. Choose $`\nu,s`$ so that $`\nu+s/2\le\gamma`$. This proves the comparison. The loss in the smaller Diophantine constant suffices, including when only one of the normals has very small divisor.

### §7.6. Sobolev and Hölder regularity of the effective data

**Statement.** For every $`1\lt p\lt\infty`$ there is a finite coefficient order $`k=k(d,p)`$ such that both data of §6.5 obey
```math
\Vert\bar g\Vert_{W^{1,p}(\Sigma)}\le C\left(\int_{\mathbb T^d}\Vert g(\cdot,\theta)\Vert_{C^1(\Sigma)}^2d\theta\right)^{1/2}.
```
The constant depends on the fixed domain, dimensions, ellipticity, $`p`$ and the coefficient bound through order $`k`$. One continuous representative is $`\alpha`$-Hölder for every $`0\lt\alpha\lt1`$, with the analogous bound at fixed $`\alpha`$. The formula holds at every good point for that representative and at all points in D. In dimension two there is also $`\Vert\bar g\Vert_{W^{s,1}(\Sigma)}\le C_s\sup_\theta\Vert g(\cdot,\theta)\Vert_{C^1(\Sigma)}`$ for $`0\lt s\lt1`$, with one coefficient order for all $`s`$.

**Proof.** Denote the input root-mean-square slow norm on the right by $`B`$. The slow $`C^1`$ slice sizes are continuous and periodic in the fast variable by smoothness and compactness of the surface. Uniform gradient and multiplier bounds in §§7.1–7.2 give $`\lvert\bar g\rvert\le CB`$. Apply §7.5 to the phase-dependent gradient factors in the formulas and use Cauchy–Schwarz in phase. All other multipliers (normal, tangent, the cell factors evaluated at the plane, inverse normal block) are uniformly bounded and vary smoothly with $`n`$, and $`n(x)`$ is Lipschitz in surface charts. The slow input difference costs $`CB\lvert x-y\rvert`$. Thus for each $`\gamma\gt0`$,
```math
\lvert\bar g(x)-\bar g(y)\rvert\le C_\gamma B\lvert x-y\rvert
(\kappa(n(x))^{-\gamma}+\kappa(n(y))^{-\gamma})
```
at all good pairs. For separated pairs use boundedness. Measurability on the good locus follows by continuity on the sets $`\kappa\ge b_0\gt0`$, taking their countable union. The Gauss-map estimate of §6.4 makes the complementary set null. For the unnormalized factors of §6.4 use $`H_*^{\mathsf T}\bar g_D`$ in D and $`M_k=\sum_j n_j\bar g_{jk}`$ in N. The latter identity follows because $`\sum_{ij} n_j n_i\widehat A_{ji} H_*^{-\mathsf T}=I`$. These factors have the same two-point estimates.

Choose $`p\ge2`$ first, and $`\gamma p\lt d-1`$. The inverse moment in §6.4 bounds $`\kappa^{-\gamma}`$ in $`L^p`$. In a surface chart mollify the bounded measurable datum on smaller balls in the chart. Write a derivative of the convolution by subtracting the datum at a second point within the scale of its support and averaging that subtraction. Since the differentiated mollifier has integral zero, the two-point inequality bounds the derivative by $`CB`$ times local averages of the integrable weight $`\kappa^{-\gamma}`$ (the distance between the subtracted points is at most a fixed multiple of the mollification radius). Jensen and Fubini give uniform $`L^p`$ bounds. Patch these smooth approximants by a fixed partition, obtaining smooth boundary functions converging in $`L^2`$ with bounded $`L^p`$ gradients. Weak $`L^2`$ compactness gives the limiting tangential gradient and the surface integration identity, and convex combinations converging strongly in $`L^2`$ give its $`L^p`$ bound by Fatou. Finite-measure Hölder gives the result also for $`1\lt p\lt2`$. The chart and surface details are `DataLocalMollify`, `DataChartMollify`, `DataWeakFromSmooth` and `DataSobolevLower`.

For $`p\gt(d-1)/(1-\alpha)`$ and $`p\ge2`$, the smooth Morrey estimate in graph coordinates gives uniform $`\alpha`$-Hölder bounds (compare ball averages at dyadic scales by Poincaré and Hölder). Compactness of the surface and Arzelà–Ascoli give a uniform limit of a subsequence, agreeing almost everywhere with the datum. All these continuous representatives agree by positive area of every surface ball. At a particular good point choose points of agreement at distance at most $`r`$ where $`\kappa\ge cr`$, using the sampling argument of §6.4. The two-point bound with $`\gamma\lt1`$ gives convergence of the formula to its value at the original good point. Thus agreement holds at every good point.

For D the plane gradient trace depends continuously on all unit normals, including bad ones. Indeed fix the trace, take normals tending to a given $`n`$, and use the uniform projected jet estimates of §7.1. Full potential jets on each finite slab are bounded by the common initial trace and the primitive of $`-n\cdot D_n V`$. Compactness of smooth functions on these slabs and a diagonal subsequence give convergence in each fixed derivative order there. The limit solves the equation for $`n`$ and has finite projected energy jets by Fatou. By the uniqueness of §7.1 it is the layer at $`n`$. Every sequence therefore has converging bottom projected gradients in the uniform phase norm. The averaged D formula is continuous through every normal and coincides with the continuous Sobolev representative everywhere.

Finally for $`d=2`$ one can take the bounded $`W^{1,2}`$ smooth approximating sequence, with coefficient order fixed using $`p=2`$. In any dimension, for near pairs in a chart the difference of a smooth approximant along a segment of length $`r`$ is bounded by $`r`$ times the integral of the gradient along that segment. Integrate over the initial point and the displacement with weight $`r^{-(d-1+s)}`$. The remaining radial integral $`\int_0^1 r^{-s}dr`$ is finite. Far pairs cost the $`L^1`$ norm. Fatou along an almost-everywhere convergent subsequence gives the $`W^{s,1}`$ bound with this fixed coefficient order and a constant depending on $`s`$. The weak $`L^{2(d-1)/3}`$ derivative bound in AKMP for $`d\gt2`$ follows from the stronger finite-$`p`$ gradient bound and Chebyshev on the finite surface. The $`W^{1,q}`$ estimates of SZ16 for $`1\le q\lt d-1`$ follow by taking $`p=d`$ and lowering the exponent, so a single coefficient order works in that range. The Sobolev and Hölder conclusions prove SZ17 Theorems 1.1 and 1.2 and their consequences.

This is the argument of SZ17 for finite exponents. The Lipschitz endpoint has a separate proof in [the note](../../paper/homogenized-boundary-data.pdf), together with an example in which the homogenized data are not differentiable. The additional background results are in `Phase` and `Trace` for the endpoint and `Kink` for the example. Their main theorem proofs are in `Proofs/Main/Lipschitz` and `Proofs/Main/Sharp` under `BoundaryLayers`, using earlier background results as needed.

In Lean: [lifted energy](../BoundaryLayers/Statements/Lift/Energy.lean), [projected recovery](../BoundaryLayers/Statements/Lift/Recover.lean), [lifted solve](../BoundaryLayers/Statements/Lift/Solve.lean), [physical bounds](../BoundaryLayers/Statements/Lift/Physical.lean), [decay and tail](../BoundaryLayers/Statements/Lift/Decay.lean), [weighted estimates](../BoundaryLayers/Statements/Lift/Weight.lean), [cell cylinder identities](../BoundaryLayers/Statements/Cell/Cylinder.lean), [comparison](../BoundaryLayers/Statements/Data/Comparison.lean), [data formula](../BoundaryLayers/Statements/Data/Formula.lean), [surface estimates](../BoundaryLayers/Statements/Data/Surface.lean), [regularity](../BoundaryLayers/Statements/Data/Regularity.lean), [SZ17](../BoundaryLayers/Statements/Main/SZ17.lean).

## §8. Higher-order Neumann expansion

For this section $`d\ge3`$ and $`u_\varepsilon,u_0`$ solve the Neumann problems for $`L_\varepsilon,L_0`$ with the same smooth fixed compatible volume and conormal data, both volume mean zero. By §1.2 they are smooth up to the boundary. Write $`\chi_{k\ell}`$ for the mean-zero second cell correctors satisfying
```math
-\mathrm{div}_y(A\nabla_y\chi_{k\ell})=b_{k\ell}+\partial_i(A_{i\ell}\chi_k).
```
The right side has mean zero, so §2 supplies unique smooth normalized solutions and all finite bounds. Define
```math
c_{ki\ell}=\phi_{ki\ell}-A_{i\ell}\chi_k-A_{ij}\partial_j\chi_{k\ell},\qquad \bar c_{ki\ell}=\langle c_{ki\ell}\rangle .
```
Indeed $`\partial_i\phi_{ki\ell}=-b_{k\ell}`$ and the second cell equation give $`\partial_i c_{ki\ell}=0`$. Hence $`c_{ki\ell}-\bar c_{ki\ell}=\partial_j\psi_{jki\ell}`$ with $`\psi`$ skew in $`j,i`$, by the torus potential construction. All cells and tensors are determined independently of the problem data. The corresponding existence and bounds are `CellSecondCorrectors`, `CellThirdFlux`, `CellThirdPotential` and `CellHigherOrderBounds`.

### §8.1. Residual decomposition

**Statement.** For
```math
w=u_\varepsilon-u_0-\varepsilon\chi_k^\varepsilon\partial_k u_0
      -\varepsilon^2\chi_{k\ell}^\varepsilon\partial_{k\ell}u_0
```
the mean-free part is a sum of four mean-free Neumann solutions. Their respective data and bounds are as follows.

**§8.1(1).** A homogeneous equation with conormal $`-\varepsilon T_{ik}\nabla(\phi_{ki\ell}^\varepsilon\partial_\ell u_0)/2`$. Divided by $`\varepsilon`$, this is the oscillating primitive problem of §6 with datum $`-\phi_{ki\ell}(\theta)\partial_\ell u_0(x)/2`$. Extend the slow field smoothly to the whole space with a cutoff equal to one near the closed domain. Its normalized effective limit $`v_1`$ has zero bulk source, and the $`L^2`$ error of this component from $`\varepsilon v_1`$ is at most $`C_\sigma\varepsilon^{3/2-\sigma}\Vert u_0\Vert_{W^{2,\infty}}`$.

**§8.1(2).** The weak flux $`+\varepsilon\bar c_{ki\ell}\partial_{k\ell}u_0`$ paired with the gradient test. Its limit after division by $`\varepsilon`$ is $`v_2`$ for $`L_0`$ with that fixed flux divided by $`\varepsilon`$. The error from $`\varepsilon v_2`$ is at most $`C\varepsilon^{3/2}\Vert u_0\Vert_{W^{3,\infty}}`$.

**§8.1(3).** The weak flux $`+\varepsilon(c_{ki\ell}-\bar c_{ki\ell})^\varepsilon\partial_{k\ell}u_0`$, with solution of $`L^2`$ norm at most $`C\varepsilon^{3/2}\Vert u_0\Vert_{W^{3,\infty}}`$.

**§8.1(4).** The weak flux $`-\varepsilon^2 A_{ij}^\varepsilon\chi_{k\ell}^\varepsilon\partial_{jk\ell}u_0`$, with solution of $`L^2`$ norm at most $`C\varepsilon^2\Vert u_0\Vert_{W^{3,\infty}}`$.

**Proof.** The strong flux identity in the $`i`$-th component is
```math
\begin{aligned}
(A^\varepsilon\nabla w)_i={}&(A^\varepsilon\nabla u_\varepsilon-\widehat A\nabla u_0)_i
-\varepsilon\partial_k(\phi_{ki\ell}^\varepsilon\partial_\ell u_0)\\
&+\varepsilon c_{ki\ell}^\varepsilon\partial_{k\ell}u_0
-\varepsilon^2 A_{ij}^\varepsilon\chi_{k\ell}^\varepsilon\partial_{jk\ell}u_0 .
\end{aligned}
```
Expand the two cell terms by the chain rule and replace the first flux defect by the derivative of its skew potential to verify the identity. The first flux difference has zero divergence and conormal since the problems have common data. The skew derivative has zero divergence by commutation of mixed derivatives, and its conormal is the term in (1), by skewness as in §4.2. The other fluxes enter the weak form with precisely matched volume source minus divergence and outward conormal equal to the normal flux. Each datum is separately compatible. Energy and uniqueness after subtracting the mean therefore give this decomposition.

For (1), §6.4 applies to a separated slow-fast datum. Every required fast derivative acts on the fixed cell potential, while its slow $`C^1`$ norm is bounded by $`C\Vert u_0\Vert_{W^{2,\infty}}`$. Multiply the first-order N rate by $`\varepsilon`$. For (2), the common fixed weak flux after division by $`\varepsilon`$ is in $`H^1`$ with norm bounded by $`C\Vert u_0\Vert_{W^{3,\infty}}`$. Apply the fixed-domain flux version of §2.1 and multiply by $`\varepsilon`$.

In (3) split the weak flux by the collar cutoff $`\zeta`$ of §2.1. The strip contribution costs $`C\varepsilon^{3/2}\Vert u_0\Vert_{W^{2,\infty}}\Vert\nabla v\Vert_2`$. In the interior write the flux defect as $`\varepsilon\partial_{x_j}\psi_{jki\ell}^\varepsilon`$, with the outside factor $`\varepsilon`$ retained. Integrate by parts, using that $`\zeta`$ vanishes at the boundary. The test Hessian cancels by skewness. The derivative of $`\zeta`$ costs $`C\varepsilon^{3/2}`$ times the second derivative sup norm, and differentiation of the slow Hessian costs $`C\varepsilon^2`$ times its first derivative sup norm. Thus the total gradient dual norm is bounded by $`C\varepsilon^{3/2}\Vert u_0\Vert_{W^{3,\infty}}`$. Coercivity and Poincaré prove (3). The last flux is itself of order $`\varepsilon^2`$ in $`L^2`$, proving (4) by the same energy test.

### §8.2. Normalization of the residual

**Statement.** $`\lvert\mathrm{avg}_\Omega(w)\rvert\le C\varepsilon^2\Vert u_0\Vert_{W^{2,\infty}}`$.

**Proof.** The leading solutions both have zero mean. The second cell term is bounded in absolute value by $`C\varepsilon^2\Vert\nabla^2u_0\Vert_\infty`$. For the first, use the torus mean-free divergence primitive $`\chi_k=\partial_i Z_{ik}`$. Then
```math
\int_\Omega\varepsilon\chi_k^\varepsilon\partial_k u_0
=\varepsilon^2\int_\Sigma n_i Z_{ik}^\varepsilon\partial_k u_0
-\varepsilon^2\int_\Omega Z_{ik}^\varepsilon\partial_{ik}u_0 .
```
Both contributions obey the asserted bound. More generally, pairing a mean-zero periodic field $`f=\partial_i Z_i`$ with a slow scalar $`h\in W^{1,1}(\Omega)`$ costs $`C\varepsilon\Vert Z\Vert_\infty\Vert h\Vert_{W^{1,1}}`$ in the volume integral. Indeed the physical integration by parts for smooth $`h`$ costs $`C\varepsilon\Vert Z\Vert_\infty(\Vert h\Vert_{L^1(\Sigma)}+\Vert\nabla h\Vert_1)`$. The collar fundamental theorem gives the $`L^1`$ trace estimate by $`C\Vert h\Vert_{W^{1,1}}`$. Smooth approximation in $`W^{1,1}`$ by local charts and reflection or interior smoothing then gives the general bound. This is `CellOscillatingMean` with the density statement `CellWOneApproximation`. This establishes the normalization independently of the microscopic scale.

### §8.3. The effective boundary layer and the higher rate

**Statement.** There exists a normalized variational $`H^1(\Omega)`$ solution $`v^{\mathrm{bl}}`$, unique up to volume-almost-everywhere equality for its effective Neumann data, with
```math
 L_0 v^{\mathrm{bl}}=-\bar c_{ki\ell}\partial_{ik\ell}u_0,\qquad
 n\widehat A\nabla v^{\mathrm{bl}}=g_* ,
 \qquad \Vert g_*\Vert_{L^q(\Sigma)}\le C_q\Vert u_0\Vert_{W^{2,\infty}(\Omega)}
```
for $`1\lt q\lt d-1`$. For every $`0\lt\sigma\lt1/2`$,
```math
\Vert u_\varepsilon-u_0-\varepsilon\chi_k^\varepsilon\partial_k u_0-\varepsilon v^{\mathrm{bl}}\Vert_2
\le C_\sigma\varepsilon^{3/2-\sigma}\Vert u_0\Vert_{W^{3,\infty}(\Omega)} .
```
The boundary layer and all its data are independent of $`\varepsilon`$, and the constants are chosen independently of the fixed bulk and boundary input.

**Proof.** Let $`v^{\mathrm{bl}}=v_1+v_2`$ from §8.1. For $`v_1`$ take the effective primitives $`\bar g_{ij}`$ obtained from the datum in (1) by §6.5. Then
```math
g_*=\sum_{ij}T_{ij}\cdot\nabla_\Sigma\bar g_{ij}
       +n_i\bar c_{ki\ell}\partial_{k\ell}u_0
```
with weak surface derivatives. The $`W^{1,q}`$ bound of §7.6 uses a slow $`C^1`$ bound of the separated input, $`C\Vert u_0\Vert_{W^{2,\infty}(\Omega)}`$. The fixed boundary flux has this same bound, so the stated estimate follows (indeed for every finite $`q\gt1`$). The divergence and face flux of the fixed tensor term give the asserted volume equation and conormal contribution by integration by parts. Compatibility and uniqueness follow from the individual components. Combining their errors from §8.1 and the mean estimate in §8.2 bounds $`\Vert w-\varepsilon v^{\mathrm{bl}}\Vert_2`$ by the desired right side. The omitted second cell term itself costs $`C\varepsilon^2\Vert u_0\Vert_{W^{2,\infty}}`$, so removing it proves the rate. This is SZ16 Theorem 9.1.

In Lean: [second cells and third-order potential](../BoundaryLayers/Statements/Cell/Potentials.lean), [oscillating mean](../BoundaryLayers/Statements/Cell/Rescale.lean), [higher residual](../BoundaryLayers/Statements/Rate/HigherResidual.lean), [higher expansion](../BoundaryLayers/Statements/Rate/HigherExpansion.lean), [SZ16](../BoundaryLayers/Statements/Main/SZ16.lean).
