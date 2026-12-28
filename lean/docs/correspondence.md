# Correspondence with the papers

[Lean formalization](../README.md)

The correspondence below was made by reading the mathematical texts and the Lean statements. It is a mathematical comparison, not a machine check of equivalence. Each Lean statement is proved as it stands. The links point to statement definitions. For each `X.Stmt`, the proof is named `X.proof` in the namespace `BoundaryLayers`.

## By paper

This section concerns AKMP, SZ16 and SZ17; the note, the expansion paper and the structure paper have their own sections at the end. The numbers are those of the arXiv versions listed in [Sources](sources.md). The Lean setting uses smooth periodic coefficients and smooth bounded uniformly convex domains, with a quantitative supporting-plane inequality in place of ordinary strict convexity. The outward normal and inward depth conventions apply throughout. Some entries give only the part of a paper result needed in the proof. Section references refer to [the proof](proof.md).

| Paper and result | Lean statement | Comparison |
|---|---|---|
| AKMP, Theorem 1 | [`AKMP.Theorem11.Stmt`](../BoundaryLayers/Statements/Main/AKMP.lean)<br>[`Combined.DirichletRate.Stmt`](../BoundaryLayers/Statements/Main/Combined.lean) | Same printed regularity and rate for the $`q`$-th power of the norm. The combined theorem improves the base exponent to $`1/2`$ in dimension two and $`1`$ in dimension three. The data use the inward supporting half-space and the divergence-first tensor convention. |
| AKMP, Proposition 2.1 | [`DioOscillation.Stmt`](../BoundaryLayers/Statements/Dio/Oscillation.lean) | Specializes the frequency lower bound to exponent two and bounds the Fourier sum by a finite periodic jet norm. Compactly supported weight and translated plane. |
| AKMP, Proposition 3.1 | — | not used. A Lipschitz scale and ball cover replace the triadic rule (§6.4). |
| AKMP, Corollary 3.2 | — | not used. Partition subordinate to the ball cover (§6.4). |
| AKMP, Proposition 4.1 | [`LiftForcedSolve.Stmt`](../BoundaryLayers/Statements/Lift/Solve.lean)<br>[`LiftDirichletValue.Stmt`](../BoundaryLayers/Statements/Lift/Physical.lean)<br>[`LiftDecay.Stmt`](../BoundaryLayers/Statements/Lift/Decay.lean)<br>[`LiftLeafCalculus.Stmt`](../BoundaryLayers/Statements/Lift/Physical.lean) | Partial counterpart for smooth lifted periodic data. Uniform boundedness at all normals, quantitative tail at Diophantine normals. No general physical uniqueness or tail theorem for every irrational normal. |
| AKMP, Proposition 4.2 | [`LiftForcedSolve.Stmt`](../BoundaryLayers/Statements/Lift/Solve.lean)<br>[`LiftHomogeneousEnergy.Stmt`](../BoundaryLayers/Statements/Lift/Solve.lean)<br>[`LiftTailEnergy.Stmt`](../BoundaryLayers/Statements/Lift/Decay.lean) | Smooth projected energy solution and tail at exponent-two normals. Finite derivative orders are explicit, and the tail estimate is for the projected gradient norm. |
| AKMP, Lemma 4.3 | [`LiftForcedSolve.Stmt`](../BoundaryLayers/Statements/Lift/Solve.lean) | Unweighted projected energy with a smooth divergence load. A scalar source is first put in divergence form using its depth primitive. |
| AKMP, Lemma 4.4 | — | not used. Weighted comparison at two good normals gives a trace estimate (§7.5). |
| AKMP, Proposition 5.1 | [`BdryCompareDirichlet.Stmt`](../BoundaryLayers/Statements/Bdry/Comparison.lean) | Boundary conormal comparison only, with supplied finite layer jets and error $`C(\sqrt{\varepsilon}+\min(1,r^2/\varepsilon))`$. |
| AKMP, Corollary 5.2 | [`BdryCompareDirichlet.Stmt`](../BoundaryLayers/Statements/Bdry/Comparison.lean) | Compares the unnormalized conormal factors at projected plane points. The effective normal inverse is handled separately. |
| AKMP, Lemma 5.3 | — | not used. Smooth layer energy jets give the requisite derivatives (§7.1–7.2). The preceding bounded-layer context gives the intended solution class. |
| AKMP, Proposition 6.1 | — | not used. Adjoint testing gives an integrated error in place of the pointwise Poisson representation (§6.4). |
| AKMP, Proposition 6.3 | [`DataDirichletTwoPoint.Stmt`](../BoundaryLayers/Statements/Data/Formula.lean) | Loss of any positive power at both good normals. Printed one-sided estimate also allows a bad normal. |
| AKMP, Proposition 6.4 | [`DataQuantitativeSobolev.Stmt`](../BoundaryLayers/Statements/Data/Regularity.lean)<br>[`AKMP.Theorem11.Stmt`](../BoundaryLayers/Statements/Main/AKMP.lean) | All finite first-order Sobolev exponents are available, including in dimension two. The main statement retains the printed weak and fractional norms. |
| AKMP, Lemma 7.1 | — | not used. Squared ball-size weights and adjoint testing replace the pointwise kernel sum (§6.4). |
| SZ16, Theorem 1.1 | [`SZ16.Theorem11.Stmt`](../BoundaryLayers/Statements/Main/SZ16.lean)<br>[`SZ16.Theorem11Compatible.Stmt`](../BoundaryLayers/Statements/Main/SZ16.lean)<br>[`Combined.NeumannRate.Stmt`](../BoundaryLayers/Statements/Main/Combined.lean) | Surface means removed from the zeroth-order loads. The compatible version recovers the original loads. Domain dependence included in regularity constants. The effective Neumann prefactor uses the spatial transpose required by adjoint duality. The combined rate includes dimension two. |
| SZ16, Theorem 1.2 | [`SZ16.Theorem12.Stmt`](../BoundaryLayers/Statements/Main/SZ16.lean) | Same low-dimensional rates and subcritical Sobolev estimate. Includes planar fractional regularity, with domain dependence in the constants. |
| SZ16, Lemma 2.1 | [`TangentialGreen.Stmt`](../BoundaryLayers/Statements/Found/Integration.lean) | Smooth bounded uniformly convex domains and smooth ambient extensions. Vector inner products encompass the scalar identity. |
| SZ16, Lemma 2.3 | — | not used. Boundary trace estimates replace the Neumann function expansion (§5.3–6.2). |
| SZ16, Lemma 2.4 | — | not used. The zeroth-order term is treated in the dual pairing (§6.2, §6.4). |
| SZ16, Lemma 2.5 | [`CellNeumannLiftDatum.Stmt`](../BoundaryLayers/Statements/Cell/Cylinder.lean)<br>[`CellTangentialFlux.Stmt`](../BoundaryLayers/Statements/Cell/Rescale.lean) | The adjoint layer datum is expressed as minus the normal flux defect via its skew potential. The tangential primitive identity includes arbitrary phase and positive scale. |
| SZ16, Proposition 3.1 | [`LiftEnergySolve.Stmt`](../BoundaryLayers/Statements/Lift/Energy.lean) | Projected gradient in a Hilbert completion with a volume flux. Tangential datum is extended into a flux. No auxiliary positive regularization parameter in the statement. |
| SZ16, Proposition 3.2 | [`LiftEnergyPhase.Stmt`](../BoundaryLayers/Statements/Lift/Energy.lean) | Weak phase jets of projected gradients, with smooth flux data and explicit coefficient order. |
| SZ16, Proposition 3.3 | [`LiftEnergyNormal.Stmt`](../BoundaryLayers/Statements/Lift/Energy.lean) | Depth jets recovered using coercivity and supplied phase bounds. Smooth flux data. |
| SZ16, Proposition 3.4 | [`TorusTangentialControl.Stmt`](../BoundaryLayers/Statements/Cell/Cylinder.lean) | The underlying small-divisor bound for a smooth scalar phase slice, with loss of two derivatives. The integrated cylinder estimate is not stated separately. |
| SZ16, Proposition 3.6 | [`LiftDecay.Stmt`](../BoundaryLayers/Statements/Lift/Decay.lean) | Homogeneous layers with supplied energy and inverse-depth bounds. Arbitrary tail powers and loss $`\kappa^{-\eta}`$ for the phase derivatives. |
| SZ16, Theorem 3.7 | [`LiftDecay.Stmt`](../BoundaryLayers/Statements/Lift/Decay.lean)<br>[`LiftLeafCalculus.Stmt`](../BoundaryLayers/Statements/Lift/Physical.lean) | Partial counterpart: physical pullback of a supplied lifted solution gives the derivative and tail bounds after subtracting its limit. Existence of the adjoint cell layers is separate. |
| SZ16, Theorem 4.1 | [`LiftNeumannGradient.Stmt`](../BoundaryLayers/Statements/Lift/Physical.lean) | Inverse-depth bound for smooth lifted solutions at good normals, with a finite datum jet norm in place of the sup norm. |
| SZ16, Lemma 4.2 | — | not used. Dyadic depth slabs replace the weight-class argument. |
| SZ16, Lemma 4.3 | [`LipPatchLipschitz.Stmt`](../BoundaryLayers/Statements/Lip/Iteration.lean) | Smooth solutions with an $`L^2`$ gradient average instead of $`L^1`$. Also constant forcing and curved caps at restricted radii. |
| SZ16, Theorem 4.4 | — | not used. Only power weights on the lifted cylinder are needed. |
| SZ16, Theorem 4.5 | — | not used. Only power weights on the lifted cylinder are needed. |
| SZ16, Theorem 4.6 | [`LiftPowerEstimate.Stmt`](../BoundaryLayers/Statements/Lift/Weight.lean) | Lifted finite-energy Dirichlet problems with homogeneous trace and matched divergence load. Weight range $`-1\lt\beta\lt1`$. |
| SZ16, Theorem 4.7 | [`LiftPowerEstimate.Stmt`](../BoundaryLayers/Statements/Lift/Weight.lean) | Lifted finite-energy Neumann problems with matched conormal load. The same larger weight range. |
| SZ16, Theorem 5.1 | — | not used in its general physical form. Comparison is made directly for corrector factors (§6.3). |
| SZ16, Lemma 5.2 | [`BdryGraphFlux.Stmt`](../BoundaryLayers/Statements/Bdry/Comparison.lean) | Exact graph flux identity for a total divergence-free field with zero planar normal component, using the depth integral. No error term. |
| SZ16, Lemma 5.3 | — | not used. The near part is tested against a localized adjoint (§6.3). |
| SZ16, Lemma 5.4 | — | not used. The far part of the curved conormal is estimated by duality (§6.3). |
| SZ16, Lemma 5.5 | [`BdryFarCommute.Stmt`](../BoundaryLayers/Statements/Bdry/Comparison.lean)<br>[`BdryFarLayerBound.Stmt`](../BoundaryLayers/Statements/Bdry/Far.lean) | The corresponding far-layer commutator and depth integral bound for smooth adjoint tests. No Neumann function difference. |
| SZ16, Theorem 5.6 | [`BdryCompareNeumann.Stmt`](../BoundaryLayers/Statements/Bdry/Comparison.lean) | Only tangential derivatives on the boundary at projected plane points. Error $`C(\sqrt{\varepsilon}\log(2+1/\varepsilon)+\min(1,r^2/\varepsilon))`$. |
| SZ16, Theorem 6.1 | [`DataNeumannTwoPoint.Stmt`](../BoundaryLayers/Statements/Data/Formula.lean) | Both normals must be good. Loss of any positive power at the smaller certificate replaces the printed bound with the larger certificate. Uses an rms slow norm. |
| SZ16, Lemma 6.2 | [`LiftPowerEstimate.Stmt`](../BoundaryLayers/Statements/Lift/Weight.lean) | Smooth matched flux and finite projected energy, with $`-1\lt\beta\lt1`$. No Diophantine constant in the estimate. |
| SZ16, Proposition 7.1 | [`DioInverseMoment.Stmt`](../BoundaryLayers/Statements/Dio/Normals.lean) | Global inverse moment in the same subcritical range. The local ball-average estimate is unnecessary. |
| SZ16, Lemma 7.2 | — | not used; Lipschitz scale and balls for the rate, chart mollification for regularity. |
| SZ16, Proposition 7.3 | — | not used. Ball sizes bounded by the Lipschitz scale (§6.4). |
| SZ16, Proposition 7.4 | [`DioSizeMoments.Stmt`](../BoundaryLayers/Statements/Dio/Moments.lean) | Ball sizes with a stipulated size tail. Same subcritical moment powers plus logarithmic endpoint. |
| SZ16, Theorem 7.5 | [`DataSZ16Sobolev.Stmt`](../BoundaryLayers/Statements/Data/Regularity.lean)<br>[`DataQuantitativeSobolev.Stmt`](../BoundaryLayers/Statements/Data/Regularity.lean) | Subcritical estimate with domain dependence. Also all finite Sobolev exponents with an exponent-dependent coefficient order. |
| SZ16, Lemma 8.1 | — | not used. Adjoint testing and squared size weights replace the potential sum. |
| SZ16, Theorem 9.1 | [`SZ16.Theorem91.Stmt`](../BoundaryLayers/Statements/Main/SZ16.lean) | Smooth compatible source and conormal data, normalized leading and layer solutions. Constants fixed before the input, explicit third-order cell source and an existential conormal datum with the printed norm bound. The proof uses the corrected Neumann prefactor. |
| SZ17, Theorem 1.1 | [`SZ17.Theorem11.Stmt`](../BoundaryLayers/Statements/Main/SZ17.lean)<br>[`SZ17.HolderDirichlet.Stmt`](../BoundaryLayers/Statements/Main/SZ17.lean) | Same rms slow norm and finite Sobolev exponents. Domain dependence included and a common Hölder representative proved. Uses the corrected Dirichlet formula in the row for Theorem 2.5. |
| SZ17, Theorem 1.2 | [`SZ17.Theorem12.Stmt`](../BoundaryLayers/Statements/Main/SZ17.lean)<br>[`SZ17.HolderNeumann.Stmt`](../BoundaryLayers/Statements/Main/SZ17.lean) | Same rms estimate with domain dependence. Zero zeroth-order conormal load and common Hölder representative. Uses the corrected Neumann formula in the row for Theorem 3.3. |
| SZ17, Theorem 2.1 | — | not used. Smooth projected layers and localized duality replace general bounded-data solvability and the Poisson kernel. |
| SZ17, Lemma 2.3 | [`LiftForcedSolve.Stmt`](../BoundaryLayers/Statements/Lift/Solve.lean)<br>[`LiftHomogeneousEnergy.Stmt`](../BoundaryLayers/Statements/Lift/Solve.lean)<br>[`LiftDecay.Stmt`](../BoundaryLayers/Statements/Lift/Decay.lean)<br>[`LiftTailEnergy.Stmt`](../BoundaryLayers/Statements/Lift/Decay.lean) | Smooth lifted Dirichlet solvability with uniform projected energy and good-normal tail. Finite coefficient and input jet orders. |
| SZ17, Theorem 2.5 | [`DataDirichletTwoPoint.Stmt`](../BoundaryLayers/Statements/Data/Formula.lean)<br>[`DataExists.Stmt`](../BoundaryLayers/Statements/Data/Formula.lean) | The formula uses the primal normal inverse on the left of the transposed adjoint flux, correcting (2.13). The formula holds even at bad normals. The comparison estimate uses good normals. |
| SZ17, Theorem 2.6 | [`DataDirichletTwoPoint.Stmt`](../BoundaryLayers/Statements/Data/Formula.lean) | Same rms slow norm and arbitrarily small power loss, at both certificates in place of the larger one. Constants include the domain. |
| SZ17, Lemma 2.7 | [`LiftDirichletGradient.Stmt`](../BoundaryLayers/Statements/Lift/Physical.lean)<br>[`LiftDecay.Stmt`](../BoundaryLayers/Statements/Lift/Decay.lean) | First projected derivatives with inverse-depth bound and higher jets at good normals. Uses higher datum order and supplies energy bounds as hypotheses for decay. |
| SZ17, Lemma 2.8 | [`LiftDirichletValue.Stmt`](../BoundaryLayers/Statements/Lift/Physical.lean)<br>[`LiftDecay.Stmt`](../BoundaryLayers/Statements/Lift/Decay.lean) | Value bound at all normals. Phase derivative bounds with small certificate loss at good normals, given energy and inverse-depth bounds. |
| SZ17, Lemma 2.9 | [`LiftPowerEstimate.Stmt`](../BoundaryLayers/Statements/Lift/Weight.lean) | Scalar source incorporated via its depth primitive. Smooth finite-energy matched flux and the larger power-weight range. |
| SZ17, Lemma 3.1 | [`LiftDecay.Stmt`](../BoundaryLayers/Statements/Lift/Decay.lean)<br>[`LiftNeumannLayers.Stmt`](../BoundaryLayers/Statements/Lift/Solve.lean)<br>[`LiftHomogeneousEnergy.Stmt`](../BoundaryLayers/Statements/Lift/Solve.lean) | Smooth normalized adjoint cell layers at good normals, with uniform energy and decay given energy and inverse-depth bounds. |
| SZ17, Theorem 3.3 | [`DataNeumannTwoPoint.Stmt`](../BoundaryLayers/Statements/Data/Formula.lean)<br>[`DataExists.Stmt`](../BoundaryLayers/Statements/Data/Formula.lean) | The differentiated adjoint layer average is retained. The prefactor in (3.6) is corrected to $`(\sum_i n_i H_{ji})(H_{nn})^{-1}`$ with $`H`$ the effective tensor. Formula at good normals. |
| SZ17, Theorem 3.4 | [`DataNeumannTwoPoint.Stmt`](../BoundaryLayers/Statements/Data/Formula.lean) | Small power loss at both certificates rather than the larger one. Domain dependence included. |
| SZ17, Lemma 3.5 | [`LiftNeumannGradient.Stmt`](../BoundaryLayers/Statements/Lift/Physical.lean)<br>[`LiftDecay.Stmt`](../BoundaryLayers/Statements/Lift/Decay.lean) | Inverse-depth projected gradient and higher derivative estimates. Finite jets specified, decay assumes an energy bound. |
| SZ17, Lemma 3.6 | [`LiftDecay.Stmt`](../BoundaryLayers/Statements/Lift/Decay.lean) | Small certificate loss for the phase derivatives of the tail-subtracted lift, with additional arbitrary depth decay. |
| SZ17, Lemma 3.7 | [`LiftPowerEstimate.Stmt`](../BoundaryLayers/Statements/Lift/Weight.lean) | Smooth finite-energy matched Neumann flux; $`-1\lt\beta\lt1`$ instead of the negative-power range. |
| SZ17, Lemma 3.8 | — | not used. Extend the excess mean-free conormal by a Fourier flux and estimate its weighted norm and trace (§7.5). |


## By section of the proof

The 273 background statements for the three papers occur once in this table. Shared ingredients are listed under one subsection. Main theorems are listed above, and the statements for the note and for the expansion below. Section numbers follow [the proof](proof.md).

| Section | Lean statement | Role |
|---|---|---|
| §1.1 | [`UnitBallDomain.Stmt`](../BoundaryLayers/Statements/Found/Class.lean) | Unit ball as reference domain for flat estimates. |
| §1.1 | [`DomainClassBasic.Stmt`](../BoundaryLayers/Statements/Found/Class.lean) | Open convex family, supporting normals and dilation. |
| §1.1 | [`DomainClassCharts.Stmt`](../BoundaryLayers/Statements/Found/Class.lean) | Common chart radius and bounds at all orders. |
| §1.1 | [`DomainCapVolume.Stmt`](../BoundaryLayers/Statements/Found/Class.lean) | Positive volume at ball scale, with all radii on the flat models. |
| §1.1 | [`GraphSurfaceArea.Stmt`](../BoundaryLayers/Statements/Found/Surface.lean) | Exact normalized Hausdorff graph Jacobian. |
| §1.1 | [`DomainSurfaceBall.Stmt`](../BoundaryLayers/Statements/Found/Surface.lean) | Uniform surface-ball upper bound. |
| §1.1 | [`DomainCollar.Stmt`](../BoundaryLayers/Statements/Found/Surface.lean) | Inward collar and measure-valued change of variables. |
| §1.1 | [`FixedCollarVolume.Stmt`](../BoundaryLayers/Statements/Found/Surface.lean) | Strip volume on the reference domain. |
| §1.1 | [`DomainDivergence.Stmt`](../BoundaryLayers/Statements/Found/Integration.lean) | Classical divergence with the outward normal. |
| §1.1 | [`DomainGreen.Stmt`](../BoundaryLayers/Statements/Found/Integration.lean) | First Green identity and integrable pairings. |
| §1.1 | [`SurfaceGreen.Stmt`](../BoundaryLayers/Statements/Found/Integration.lean) | Intrinsic integration by parts for tangential fields. |
| §1.1 | [`TangentialGreen.Stmt`](../BoundaryLayers/Statements/Found/Integration.lean) | Skew integration by parts for the specified T fields. |
| §1.1 | [`ConvexMeanPoincare.Stmt`](../BoundaryLayers/Statements/Found/Poincare.lean) | Diameter-scaled mean oscillation. |
| §1.1 | [`CapZeroPoincare.Stmt`](../BoundaryLayers/Statements/Found/Poincare.lean) | Zero extension through the true face only. |
| §1.1 | [`DomainHardy.Stmt`](../BoundaryLayers/Statements/Found/Poincare.lean) | Reference-domain boundary-distance Hardy. |
| §1.1 | [`DomainTrace.Stmt`](../BoundaryLayers/Statements/Found/Trace.lean) | Multiplicative global L² trace. |
| §1.1 | [`CapTrace.Stmt`](../BoundaryLayers/Statements/Found/Trace.lean) | Radius-scaled trace on a smaller cap. |
| §1.1 | [`SmoothH1Extend.Stmt`](../BoundaryLayers/Statements/Found/Trace.lean) | Weak H¹ extension for the smooth inputs of the expansion. |
| §1.1 | [`SignedCollarCoordinates.Stmt`](../BoundaryLayers/Statements/Found/Shared.lean) | Signed collar coordinates, normals and reflection. |
| §1.2 | [`SmoothEnergyMembership.Stmt`](../BoundaryLayers/Statements/Found/Density.lean) | Approximation of smooth finite-H¹ gradients. |
| §1.2 | [`SmoothLocalEnergy.Stmt`](../BoundaryLayers/Statements/Found/Density.lean) | Local weak gradients and zero-trace extension. |
| §1.2 | [`EnergyGradientLinear.Stmt`](../BoundaryLayers/Statements/Found/EnergyCore.lean) | Linear closure under energy-gradient operations. |
| §1.2 | [`EnergySolve.Stmt`](../BoundaryLayers/Statements/Found/EnergyCore.lean) | Coercive variational existence, uniqueness and norm bound. |
| §1.2 | [`EnergyReconstruct.Stmt`](../BoundaryLayers/Statements/Found/EnergyCore.lean) | Recover locally H¹ energy representatives. |
| §1.2 | [`SmoothEnergySolution.Stmt`](../BoundaryLayers/Statements/Found/Solvability.lean) | Classical solution from a variational gradient. |
| §1.2 | [`BoundedSmoothSolve.Stmt`](../BoundaryLayers/Statements/Found/Solvability.lean) | Bounded-domain smooth data and mean normalization. |
| §1.3 | [`FlatWeakTestDensity.Stmt`](../BoundaryLayers/Statements/Found/FlatRegularity.lean) | Admissible flat weak tests by mollification. |
| §1.3 | [`FlatTangentialDerivative.Stmt`](../BoundaryLayers/Statements/Found/FlatRegularity.lean) | Tangential quotient estimate and preserved zero trace. |
| §1.3 | [`FlatNormalRecovery.Stmt`](../BoundaryLayers/Statements/Found/FlatRegularity.lean) | Second normal derivative from the coercive block. |
| §1.3 | [`FlatTangentialEquation.Stmt`](../BoundaryLayers/Statements/Found/FlatRegularity.lean) | Differentiated equation with flux commutator. |
| §1.3 | [`FlatHigherJet.Stmt`](../BoundaryLayers/Statements/Found/FlatRegularity.lean) | Weak higher-order derivatives on nested patches. |
| §1.3 | [`FlatJetExtend.Stmt`](../BoundaryLayers/Statements/Found/Sobolev.lean) | Finite-order weak reflection extension. |
| §1.3 | [`SupportedJetEmbed.Stmt`](../BoundaryLayers/Statements/Found/Sobolev.lean) | Integer Sobolev embedding for supported jets. |
| §1.3 | [`FlatSmoothExtend.Stmt`](../BoundaryLayers/Statements/Found/Sobolev.lean) | Compatible smooth extension of all orders. |
| §1.3 | [`WeakPatchSmooth.Stmt`](../BoundaryLayers/Statements/Found/WeakRegularity.lean) | Smooth local representative and classical boundary equation. |
| §1.3 | [`PatchCaccioppoli.Stmt`](../BoundaryLayers/Statements/Found/Estimates.lean) | Localized energy estimate with matched sources. |
| §1.3 | [`LocalSmoothEstimate.Stmt`](../BoundaryLayers/Statements/Found/Estimates.lean) | Pointwise bounds with scaled inhomogeneous data. |
| §1.3 | [`LocalSmoothH2.Stmt`](../BoundaryLayers/Statements/Found/Estimates.lean) | Local scaled H² from a finite gradient. |
| §1.3 | [`GlobalSmoothH2.Stmt`](../BoundaryLayers/Statements/Found/Estimates.lean) | Bounded-overlap global H² estimate. |
| §1.3 | [`FlatWeakCaccioppoli.Stmt`](../BoundaryLayers/Statements/Found/Shared.lean) | Weak Caccioppoli estimate on nested flat caps. |
| §1.3 | [`GraphPatchTransport.Stmt`](../BoundaryLayers/Statements/Found/Shared.lean) | Weak derivative transport through graph charts. |
| §2.1 | [`TorusSmoothData.Stmt`](../BoundaryLayers/Statements/Cell/Torus.lean) | Differentiate periodic lifts and obtain finite jet bounds. |
| §2.1 | [`TorusAverageDeriv.Stmt`](../BoundaryLayers/Statements/Cell/Torus.lean) | The average of a coordinate derivative vanishes. |
| §2.1 | [`TorusInnerIBP.Stmt`](../BoundaryLayers/Statements/Cell/Torus.lean) | Periodic integration by parts in the real system pairing. |
| §2.1 | [`TorusPoincare.Stmt`](../BoundaryLayers/Statements/Cell/Fourier.lean) | The normalized periodic energy estimate uses Poincaré. |
| §2.1 | [`TorusGalerkinSpace.Stmt`](../BoundaryLayers/Statements/Cell/Galerkin.lean) | Normalized finite-dimensional trial spaces. |
| §2.1 | [`TorusGalerkinExists.Stmt`](../BoundaryLayers/Statements/Cell/Galerkin.lean) | Apply nonsymmetric Lax–Milgram at finite cutoff. |
| §2.1 | [`TorusVariationalBounds.Stmt`](../BoundaryLayers/Statements/Cell/Trial.lean) | Uniform derivative energy bounds on invariant test spaces. |
| §2.1 | [`TorusSmoothCompact.Stmt`](../BoundaryLayers/Statements/Cell/Galerkin.lean) | Extract one subsequence converging in every smooth jet. |
| §2.1 | [`TorusGalerkinLimit.Stmt`](../BoundaryLayers/Statements/Cell/Galerkin.lean) | Identify the classical equation by testing Fourier modes. |
| §2.1 | [`TorusPeriodicSolve.Stmt`](../BoundaryLayers/Statements/Cell/Solve.lean) | Solve the smooth normalized periodic elliptic equation. |
| §2.1 | [`TorusPeriodicEnergy.Stmt`](../BoundaryLayers/Statements/Cell/Solve.lean) | Estimate the gradient of a smooth normalized cell solution. |
| §2.1 | [`TorusPeriodicUnique.Stmt`](../BoundaryLayers/Statements/Cell/Solve.lean) | The mean-zero condition gives uniqueness. |
| §2.1 | [`TorusPeriodicBounds.Stmt`](../BoundaryLayers/Statements/Cell/Solve.lean) | Quantitative smooth elliptic bounds at the fixed scale. |
| §2.1 | [`CellAffineReduction.Stmt`](../BoundaryLayers/Statements/Cell/Correctors.lean) | Rewrite the affine cell equation as divergence forcing. |
| §2.1 | [`CellCorrectors.Stmt`](../BoundaryLayers/Statements/Cell/Correctors.lean) | Solve the primal and adjoint normalized first cells. |
| §2.1 | [`CellAdjointEffective.Stmt`](../BoundaryLayers/Statements/Cell/Correctors.lean) | Effective fluxes commute with the full transpose. |
| §2.1 | [`CellHomogenizedEnergy.Stmt`](../BoundaryLayers/Statements/Cell/Correctors.lean) | Preserve the lower ellipticity constant. |
| §2.1 | [`CellHasCells.Stmt`](../BoundaryLayers/Statements/Cell/Correctors.lean) | Existence of primal and adjoint cells and their joint effective tensor. |
| §2.1 | [`CellFluxDefect.Stmt`](../BoundaryLayers/Statements/Cell/Potentials.lean) | The first flux defect is normalized and solenoidal. |
| §2.1 | [`CellFluxDefectBounds.Stmt`](../BoundaryLayers/Statements/Cell/Potentials.lean) | Control the defect using only finitely many norms of A. |
| §2.1 | [`CellRescale.Stmt`](../BoundaryLayers/Statements/Cell/Rescale.lean) | Chain rule for positive rescaling and arbitrary phase. |
| §2.1 | [`CollarCutoff.Stmt`](../BoundaryLayers/Statements/Found/Surface.lean) | Smooth cutoff at positive distance from the true face. |
| §2.1 | [`DomainStripL2.Stmt`](../BoundaryLayers/Statements/Found/Trace.lean) | Uniform square-root strip width gain. |
| §2.1 | [`LocalizedVolumeLoad.Stmt`](../BoundaryLayers/Statements/Found/Loads.lean) | Energy bound for cap-supported scalar data and a flux. |
| §2.1 | [`LipCutoffRate.Stmt`](../BoundaryLayers/Statements/Lip/Rate.lean) | Common weak load, cutoff correction and flux remainder. Uniform at order 2d+6. |
| §2.1 | [`LipLocalizedRate.Stmt`](../BoundaryLayers/Statements/Lip/Rate.lean) | Cap-supported volume load and normalized local value error. Uniform at order 2d+6. Cutoff vanishes on the inner strip. |
| §2.1 | [`LipCoefficientRescale.Stmt`](../BoundaryLayers/Statements/Lip/UniformInputs.lean) | Extend the coefficient jets from the cell and rescale. |
| §2.2 | [`CellAdjointCoefficients.Stmt`](../BoundaryLayers/Statements/Cell/Correctors.lean) | The adjoint keeps the coefficient and ellipticity bounds. |
| §2.2 | [`CellRescaledDivPairing.Stmt`](../BoundaryLayers/Statements/Cell/Rescale.lean) | Integrate the rescaled divergence against compact tests. |
| §2.2 | [`CompactTestDensity.Stmt`](../BoundaryLayers/Statements/Found/Density.lean) | Interior smooth density with optional exact cancellation. |
| §2.2 | [`EnergyTestVolume.Stmt`](../BoundaryLayers/Statements/Found/Loads.lean) | Extend compact tests to reconstructed energy representatives. |
| §2.2 | [`LipDilation.Stmt`](../BoundaryLayers/Statements/Lip/Comparison.lean) | Dilation, gradient change and volume norm factor. |
| §2.2 | [`LipOneStep.Stmt`](../BoundaryLayers/Statements/Lip/Comparison.lean) | Quarter-cap comparison with a constant volume source. Uniform at order 2d+6. |
| §2.3 | [`LipAffineNorm.Stmt`](../BoundaryLayers/Statements/Lip/Iteration.lean) | Quantitative nondegeneracy of affine values on a cap. |
| §2.3 | [`LipLeastSquares.Stmt`](../BoundaryLayers/Statements/Lip/Iteration.lean) | Constrained affine fit in cap L2. |
| §2.3 | [`LipExcessStep.Stmt`](../BoundaryLayers/Statements/Lip/Iteration.lean) | Excess contraction and slope increment. Uniform at order 2d+6. |
| §2.3 | [`LipFiniteIteration.Stmt`](../BoundaryLayers/Statements/Lip/Iteration.lean) | Finite coupled real recurrence for excess and slope. |
| §2.3 | [`LipCenteredOscillation.Stmt`](../BoundaryLayers/Statements/Lip/Iteration.lean) | Value oscillation down to the microscopic scale. Uniform at order 2d+6. |
| §2.3 | [`LipPatchLipschitz.Stmt`](../BoundaryLayers/Statements/Lip/Iteration.lean) | All-scale value and energy estimates with constant source. |
| §3.1 | [`LipDirichletOffSource.Stmt`](../BoundaryLayers/Statements/Lip/Dual.lean) | Dirichlet adjoint values and gradients on separated targets. Uniform at order 2d+6. |
| §3.2 | [`LipDirichletBoundary.Stmt`](../BoundaryLayers/Statements/Lip/Boundary.lean) | Weighted maximum principle and gradient bound. |
| §3.3 | [`CapFluxRepresentation.Stmt`](../BoundaryLayers/Statements/Found/Loads.lean) | Represent a mean-zero L² load supported a.e. in the cap by a cap flux. |
| §3.3 | [`LipOffRepresentative.Stmt`](../BoundaryLayers/Statements/Lip/Dual.lean) | Smooth representative with the correct exterior equation. |
| §3.3 | [`LipDipoleGradient.Stmt`](../BoundaryLayers/Statements/Lip/Dual.lean) | Weak flux source including face support and interior targets. Uniform at order 2d+6. |
| §3.3 | [`LipDecayToConstant.Stmt`](../BoundaryLayers/Statements/Lip/Dual.lean) | One additive constant from integrated gradient decay. |
| §3.3 | [`LipDipoleValue.Stmt`](../BoundaryLayers/Statements/Lip/Dual.lean) | Separated dipole values and gradients with one normalization. Uniform at order 2d+6. |
| §3.3 | [`LipScalarOffGradient.Stmt`](../BoundaryLayers/Statements/Lip/Dual.lean) | Compensated scalar source on the fixed domain. |
| §3.3 | [`LipNeumannBoundary.Stmt`](../BoundaryLayers/Statements/Lip/Boundary.lean) | Tangential and raw conormal bounds for smooth data. |
| §3.3 | [`LipMicroscopicTraces.Stmt`](../BoundaryLayers/Statements/Lip/Boundary.lean) | Scaled trace estimates for the approximating smooth adjoints. |
| §3.3 | [`LipMicroscopicAdjoint.Stmt`](../BoundaryLayers/Statements/Lip/Boundary.lean) | L2 cap source, boundary traces, tails and Green pairing. Tangential and exterior trace identities. |
| §3.3 | [`LipSmoothDipole.Stmt`](../BoundaryLayers/Statements/Lip/Bridge.lean) | Smooth normalized dipole with either sign and one far-field constant. |
| §3.3 | [`LipScalarDecayToAnchor.Stmt`](../BoundaryLayers/Statements/Lip/Bridge.lean) | Common additive normalization for the scalar adjoint gradient bound. |
| §4.1 | [`BdryCorrectorExists.Stmt`](../BoundaryLayers/Statements/Bdry/Correctors.lean) | Smooth affine boundary problems. |
| §4.1 | [`BdryDirichletRemainder.Stmt`](../BoundaryLayers/Statements/Bdry/Correctors.lean) | Dirichlet value and two gradient bounds. |
| §4.1 | [`CellCorrectorBounds.Stmt`](../BoundaryLayers/Statements/Cell/Correctors.lean) | Bound the first-corrector jets from finitely many coefficient jets. |
| §4.2 | [`BdryConormalCap.Stmt`](../BoundaryLayers/Statements/Bdry/Correctors.lean) | Transfer the cap gradient average to a pointwise gradient bound. |
| §4.2 | [`BdryNeumannRemainder.Stmt`](../BoundaryLayers/Statements/Bdry/Correctors.lean) | Normalized Neumann value and gradient bounds. |
| §4.2 | [`TorusPoisson.Stmt`](../BoundaryLayers/Statements/Cell/Potentials.lean) | Invert the positive-sign Laplacian at zero mean. |
| §4.2 | [`TorusSkewPotential.Stmt`](../BoundaryLayers/Statements/Cell/Potentials.lean) | Build a periodic skew potential of a solenoidal row. |
| §4.2 | [`CellFluxPotential.Stmt`](../BoundaryLayers/Statements/Cell/Potentials.lean) | Supply first-order flux potentials for A and its adjoint. |
| §4.2 | [`CellTangentialFlux.Stmt`](../BoundaryLayers/Statements/Cell/Rescale.lean) | Turn the normal flux contraction into a tangential derivative. |
| §5.1 | [`BdryWholeH1Approx.Stmt`](../BoundaryLayers/Statements/Bdry/Expansion.lean) | Whole-space H¹ approximation after extension. |
| §5.1 | [`BdrySmoothGradient.Stmt`](../BoundaryLayers/Statements/Bdry/Expansion.lean) | Mollified weak extensions and scaled L² estimates. |
| §5.1 | [`BdryDirichletFluxTest.Stmt`](../BoundaryLayers/Statements/Bdry/Expansion.lean) | Hardy and skew bound for a column. |
| §5.1 | [`BdryExpansionEquation.Stmt`](../BoundaryLayers/Statements/Bdry/Expansion.lean) | Exact strong and weak residuals. |
| §5.2 | [`BdryKernelBounds.Stmt`](../BoundaryLayers/Statements/Bdry/Potential.lean) | Explicit differentiated Laplace kernel bounds. |
| §5.2 | [`BdryKernelDivergence.Stmt`](../BoundaryLayers/Statements/Bdry/Potential.lean) | Unit distributional divergence. |
| §5.2 | [`BdrySkewIdentity.Stmt`](../BoundaryLayers/Statements/Bdry/Potential.lean) | Weak divergence of the skew potential. |
| §5.2 | [`BdryDepthPotential.Stmt`](../BoundaryLayers/Statements/Bdry/Potential.lean) | Weighted volume convolution. |
| §5.2 | [`BdryPotentialBound.Stmt`](../BoundaryLayers/Statements/Bdry/Potential.lean) | Uniform bound for the Neumann potential. |
| §5.2 | [`BdryNeumannFluxTest.Stmt`](../BoundaryLayers/Statements/Bdry/Expansion.lean) | Whole-space skew pairing estimate. |
| §5.2 | [`BdryExpansionEnergy.Stmt`](../BoundaryLayers/Statements/Bdry/Expansion.lean) | Gradient estimate in the two boundary conditions. |
| §5.2 | [`LocalCollarVolume.Stmt`](../BoundaryLayers/Statements/Found/Surface.lean) | Strip volume in a ball below the common collar width. |
| §5.3 | [`BdryResidualBounds.Stmt`](../BoundaryLayers/Statements/Bdry/Expansion.lean) | Bounds for differentiated residual and conormal lifting. |
| §5.3 | [`BdryExpansionTrace.Stmt`](../BoundaryLayers/Statements/Bdry/Expansion.lean) | Microscopic H² and full gradient trace. |
| §5.3 | [`BdryTangentialTrace.Stmt`](../BoundaryLayers/Statements/Bdry/Duality.lean) | Tangential form of the gradient trace. |
| §6.1 | [`BdryDirichletDuality.Stmt`](../BoundaryLayers/Statements/Bdry/Duality.lean) | Exact smooth adjoint pairing. |
| §6.1 | [`BdryDirichletDualityError.Stmt`](../BoundaryLayers/Statements/Bdry/Duality.lean) | Reduction to the adjoint conormal factor. |
| §6.1 | [`RateClassicalDirichlet.Stmt`](../BoundaryLayers/Statements/Rate/Problems.lean) | Smooth Dirichlet solution. |
| §6.2 | [`BdryNeumannDuality.Stmt`](../BoundaryLayers/Statements/Bdry/Duality.lean) | Exact identity with the surface-centered trace. |
| §6.2 | [`BdryNeumannDualityError.Stmt`](../BoundaryLayers/Statements/Bdry/Duality.lean) | Derivative and zeroth-order pairing errors. |
| §6.2 | [`MainWeakGradientBridge.Stmt`](../BoundaryLayers/Statements/Found/Density.lean) | Compatibility with the shared main weak gradient. |
| §6.2 | [`LipFixedL2Rate.Stmt`](../BoundaryLayers/Statements/Lip/Rate.lean) | Arbitrary L2 volume source, traces and centered trace error. Effective trace has a surface H1 bound. |
| §6.2 | [`LipNeumannTraceTest.Stmt`](../BoundaryLayers/Statements/Lip/TraceTest.lean) | Signed bulk-to-surface identity for a raw conormal datum and an adjoint trace. |
| §6.2 | [`RateClassicalNeumann.Stmt`](../BoundaryLayers/Statements/Rate/Problems.lean) | Compatible normalized smooth solution. |
| §6.2 | [`RateWeakLimitPairing.Stmt`](../BoundaryLayers/Statements/Rate/Convergence.lean) | Centered-force Green identity. |
| §6.2 | [`RateCenteredLoads.Stmt`](../BoundaryLayers/Statements/Rate/Problems.lean) | Integrability, compatibility, and size after centering. |
| §6.2 | [`RateAverageZeroOrder.Stmt`](../BoundaryLayers/Statements/Rate/BoundaryAverage.lean) | Surface-centered zeroth-order pairing. |
| §6.3 | [`BdryGraphFlux.Stmt`](../BoundaryLayers/Statements/Bdry/Comparison.lean) | Exact flux pulled back to the inward graph. |
| §6.3 | [`BdryFlatDirichletFactor.Stmt`](../BoundaryLayers/Statements/Bdry/Comparison.lean) | Planar conormal in the normal-slope matrix order. |
| §6.3 | [`BdryFlatNeumannFactor.Stmt`](../BoundaryLayers/Statements/Bdry/Comparison.lean) | Planar derivative in the lifted trace order. |
| §6.3 | [`BdryFarCommute.Stmt`](../BoundaryLayers/Statements/Bdry/Comparison.lean) | Exact two-volume-term commutator. |
| §6.3 | [`BdryPlaneDepthMass.Stmt`](../BoundaryLayers/Statements/Bdry/Comparison.lean) | Half-ball integral of the gradient depth majorant. |
| §6.3 | [`BdryFarLayerBound.Stmt`](../BoundaryLayers/Statements/Bdry/Far.lean) | Far commutator estimated by a single half-ball mean. |
| §6.3 | [`BdryCompareDirichlet.Stmt`](../BoundaryLayers/Statements/Bdry/Comparison.lean) | Dirichlet conormal factor difference to the plane. |
| §6.3 | [`BdryNeumannInteriorComparison.Stmt`](../BoundaryLayers/Statements/Bdry/Comparison.lean) | Inverse-depth estimate on the microscopic cap. |
| §6.3 | [`BdryCompareNeumann.Stmt`](../BoundaryLayers/Statements/Bdry/Comparison.lean) | Tangential derivative difference to the plane. |
| §6.3 | [`DioGraphGeometry.Stmt`](../BoundaryLayers/Statements/Dio/Graph.lean) | Graph coverage, quadratic displacement and Jacobian. |
| §6.3 | [`InwardHalfSpace.Stmt`](../BoundaryLayers/Statements/Found/Class.lean) | Strict inclusion on the interior and closure inclusion on the closed side. |
| §6.4 | [`TorusFourierInversion.Stmt`](../BoundaryLayers/Statements/Cell/Fourier.lean) | Recover a smooth periodic function pointwise. |
| §6.4 | [`TorusPlaneAveraging.Stmt`](../BoundaryLayers/Statements/Cell/Rescale.lean) | Average a periodic factor on a cutoff tangent plane. |
| §6.4 | [`DioKappaFacts.Stmt`](../BoundaryLayers/Statements/Dio/Normals.lean) | Borel best exponent-two certificate and equivalence with the main definition. |
| §6.4 | [`DioTailFromCaps.Stmt`](../BoundaryLayers/Statements/Dio/Normals.lean) | Lattice cap sum with the surface-dimensional exponent. |
| §6.4 | [`DioSurfaceBallLower.Stmt`](../BoundaryLayers/Statements/Dio/Normals.lean) | Lower surface density including at large radii. |
| §6.4 | [`DioBoundaryTail.Stmt`](../BoundaryLayers/Statements/Dio/Normals.lean) | Inverse cap bound from uniform support and almost-everywhere goodness. |
| §6.4 | [`DioSphereTail.Stmt`](../BoundaryLayers/Statements/Dio/Normals.lean) | Round-domain instance with the sphere Hausdorff measure. |
| §6.4 | [`DioGoodSample.Stmt`](../BoundaryLayers/Statements/Dio/Normals.lean) | A good agreement point at every small radius. |
| §6.4 | [`DioScaleFacts.Stmt`](../BoundaryLayers/Statements/Dio/Cover.lean) | Positive Lipschitz infimum scale and approximate minimizer. |
| §6.4 | [`DioBallSelect.Stmt`](../BoundaryLayers/Statements/Dio/Cover.lean) | Disjoint small balls with finite centres and fourfold cover. |
| §6.4 | [`DioBallOverlap.Stmt`](../BoundaryLayers/Statements/Dio/Cover.lean) | Comparability and bounded overlap of footprint balls. |
| §6.4 | [`DioBoundaryCover.Stmt`](../BoundaryLayers/Statements/Dio/Cover.lean) | Ball cover, good tangent points and weighted size tail. |
| §6.4 | [`DioPartition.Stmt`](../BoundaryLayers/Statements/Dio/Partition.lean) | Smooth normalized cutoffs with scaled derivatives. |
| §6.4 | [`DioSizeMoments.Stmt`](../BoundaryLayers/Statements/Dio/Moments.lean) | Power moments and the logarithmic endpoint. |
| §6.4 | [`DioCollarVolume.Stmt`](../BoundaryLayers/Statements/Dio/Moments.lean) | Volume of the padded region. |
| §6.4 | [`DioSquaredWeight.Stmt`](../BoundaryLayers/Statements/Dio/Moments.lean) | Squared capped weight with the loss in the exponent. |
| §6.4 | [`DioGraphIntegralError.Stmt`](../BoundaryLayers/Statements/Dio/Graph.lean) | Keep the slow weight on the graph in the surface comparison. |
| §6.4 | [`DioPulledWeight.Stmt`](../BoundaryLayers/Statements/Dio/Graph.lean) | Scaled smooth pullback of cutoff times adjoint test. |
| §6.4 | [`DioOscillation.Stmt`](../BoundaryLayers/Statements/Dio/Oscillation.lean) | Fourier averaging with an L1 derivative norm. |
| §6.4 | [`DioPlaneAverage.Stmt`](../BoundaryLayers/Statements/Dio/Oscillation.lean) | Averaging on a weight support of radius R times the scale. |
| §6.4 | [`DioRateCover.Stmt`](../BoundaryLayers/Statements/Dio/RateCover.lean) | Complete ball cover and rate data for the duality step. |
| §6.4 | [`CollarRayTrace.Stmt`](../BoundaryLayers/Statements/Found/Trace.lean) | Integrated maximal value on short normal rays. |
| §6.4 | [`LipWeakNeumannLog.Stmt`](../BoundaryLayers/Statements/Lip/Boundary.lean) | Logarithmic value bound for weak homogenized data. |
| §6.4 | [`RateDatumFinite.Stmt`](../BoundaryLayers/Statements/Rate/Problems.lean) | Finite slow and fast jets. |
| §6.4 | [`RateCoefficientFinite.Stmt`](../BoundaryLayers/Statements/Rate/Problems.lean) | Fixed-order coefficient envelope. |
| §6.4 | [`RateDirichletSup.Stmt`](../BoundaryLayers/Statements/Rate/Problems.lean) | Microscopic and effective sup bounds. |
| §6.4 | [`RatePatchCompare.Stmt`](../BoundaryLayers/Statements/Rate/PatchErrors.lean) | Curved-to-flat corrector comparison. |
| §6.4 | [`RatePatchFreeze.Stmt`](../BoundaryLayers/Statements/Rate/PatchErrors.lean) | Freeze slow value and move fast phase. |
| §6.4 | [`RatePatchReturn.Stmt`](../BoundaryLayers/Statements/Rate/PatchErrors.lean) | Restore the surface area factor. |
| §6.4 | [`RatePatchMean.Stmt`](../BoundaryLayers/Statements/Rate/PatchErrors.lean) | Replace the mean at the chosen tangent point by the effective datum. |
| §6.4 | [`RatePatchAverage.Stmt`](../BoundaryLayers/Statements/Rate/PatchErrors.lean) | Quantitative torus averaging. |
| §6.4 | [`RatePatchSum.Stmt`](../BoundaryLayers/Statements/Rate/BoundaryAverage.lean) | Weighted Cauchy–Schwarz. |
| §6.4 | [`RatePatchTests.Stmt`](../BoundaryLayers/Statements/Rate/PatchTests.lean) | Scaled adjoint derivatives and squared amplitude bound. |
| §6.4 | [`RateAverageDirichlet.Stmt`](../BoundaryLayers/Statements/Rate/BoundaryAverage.lean) | Dirichlet patch telescope. |
| §6.4 | [`RateAverageNeumann.Stmt`](../BoundaryLayers/Statements/Rate/BoundaryAverage.lean) | Tangential pairing telescope. |
| §6.4 | [`RateCollarError.Stmt`](../BoundaryLayers/Statements/Rate/Convergence.lean) | Logarithmic mass in the collar. |
| §6.4 | [`RateOffCollarDual.Stmt`](../BoundaryLayers/Statements/Rate/Convergence.lean) | L² estimate off the excluded balls. |
| §6.4 | [`RateDirichletL2.Stmt`](../BoundaryLayers/Statements/Rate/Convergence.lean) | Linear datum-size Dirichlet L² rate. |
| §6.4 | [`RateNeumannL2.Stmt`](../BoundaryLayers/Statements/Rate/Convergence.lean) | Linear datum-size Neumann L² rate. |
| §6.4 | [`RateDirichletPower.Stmt`](../BoundaryLayers/Statements/Rate/Convergence.lean) | Powered finite-q Dirichlet estimate. |
| §6.5 | [`CellNormalInverse.Stmt`](../BoundaryLayers/Statements/Cell/Correctors.lean) | Invert the normal system block uniformly. |
| §6.5 | [`DataDirichletPairing.Stmt`](../BoundaryLayers/Statements/Data/Pairing.lean) | Torus mean and primal normal block in Dirichlet duality. |
| §6.5 | [`DataNeumannPairing.Stmt`](../BoundaryLayers/Statements/Data/Pairing.lean) | Neumann normal contraction and the transposed adjoint product. |
| §6.5 | [`DataNeumannAverage.Stmt`](../BoundaryLayers/Statements/Data/Pairing.lean) | Interchange adjoint-column sum and phase average. |
| §6.5 | [`DataFiberIntegrable.Stmt`](../BoundaryLayers/Statements/Data/Formula.lean) | Integrability of the literal phase integrands. |
| §6.5 | [`DataExists.Stmt`](../BoundaryLayers/Statements/Data/Formula.lean) | Existence of effective Dirichlet and Neumann data. |
| §6.5 | [`LiftDirichletTailFormula.Stmt`](../BoundaryLayers/Statements/Lift/Decay.lean) | Conserved adjoint pairing identifies the Dirichlet tail. |
| §6.5 | [`RateSmoothHOneDense.Stmt`](../BoundaryLayers/Statements/Rate/Problems.lean) | Smooth density in weak H¹. |
| §6.5 | [`RateWeakNeumannSolve.Stmt`](../BoundaryLayers/Statements/Rate/Problems.lean) | Effective weak Neumann existence. |
| §6.5 | [`RateWeakNeumannUnique.Stmt`](../BoundaryLayers/Statements/Rate/Problems.lean) | Weak uniqueness by smooth tests. |
| §6.5 | [`RateBoundedDirichlet.Stmt`](../BoundaryLayers/Statements/Rate/Problems.lean) | Bounded transposition and uniqueness. |
| §6.5 | [`RateMeanIdentification.Stmt`](../BoundaryLayers/Statements/Rate/BoundaryAverage.lean) | Raw and effective adjoint matrix pairings. |
| §7.1 | [`TorusCellRepresentative.Stmt`](../BoundaryLayers/Statements/Cell/Torus.lean) | Reduce smooth periodic bounds to the unit cell. |
| §7.1 | [`TorusQuotientMeasure.Stmt`](../BoundaryLayers/Statements/Cell/Torus.lean) | Bridge the shared torus measure to Mathlib Haar measure. |
| §7.1 | [`TorusContinuousDescend.Stmt`](../BoundaryLayers/Statements/Cell/Torus.lean) | Descend continuous periodic complex lifts. |
| §7.1 | [`TorusCharacterCalc.Stmt`](../BoundaryLayers/Statements/Cell/Fourier.lean) | Evaluate the character derivative and norm. |
| §7.1 | [`TorusFourierDerivative.Stmt`](../BoundaryLayers/Statements/Cell/Fourier.lean) | Fourier multiplier in a constant real direction. |
| §7.1 | [`TorusParseval.Stmt`](../BoundaryLayers/Statements/Cell/Fourier.lean) | Parseval with the shared Euclidean cell measure. |
| §7.1 | [`TorusFourierDecay.Stmt`](../BoundaryLayers/Statements/Cell/Fourier.lean) | Polynomially weighted summability from finite jets. |
| §7.1 | [`TorusFourierSynthesis.Stmt`](../BoundaryLayers/Statements/Cell/Fourier.lean) | Synthesize rapidly decreasing Fourier coefficients. |
| §7.1 | [`TorusSobolev.Stmt`](../BoundaryLayers/Statements/Cell/Fourier.lean) | Control smooth phase jets from finitely many L² derivatives. |
| §7.1 | [`CellNeumannLiftDatum.Stmt`](../BoundaryLayers/Statements/Cell/Cylinder.lean) | Identify the exact outward adjoint layer datum. |
| §7.1 | [`LiftEnergySolve.Stmt`](../BoundaryLayers/Statements/Lift/Energy.lean) | Projected Hilbert-space variational solution. |
| §7.1 | [`LiftEnergyPhase.Stmt`](../BoundaryLayers/Statements/Lift/Energy.lean) | Finite coefficient order r for the phase estimates. |
| §7.1 | [`LiftEnergyNormal.Stmt`](../BoundaryLayers/Statements/Lift/Energy.lean) | Finite coefficient order r for the depth estimates. |
| §7.1 | [`LiftEnergySmooth.Stmt`](../BoundaryLayers/Statements/Lift/Energy.lean) | Smooth representative from the weak jets. |
| §7.1 | [`LiftSmoothExtension.Stmt`](../BoundaryLayers/Statements/Lift/Energy.lean) | Extend the smooth closed-cylinder jets across the face. |
| §7.1 | [`LiftProjectedStructure.Stmt`](../BoundaryLayers/Statements/Lift/Recover.lean) | Projected curl and tangential mean and trace conditions. |
| §7.1 | [`LiftGradientRecover.Stmt`](../BoundaryLayers/Statements/Lift/Recover.lean) | Recover the normalized periodic potential. |
| §7.1 | [`LiftEnergyStrong.Stmt`](../BoundaryLayers/Statements/Lift/Recover.lean) | Equivalence between smooth flux and weak energy equations. |
| §7.1 | [`LiftEnergyMembership.Stmt`](../BoundaryLayers/Statements/Lift/Recover.lean) | Vertical cutoff approximation in the energy norm. |
| §7.1 | [`LiftForcedUnique.Stmt`](../BoundaryLayers/Statements/Lift/Recover.lean) | Uniqueness for the smooth matched-load predicate on the closed cylinder. |
| §7.1 | [`LiftForcedSolve.Stmt`](../BoundaryLayers/Statements/Lift/Solve.lean) | Smooth forced solution with coefficient order r and trace order r+1. |
| §7.1 | [`LiftTangentExtension.Stmt`](../BoundaryLayers/Statements/Lift/Solve.lean) | Solenoidal extension of tangent data supported below depth one. |
| §7.1 | [`LiftDirichletLayers.Stmt`](../BoundaryLayers/Statements/Lift/Solve.lean) | Exact adjoint Dirichlet family. |
| §7.1 | [`LiftNeumannLayers.Stmt`](../BoundaryLayers/Statements/Lift/Solve.lean) | Exact adjoint Neumann family. |
| §7.1 | [`LiftHomogeneousEnergy.Stmt`](../BoundaryLayers/Statements/Lift/Solve.lean) | Uniform projected energy with coefficient order r and datum order r+1. |
| §7.2 | [`LiftLeafCalculus.Stmt`](../BoundaryLayers/Statements/Lift/Physical.lean) | Offset pullback, gradients and conormals on the physical plane. |
| §7.2 | [`LiftGradSlab.Stmt`](../BoundaryLayers/Statements/Lift/Physical.lean) | Pointwise and integrated gradient jets from explicit energy order r+d+3. |
| §7.2 | [`LiftDirichletValue.Stmt`](../BoundaryLayers/Statements/Lift/Physical.lean) | Uniform Dirichlet value bound at coefficient order 2d+6. |
| §7.2 | [`LiftDirichletGradient.Stmt`](../BoundaryLayers/Statements/Lift/Physical.lean) | Uniform Dirichlet gradient bound at coefficient order 2d+6 and datum order d+4. |
| §7.2 | [`LiftNeumannGradient.Stmt`](../BoundaryLayers/Statements/Lift/Physical.lean) | Uniform Neumann gradient bound at coefficient order 2d+6 and datum order d+4. |
| §7.3 | [`TorusTangentialNegativeBound.Stmt`](../BoundaryLayers/Statements/Cell/Cylinder.lean) | Control the negative-order phase norm in the tail identity. |
| §7.3 | [`TorusTangentialControl.Stmt`](../BoundaryLayers/Statements/Cell/Cylinder.lean) | Recover the phase derivatives lost to a small divisor. |
| §7.3 | [`LiftDecay.Stmt`](../BoundaryLayers/Statements/Lift/Decay.lean) | Combined gradient and phase decay with finite energy order chosen before m. |
| §7.3 | [`LiftTailEnergy.Stmt`](../BoundaryLayers/Statements/Lift/Decay.lean) | Tail recurrence with order-zero coefficient budget and finite supplied energy. |
| §7.3 | [`LiftNeumannClass.Stmt`](../BoundaryLayers/Statements/Lift/Decay.lean) | Boundedness and full phase energy at a good normal. |
| §7.3 | [`LiftSlabInterpolation.Stmt`](../BoundaryLayers/Statements/Lift/Decay.lean) | Slab interpolation with energy order independent of system size. |
| §7.4 | [`LiftProjectedLeaf.Stmt`](../BoundaryLayers/Statements/Lift/Recover.lean) | Physical recovery at resonant normals for slab estimates. |
| §7.4 | [`LiftPowerEstimate.Stmt`](../BoundaryLayers/Statements/Lift/Weight.lean) | Smooth matched-load weight bound at coefficient order 2d+6. |
| §7.4 | [`LiftEnergyBlock.Stmt`](../BoundaryLayers/Statements/Lift/Weight.lean) | Lower-side dyadic block at coefficient order 2d+6. |
| §7.4 | [`LiftEnergyPower.Stmt`](../BoundaryLayers/Statements/Lift/Weight.lean) | Dyadic weighted operator bound at coefficient order 2d+6. |
| §7.5 | [`TorusCylinderFlux.Stmt`](../BoundaryLayers/Statements/Cell/Cylinder.lean) | Extend a smooth mean-zero lifted conormal with a weighted estimate. |
| §7.5 | [`DataDifferenceEquation.Stmt`](../BoundaryLayers/Statements/Data/Comparison.lean) | Lifted difference equation, inward primitive and true excess face flux. |
| §7.5 | [`DataDifferenceBounds.Stmt`](../BoundaryLayers/Statements/Data/Comparison.lean) | Weighted bulk bounds and two phase derivatives on the excess face flux. |
| §7.5 | [`DataConormalExtension.Stmt`](../BoundaryLayers/Statements/Data/Comparison.lean) | Fourier flux extension using the receiving normal’s Diophantine constant. |
| §7.5 | [`DataForcedTrace.Stmt`](../BoundaryLayers/Statements/Data/Comparison.lean) | Weighted first derivatives and the bottom gradient trace. |
| §7.5 | [`DataLayerTrace.Stmt`](../BoundaryLayers/Statements/Data/Comparison.lean) | Uniform projected traces and loss at both good normals. |
| §7.5 | [`LiftConormalSolve.Stmt`](../BoundaryLayers/Statements/Lift/Solve.lean) | Mean-free excess conormal plus volume flux at a good normal. |
| §7.6 | [`DataDirichletTwoPoint.Stmt`](../BoundaryLayers/Statements/Data/Formula.lean) | Two-point bound for the Dirichlet mean. |
| §7.6 | [`DataNeumannTwoPoint.Stmt`](../BoundaryLayers/Statements/Data/Formula.lean) | Two-point bound for the Neumann mean. |
| §7.6 | [`DataInputSizes.Stmt`](../BoundaryLayers/Statements/Data/Surface.lean) | Slow-variable norms and torus integrability. |
| §7.6 | [`DataMeasurableFromPairs.Stmt`](../BoundaryLayers/Statements/Data/Surface.lean) | Essential bound and measurable representative on the good locus. |
| §7.6 | [`DataLocalMollify.Stmt`](../BoundaryLayers/Statements/Data/Surface.lean) | Euclidean two-point mollification on a buffered chart. |
| §7.6 | [`DataChartMollify.Stmt`](../BoundaryLayers/Statements/Data/Surface.lean) | Smooth ambient approximations in surface charts. |
| §7.6 | [`DataWeakFromSmooth.Stmt`](../BoundaryLayers/Statements/Data/Surface.lean) | Identify the weak tangential gradient. |
| §7.6 | [`DataSmoothMorrey.Stmt`](../BoundaryLayers/Statements/Data/Surface.lean) | Smooth surface Morrey estimate. |
| §7.6 | [`DataHolderFromPairs.Stmt`](../BoundaryLayers/Statements/Data/Surface.lean) | Quantitative Hölder representative with agreement at good points. |
| §7.6 | [`DataSobolevLower.Stmt`](../BoundaryLayers/Statements/Data/Surface.lean) | Finite-measure Sobolev exponent reduction. |
| §7.6 | [`DataFractionalFromSmooth.Stmt`](../BoundaryLayers/Statements/Data/Surface.lean) | Fractional norm from a fixed smooth first-order approximation. |
| §7.6 | [`DataQuantitativeSobolev.Stmt`](../BoundaryLayers/Statements/Data/Regularity.lean) | Quantitative SZ17 estimates with rms slow norm. |
| §7.6 | [`DataQuantitativeHolder.Stmt`](../BoundaryLayers/Statements/Data/Regularity.lean) | A common representative with all Hölder bounds. |
| §7.6 | [`DataSZ16Sobolev.Stmt`](../BoundaryLayers/Statements/Data/Regularity.lean) | SZ16 sup slow norm and planar fractional estimates. |
| §7.6 | [`DioInverseMoment.Stmt`](../BoundaryLayers/Statements/Dio/Normals.lean) | Global inverse moment for the mollified gradient estimates. |
| §7.6 | [`LiftDirichletTraceContinuous.Stmt`](../BoundaryLayers/Statements/Lift/Physical.lean) | Continuity of Dirichlet trace gradients through bad normals. |
| §8.1 | [`CellSecondCorrectors.Stmt`](../BoundaryLayers/Statements/Cell/Potentials.lean) | Solve the normalized second cell equations. |
| §8.1 | [`CellThirdFlux.Stmt`](../BoundaryLayers/Statements/Cell/Potentials.lean) | Identify the average and flux-index divergence of the third flux. |
| §8.1 | [`CellThirdPotential.Stmt`](../BoundaryLayers/Statements/Cell/Potentials.lean) | Represent the centered third flux as a skew divergence. |
| §8.1 | [`CellSecondCorrectorBounds.Stmt`](../BoundaryLayers/Statements/Cell/Potentials.lean) | Control second-corrector derivatives from coefficient jets. |
| §8.1 | [`CellHigherOrderBounds.Stmt`](../BoundaryLayers/Statements/Cell/Potentials.lean) | Fix both skew potentials and the second cells before choosing derivative orders. |
| §8.1 | [`LipFixedSmoothRate.Stmt`](../BoundaryLayers/Statements/Lip/Rate.lean) | Smooth fixed-domain common volume and natural flux load. |
| §8.1 | [`RateHigherResidual.Stmt`](../BoundaryLayers/Statements/Rate/HigherResidual.lean) | Residual flux and skew conormal. |
| §8.1 | [`RateHigherSplit.Stmt`](../BoundaryLayers/Statements/Rate/HigherResidual.lean) | Four normalized components. |
| §8.1 | [`RateHigherFixedFlux.Stmt`](../BoundaryLayers/Statements/Rate/HigherExpansion.lean) | Fixed mean flux comparison. |
| §8.1 | [`RateHigherOscFluxError.Stmt`](../BoundaryLayers/Statements/Rate/HigherResidual.lean) | Centered flux cutoff and skew cancellation. |
| §8.1 | [`RateHigherLastFluxError.Stmt`](../BoundaryLayers/Statements/Rate/HigherResidual.lean) | Last flux energy estimate. |
| §8.1 | [`RateHigherPrimitiveData.Stmt`](../BoundaryLayers/Statements/Rate/HigherExpansion.lean) | Separated primitive with one slow derivative. |
| §8.2 | [`TorusMeanZeroDivergence.Stmt`](../BoundaryLayers/Statements/Cell/Potentials.lean) | Build a bounded periodic primitive for a mean-zero field. |
| §8.2 | [`CellWOneApproximation.Stmt`](../BoundaryLayers/Statements/Cell/Rescale.lean) | Approximate integrable weak-gradient tests by smooth tests. |
| §8.2 | [`CellOscillatingMean.Stmt`](../BoundaryLayers/Statements/Cell/Rescale.lean) | Gain one power of ε in a volume mean pairing. |
| §8.2 | [`RateHigherMean.Stmt`](../BoundaryLayers/Statements/Rate/HigherResidual.lean) | Corrector volume mean. |
| §8.3 | [`RateHigherLimit.Stmt`](../BoundaryLayers/Statements/Rate/HigherExpansion.lean) | Weak limit and effective conormal with integrable third-order coefficient. |
| §8.3 | [`RateHigherExpansion.Stmt`](../BoundaryLayers/Statements/Rate/HigherExpansion.lean) | Higher-order error bound with constants independent of the input. |

## By section of the note

The three Lean main results correspond to the two theorems of the note. They use the same homogenized data, with the Dirichlet formula in Lean specified at every boundary point and the Neumann formula at good points. The Lipschitz estimates strengthen the finite-exponent regularity results. For the sharpness example the formal proof uses weaker intermediate numerical bounds than §7, sufficient to show that no surface-almost-everywhere equal representative is differentiable at the specified point.

| Section | Lean statement | Role |
|---|---|---|
| Theorem 1 | [`Lipschitz.Dirichlet.Stmt`](../BoundaryLayers/Statements/Main/Lipschitz.lean) | Bounded Lipschitz representative of the Dirichlet datum. Finite coefficient order depending only on dimension. The bound includes the domain. |
| Theorem 1 | [`Lipschitz.Neumann.Stmt`](../BoundaryLayers/Statements/Main/Lipschitz.lean) | The same estimate for the first-order Neumann array. |
| Theorem 2 | [`Lipschitz.Sharp.Stmt`](../BoundaryLayers/Statements/Main/Lipschitz.lean) | Scalar laminate and smooth periodic inputs on the unit ball in each dimension. Neither datum has a representative differentiable within the boundary at the first coordinate vector. |
| Proposition 3 | [`TraceDirichletLipschitz.Stmt`](../BoundaryLayers/Statements/Trace/Layers.lean) | Uniform phase $`L^2`$ bound and Lipschitz normal dependence of the outward flux for fixed Dirichlet trace, at good normals. |
| Proposition 3 | [`TraceNeumannLipschitz.Stmt`](../BoundaryLayers/Statements/Trace/Layers.lean) | The corresponding bound for the tangential trace derivatives with fixed tangential primitives. |
| §5 | [`PhaseAxisProjection.Stmt`](../BoundaryLayers/Statements/Phase/Axis.lean) | Orthogonal block projection in lp. |
| §5, (5.2) | [`PhaseProjectedBound.Stmt`](../BoundaryLayers/Statements/Phase/Axis.lean) | Coercive estimate of the two residuals. |
| §5, (5.1)–(5.3) | [`PhaseAxisBound.Stmt`](../BoundaryLayers/Statements/Phase/Axis.lean) | Uniform transform and flux sequence-norm bound used to derive the modal amplitudes in (5.3). |
| §5, (5.4) | [`PhaseAxisIncrement.Stmt`](../BoundaryLayers/Statements/Phase/Axis.lean) | Modal real-frequency translation increments. |
| §5, (5.5) | [`PhaseAxisDifference.Stmt`](../BoundaryLayers/Statements/Phase/Axis.lean) | Summable modal amplitudes control transform increments. |
| §5 | [`PhaseModulusSum.Stmt`](../BoundaryLayers/Statements/Phase/Axis.lean) | Uniform dyadic geometric sum. |
| §5 | [`PhaseAxisL1.Stmt`](../BoundaryLayers/Statements/Phase/Axis.lean) | Abstract uniform depth integral. |
| §5, Lemma 6 | [`PhaseGradientL1.Stmt`](../BoundaryLayers/Statements/Phase/Bounds.lean) | Weighted uniform depth L¹ gradient. |
| §5, Lemma 6 | [`PhaseBoundedPotential.Stmt`](../BoundaryLayers/Statements/Phase/Bounds.lean) | Depth integral controls potential. |
| §§3–5, Lemmas 4–6 | [`PhaseLayerEstimates.Stmt`](../BoundaryLayers/Statements/Phase/Bounds.lean) | Uniform depth L¹ and L² gradient bounds, bounded potential and normalized flux norm, with a fixed input loss. |
| §5 | [`PhaseFourierL1L2.Stmt`](../BoundaryLayers/Statements/Phase/Depth.lean) | Bridge between classical Fourier integral and Plancherel. |
| §5 | [`PhaseDepthAnnulus.Stmt`](../BoundaryLayers/Statements/Phase/Depth.lean) | Annular depth mass from one Fourier increment. |
| §3 | [`PhaseSpectrumParseval.Stmt`](../BoundaryLayers/Statements/Phase/Dictionary.lean) | Genuine spectra and cell Parseval. |
| §3 | [`PhaseMovingCalculus.Stmt`](../BoundaryLayers/Statements/Phase/Dictionary.lean) | Moving phase and zero mean flux. |
| §5 | [`PhaseDepthSpectra.Stmt`](../BoundaryLayers/Statements/Phase/Dictionary.lean) | Qualitative fixed-normal L¹ and L² spectra. |
| §5, (5.1) | [`PhaseRealAxis.Stmt`](../BoundaryLayers/Statements/Phase/Dictionary.lean) | Actual projected transform equations. |
| §3 | [`PhaseTangentFourier.Stmt`](../BoundaryLayers/Statements/Phase/Dictionary.lean) | Tangential divergence and trace symbols. |
| §§2, 6 | [`PhaseFaceJet.Stmt`](../BoundaryLayers/Statements/Phase/Dictionary.lean) | Smoothness of the outward face flux and tangential trace derivatives. |
| §§3, 5 | [`PhaseWeightFacts.Stmt`](../BoundaryLayers/Statements/Phase/Dictionary.lean) | Weight equivalence and summability of a sufficient inverse lattice power. |
| §4 | [`PhaseModulatedPair.Stmt`](../BoundaryLayers/Statements/Phase/Dictionary.lean) | Mode concentration of the two-scale test. |
| §6 | [`PhaseSlicePair.Stmt`](../BoundaryLayers/Statements/Phase/Dictionary.lean) | Signed Sobolev duality and phase derivative. |
| §3 | [`PhaseMultiplier.Stmt`](../BoundaryLayers/Statements/Phase/Dictionary.lean) | Signed phase multiplier bound. |
| §§3, 6 | [`PhaseInputSizes.Stmt`](../BoundaryLayers/Statements/Phase/Dictionary.lean) | A finite smooth jet bound controls the signed phase norm, with monotonicity in the order. |
| §6 | [`PhaseInputSolve.Stmt`](../BoundaryLayers/Statements/Phase/Reciprocity.lean) | Solvability for real smooth tests. |
| §6, between (6.1) and (6.2) | [`PhaseCrossPair.Stmt`](../BoundaryLayers/Statements/Phase/Reciprocity.lean) | Two-normal boundary pairing bounded by the normal difference times layer bounds of orders s+1 and −s. |
| §6 | [`PhaseDirichletPair.Stmt`](../BoundaryLayers/Statements/Phase/Reciprocity.lean) | Dual test for flux Lipschitz bound. |
| §6 | [`PhaseNeumannPair.Stmt`](../BoundaryLayers/Statements/Phase/Reciprocity.lean) | Dual test for tangential Lipschitz bound. |
| §4, (4.1) | [`PhaseProbeSolve.Stmt`](../BoundaryLayers/Statements/Phase/SmallMode.lean) | Constant-coefficient D and N one-mode probes. |
| §4 | [`PhaseProbeFlux.Stmt`](../BoundaryLayers/Statements/Phase/SmallMode.lean) | Corrected probe flux expansion. |
| §4 | [`PhaseProbeIdentity.Stmt`](../BoundaryLayers/Statements/Phase/SmallMode.lean) | Exact two-scale skew face identity. |
| §4, (4.2) | [`PhaseProbeError.Stmt`](../BoundaryLayers/Statements/Phase/SmallMode.lean) | Weighted two-scale pairing remainder. |
| §4, Lemma 5 | [`PhaseSmallMode.Stmt`](../BoundaryLayers/Statements/Phase/SmallMode.lean) | Grazing trace estimates in both directions. |
| §4, Lemma 5 | [`PhaseTraceModes.Stmt`](../BoundaryLayers/Statements/Phase/SmallMode.lean) | Uniform f and h/p modal bounds. |
| §3 | [`PhaseWeightedOperator.Stmt`](../BoundaryLayers/Statements/Phase/Weights.lean) | Bounded accretive conjugated kernel. |
| §3 | [`PhaseKernelAction.Stmt`](../BoundaryLayers/Statements/Phase/Weights.lean) | Convolution action on real smooth slices. |
| §3, Lemma 4 | [`PhaseFaceEnergy.Stmt`](../BoundaryLayers/Statements/Phase/Weights.lean) | Weighted normal flux and projected face gradient. |
| §3 | [`PhaseModalGreen.Stmt`](../BoundaryLayers/Statements/Phase/Weights.lean) | Per-mode boundary testing. |
| §3, Lemma 4 | [`PhaseEnergyCore.Stmt`](../BoundaryLayers/Statements/Phase/Weights.lean) | Energy from either weighted boundary energy. |
| §3, Lemma 4 | [`PhaseWeightedEnergy.Stmt`](../BoundaryLayers/Statements/Phase/Weights.lean) | Signed energy with one input derivative. |
| §2 | [`TraceCellDirichlet.Stmt`](../BoundaryLayers/Statements/Trace/Layers.lean) | Apply the flux estimate to adjoint Dirichlet columns. |
| §2 | [`TraceCellNeumann.Stmt`](../BoundaryLayers/Statements/Trace/Layers.lean) | Apply the tangential trace estimate to adjoint Neumann columns. |
| §2 | [`TraceDirichletFluxIdentity.Stmt`](../BoundaryLayers/Statements/Trace/Data.lean) | Reexpress the Dirichlet factor as the sum of cell and layer conormals. |
| §2 | [`TraceDirichletKernel.Stmt`](../BoundaryLayers/Statements/Trace/Data.lean) | Bounded Lipschitz phase kernel in $`L^2`$ at good normals. |
| §2 | [`TraceNeumannKernel.Stmt`](../BoundaryLayers/Statements/Trace/Data.lean) | The corresponding phase kernel bound for Neumann layers. |
| §2 | [`TraceNeumannKernelFormula.Stmt`](../BoundaryLayers/Statements/Trace/Data.lean) | Reassociate the Neumann mean as a kernel pairing. |
| §2 | [`TracePhasePair.Stmt`](../BoundaryLayers/Statements/Trace/Data.lean) | Cauchy–Schwarz for the phase averages with the rms slow norm. |
| §2 | [`TraceDirichletDataPairs.Stmt`](../BoundaryLayers/Statements/Trace/Data.lean) | Boundedness and Lipschitz differences of the Dirichlet datum on good boundary points. |
| §2 | [`TraceNeumannDataPairs.Stmt`](../BoundaryLayers/Statements/Trace/Data.lean) | The same estimates for the Neumann array. |
| §2 | [`TraceGoodRepresentative.Stmt`](../BoundaryLayers/Statements/Trace/Data.lean) | Extend from the full-measure good locus to one bounded Lipschitz representative. |
| §7 | [`KinkCoefficient.Stmt`](../BoundaryLayers/Statements/Kink/Cells.lean) | Bounds, smoothness, periodicity and ellipticity of the scalar laminate. |
| §7 | [`KinkPrimitive.Stmt`](../BoundaryLayers/Statements/Kink/Cells.lean) | Normalized periodic primitive with quantitative bounds. |
| §7 | [`KinkCells.Stmt`](../BoundaryLayers/Statements/Kink/Cells.lean) | Explicit normalized correctors and effective tensor. |
| §7 | [`KinkInputSmooth.Stmt`](../BoundaryLayers/Statements/Kink/Cells.lean) | Smooth periodic single-entry inputs. |
| §7 | [`KinkCoordinateAverage.Stmt`](../BoundaryLayers/Statements/Kink/Profiles.lean) | Reduction of a coordinate integral on the torus to the unit interval. |
| §7 | [`KinkExtension.Stmt`](../BoundaryLayers/Statements/Kink/Profiles.lean) | Exponential extension with exact trace and energy. |
| §7 | [`KinkHarmonicModes.Stmt`](../BoundaryLayers/Statements/Kink/Profiles.lean) | Harmonic sine and cosine modes with explicit flux and energy. |
| §7 | [`KinkTrigAverage.Stmt`](../BoundaryLayers/Statements/Kink/Profiles.lean) | Elementary trigonometric averages. |
| §7 | [`KinkCompactGreen.Stmt`](../BoundaryLayers/Statements/Kink/Energy.lean) | Green identity with compact-depth tests. |
| §7 | [`KinkTraceApprox.Stmt`](../BoundaryLayers/Statements/Kink/Energy.lean) | Depth cutoff preserving the bottom trace and approximating projected energy. |
| §7 | [`KinkGreen.Stmt`](../BoundaryLayers/Statements/Kink/Energy.lean) | Green identity for finite projected energy. |
| §7 | [`KinkEnergyAlgebra.Stmt`](../BoundaryLayers/Statements/Kink/Energy.lean) | Weighted energy Cauchy–Schwarz and comparison with unit weight. |
| §7 | [`KinkEnergyPerturbation.Stmt`](../BoundaryLayers/Statements/Kink/Energy.lean) | Signed coefficient error bounded by the two projected energies. |
| §7 | [`KinkRho.Stmt`](../BoundaryLayers/Statements/Kink/LayerBounds.lean) | Length of the projected first coordinate and positivity at good normals. |
| §7 | [`KinkDirichletLayer.Stmt`](../BoundaryLayers/Statements/Kink/LayerBounds.lean) | Comparison bounds for the sine pairing of the outward Dirichlet flux. |
| §7, Neumann comparison | [`KinkNeumannLayer.Stmt`](../BoundaryLayers/Statements/Kink/LayerBounds.lean) | For prescribed cosine flux −n_j cos(2π y_i)/50, bounds on 2π n_j times the cosine pairing of the trace. |
| §7 | [`KinkNormalBlock.Stmt`](../BoundaryLayers/Statements/Kink/Reduction.lean) | Uniform bounds for the scalar effective normal block. |
| §7 | [`KinkDirichletReduction.Stmt`](../BoundaryLayers/Statements/Kink/Reduction.lean) | Reduction of the Dirichlet mean to the sine pairing of one adjoint column. |
| §7 | [`KinkNeumannReduction.Stmt`](../BoundaryLayers/Statements/Kink/Reduction.lean) | Reduction of one effective Neumann entry to the cosine pairing with the appropriate column. |
| §7, (7.1) | [`KinkDirichletDataBounds.Stmt`](../BoundaryLayers/Statements/Kink/DataBounds.lean) | At good normals with $`n_i\ge 3/4`$, the scalar datum lies between $`\rho/1000`$ and $`\rho/25`$. |
| §7, (7.2) | [`KinkNeumannDataBounds.Stmt`](../BoundaryLayers/Statements/Kink/DataBounds.lean) | At good normals with $`n_i\ge 3/4`$, the negative selected entry is nonnegative and at most $`\rho/25`$, and is at least $`\rho/1000`$ when the absolute value of $`n_j`$ is at least $`\rho/2`$. |
| §7 | [`KinkBallNormal.Stmt`](../BoundaryLayers/Statements/Kink/Geometry.lean) | The boundary and outward normal for every domain with unit ball interior. |
| §7 | [`KinkSphereNoDerivative.Stmt`](../BoundaryLayers/Statements/Kink/Geometry.lean) | Opposite tangential cones exclude a derivative for any surface-almost-everywhere equal representative. |

## The expansion paper

The numbers are those of [Boundary layers to all orders in periodic homogenization](../../paper/boundary-layers-to-all-orders.pdf). The Lean setting uses smooth bounded domains without convexity. The comparison of this section was made by reading the paper and the Lean statements, as above. See [the main theorems](theorems.md) and [the differences](differences.md).

| Paper and result | Lean statement | Comparison |
|---|---|---|
| Theorem 1.1 | [`Expansion.AllOrders.Stmt`](../BoundaryLayers/Statements/Main/Expansion.lean) | The whole theorem for given coefficients and data. The dependence of the constants is in `Expansion.Bounds.Stmt`. |
| Section 2.1, normal coordinates | [`Expansion.CollarExists.Stmt`](../BoundaryLayers/Statements/Main/Expansion.lean) | Normal coordinates and cutoffs exist for every smooth domain with $`d\ge2`$. |
| Section 2.1, cell correctors | [`Expansion.CorrectorExists.Stmt`](../BoundaryLayers/Statements/Main/Expansion.lean) | Existence and uniqueness of the smooth periodic correctors with mean zero. |
| The problem (1.2) | [`Expansion.SolutionExists.Stmt`](../BoundaryLayers/Statements/Main/Expansion.lean) | Existence and uniqueness of the classical solution for every $`\varepsilon\gt0`$. |
| Proposition 2.2, existence | [`Expansion.AdmissibleExists.Stmt`](../BoundaryLayers/Statements/Main/Expansion.lean) | Constants independent of $`\varepsilon`$, $`\sigma=1`$, nonnegative weights, rational vectors. |
| Proposition 2.2, extension | [`Expansion.AdmissibleExtend.Stmt`](../BoundaryLayers/Statements/Main/Expansion.lean) | Every admissible family is the restriction of one of higher order, with the bounds $`\max\{H_i,C_i\}`$. |
| Theorem 2.3, existence and uniqueness | [`Expansion.Solvable.Stmt`](../BoundaryLayers/Statements/Main/Expansion.lean) | The recursion has a solution, its functions are smooth, the layers decay rapidly, and the choice of the pieces determines all functions. This holds for every $`\varepsilon\in(0,1)`$. |
| Theorem 1.1; Theorem 2.3, estimates | [`Expansion.Bounds.Stmt`](../BoundaryLayers/Statements/Main/Expansion.lean) | All derivatives up to a given order, in the open domain, for every admissible choice. Bounds for the data enter through a factor $`N`$. |
| Corollary 1.2 | [`Expansion.LrBounds.Stmt`](../BoundaryLayers/Statements/Main/Expansion.lean) | All $`r\in[1,\infty]`$ with a constant independent of $`r`$. |
| Proposition 1.3, lower bound | [`Expansion.GradientLower.Stmt`](../BoundaryLayers/Statements/Main/Expansion.lean) | Gradient of the solution in $`L^r`$ for oscillating data. |
| Proposition 1.3, relative error | [`Expansion.RelativeError.Stmt`](../BoundaryLayers/Statements/Main/Expansion.lean) | With the constant $`CN/c_0`$, for every constant $`c_0`$ in a lower bound for the gradient. |
| Proposition 1.4 (i) | [`Expansion.FlatNoLimit.Stmt`](../BoundaryLayers/Statements/Main/Expansion.lean) | No limit at a flat piece with normal $`e_1`$. |
| Proposition 1.4 (ii) | [`Expansion.FlatNoRate.Stmt`](../BoundaryLayers/Statements/Main/Expansion.lean) | Limit zero and no algebraic rate at a flat piece with an irrational direction. |

### By section of the expansion paper

The 36 background statements of the expansion occur once in this table. The main statements are listed above. Section numbers are those of the expansion paper.

Some of the known facts in Section 4.3 were already part of the library: in (I) the local estimates in balls are [`LocalSmoothEstimate.Stmt`](../BoundaryLayers/Statements/Found/Estimates.lean), fact (II) consists of [`TorusPeriodicSolve.Stmt`, `TorusPeriodicUnique.Stmt` and `TorusPeriodicBounds.Stmt`](../BoundaryLayers/Statements/Cell/Solve.lean), and fact (III) is [`LipPatchLipschitz.Stmt`](../BoundaryLayers/Statements/Lip/Iteration.lean), which holds for balls and for half-spaces, with no upper bound for the radius.

| Section | Lean statement | Role |
|---|---|---|
| §2, (2.6) | [`Expansion.LayerChain.Stmt`](../BoundaryLayers/Statements/Expansion/Layers.lean) | The physical gradient acts on a layer as $`D+R`$. |
| §2.3, Step 1 | [`Expansion.LayerUnique.Stmt`](../BoundaryLayers/Statements/Expansion/Layers.lean) | One step of the recursion on a piece has at most one solution. |
| §3, Lemma 3.1 | [`Expansion.Rounding.Stmt`](../BoundaryLayers/Statements/Expansion/Choices.lean) | A rational direction near a given one with lower bounds for the projected lattice vectors. |
| §3, Proposition 2.2 | [`Expansion.BoundaryPartition.Stmt`](../BoundaryLayers/Statements/Expansion/Choices.lean) | Partitions of unity on the boundary at every length, with bounded overlap. |
| §3, Proposition 2.2 | [`Expansion.Extension.Stmt`](../BoundaryLayers/Statements/Expansion/Choices.lean) | Extension of an admissible family, with the new bounds $`\max\{H_i,C_i\}`$. |
| §4.2, Lemma 4.1 (i) | [`Expansion.DefectBound.Stmt`](../BoundaryLayers/Statements/Expansion/Layers.lean) | The operator $`R`$ gains the factor $`q/T`$. |
| §4.2, Lemma 4.1 | [`Expansion.DefectRapid.Stmt`](../BoundaryLayers/Statements/Expansion/Layers.lean) | $`D`$ and $`R`$ preserve rapid decay. |
| §4.2, Lemma 4.1 (ii) | [`Expansion.FreeTrace.Stmt`](../BoundaryLayers/Statements/Expansion/Layers.lean) | A free function on the curved boundary varies on the length $`q^3T`$. |
| §4.3, (I) | [`Expansion.DomainSolve.Stmt`](../BoundaryLayers/Statements/Expansion/Domain.lean) | Classical solvability of the Dirichlet problem. |
| §4.3, (I) | [`Expansion.DomainPoincare.Stmt`](../BoundaryLayers/Statements/Expansion/Domain.lean) | Poincaré inequality in balls centered on the boundary. |
| §4.3, (I) | [`Expansion.DomainLocal.Stmt`](../BoundaryLayers/Statements/Expansion/Domain.lean) | Local estimates of all derivatives up to the boundary. |
| §4.3, (II) | [`Expansion.CellParameter.Stmt`](../BoundaryLayers/Statements/Expansion/HalfSpace.lean) | Cell problems with data which depend smoothly on a parameter. |
| §4.3, (IV) | [`Expansion.HalfSolve.Stmt`](../BoundaryLayers/Statements/Expansion/HalfSpace.lean) | Half-space solutions for every normal, with bounds independent of it. |
| §4.3, (IV) | [`Expansion.HalfUnique.Stmt`](../BoundaryLayers/Statements/Expansion/HalfSpace.lean) | Uniqueness in the energy class. |
| §4.3, (IV) | [`Expansion.HalfSup.Stmt`](../BoundaryLayers/Statements/Expansion/HalfSpace.lean) | Bounds for the values and the gradient of homogeneous solutions. |
| §4.3, parameters | [`Expansion.HalfParameter.Stmt`](../BoundaryLayers/Statements/Expansion/HalfSpace.lean) | Smooth dependence of half-space solutions on a parameter. |
| §5, Lemma 5.1 | [`Expansion.AdjointBound.Stmt`](../BoundaryLayers/Statements/Expansion/Domain.lean) | The solution for a source near one point, away from this point. |
| §5, Proposition 5.2 | [`Expansion.StripVolume.Stmt`](../BoundaryLayers/Statements/Expansion/Domain.lean) | Volume of thin boundary strips in balls. |
| §5, Proposition 5.2 | [`Expansion.BulkSup.Stmt`](../BoundaryLayers/Statements/Expansion/Domain.lean) | A supremum bound for a source which is large near the boundary. |
| §6, Proposition 6.1 | [`Expansion.LayerColumn.Stmt`](../BoundaryLayers/Statements/Expansion/Layers.lean) | All layers of one piece, of size $`q^n`$. |
| §6.1, Lemma 6.2 | [`Expansion.HalfDecay.Stmt`](../BoundaryLayers/Statements/Expansion/HalfSpace.lean) | Free limit and decay on the depth $`T`$, without parameter. |
| §6.1, Lemma 6.2 | [`Expansion.LayerFirst.Stmt`](../BoundaryLayers/Statements/Expansion/Layers.lean) | The first layer on a piece. |
| §6.2, Lemma 6.3 | [`Expansion.WeightedEnergy.Stmt`](../BoundaryLayers/Statements/Expansion/HalfSpace.lean) | Weighted energy estimate, one factor $`T`$ per power of the depth. |
| §6.2, Lemma 6.3 | [`Expansion.ForcedDecay.Stmt`](../BoundaryLayers/Statements/Expansion/HalfSpace.lean) | Limit and decay for a source of depth $`T`$. |
| §6.3, Lemma 6.4 | [`Expansion.CenterGradient.Stmt`](../BoundaryLayers/Statements/Expansion/HalfSpace.lean) | Gradient at the center of a ball for an equation with a source. |
| §6.4, Proposition 6.5 | [`Expansion.LayerNext.Stmt`](../BoundaryLayers/Statements/Expansion/Layers.lean) | The next layer is smaller by the factor $`q`$. |
| §7, Proposition 7.1 | [`Expansion.StageLayers.Stmt`](../BoundaryLayers/Statements/Expansion/Induction.lean) | The induction step for the layers. |
| §7, (boundary values) | [`Expansion.StageTrace.Stmt`](../BoundaryLayers/Statements/Expansion/Induction.lean) | The boundary values of $`v_j`$. |
| §7, (cells) | [`Expansion.StageCells.Stmt`](../BoundaryLayers/Statements/Expansion/Induction.lean) | The cell functions of order $`j\ge1`$. |
| §7, Proposition 7.1 | [`Expansion.StageInterior.Stmt`](../BoundaryLayers/Statements/Expansion/Induction.lean) | The induction step for the functions in the domain. |
| §7, Proposition 7.1 | [`Expansion.FluxFacts.Stmt`](../BoundaryLayers/Statements/Expansion/Induction.lean) | The two identities for the fluxes. |
| §7, Proposition 7.1 | [`Expansion.RecursionBounds.Stmt`](../BoundaryLayers/Statements/Expansion/Induction.lean) | All estimates of the recursion. |
| §8.1, Lemma 8.1 | [`Expansion.TermBounds.Stmt`](../BoundaryLayers/Statements/Expansion/Induction.lean) | Estimates and boundary values of the terms. |
| §8.2, Lemma 8.2 | [`Expansion.Residual.Stmt`](../BoundaryLayers/Statements/Expansion/Induction.lean) | The equation for the expansion without its last cell function. |
| §8.3 | [`Expansion.DomainEnergy.Stmt`](../BoundaryLayers/Statements/Expansion/Domain.lean) | Energy inequality for functions with zero boundary values, and the estimates which follow from it. |
| §8.3 | [`Expansion.Restriction.Stmt`](../BoundaryLayers/Statements/Expansion/Induction.lean) | The functions up to order $`J`$ do not depend on the pieces of higher order. |

## The structure paper

The numbers are those of [The structure of homogenized boundary data](../../paper/homogenized-boundary-data-structure.pdf). The domains, coefficients and homogenized data are those of the first three papers. The comparison of this section was made by reading the paper and the Lean statements, as above. See [the main theorems](theorems.md) and [the differences](differences.md).

| Paper and result | Lean statement | Comparison |
|---|---|---|
| The homogenized data, (1.5), (2.5) and (2.6) | [`DirichletData`, `NeumannData`](../BoundaryLayers/Defs/Main/Layers.lean) (definitions) | The data are defined by the formulas with adjoint layers. The representation (1.5) by the kernel is part of `Structure.Dirichlet.Stmt` and `Structure.Neumann.Stmt`. |
| Theorem 1.1 | [`Structure.Dirichlet.Stmt`<br>`Structure.Neumann.Stmt`](../BoundaryLayers/Statements/Main/Structure.lean) | The whole theorem. The norms of $`H^s(\mathbb T^d)`$ are replaced by bounds for all derivatives in the normal and the phase together, and the sum over $`\nu`$ by a bound for each term with every power of the height. |
| Section 1.2, after Theorem 1.1 | [`Regularity.Differentiable.Stmt`](../BoundaryLayers/Statements/Main/Structure.lean) | Differentiability at every point with irrational normal, for both problems. |
| Theorem 1.2 | [`Regularity.Dirichlet.Stmt`<br>`Regularity.Neumann.Stmt`](../BoundaryLayers/Statements/Main/Structure.lean) | The same exponents and the same norms of the datum, in local coordinates with a cutoff function. The third part of the statement is the estimate in weak $`L^{D/(j-1)}`$ for the derivatives of order $`2\le j\le D`$, which follows Theorem 1.2 in the paper. |
| Section 1.3, the case $`d=2`$ | [`Regularity.Jumps.Stmt`](../BoundaryLayers/Statements/Main/Structure.lean) | The derivative is written as a Lipschitz function plus a series of jumps. This contains the bounded variation and the formula for the second derivative. |
| Theorem 1.3, first part, and the statement for $`B^{1+D/p}_{p,q}`$ | [`Regularity.Sharp.Stmt`](../BoundaryLayers/Statements/Main/Structure.lean) | Stated for every cutoff function which is not zero at the kink. The third part is the last sentence of Proposition 9.3. |
| Theorem 1.3, second part, and the two estimates after it | [`Regularity.NoKink.Stmt`](../BoundaryLayers/Statements/Main/Structure.lean) | The paper assumes that there is no kink at all. In Lean it is enough that the function with the cutoff is differentiable. |
| Section 1.4, the measure after (1.10) | [`PointExpansion.Measure.Stmt`](../BoundaryLayers/Statements/Main/Points.lean) | The same estimate and its consequence for almost every point. |
| Theorem 1.4, with (1.12) and (1.13) | [`PointExpansion.Diophantine.Stmt`](../BoundaryLayers/Statements/Main/Points.lean) | One smooth function for all orders and all points of $`\mathcal E_{\kappa,\sigma}`$. The estimate (1.11) has the norm of $`g(x,\cdot)`$ in $`L^2`$ at the same point $`x`$. The other two are stated in local coordinates. |
| Theorem 1.5 | [`ConeData.Dirichlet.Stmt`](../BoundaryLayers/Statements/Main/Cones.lean) | The expansion with an error $`O(r^2)`$ for all $`0\lt r\le1/2`$, the criterion for a kink, and the criterion for scalar symmetric equations. The mean energy is that of the solution of the homogenized equation. |
| (1.16) | [`SymbolScalar.Stmt`](../BoundaryLayers/Statements/Main/Cones.lean) | The Dirichlet-to-Neumann matrix of a scalar symmetric operator, for orthogonal unit vectors $`n`$, $`\xi`$. |
| Theorem 1.6 | [`KinksEverywhere.Stmt`](../BoundaryLayers/Statements/Main/Points.lean) | With any bound $`S`$ for $`\vert a\vert`$ in place of the maximum. One countable set for both problems. The discontinuity holds for every choice of the values of the Neumann datum on a set of measure zero. |
| Proposition 4.4 | [`RegBallPole.Stmt`](../BoundaryLayers/Statements/Regularity/Ball.lean)<br>[`RegSlowBlock.Stmt`](../BoundaryLayers/Statements/Regularity/Tail.lean) | Two background statements. The first one contains the smoothness in polar coordinates, with bounds which are powers of $`R`$, and the values at $`\rho=0`$. The second one identifies the coefficients in (4.10), with constants which depend on $`R`$ in an unspecified way. The proposition follows from both by Taylor's formula. This step is not formal. |
| Proposition 6.2, homogenized data | [`PointExpansion.Rational.Stmt`](../BoundaryLayers/Statements/Main/Points.lean) | For both problems, with the same dependence on the height, on $`r`$ and on the datum, in local coordinates. The irrational normals are in `Regularity.Differentiable.Stmt`. |
| Section 6, after Proposition 6.2, kernels | [`PointExpansion.Kernels.Stmt`](../BoundaryLayers/Statements/Main/Points.lean) | With bounds for all derivatives in $`y`$ in place of the norms of $`H^s`$, and with differentiability at the irrational normals in the same sense. |
| Section 6, after Proposition 6.2, outputs and pairings | [`PointExpansion.Layers.Stmt`](../BoundaryLayers/Statements/Main/Points.lean) | The same. In the Neumann problem the output is the array of the tangential derivatives $`T_{ij}\cdot\nabla`$ of the boundary values. |
| Theorem 7.1 | [`ConeFormula.Dirichlet.Stmt`<br>`ConeFormula.Neumann.Stmt`](../BoundaryLayers/Statements/Main/Cones.lean) | The energies are those of the solutions of the homogenized equation. The error is $`O(r^2)`$ for all $`0\lt r\le1/2`$, for the continuous extension of the means to all normals. The linear part is identified, and the energies are also written as the absolutely convergent series of the paper. |
| Section 7, (7.6) | [`ConeData.Dirichlet.Stmt`<br>`ConeData.Neumann.Stmt`](../BoundaryLayers/Statements/Main/Cones.lean) | The cones of the homogenized data in both problems, with the factors from the formulas for $`\bar g`$. |
| Proposition 7.2 | [`ConeTrace.Neumann.Stmt`](../BoundaryLayers/Statements/Main/Cones.lean) | An error $`O(r)`$ in all derivatives. The layers are normalized to have mean zero on the boundary, so there is no additive constant. |
| Section 8, *A laminate*, Dirichlet problem | [`Laminate.Dirichlet.Stmt`](../BoundaryLayers/Statements/Main/Points.lean) | The same constant. The error is $`O(\rho^2)`$ on the half sphere $`x_1\gt0`$. |
| Section 8, *A laminate*, Neumann problem | [`Laminate.Neumann.Stmt`](../BoundaryLayers/Statements/Main/Points.lean) | All entries of the array on the half sphere $`x_1\gt0`$, and the Neumann datum almost everywhere there. |
| Proposition 9.3 | [`Regularity.Principal.Stmt`](../BoundaryLayers/Statements/Main/Principal.lean)<br>[`Regularity.NoKink.Stmt`<br>`Regularity.Sharp.Stmt`](../BoundaryLayers/Statements/Main/Structure.lean) | The decomposition is the first statement. That the derivatives of order $`d`$ are integrable if there is no kink is the third part of the second one, with $`k=D+1`$, $`\theta=0`$, $`p=1`$. That they are not all measures if there is a kink is the third part of the last one. |

### By section of the structure paper

The 57 background statements of the structure paper occur once in this table. The main statements, and once more the two for Proposition 4.4, are listed above. Section numbers are those of the structure paper. The proofs also use the theorems on layers and phases which were proved for the first four papers, above all those in the parts `Lift`, `Phase` and `Trace`. Green's identity (Lemma 3.2) and the continuation of an invariant space (Lemma 3.4) have no statement of their own, see the [differences](differences.md#proofs).

For three of these statements, `RegOutputs.Stmt`, `RegKernelDirichlet.Stmt` and `RegKernelNeumann.Stmt`, there is no theorem named `X.proof`. The library contains `X.of_inputs`, which proves the statement from other statements of this table. These have proofs, and `X.of_inputs` is applied to them where the statement is used.

| Section | Lean statement | Role |
|---|---|---|
| §2, (2.5) | [`RegKernelDirichlet.Stmt`](../BoundaryLayers/Statements/Regularity/Kernel.lean) | The kernel of the Dirichlet data, for a coefficient with given bounds for all derivatives. |
| §2, (2.6) | [`RegKernelNeumann.Stmt`](../BoundaryLayers/Statements/Regularity/Kernel.lean) | The kernel of the Neumann array. |
| §2, (2.5); Theorem 1.1 | [`RegDirichletKernel.Stmt`](../BoundaryLayers/Statements/Regularity/Kernel.lean) | The same kernel, with constants which depend on finitely many derivatives of the coefficient. |
| §2, (2.6); Theorem 1.1 | [`RegNeumannKernel.Stmt`](../BoundaryLayers/Statements/Regularity/Kernel.lean) | The same for the Neumann array. |
| §3, (3.4) | [`RegLayerIdentity.Stmt`](../BoundaryLayers/Statements/Regularity/Layer.lean) | The energy of a layer with finitely many modes decreases at the rate of the dissipated energy. |
| §3, (3.4) | [`RegLayerDissipative.Stmt`](../BoundaryLayers/Statements/Regularity/Layer.lean) | Dissipation for the potential and the flux, if no tangential frequency is small. |
| §3 | [`RegLayerFamily.Stmt`](../BoundaryLayers/Statements/Regularity/Layer.lean) | The system of ordinary differential equations depends smoothly on the parameters, with polynomial bounds. |
| §3, Lemma 3.1 | [`RegGraphSplit.Stmt`](../BoundaryLayers/Statements/Regularity/Abstract.lean) | The solutions which decay at $`+\infty`$ and at $`-\infty`$ are graphs, with polynomial bounds. |
| §3, Lemma 3.1 | [`RegGraphUnique.Stmt`](../BoundaryLayers/Statements/Regularity/Abstract.lean) | Every solution which tends to zero at $`+\infty`$ is in the first graph. |
| §3, Lemma 3.3 | [`RegContinuation.Stmt`](../BoundaryLayers/Statements/Regularity/Abstract.lean) | Continuation of the solution of a quadratic equation, with polynomial bounds for all derivatives. |
| §4, (4.1) | [`RegLatticeSeparation.Stmt`](../BoundaryLayers/Statements/Regularity/Abstract.lean) | Distance of two rational directions, and a lower bound for the tangential frequencies of the fast modes. |
| §4, Lemma 4.1 | [`RegGraphFamily.Stmt`](../BoundaryLayers/Statements/Regularity/Layer.lean) | The graph of the decaying solutions is smooth in the parameters, and so is its inverse, where no tangential frequency is small. |
| §4, Lemma 4.2 | [`RegFastContinuation.Stmt`](../BoundaryLayers/Statements/Regularity/Pole.lean) | The fast solutions for a family of layers with a parameter. |
| §4, Lemma 4.2 | [`RegFastColumns.Stmt`](../BoundaryLayers/Statements/Regularity/Pole.lean) | The fast solutions near a rational direction. Their slow fluxes are of order $`\rho`$. |
| §4, Lemma 4.3 | [`RegSlowColumns.Stmt`](../BoundaryLayers/Statements/Regularity/Pole.lean) | One slow mode near a rational direction. |
| §4, (4.5) | [`RegShiftedTensor.Stmt`](../BoundaryLayers/Statements/Regularity/Tail.lean) | The homogenized matrices of the cell problems with finitely many modes, and their limit. |
| §4, (4.6) | [`RegSymbol.Stmt`](../BoundaryLayers/Statements/Regularity/Tail.lean) | The Dirichlet-to-Neumann matrix of an operator with constant coefficients: bounds, continuity in the coefficient, and the adjoint. |
| §4, Proposition 4.4 | [`RegPoleValue.Stmt`](../BoundaryLayers/Statements/Regularity/Ball.lean) | The outputs near one rational direction are smooth in polar coordinates up to $`\rho=0`$, and their values there. |
| §4, Proposition 4.4 | [`RegSlowBlock.Stmt`](../BoundaryLayers/Statements/Regularity/Tail.lean) | The slow block of the outputs up to $`O(\rho^2)`$. |
| §4, Lemma 4.1 and Proposition 4.4 | [`RegBallPole.Stmt`](../BoundaryLayers/Statements/Regularity/Ball.lean) | The outputs on the whole sphere: polar coordinates near the rational directions of height at most $`R`$, ordinary smoothness elsewhere, with polynomial bounds in $`R`$. |
| §5, (5.1) | [`RegBallBound.Stmt`](../BoundaryLayers/Statements/Regularity/Limit.lean) | Bounds for the outputs in all Sobolev norms, uniform in the normal and in the number of modes. |
| §5, Lemma 5.1 | [`RegBallCauchy.Stmt`](../BoundaryLayers/Statements/Regularity/Limit.lean) | The outputs with $`R`$ and with more modes differ by less than every power of $`1/R`$. |
| §5, Lemma 5.1 | [`RegBallExact.Stmt`](../BoundaryLayers/Statements/Regularity/Limit.lean) | At a good normal the limits are the outputs of the exact layer. |
| §5, Lemma 5.2 | [`RegRationalLimit.Stmt`](../BoundaryLayers/Statements/Regularity/Tail.lean) | At a rational direction the tails and the currents with finitely many modes converge to those of the exact layers. |
| §5, Lemma 5.2 | [`RegRationalLayer.Stmt`](../BoundaryLayers/Statements/Regularity/Cones.lean) | Existence and uniqueness of the limit and of the current at a rational direction. |
| §6, Lemma 6.1, Step 1 | [`RegInterpolation.Stmt`](../BoundaryLayers/Statements/Regularity/Abstract.lean) | A very small function with polynomial bounds for all derivatives has very small derivatives. |
| §6, Lemma 6.1 | [`RegSeries.Stmt`](../BoundaryLayers/Statements/Regularity/Series.lean) | The limit is a smooth function plus a rapidly convergent series of conical terms. |
| §6, Lemma 6.1 | [`RegSeriesSlope.Stmt`](../BoundaryLayers/Statements/Regularity/Series.lean) | The coefficient of $`\rho`$ of the limit is the limit of the coefficients. |
| §6, proof of Theorem 1.1 | [`RegOutputs.Stmt`](../BoundaryLayers/Statements/Regularity/Outputs.lean) | The outputs of both problems are such series, in every Sobolev norm of the phase. |
| §6, proof of Theorem 1.1 | [`RegSynthesis.Stmt`](../BoundaryLayers/Statements/Regularity/Kernel.lean) | From Fourier coefficients to functions of the phase. |
| §6, proof of Theorem 1.1 | [`RegKernelAlgebra.Stmt`](../BoundaryLayers/Statements/Regularity/Kernel.lean) | Sums of kernels, and products with smooth functions. |
| §6, Proposition 6.2 | [`RegKernelExpansion.Stmt`](../BoundaryLayers/Statements/Regularity/Cones.lean) | Expansions of a kernel at every rational direction, and Taylor expansions at every normal which is badly approximated by rational ones. |
| §6, Proposition 6.2 | [`RegPointRational.Stmt`](../BoundaryLayers/Statements/Regularity/Point.lean) | Expansions of the homogenized data at a point with rational normal, without uniform constants. |
| §6, Proposition 6.2 | [`RegPhaseExpansion.Stmt`](../BoundaryLayers/Statements/Regularity/Phase.lean) | Expansions of a kernel with all derivatives in the phase. |
| §7, Theorem 7.1 | [`RegBallSlopeDirichlet.Stmt`](../BoundaryLayers/Statements/Regularity/Tail.lean) | The coefficient of $`\rho`$ of the boundary flux with finitely many modes. |
| §7, Theorem 7.1 | [`RegBallSlopeNeumann.Stmt`](../BoundaryLayers/Statements/Regularity/Tail.lean) | The same for the boundary values in the Neumann problem. |
| §7, (7.3) | [`RegSlowSolution.Stmt`](../BoundaryLayers/Statements/Regularity/Cones.lean) | The slowly varying solutions of the homogenized equation: existence, uniqueness, and their energies as series. |
| §7, Theorem 7.1 | [`RegConeDirichlet.Stmt`](../BoundaryLayers/Statements/Regularity/Cones.lean) | The cone formula in the Dirichlet problem, with the series for the energy and some linear part. |
| §7, Theorem 7.1 | [`RegConeNeumann.Stmt`](../BoundaryLayers/Statements/Regularity/Cones.lean) | The same in the Neumann problem. |
| §8, Lemma 8.1 | [`RegCellAnalytic.Stmt`](../BoundaryLayers/Statements/Regularity/Analytic.lean) | The correctors, the homogenized matrix and the potentials of the flux are analytic in $`\eta`$. |
| §8, Lemma 8.1 | [`RegTailAnalytic.Stmt`](../BoundaryLayers/Statements/Regularity/Analytic.lean) | The tails and the currents at a rational direction are analytic, if the inputs are. |
| §9 | [`RegCharts.Stmt`](../BoundaryLayers/Statements/Regularity/Charts.lean) | Local coordinates of the boundary, differentiability in them, and uniqueness of the continuous representative. |
| §9, (9.1) | [`RegLocalForm.Stmt`](../BoundaryLayers/Statements/Regularity/Kernel.lean) | The data in local coordinates are a smooth function plus a series of cones, with bounds which are linear in the datum. |
| §6, (6.2); §9, Lemma 9.1 | [`RegConeDerivatives.Stmt`](../BoundaryLayers/Statements/Regularity/Abstract.lean) | The derivatives of one cone, and its Lipschitz constant. |
| §9, Lemma 9.1 | [`RegConeWeak.Stmt`](../BoundaryLayers/Statements/Regularity/Abstract.lean) | The derivatives of one cone through order $`D`$ are the weak derivatives. |
| §9, Lemma 9.2 | [`RegPowerBesov.Stmt`](../BoundaryLayers/Statements/Regularity/Spaces.lean) | A function with one singular point, whose derivatives have the bounds of a homogeneous function, in Besov spaces. |
| §9, Lemma 9.2 | [`RegPowerSobolev.Stmt`](../BoundaryLayers/Statements/Regularity/Spaces.lean) | The same in Sobolev spaces. |
| §9 | [`RegSobolevSum.Stmt`](../BoundaryLayers/Statements/Regularity/Spaces.lean) | Series in $`W^{k+\theta,p}`$. |
| §9 | [`RegSpaceLipschitz.Stmt`](../BoundaryLayers/Statements/Regularity/Spaces.lean) | A series of cones is Lipschitz, and its points of differentiability. |
| §9, Theorem 1.2 | [`RegSpaceBesov.Stmt`](../BoundaryLayers/Statements/Regularity/Spaces.lean) | A series of cones in $`B^{1+D/p}_{p,\infty}`$. |
| §9, Theorem 1.2 | [`RegSpaceSobolev.Stmt`](../BoundaryLayers/Statements/Regularity/Spaces.lean) | A series of cones in $`W^{s,p}`$, $`s\lt1+D/p`$. |
| §9, after Theorem 1.2 | [`RegSpaceWeak.Stmt`](../BoundaryLayers/Statements/Regularity/Spaces.lean) | Its derivatives of order $`2\le j\le D`$ in weak $`L^{D/(j-1)}`$. |
| §9, after Theorem 1.2 | [`RegSpaceJumps.Stmt`](../BoundaryLayers/Statements/Regularity/Spaces.lean) | Its derivative for $`D=1`$. |
| §9, Theorem 1.3 | [`RegSpaceSharp.Stmt`](../BoundaryLayers/Statements/Regularity/Spaces.lean) | One kink excludes all other spaces on the critical line. |
| §9, Theorem 1.3 | [`RegSpaceNoKink.Stmt`](../BoundaryLayers/Statements/Regularity/Spaces.lean) | One more derivative without kinks. |
| §9, Proposition 9.3 | [`RegSpaceMeasure.Stmt`](../BoundaryLayers/Statements/Regularity/Spaces.lean) | The derivatives of order $`D+1`$: integrable functions without kinks, and not all measures with a kink. |
| §9, Proposition 9.3 | [`RegSpacePrincipal.Stmt`](../BoundaryLayers/Statements/Regularity/Principal.lean) | The derivatives of order $`D+1`$ as a function, point masses and principal values. |
