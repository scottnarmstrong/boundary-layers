/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Bdry.Comparison
public import BoundaryLayers.Defs.Lift.Cylinder

/-! Comparisons with physical layers on the supporting half-space. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

/-- PROOF §6.3 Neumann near part. Exact graph flux with outward normal and inward
vertical variable. The right-hand side gives the flux of Q, before taking its negative
for the curved-minus-flat difference. -/
def BdryGraphFlux.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d), 2 ≤ d →
    ∀ p ∈ boundary Ω, ∀ (ρ : ℝ) (E : Point (d - 1) →ₗᵢ[ℝ] Point d) h,
      0 < ρ → BoundaryGraph Ω.interior p (Ω.normal p) ρ E h →
      let n := Ω.normal p
      let a := inner ℝ p n
      let P := fun z t => p + E z - t • n
      ∀ Q : FluxField d m, SmoothNear (closure (halfSpace n a)) Q →
        EqOn (fluxDiv Q) 0 (halfSpace n a) →
        (∀ z ∈ Metric.ball 0 ρ, normalFlux (fun _ => n) Q (P z 0) = 0) →
        (∀ j, ContDiffOn ℝ ∞ (graphFluxPrimitive p n E h Q j) (Metric.ball 0 ρ)) ∧
        ∀ z ∈ Metric.ball 0 ρ,
          (∀ j, IntervalIntegrable
            (fun t => ∑ i, E (basis j) i • fluxRow Q i (P z t)) volume 0 (h z)) ∧
          dioGraphJacobian h z • normalFlux Ω.normal Q (P z (h z)) =
            ∑ j, derivCoord j (graphFluxPrimitive p n E h Q j) z

/-- PROOF §6.3 Neumann far part. The exact commutator for moving the flat conormal
with a cutoff into the fixed domain. The adjoint source is a divergence supported
where the cutoff and its gradient vanish. -/
def BdryFarCommute.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d), 2 ≤ d →
    ∀ (A : Coeff d m) (u ψ : Field d m) (G : FluxField d m)
        (α : Point d → ℝ) (c E : Value m),
      SmoothCoeffNear (closure Ω.interior) A →
      SmoothNear (closure Ω.interior) u → SmoothNear (closure Ω.interior) ψ →
      ContDiff ℝ ∞ G → ContDiff ℝ ∞ α →
      EqOn α 0 (tsupport G) → EqOn (fun x => fderiv ℝ α x) 0 (tsupport G) →
      EqOn (ellipticOp A u) 0 Ω.interior →
      EqOn (ellipticOp (adjoint A) ψ) (fluxDiv G) Ω.interior →
      HasBoundaryCondition .conormal (boundary Ω) Ω.normal (adjoint A) ψ 0 →
      let b := fun x => α x * inner ℝ (ψ x - c) (conormal A (Ω.normal x) u x)
      let I := fun x => ∑ i, derivCoord i α x *
        inner ℝ (ψ x - c) (flux A u i x)
      let J := fun x => ∑ i, derivCoord i α x *
        inner ℝ (u x - E) (flux (adjoint A) ψ i x)
      Integrable b (surface Ω) ∧ Integrable I (bulk Ω) ∧ Integrable J (bulk Ω) ∧
        (∫ x, b x ∂surface Ω) = (∫ x, I x ∂bulk Ω) - ∫ x, J x ∂bulk Ω

/-- PROOF §6.3 Neumann far part. Half-ball volume estimate for the depth profile of
the gradient of the layer. The constant depends only on the ambient dimension. -/
def BdryPlaneDepthMass.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C > 0,
    ∀ (p n : Point d) (ε R : ℝ), ‖n‖ = 1 → 0 < ε → ε ≤ R →
      let H := halfSpace n (inner ℝ p n) ∩ Metric.ball p R
      let f := fun x => min 1 (ε / inner ℝ n (p - x))
      Integrable f (volume.restrict H) ∧
        (∫ x in H, f x) ≤ C * R ^ (d - 1) * ε * Real.log (2 + R / ε)

/-- PROOF §§6.3–6.4 Dirichlet comparison. The physical layer family is supplied
with uniform derivative bounds through order d+8. The constant depends on these
bounds, the domain, dimensions, ellipticity and finite coefficient and cell seminorms.
It is uniform in the center, plane offset, microscopic scale and patch radius. -/
def BdryCompareDirichlet.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (ell M : ℝ)
    (χ : Corrector d m) (H : Tensor d m),
    2 ≤ d → Elliptic ell A → SmoothCoefficients A → IsCorrector A χ → 0 ≤ M →
    ∃ C > 0, ∀ (ε : ℝ) (U V : Corrector d m) (p : Point d) (r : ℝ),
      0 < ε → ε ≤ 1 → ε ≤ r → p ∈ boundary Ω →
      IsBdryCorrector Ω .dirichlet A H χ ε U →
      let n := Ω.normal p
      let a := inner ℝ p n
      let D := halfSpace n a
      (∀ k β, SmoothNear (closure D) (V k β) ∧
        EqOn (ellipticOp (oscillating A ε) (V k β)) 0 D ∧
        EqOn (V k β) (fun x => -ε • χ k β (ε⁻¹ • x)) (frontier D) ∧
        ScaledDerivBound (d + 8) ε (closure D) (M * ε) (V k β)) →
      let W : Corrector d m := fun k β x => affineCell χ ε k β x + V k β x
      ∀ y ∈ boundary Ω ∩ Metric.ball p r, ∀ β,
        let yp := p + project n (y - p)
        ‖bdryNormalFactor (oscillating A ε) U (Ω.normal y) β y -
          bdryNormalFactor (oscillating A ε) W n β yp‖ ≤
          C * (Real.sqrt ε + min 1 (r ^ 2 / ε))

/-- PROOF §6.3, used only to transfer the Neumann comparison to the boundary.
The constants, including the smallness threshold, depend on the fixed domain,
dimensions, ellipticity and the finite coefficient, cell and layer bounds. -/
def BdryNeumannInteriorComparison.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (ell M : ℝ)
    (χ : Corrector d m) (H : Tensor d m) (Φ : FluxPotential d m),
    2 ≤ d → Elliptic ell A → SmoothCoefficients A → IsCorrector A χ →
    HasFluxPotential A H χ Φ → 0 ≤ M →
    ∃ C > 0, ∃ ε₀ > 0, ∀ (ε : ℝ) (U V : Corrector d m) (p : Point d) (r : ℝ),
      0 < ε → ε ≤ 1 → ε ≤ ε₀ → ε ≤ r → r ≤ Real.sqrt ε →
      p ∈ boundary Ω →
      IsBdryCorrector Ω .conormal A H χ ε U →
      let n := Ω.normal p
      let a := inner ℝ p n
      let D := halfSpace n a
      (∀ k β, SmoothNear (closure D) (V k β) ∧
        EqOn (ellipticOp (oscillating A ε) (V k β)) 0 D ∧
        EqOn (normalFlux (fun _ => n) (flatTotalDefect A H χ ε k β (V k β)))
          0 (frontier D) ∧
        ScaledDerivBound (d + 7) ε (closure D) M (gradVec (V k β)) ∧
        (∀ x ∈ D, ‖gradVec (V k β) x‖ ≤ M * (ε / inner ℝ n (p - x)))) →
      ∀ q ∈ boundary Ω ∩ Metric.ball p r,
      ∀ x ∈ Ω.interior ∩ Metric.ball q ε, ∀ k β,
        ‖gradVec (bdryRemainder χ U ε k β - V k β) x‖ ≤
          C * (Real.sqrt ε * bdryLog ε + r ^ 2 / bdryDepth Ω x)

/-- PROOF §§6.3–6.4 Neumann comparison. The constant depends on the fixed domain,
dimensions, ellipticity, finite coefficient, cell and potential seminorms and the
supplied derivative bounds through order d+8. It is uniform in plane offset, center,
scale and radius and uses no Diophantine constant. -/
def BdryCompareNeumann.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (ell M : ℝ)
    (χ : Corrector d m) (H : Tensor d m) (Φ : FluxPotential d m),
    2 ≤ d → Elliptic ell A → SmoothCoefficients A → IsCorrector A χ →
    HasFluxPotential A H χ Φ → 0 ≤ M →
    ∃ C > 0, ∀ (ε : ℝ) (U V : Corrector d m) (p : Point d) (r : ℝ),
      0 < ε → ε ≤ 1 → ε ≤ r → p ∈ boundary Ω →
      IsBdryCorrector Ω .conormal A H χ ε U →
      let n := Ω.normal p
      let a := inner ℝ p n
      let D := halfSpace n a
      (∀ k β, SmoothNear (closure D) (V k β) ∧
        EqOn (ellipticOp (oscillating A ε) (V k β)) 0 D ∧
        EqOn (normalFlux (fun _ => n) (flatTotalDefect A H χ ε k β (V k β)))
          0 (frontier D) ∧
        ScaledDerivBound (d + 7) ε (closure D) M (gradVec (V k β)) ∧
        (∀ x ∈ D, ‖gradVec (V k β) x‖ ≤ M * (ε / inner ℝ n (p - x)))) →
      ∀ y ∈ boundary Ω ∩ Metric.ball p r, ∀ i j k β,
        let W := fun x => affineCell χ ε k β x + V k β x
        let yp := p + project n (y - p)
        ‖fderiv ℝ (U k β) y (tangent (Ω.normal y) i j) -
          fderiv ℝ W yp (tangent n i j)‖ ≤
          C * (Real.sqrt ε * bdryLog ε + min 1 (r ^ 2 / ε))

/-- PROOF §§6.3–6.4. Identify the planar conormal supplied by comparison with the
normal-slope matrix in the homogenized Dirichlet integrand, before transposing it. -/
def BdryFlatDirichletFactor.Stmt : Prop :=
  ∀ {d m : ℕ} (A : Coeff d m) (χ : Corrector d m) (V : CylinderCorrector d m)
    (n : Point d) (a ε : ℝ),
    SmoothCoefficients A → IsCorrector (adjoint A) χ → DirichletLayers A χ n V →
    0 < ε → ∀ x : Point d, inner ℝ x n = a →
      let θ := ε⁻¹ • x
      let W : Corrector d m := fun k β y =>
        affineCell χ ε k β y + ε • liftLeaf n (ε⁻¹ * a) 0 (V k β) (ε⁻¹ • y)
      ∀ β, bdryNormalFactor (oscillating (adjoint A) ε) W n β x =
        vec (fun α => (normalBlock (adjoint A θ) n * normalSlope χ V n θ) α β)

/-- PROOF §§6.3–6.4. Identify the planar tangential derivatives supplied by the
comparison with the differentiated trace in the Neumann averaging integrand. -/
def BdryFlatNeumannFactor.Stmt : Prop :=
  ∀ {d m : ℕ} (A : Coeff d m) (χ : Corrector d m) (H : Tensor d m)
    (V : CylinderCorrector d m) (n : Point d) (a ε : ℝ),
    IsCorrector (adjoint A) χ → NeumannLayers A H χ n V →
    0 < ε → ∀ x : Point d, inner ℝ x n = a →
      let θ := ε⁻¹ • x
      let W : Corrector d m := fun k β y =>
        affineCell χ ε k β y + ε • liftLeaf n (ε⁻¹ * a) 0 (V k β) (ε⁻¹ • y)
      ∀ i j k β, fderiv ℝ (W k β) x (tangent n i j) =
        fderiv ℝ (fun y => affine k β y + χ k β y + V k β (y, 0)) θ (tangent n i j)

end BoundaryLayers
