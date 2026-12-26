/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Bdry.Comparison

/-! Estimate for the far physical-layer term. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

/-- PROOF §6.3 Neumann interior comparison. Bound the two volume terms in
BdryFarCommute using one mean on the tangent half-ball. The constant depends only
on the dimensions. The sizes of the layer, cutoff and adjoint are factored out. -/
def BdryFarLayerBound.Stmt : Prop :=
  ∀ {d m : ℕ}, 2 ≤ d → ∃ C > 0,
    ∀ (Ω : Domain d) (A : Coeff d m) (v ψ : Field d m) (α : Point d → ℝ)
      (p n : Point d) (ε R L M N : ℝ) (c : Value m),
      ‖n‖ = 1 → 0 < ε → ε ≤ R → 0 ≤ L → 0 ≤ M → 0 ≤ N →
      let D := halfSpace n (inner ℝ p n)
      let S := Metric.ball p (2 * R) \ Metric.ball p R
      let E := volumeMean (D ∩ Metric.ball p (2 * R)) v
      Ω.interior ⊆ D →
      SmoothCoeffNear (closure Ω.interior) A →
      SmoothNear (closure D) v → SmoothNear (closure Ω.interior) ψ →
      ContDiff ℝ ∞ α →
      EqOn (fderiv ℝ α) 0 (Ω.interior \ S) →
      (∀ x ∈ Ω.interior ∩ S, ∀ i j γ β, |A x i j γ β| ≤ L) →
      (∀ x ∈ Ω.interior ∩ S, ‖fderiv ℝ α x‖ ≤ M / R ∧
        ‖ψ x - c‖ ≤ N * R ^ (1 - (d : ℝ)) ∧
        ‖gradVec ψ x‖ ≤ N * R ^ (-(d : ℝ))) →
      (∀ x ∈ D ∩ Metric.ball p (2 * R),
        ‖gradVec v x‖ ≤ L * min 1 (ε / inner ℝ n (p - x))) →
      let I := fun x => ∑ i, derivCoord i α x * inner ℝ (ψ x - c) (flux A v i x)
      let J := fun x => ∑ i, derivCoord i α x * inner ℝ (v x - E) (flux (adjoint A) ψ i x)
      Integrable v (volume.restrict (D ∩ Metric.ball p (2 * R))) ∧
      Integrable I (bulk Ω) ∧ Integrable J (bulk Ω) ∧
        |∫ x, I x ∂bulk Ω| + |∫ x, J x ∂bulk Ω| ≤
          C * L ^ 2 * M * N * (ε / R) * Real.log (2 + R / ε)

end BoundaryLayers
