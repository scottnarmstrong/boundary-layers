/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.ModePairLimit

/-! A depth majorant for the sum of the potential and gradient pairings. -/

open MeasureTheory Set

namespace BoundaryLayers.ConeGreen

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]

local notation "depth" => (volume.restrict (Ioi (0 : ℝ)))

public theorem split_pair_integral_bound {u p q : ℝ → U}
    (hu : AEStronglyMeasurable u depth) (hp : MemLp p 2 depth)
    (hq : IntegrableOn q (Ioi 0)) (hq₂ : MemLp q 2 depth)
    {M P Q B : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ᵐ t ∂depth, ‖u t‖ ≤ M)
    (hP : Real.sqrt (∫ t in Ioi (0 : ℝ), ‖p t‖ ^ 2) ≤ P)
    (hQ : (∫ t in Ioi (0 : ℝ), ‖q t‖) ≤ Q)
    (hB : Real.sqrt (∫ t in Ioi (0 : ℝ), ‖q t‖ ^ 2) ≤ B) :
    IntegrableOn (fun t => inner ℂ (u t + p t) (q t)) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), ‖inner ℂ (u t + p t) (q t)‖) ≤ M * Q + P * B := by
  have h₁ := integrable_inner_of_bounded_left hu hM hq
  have h₂ := square_inner_integral_bound hp hq₂
  simp only [inner_add_left]
  refine ⟨h₁.add h₂.1, ?_⟩
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), ‖inner ℂ (u t) (q t)‖ + ‖inner ℂ (p t) (q t)‖ :=
      integral_mono (h₁.add h₂.1).norm (h₁.norm.add h₂.1.norm) fun t => norm_add_le _ _
    _ ≤ _ := by
      rw [integral_add h₁.norm h₂.1.norm]
      apply add_le_add (mode_inner_integral_bound hM₀ hu hM hq hQ)
      exact h₂.2.trans (mul_le_mul hP hB (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hP))

end BoundaryLayers.ConeGreen
