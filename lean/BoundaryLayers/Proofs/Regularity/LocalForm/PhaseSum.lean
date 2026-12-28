/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.LocalForm.Bounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Summing a uniformly dominated series of phase pairings in the local form. -/

open MeasureTheory Set Filter

noncomputable section

namespace BoundaryLayers.LocalForm

variable {I J : Type*} [Fintype I] [Fintype J]
variable {P A : Type*} [MeasurableSpace P] [Countable A]

/-- Uniform summable matrix bounds permit taking the phase pairing term by term. -/
public theorem hasSum_phase_action {μ : Measure P} {f : A → P → Vec (I × J)}
    {F : P → Vec (I × J)} {g : P → Vec J} {b : A → ℝ}
    (hi : ∀ i, Integrable (fun t => matrixContract (f i t) (g t)) μ)
    (hg : Integrable g μ) (hb : Summable b) (hbound : ∀ i t, ‖f i t‖ ≤ b i)
    (hs : ∀ t, HasSum (fun i => f i t) (F t)) :
    HasSum (fun i => ∫ t, matrixContract (f i t) (g t) ∂μ)
      (∫ t, matrixContract (F t) (g t) ∂μ) := by
  have hnorm : ∀ i t, ‖matrixContract (f i t) (g t)‖ ≤ b i * ‖g t‖ := by
    intro i t
    calc
      _ ≤ ‖matrixContract (f i t)‖ * ‖g t‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖matrixContract (I := I) (J := J)‖ * ‖f i t‖) * ‖g t‖ := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by
        calc
          _ ≤ (1 * b i) * ‖g t‖ := by gcongr <;> first | exact matrixContract_norm | exact hbound i t
          _ = _ := by rw [one_mul]
  have hsum : Summable (fun i => ∫ t, ‖matrixContract (f i t) (g t)‖ ∂μ) := by
    refine (hb.mul_right (∫ t, ‖g t‖ ∂μ)).of_nonneg_of_le
      (fun i => integral_nonneg fun t => norm_nonneg _) (fun i => ?_)
    rw [← integral_const_mul]
    exact integral_mono (hi i).norm (hg.norm.const_mul _) (hnorm i)
  have ht := hasSum_integral_of_summable_integral_norm hi hsum
  have hsum' (t : P) :
      HasSum (fun i => matrixContract (f i t) (g t)) (matrixContract (F t) (g t)) := by
    let L := (ContinuousLinearMap.apply ℝ (Vec I) (g t)).comp (matrixContract (I := I) (J := J))
    exact L.hasSum (hs t)
  rw [show (∫ t, ∑' i, matrixContract (f i t) (g t) ∂μ) =
      (∫ t, matrixContract (F t) (g t) ∂μ) from
    integral_congr_ae (Eventually.of_forall fun t => (hsum' t).tsum_eq)] at ht
  exact ht

end BoundaryLayers.LocalForm
