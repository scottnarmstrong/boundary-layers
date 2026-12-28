/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Spaces
import Mathlib.Analysis.Normed.Group.Tannery
import all BoundaryLayers.Proofs.Regularity.Cone.Derivatives

/-! The differentiable part of the cone series. -/

public section

open Filter Set
open scoped ContDiff Topology

namespace BoundaryLayers.SpacesSharp

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem differentiableAt_of_sum {ι : Type} {f : ι → E → V} {S : E → V}
    {M : ι → ℝ} (hM : Summable M) (hM₀ : ∀ i, 0 ≤ M i) (hlip : ∀ i x y, ‖f i x - f i y‖ ≤ M i * ‖x - y‖)
    (x : E) (hd : ∀ i, DifferentiableAt ℝ (f i) x)
    (hs : ∀ y, HasSum (fun i => f i y) (S y)) : DifferentiableAt ℝ S x := by
  let A i := fderiv ℝ (f i) x
  have hA i : ‖A i‖ ≤ M i := (hd i).hasFDerivAt.le_of_lip' (hM₀ i) (Eventually.of_forall (fun y => hlip i y x))
  have hAs : Summable A := hM.of_norm_bounded hA
  let e (y : E) (i : ι) := ‖y - x‖⁻¹ • (f i y - f i x - A i (y - x))
  have helim i : Tendsto (e · i) (𝓝 x) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h := (hasFDerivAt_iff_tendsto.mp (hd i).hasFDerivAt).eventually_lt_const hε
    filter_upwards [h] with y hy
    simpa only [e, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      using hy
  have heb (y : E) (i : ι) : ‖e y i‖ ≤ 2 * M i := by
    have hMi : 0 ≤ M i := (norm_nonneg _).trans (hA i)
    by_cases hy : y = x
    · subst y
      simpa [e] using mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hMi
    calc
      ‖e y i‖ ≤ ‖y - x‖⁻¹ * (‖f i y - f i x‖ + ‖A i (y - x)‖) := by
        dsimp only [e]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
        gcongr
        exact norm_sub_le _ _
      _ ≤ ‖y - x‖⁻¹ * (M i * ‖y - x‖ + M i * ‖y - x‖) := by
        gcongr
        · exact hlip i y x
        · exact (A i).le_of_opNorm_le (hA i) _
      _ = 2 * M i := by field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)]
                        ring
  have ht := tendsto_tsum_of_dominated_convergence (hM.mul_left 2) helim
    (Eventually.of_forall heb)
  have heq (y : E) : (∑' i, e y i) = ‖y - x‖⁻¹ • (S y - S x - (∑' i, A i) (y - x)) := by
    have hEval := (ContinuousLinearMap.apply ℝ V (y - x)).hasSum hAs.hasSum
    exact (((hs y).sub (hs x)).sub hEval |>.const_smul _).tsum_eq
  simp only [heq, tsum_zero] at ht
  apply (hasFDerivAt_iff_tendsto.mpr ?_ : HasFDerivAt S (∑' i, A i) x).differentiableAt
  simpa only [Function.comp_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    norm_zero] using tendsto_norm.comp ht

end BoundaryLayers.SpacesSharp
