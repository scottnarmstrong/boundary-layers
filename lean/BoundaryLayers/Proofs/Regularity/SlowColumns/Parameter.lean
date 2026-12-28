/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowColumns.Affine
import all BoundaryLayers.Proofs.Regularity.Layer.Family

/-! Bounds for the radial and phase parameters in the slow-pair lemma. -/

noncomputable section

namespace BoundaryLayers.SlowColumns

open Set ContinuousLinearMap RegLayer

public theorem pb_phase {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {K : ℝ} {e : ℕ → ℕ} {a : E → ℝ}
    (hS : IsOpen S) (ha : PowerBound S K e a) :
    PowerBound S K e (fun x => Complex.I * (a x : ℂ)) := by
  let L : ℝ →L[ℝ] ℂ := ((lsmul ℂ ℂ (E := ℂ) Complex.I).restrictScalars ℝ).comp Complex.ofRealCLM
  have hL : ‖L‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro r
    change ‖Complex.I * (r : ℂ)‖ ≤ 1 * ‖r‖
    simp
  exact pb_clm L hL hS ha

public theorem pb_radial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ} (hK : 1 ≤ K) (b : ℕ) (Θ : Set E) :
    PowerBound (strip K b Θ) K (fun _ => 0) (fun x => (x.1 : ℂ)) := by
  let L := Complex.ofRealCLM.comp (fst ℝ ℝ E)
  have hL : ‖L‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro z
    simpa [L, Complex.norm_real] using _root_.norm_fst_le z
  apply pb_linear_coordinate L hL
  intro x hx
  have hr : (K ^ b)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hK)
  have ha : |x.1| < (K ^ b)⁻¹ := abs_lt.mpr hx.1
  change ‖(x.1 : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact ha.le.trans hr

end BoundaryLayers.SlowColumns
