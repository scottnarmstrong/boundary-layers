/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Radial integration at the center for the series of cones. -/

open Set Filter MeasureTheory
open scoped Topology

namespace BoundaryLayers.Series

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A bounded radial derivative represents the quotient as an integral over the open unit interval. -/
public theorem quotient_eq_integral {f g : ℝ → V} {r M : ℝ} (hr : 0 < r)
    (hcont : ContinuousOn f (Icc 0 r))
    (hg : ContinuousOn g (Ioo 0 r)) (hb : ∀ u ∈ Ioo 0 r, ‖g u‖ ≤ M)
    (hd : ∀ u ∈ Ioo 0 r, HasDerivAt f (g u) u) :
    r⁻¹ • (f r - f 0) = ∫ t in Ioo (0 : ℝ) 1, g (t * r) := by
  let φ : ℝ → ℝ := fun t => t * r
  have hmaps : MapsTo φ (Ioo 0 1) (Ioo 0 r) := by
    intro t ht
    exact ⟨mul_pos ht.1 hr, by simpa only [one_mul] using mul_lt_mul_of_pos_right ht.2 hr⟩
  have hmaps' : MapsTo φ (Icc 0 1) (Icc 0 r) := by
    intro t ht
    exact ⟨mul_nonneg ht.1 hr.le, by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 hr.le⟩
  have hφ : Continuous φ := continuous_id.mul continuous_const
  have ha : AEStronglyMeasurable (g ∘ φ) (volume.restrict (Ioo 0 1)) :=
    (hg.comp hφ.continuousOn hmaps).aestronglyMeasurable measurableSet_Ioo
  have hb' : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), ‖(g ∘ φ) t‖ ≤ M :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht => hb (φ t) (hmaps ht)
  have hint : Integrable (g ∘ φ) (volume.restrict (Ioo 0 1)) :=
    (integrable_const M).mono' ha hb'
  have hinterval : IntervalIntegrable (fun t => r • (g ∘ φ) t) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (hint.smul r)
  have hderiv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (f ∘ φ) (r • (g ∘ φ) t) t := by
    exact (hd _ (hmaps ht)).scomp t (by simpa [φ] using (hasDerivAt_id t).mul_const r)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hcont.comp hφ.continuousOn hmaps') hderiv hinterval
  rw [intervalIntegral.integral_of_le zero_le_one,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, integral_smul] at hFTC
  have hFTC' : r • (∫ t in Ioo (0 : ℝ) 1, g (t * r)) = f r - f 0 := by
    simpa only [Function.comp_apply, φ, one_mul, zero_mul] using hFTC
  rw [← hFTC', smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

end BoundaryLayers.Series
