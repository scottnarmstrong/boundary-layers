/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Principal
import all BoundaryLayers.Proofs.Regularity.SpacesNoKink.Weak
import all BoundaryLayers.Proofs.Regularity.Principal.Local

/-! Summability of the regular remainder. -/

open Set MeasureTheory Filter Metric Topology
open scoped ContDiff

namespace BoundaryLayers.Principal

open SpacesNoKink

variable {D : ℕ} {ι W : Type} [Countable ι]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

omit [NormedSpace ℝ W] [CompleteSpace W] in
theorem finite_compact_kernel_series (hD : 1 ≤ D) {k : ℕ} (hk : k < D)
    (a : ι → Point D) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hws : Summable w)
    {g : ι → Point D → W} (hgm : ∀ i, AEStronglyMeasurable (g i) volume)
    (hgb : ∀ i, ∀ᵐ x ∂volume, ‖g i x‖ ≤ w i * ‖x - a i‖ ^ (-(k : ℝ)))
    {s : Set (Point D)} (hsc : IsCompact s) :
    (∑' i, ∫⁻ x, ‖s.indicator (g i) x‖ₑ) ≠ ⊤ := by
  let K i := nearKernel (a i) k 1
  let I := ∫ x, nearKernel (0 : Point D) k 1 x
  have hI : 0 ≤ I := integral_nonneg (nearKernel_nonneg _ _ _)
  have hKi i := nearKernel_integrable hD hk (a i) one_pos
  let A := I + volume.real s
  have hA : 0 ≤ A := add_nonneg hI ENNReal.toReal_nonneg
  have hc : Integrable (s.indicator (fun _ : Point D => (1 : ℝ))) volume :=
    (integrable_indicator_iff hsc.measurableSet).mpr (integrableOn_const hsc.measure_lt_top.ne)
  have hnorm (i : ι) : ∀ᵐ x ∂volume, ‖s.indicator (g i) x‖ ≤ w i * (K i x + s.indicator (fun _ => 1) x) := by
    filter_upwards [hgb i] with x hx
    by_cases hx' : x ∈ s
    · rw [indicator_of_mem hx', indicator_of_mem hx']
      exact hx.trans (mul_le_mul_of_nonneg_left
        (by simpa only [Real.one_rpow] using kernel_le_near_add (a i) k one_pos x) (hw i))
    · rw [indicator_of_notMem hx', indicator_of_notMem hx', add_zero, norm_zero]
      exact mul_nonneg (hw i) (nearKernel_nonneg _ _ _ _)
  have hdom i := ((hKi i).add hc).const_mul (w i)
  have hi (i : ι) : Integrable (s.indicator (g i)) volume :=
    (hdom i).mono' ((hgm i).indicator hsc.measurableSet) (hnorm i)
  have hb i : ∫ x, ‖s.indicator (g i) x‖ ≤ w i * A := by
    calc
      _ ≤ ∫ x, w i * (K i x + s.indicator (fun _ => 1) x) :=
        integral_mono_ae (hi i).norm (hdom i) (hnorm i)
      _ = _ := by
        rw [integral_const_mul, integral_add (hKi i) hc,
          nearKernel_integral (a i) k one_pos, Real.one_rpow, mul_one,
          integral_indicator hsc.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_tsum_bound hi
    (hws.mul_right A) (fun i => mul_nonneg (hw i) hA) hb)

omit [NormedSpace ℝ W] in
theorem locallyIntegrable_kernel_series (hD : 1 ≤ D) {k : ℕ} (hk : k < D)
    (a : ι → Point D) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hws : Summable w)
    {g : ι → Point D → W} (hgm : ∀ i, AEStronglyMeasurable (g i) volume)
    (hgb : ∀ i, ∀ᵐ x ∂volume, ‖g i x‖ ≤ w i * ‖x - a i‖ ^ (-(k : ℝ))) :
    LocallyIntegrable (fun x => ∑' i, g i x) volume := by
  refine locallyIntegrable_iff.mpr fun s hs => ?_
  have hfin := finite_compact_kernel_series hD hk a hw hws hgm hgb hs
  have hi := integrable_sum (fun i => (hgm i).indicator hs.measurableSet) hfin
  refine (integrable_indicator_iff hs.measurableSet).mp ?_
  apply hi.congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ s
  · simp [indicator_of_mem hx]
  · simp [indicator_of_notMem hx]

theorem pairing_hasSum {g : ι → Point D → W} {G : Point D → W}
    (hg : ∀ i, AEStronglyMeasurable (g i) volume)
    (hs : ∀ᵐ x ∂volume, HasSum (g · x) (G x))
    (hfin : (∑' i, ∫⁻ x, ‖g i x‖ₑ) ≠ ⊤) {φ : Point D → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    HasSum (fun i => ∫ x, φ x • g i x) (∫ x, φ x • G x) := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hφ
  have hbound (i : ι) : ‖∫ x, φ x • g i x‖ₑ ≤ ENNReal.ofReal M * ∫⁻ x, ‖g i x‖ₑ := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_const_mul'' _ (hg i).enorm]
    apply lintegral_mono
    intro x
    change ‖φ x • g i x‖ₑ ≤ ENNReal.ofReal M * ‖g i x‖ₑ
    rw [enorm_smul]
    exact mul_le_mul' (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (hM x)) le_rfl
  have habs : (∑' i, ‖∫ x, φ x • g i x‖ₑ) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hbound)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  rw [sum_pairing hg hs hfin hφ hc]
  exact (Summable.of_enorm habs).hasSum

theorem pairing_kernel_series (hD : 1 ≤ D) {k : ℕ} (hk : k < D)
    (a : ι → Point D) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hws : Summable w)
    {g : ι → Point D → W} (hgm : ∀ i, AEStronglyMeasurable (g i) volume)
    (hgb : ∀ i, ∀ᵐ x ∂volume, ‖g i x‖ ≤ w i * ‖x - a i‖ ^ (-(k : ℝ)))
    {φ : Point D → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    HasSum (fun i => ∫ x, φ x • g i x) (∫ x, φ x • (∑' i, g i x)) := by
  let s := tsupport φ
  let f i := s.indicator (g i)
  have hfm (i) : AEStronglyMeasurable (f i) volume :=
    (hgm i).indicator (isClosed_tsupport _).measurableSet
  have hfin := finite_compact_kernel_series hD hk a hw hws hgm hgb hφc
  have ha : ∀ᵐ x ∂volume, ∑' i, ‖f i x‖ₑ < ⊤ := by
    apply ae_lt_top' (AEMeasurable.tsum (fun i => (hfm i).enorm))
    rw [lintegral_tsum (fun i => (hfm i).enorm)]
    exact hfin
  have hs : ∀ᵐ x ∂volume, HasSum (fun i => f i x) (∑' i, f i x) :=
    ha.mono fun x hx => (Summable.of_enorm hx.ne).hasSum
  have hzero (x : Point D) (hx : x ∉ s) := image_eq_zero_of_notMem_tsupport hx
  have he (i : ι) (x : Point D) : φ x • f i x = φ x • g i x := by
    by_cases hx : x ∈ s
    · simp [f, indicator_of_mem hx]
    · simp [hzero x hx]
  have htotal : (∫ x, φ x • (∑' i, g i x)) = ∫ x, φ x • (∑' i, f i x) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      by_cases hx : x ∈ s
      · simp [f, indicator_of_mem hx]
      · simp [hzero x hx]
  rw [htotal]
  exact (pairing_hasSum hfm hs hfin hφ hφc).congr_fun (fun i => by simp_rw [he])

end BoundaryLayers.Principal
