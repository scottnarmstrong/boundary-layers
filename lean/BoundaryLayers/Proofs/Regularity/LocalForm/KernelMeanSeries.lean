/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.LocalForm.ChartMean
public import BoundaryLayers.Proofs.Regularity.LocalForm.PhaseSum
public import BoundaryLayers.Proofs.Regularity.Series.CapCone

import all BoundaryLayers.Proofs.Regularity.LocalForm.ChartMean

/-! The averaged kernel series in the local form. -/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.LocalForm

variable {D d : ℕ} {I J : Type} [Fintype I] [Fintype J]

/-- The matrix action averaged over the phase. -/
@[expose] public def phaseAction (f : Point d → Vec (I × J)) (v : Point d → Vec J) : Vec I :=
  ∫ t, matrixContract (f t) (v t) ∂torus d

private theorem matrix_entry (A : Vec (I × J)) (v : Vec J) (i : I) :
    matrixContract A v i = ∑ j, A (i, j) * v j := rfl

public theorem phaseAction_kernel {K : Point d → Point d → Vec (I × J)}
    {g : BoundaryInput d J} {n x : Point d}
    (hi : Integrable (fun t => matrixContract (K n t) (g (x, t))) (torus d)) :
    phaseAction (K n) (fun t => g (x, t)) = kernelMean K g n x := by
  ext i
  let L : Vec I →L[ℝ] ℝ := EuclideanSpace.proj i
  change L (∫ t, matrixContract (K n t) (g (x, t)) ∂torus d) = _
  rw [← L.integral_comp_comm hi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => matrix_entry (K n t) (g (x, t)) i

private theorem integrable_phase {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Point d → F} (hf : Continuous f) : Integrable f (torus d) := by
  have : IsProbabilityMeasure (torus d) := ⟨StageInterior.torus_univ⟩
  obtain ⟨S, hS, hμ⟩ := phase_compact d
  have hm : (torus d).restrict S = torus d := Measure.restrict_eq_self_of_ae_mem hμ
  rw [← hm]
  exact hf.continuousOn.integrableOn_compact hS

/-- The phase slice of a cap term is smooth, including at the pole and on the opposite hemisphere. -/
public theorem cap_phase_smooth {ν n : Point (D + 1)}
    {e : Point D →ₗᵢ[ℝ] Point (D + 1)} {B : (ℝ × Point D) × Point (D + 1) → Vec (I × J)}
    (hB : ContDiffOn ℝ ∞ B (polarDomain (Point D) ×ˢ univ)) :
    ContDiff ℝ ∞ (fun t => capCone ν e (fun z => B (z, t)) n) := by
  classical
  simp only [capCone]
  split_ifs
  · let y := e.toContinuousLinearMap.adjoint n
    by_cases hy : y = 0
    · have hz : (fun t => cone 0 (fun z => B (z, t)) y) =
          (fun _ : Point (D + 1) => (0 : Vec (I × J))) := by
        funext t
        simp [cone, hy]
      change ContDiff ℝ ∞ (fun t => cone 0 (fun z => B (z, t)) y)
      rw [hz]
      exact contDiff_const
    have hp := Series.coneCoords_mem hy
    have hs : ContDiff ℝ ∞ (fun t => B ((‖y‖, ‖y‖⁻¹ • y), t)) := by
      rw [← contDiffOn_univ]
      exact hB.comp ((contDiff_const.prodMk contDiff_id).contDiffOn) (fun _ _ => ⟨hp, mem_univ _⟩)
    change ContDiff ℝ ∞ (fun t => cone 0 (fun z => B (z, t)) y)
    have hh : ContDiff ℝ ∞ (fun t : Point (D + 1) => ‖y‖ • B ((‖y‖, ‖y‖⁻¹ • y), t)) :=
      (contDiff_const (c := ‖y‖)).smul hs
    simpa only [cone, sub_zero] using hh
  · exact contDiff_const

/-- The averaged cap terms sum to the kernel mean minus its smooth kernel part. -/
public theorem hasSum_kernel_phase
    {C : ℕ → ℕ → ℝ} {e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)}
    {K₀ : Point (D + 1) × Point (D + 1) → Vec (I × J)}
    {B : (Fin (D + 1) → ℤ) → (ℝ × Point D) × Point (D + 1) → Vec (I × J)}
    {K : Point (D + 1) → Point (D + 1) → Vec (I × J)}
    (hK : KernelSeries C e K₀ B K) {g : BoundaryInput (D + 1) J} (hg : SmoothDatum g)
    {n x : Point (D + 1)} (hn : ‖n‖ = 1) :
    HasSum (fun k : {k : Fin (D + 1) → ℤ // PrimitiveVector k} =>
      phaseAction (fun t => capCone (direction k.1) (e k.1) (fun z => B k.1 (z, t)) n)
        (fun t => g (x, t)))
      (kernelMean K g n x - phaseAction (fun t => K₀ (n, t)) (fun t => g (x, t))) := by
  classical
  let A := {k : Fin (D + 1) → ℤ // PrimitiveVector k}
  let f (k : A) (t : Point (D + 1)) :=
    capCone (direction k.1) (e k.1) (fun z => B k.1 (z, t)) n
  let v : Point (D + 1) → Vec J := fun t => g (x, t)
  let b (k : A) := |C 0 (D + 3)| * (‖lattice k.1‖ ^ (D + 3))⁻¹
  have hb : Summable b := (summable_height (D + 1)).mul_left _
  have hv : Continuous v := hg.1.continuous.comp (continuous_const.prodMk continuous_id)
  have hi (k : A) : Integrable (fun t => matrixContract (f k t) (v t)) (torus (D + 1)) :=
    integrable_phase ((matrixContract.continuous.comp (cap_phase_smooth (hK.profile k.1 k.2)).continuous).clm_apply hv)
  have hbound (k : A) (t : Point (D + 1)) : ‖f k t‖ ≤ b k := by
    unfold f
    rw [capCone]
    split_ifs
    · let y := (e k.1).toContinuousLinearMap.adjoint n
      have hry : ‖y‖ ≤ 1 := by
        have h := (e k.1).toContinuousLinearMap.adjoint.le_opNorm n
        rw [ContinuousLinearMap.adjoint.norm_map, hn, mul_one] at h
        exact h.trans ((e k.1).toContinuousLinearMap.opNorm_le_bound zero_le_one
          (fun z => by simp [(e k.1).norm_map]))
      by_cases hy : y = 0
      · simp [cone, y, hy, b, mul_nonneg]
      · have h := hK.profile_bound k.1 k.2 0 (D + 3)
          ((‖y‖, ‖y‖⁻¹ • y), t) ⟨Series.coneCoords_mem hy, mem_univ _⟩
        rw [norm_iteratedFDeriv_zero] at h
        change ‖cone 0 (fun z => B k.1 (z, t)) y‖ ≤ _
        rw [cone, sub_zero, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
        exact ((mul_le_mul_of_nonneg_right hry (norm_nonneg _)).trans_eq (one_mul _)).trans
          (h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
    · simp [b, mul_nonneg]
  have hs := hasSum_phase_action hi (integrable_phase hv) hb hbound (fun t => hK.hasSum n hn t)
  have h0c : Continuous (fun t => K₀ (n, t)) := by
    have hnd : n ∈ shell (D + 1) := by norm_num [shell, hn]
    exact continuousOn_univ.mp (hK.smooth.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨hnd, mem_univ _⟩))
  have h0i : Integrable (fun t => matrixContract (K₀ (n, t)) (v t)) (torus (D + 1)) :=
    integrable_phase ((matrixContract.continuous.comp h0c).clm_apply hv)
  let F (t : Point (D + 1)) := matrixContract (K n t - K₀ (n, t)) (v t)
  have hpt (t : Point (D + 1)) : HasSum (fun i => matrixContract (f i t) (v t)) (F t) :=
    ((ContinuousLinearMap.apply ℝ (Vec I) (v t)).comp matrixContract).hasSum (hK.hasSum n hn t)
  have hdiffi : Integrable F (torus (D + 1)) := by
    have hm : AEStronglyMeasurable (fun t => ∑' i : A, matrixContract (f i t) (v t))
        (torus (D + 1)) := AEStronglyMeasurable.tsum (fun i => (hi i).aestronglyMeasurable)
    have he : (fun t => ∑' i : A, matrixContract (f i t) (v t)) =ᵐ[torus (D + 1)] F :=
      Filter.Eventually.of_forall (fun t => (hpt t).tsum_eq)
    refine ((integrable_phase hv).norm.const_mul (∑' i, b i)).mono'
      (hm.congr he) (Filter.Eventually.of_forall fun t => ?_)
    have hn' : ‖F t‖ ≤ ∑' i, b i * ‖v t‖ := by
      rw [← (hpt t).tsum_eq]
      apply tsum_of_norm_bounded (hb.mul_right (‖v t‖)).hasSum
      intro i
      refine ((matrixContract (I := I) (J := J)).le_opNorm₂ (f i t) (v t)).trans ?_
      calc
        _ ≤ (1 * b i) * ‖v t‖ := by gcongr <;> first | exact matrixContract_norm | exact hbound i t
        _ = _ := by rw [one_mul]
    simpa only [tsum_mul_right] using hn'
  have hki : Integrable (fun t => matrixContract (K n t) (v t)) (torus (D + 1)) :=
    (hdiffi.add h0i).congr (Filter.Eventually.of_forall fun t => by
      change F t + matrixContract (K₀ (n, t)) (v t) = _
      simp [F, map_sub, sub_apply])
  have hEq : (∫ t, F t ∂torus (D + 1)) =
      kernelMean K g n x - phaseAction (fun t => K₀ (n, t)) v := by
    simp only [F, map_sub, sub_apply]
    rw [integral_sub hki h0i, ← phaseAction_kernel hki]
    rfl
  exact hEq ▸ hs

end BoundaryLayers.LocalForm
