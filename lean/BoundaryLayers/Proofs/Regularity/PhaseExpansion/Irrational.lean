/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Phase
import all BoundaryLayers.Proofs.Regularity.PhaseExpansion.Derivative
import all BoundaryLayers.Proofs.Regularity.PhaseExpansion.IrrationalBase
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-! Differentiability at irrational normals in every phase derivative. -/

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace BoundaryLayers.PhaseExpansionProof

variable {D : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

private def radialSeq (j : ℕ) : ℝ := 1 / ((j : ℝ) + 2)

private theorem radialSeq_pos (j : ℕ) : 0 < radialSeq j := by unfold radialSeq; positivity

private theorem radialSeq_half (j : ℕ) : radialSeq j ≤ 1 / 2 := by
  unfold radialSeq
  gcongr
  linarith [Nat.cast_nonneg (α := ℝ) j]

private theorem radialSeq_tendsto : Tendsto radialSeq atTop (𝓝 0) := by
  unfold radialSeq
  simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)

private theorem nearPoint_norm_dist {ν w : Point (D + 1)} (hν : ‖ν‖ = 1) (hw : ‖w‖ = 1)
    (ho : inner ℝ ν w = 0) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) :
    ‖nearPoint ν w r‖ = 1 ∧ ‖nearPoint ν w r - ν‖ ≤ 2 * r := by
  have hs : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hsq := Real.sq_sqrt hs
  refine ⟨?_, ?_⟩
  · have h := norm_add_sq_real (√(1 - r ^ 2) • ν) (r • w)
    rw [real_inner_smul_left, real_inner_smul_right, ho, mul_zero, mul_zero, mul_zero,
      add_zero, norm_smul, norm_smul, hν, hw, mul_one, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hr, hsq] at h
    change ‖nearPoint ν w r‖ ^ 2 = 1 - r ^ 2 + r ^ 2 at h
    nlinarith [norm_nonneg (nearPoint ν w r)]
  · have hle : √(1 - r ^ 2) ≤ 1 := (Real.sqrt_le_iff).2 ⟨by norm_num, by nlinarith⟩
    have habs : |√(1 - r ^ 2) - 1| ≤ r := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      nlinarith [mul_nonneg (Real.sqrt_nonneg (1 - r ^ 2)) (sub_nonneg.mpr hle)]
    have he : nearPoint ν w r - ν = (√(1 - r ^ 2) - 1) • ν + r • w := by
      simp only [nearPoint, sub_smul, one_smul]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hν, hw, mul_one, mul_one, Real.norm_eq_abs, Real.norm_of_nonneg hr]
    linarith

omit [CompleteSpace W] in
private theorem normal_limit {K : Point (D + 1) → Point (D + 1) → W}
    {ν w : Point (D + 1)} (hν : ‖ν‖ = 1) (hw : ‖w‖ = 1) (ho : inner ℝ ν w = 0)
    {L : NormalLinear D W} (hLν : L ν = 0) (hL : NormalRemainder K ν L 0) :
    TendstoUniformly (fun j : ℕ => fun y =>
      (radialSeq j)⁻¹ • (K (nearPoint ν w (radialSeq j)) y - K ν y)) (L w) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hL (ε / 4) (by positivity)
  filter_upwards [radialSeq_tendsto.eventually_lt_const (show 0 < δ / 2 by positivity)] with j hj y
  let r := radialSeq j
  have hr : 0 < r := radialSeq_pos j
  have hnear := nearPoint_norm_dist hν hw ho hr.le (radialSeq_half j)
  have hdr : ‖nearPoint ν w r - ν‖ ≤ δ := hnear.2.trans (by linarith)
  have ha := h _ hnear.1 hdr y
  rw [norm_iteratedFDeriv_zero] at ha
  have hl : L (nearPoint ν w r - ν) y = r • L w y := by
    have he : nearPoint ν w r - ν = (√(1 - r ^ 2) - 1) • ν + r • w := by
      simp only [nearPoint, sub_smul, one_smul]
      abel
    rw [he, map_add, map_smul, hLν, smul_zero, zero_add, map_smul, Pi.smul_apply]
  rw [hl] at ha
  rw [dist_comm, dist_eq_norm]
  change ‖r⁻¹ • (K (nearPoint ν w r) y - K ν y) - L w y‖ < ε
  have he : r⁻¹ • (K (nearPoint ν w r) y - K ν y) - L w y =
      r⁻¹ • (K (nearPoint ν w r) y - K ν y - r • L w y) := by
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rw [he, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_left hnear.2 (by positivity)))
    (by positivity)).trans_lt ?_
  calc
    _ = ε / 2 := by
      field_simp
      norm_num
    _ < ε := by linarith

omit [CompleteSpace W] in
private theorem normal_compatible {K : Point (D + 1) → Point (D + 1) → W}
    {ν : Point (D + 1)} (hν : ‖ν‖ = 1)
    (hK : ∀ n, ‖n‖ = 1 → TorusSmooth (K n))
    {L : NormalLinear D W} {L' : NormalLinear D (Point (D + 1) →L[ℝ] W)}
    (hLν : L ν = 0) (hLν' : L' ν = 0)
    (hL : NormalRemainder K ν L 0) (hL' : NormalRemainder (fun n => fderiv ℝ (K n)) ν L' 0) :
    ∀ w y, HasFDerivAt (L w) (L' w y) y := by
  have hunit (w : Point (D + 1)) (hw : ‖w‖ = 1) (ho : inner ℝ ν w = 0)
      (y : Point (D + 1)) : HasFDerivAt (L w) (L' w y) y := by
    have hd j := (nearPoint_norm_dist hν hw ho (radialSeq_pos j).le (radialSeq_half j)).1
    refine hasFDerivAt_of_tendstoUniformly (normal_limit hν hw ho hLν' hL') (fun j z => ?_)
      (fun z => (normal_limit hν hw ho hLν hL).tendsto_at z) y
    exact (((hK _ (hd j)).1.differentiable (by simp) z).hasFDerivAt.fun_sub
      ((hK _ hν).1.differentiable (by simp) z).hasFDerivAt).const_smul _
  intro w y
  let v := w - inner ℝ ν w • ν
  have ho : inner ℝ ν v = 0 := by
    simp [v, inner_sub_right, real_inner_smul_right, hν]
  have hl : L v = L w := by simp [v, hLν]
  have hl' : L' v = L' w := by simp [v, hLν']
  rw [← hl, ← hl']
  by_cases hv : v = 0
  · simpa only [hv, map_zero, Pi.zero_apply, ← Pi.zero_def] using (hasFDerivAt_const (0 : W) y)
  let θ := ‖v‖⁻¹ • v
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hθ : ‖θ‖ = 1 := by
    rw [show θ = ‖v‖⁻¹ • v from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  have hθo : inner ℝ ν θ = 0 := by simp [θ, real_inner_smul_right, ho]
  have he : v = ‖v‖ • θ := by simp [θ, smul_smul, mul_inv_cancel₀ hpos.ne']
  have h₁ : L v = ‖v‖ • L θ := (congrArg L he).trans (L.map_smul _ _)
  have h₂ : L' v y = ‖v‖ • L' θ y := congrFun ((congrArg L' he).trans (L'.map_smul _ _)) y
  rw [h₁, h₂]
  exact (hunit θ hθ hθo y).const_smul _

private theorem normal_all (hD : 1 ≤ D) {C e K₀ B K} (he : IsFrame e)
    (hK : KernelSeries (D := D) (W := W) C e K₀ B K)
    {ν : Point (D + 1)} (hν : ‖ν‖ = 1)
    (hirr : ∀ k, PrimitiveVector k → ν ≠ direction k)
    {L : NormalLinear D W} (hLν : L ν = 0) (hL : NormalRemainder K ν L 0)
    (s : ℕ) : (∀ w, ContDiff ℝ s (L w)) ∧ NormalRemainder K ν L s := by
  induction s generalizing W C with
  | zero =>
    obtain ⟨hKs, hK'⟩ := kernel_phase_deriv hK
    obtain ⟨L', hLν', _, hL'⟩ := normal_base hD he hK' hν hirr
    have hdiff := normal_compatible hν hKs hLν hLν' hL hL'
    exact ⟨fun w => contDiff_zero.mpr
      (show Differentiable ℝ (L w) from fun y => (hdiff w y).differentiableAt).continuous, hL⟩
  | succ s ih =>
    obtain ⟨hKs, hK'⟩ := kernel_phase_deriv hK
    obtain ⟨L', hLν', _, hL'⟩ := normal_base hD he hK' hν hirr
    have hdiff := normal_compatible hν hKs hLν hLν' hL hL'
    have heq (w) : fderiv ℝ (L w) = L' w := funext fun y => (hdiff w y).fderiv
    obtain ⟨hs, hr⟩ := ih hK' hLν' hL'
    refine ⟨fun w => ?_, ?_⟩
    · rw [Nat.cast_succ, contDiff_succ_iff_fderiv, heq w]
      exact ⟨fun y => (hdiff w y).differentiableAt, by simp, hs w⟩
    · intro ε hε
      obtain ⟨δ, hδ, hb⟩ := hr ε hε
      refine ⟨δ, hδ, fun n hn hd y => ?_⟩
      have hf : fderiv ℝ (fun t => K n t - K ν t - L (n - ν) t) =
          fun t => fderiv ℝ (K n) t - fderiv ℝ (K ν) t - L' (n - ν) t := by
        funext t
        have h₁ := (hKs _ hn).1.differentiable (by simp) t
        have h₂ := (hKs _ hν).1.differentiable (by simp) t
        rw [fderiv_fun_sub (h₁.fun_sub h₂) (hdiff (n - ν) t).differentiableAt,
          fderiv_fun_sub h₁ h₂, heq]
      rw [← norm_iteratedFDeriv_fderiv, hf]
      exact hb n hn hd y

private theorem irrational_phase (hD : 1 ≤ D) {C e K₀ B K} (he : IsFrame e)
    (hK : KernelSeries (D := D) (W := W) C e K₀ B K)
    {ν : Point (D + 1)} (hν : ‖ν‖ = 1)
    (hirr : ∀ k, PrimitiveVector k → ν ≠ direction k) :
    PhaseDifferentiableAt K ν := by
  obtain ⟨L, hLν, hp, hL⟩ := normal_base hD he hK hν hirr
  have h := normal_all hD he hK hν hirr hLν hL
  exact ⟨L, fun w => ⟨contDiff_all_iff_nat.mpr (fun s => (h s).1 w) (⊤ : ℕ∞), hp w⟩,
    fun s => (h s).2⟩

end BoundaryLayers.PhaseExpansionProof
