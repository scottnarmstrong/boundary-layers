/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Surface
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! The strip cutoff used in SLN L2482–2485, for the strip of SLN L2214–2220.
Smoothing a clipped distance profile with a positive kernel preserves the Lipschitz bound
and keeps both prescribed constant regions. -/

open MeasureTheory Set Metric ContinuousLinearMap
open scoped ContDiff Convolution ENNReal NNReal

noncomputable section

namespace BoundaryLayers

private theorem mollified_profile {d : ℕ} (b : ContDiffBump (0 : Point d))
    {g : Point d → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    (hlo : ∀ x, 0 ≤ g x) (hhi : ∀ x, g x ≤ 1) :
    let ζ := b.normed volume ⋆[lsmul ℝ ℝ, volume] g
    ContDiff ℝ ∞ ζ ∧ LipschitzWith L ζ ∧ ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1 := by
  let k := b.normed (volume : Measure (Point d))
  let ζ := k ⋆[lsmul ℝ ℝ, volume] g
  change ContDiff ℝ ∞ ζ ∧ LipschitzWith L ζ ∧ ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1
  have hk : Integrable k := b.integrable_normed
  have hk₁ : ∫ t, k t = 1 := b.integral_normed
  have hkg (x : Point d) : Integrable (fun t => k t * g (x - t)) := by
    have hc : Continuous (fun t => k t * g (x - t)) := by
      exact b.continuous_normed.mul (hg.continuous.comp (continuous_const.sub continuous_id))
    have hcs : HasCompactSupport (k * fun t => g (x - t)) :=
      (b.hasCompactSupport_normed (μ := volume)).mul_right
    exact hc.integrable_of_hasCompactSupport hcs
  have hζ (x : Point d) : ζ x = ∫ t, k t * g (x - t) := by
    simp [ζ, convolution_def, smul_eq_mul]
  refine ⟨b.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    b.contDiff_normed hg.continuous.locallyIntegrable, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [hζ, hζ, Real.dist_eq, ← Real.norm_eq_abs, ← integral_sub (hkg x) (hkg y)]
    calc
      ‖∫ t, (k t * g (x - t) - k t * g (y - t))‖ ≤
          ∫ t, ‖k t * g (x - t) - k t * g (y - t)‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ t, k t * ((L : ℝ) * dist x y) := by
        refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
          (hk.mul_const _) (.of_forall fun t => ?_)
        change ‖k t * g (x - t) - k t * g (y - t)‖ ≤ k t * ((L : ℝ) * dist x y)
        rw [← mul_sub, norm_mul, Real.norm_eq_abs (k t), abs_of_nonneg (b.nonneg_normed t)]
        apply mul_le_mul_of_nonneg_left _ (b.nonneg_normed t)
        simpa only [← Real.dist_eq, Real.norm_eq_abs, dist_sub_right] using hg.dist_le_mul (x - t) (y - t)
      _ = (L : ℝ) * dist x y := by rw [integral_mul_const, hk₁, one_mul]
  · intro x
    rw [hζ]
    refine ⟨integral_nonneg fun t => mul_nonneg (b.nonneg_normed t) (hlo _), ?_⟩
    rw [← hk₁]
    exact integral_mono (hkg x) hk fun t => by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hhi (x - t)) (b.nonneg_normed t)

public theorem CollarCutoff.proof : CollarCutoff.Stmt := by
  intro d Ω hd
  refine ⟨1, one_pos, 2, by norm_num, ?_⟩
  intro D n hD ε hε hερ
  by_cases hs : (frontier D).Nonempty
  · let δ := fun x => infDist x (frontier D)
    let L : ℝ≥0 := ⟨2 / ε, by positivity⟩
    let g := fun x => min 1 (max 0 ((L : ℝ) * δ x - 5 / 2))
    have hδ : LipschitzWith 1 δ := lipschitz_infDist_pt _
    have hg : LipschitzWith L g := by
      apply LipschitzWith.const_min
      apply LipschitzWith.const_max
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_sub_right, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg L.coe_nonneg]
      apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
      simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using hδ.dist_le_mul x y
    let b : ContDiffBump (0 : Point d) := ⟨ε / 8, ε / 4, by positivity, by linarith⟩
    let ζ := b.normed volume ⋆[lsmul ℝ ℝ, volume] g
    obtain ⟨hζ, hζL, hζrange⟩ := mollified_profile b hg
      (fun _ => le_min zero_le_one (le_max_left _ _)) (fun _ => min_le_left _ _)
    have hdistance (x : Point d) : ENNReal.ofReal (δ x) = infEDist x (frontier D) :=
      ENNReal.ofReal_toReal (infEDist_ne_top hs)
    have hzero (x : Point d) (hx : δ x ≤ ε) (y : Point d) (hy : y ∈ ball x b.rOut) :
        g y = 0 := by
      have hy' : dist y x < ε / 4 := hy
      have hyδ := infDist_le_infDist_add_dist (x := y) (y := x) (s := frontier D)
      have hy_le : δ y ≤ 5 * ε / 4 := by dsimp [δ] at hx ⊢; linarith
      have hmul : (2 / ε) * δ y ≤ 5 / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hε]
        linarith
      change min 1 (max 0 ((2 / ε) * δ y - 5 / 2)) = 0
      rw [max_eq_left (sub_nonpos.mpr hmul), min_eq_right zero_le_one]
    have hone (x : Point d) (hx : 2 * ε ≤ δ x) (y : Point d) (hy : y ∈ ball x b.rOut) :
        g y = 1 := by
      have hy' : dist x y < ε / 4 := by rw [dist_comm]; exact hy
      have hyδ := infDist_le_infDist_add_dist (x := x) (y := y) (s := frontier D)
      have hy_le : 7 * ε / 4 ≤ δ y := by dsimp [δ] at hx ⊢; linarith
      have hmul : 7 / 2 ≤ (2 / ε) * δ y := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hε]
        linarith
      change min 1 (max 0 ((2 / ε) * δ y - 5 / 2)) = 1
      exact min_eq_left ((show 1 ≤ (2 / ε) * δ y - 5 / 2 by linarith).trans (le_max_right _ _))
    refine ⟨ζ, ⟨univ, isOpen_univ, subset_univ _, hζ.contDiffOn⟩,
      fun x _ => ⟨(hζrange x).1, (hζrange x).2, norm_fderiv_le_of_lipschitz ℝ hζL⟩, ?_, ?_⟩
    · intro x hx
      have hxδ : δ x ≤ ε := by
        rcases hx with hx | hx
        · exact (infDist_zero_of_mem hx).le.trans (by simpa using hε.le)
        · have hlt : ENNReal.ofReal (δ x) < ENNReal.ofReal ε := (hdistance x).symm ▸ hx.2
          exact (lt_of_not_ge fun h => hlt.not_ge (ENNReal.ofReal_le_ofReal h)).le
      have hz := hzero x hxδ
      exact (b.normed_convolution_eq_right
        (fun y hy => (hz y hy).trans (hz x (mem_ball_self b.rOut_pos)).symm)).trans
          (hz x (mem_ball_self b.rOut_pos))
    · intro x hx
      have hxδ : 2 * ε ≤ δ x := by
        have hn : ¬ infEDist x (frontier D) < ENNReal.ofReal (2 * ε) :=
          fun h => hx.2 ⟨hx.1, h⟩
        rw [← hdistance] at hn
        exact (ENNReal.ofReal_le_ofReal_iff (infDist_nonneg (x := x) (s := frontier D))).mp (le_of_not_gt hn)
      have ho := hone x hxδ
      exact (b.normed_convolution_eq_right
        (fun y hy => (ho y hy).trans (ho x (mem_ball_self b.rOut_pos)).symm)).trans
          (ho x (mem_ball_self b.rOut_pos))
  · have he : frontier D = ∅ := not_nonempty_iff_eq_empty.mp hs
    refine ⟨fun _ => 1, ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩,
      fun x _ => ⟨zero_le_one, le_rfl, ?_⟩, ?_, fun _ _ => rfl⟩
    · simpa using (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε.le)
    · simp [he, boundaryStrip, EqOn]

end BoundaryLayers
