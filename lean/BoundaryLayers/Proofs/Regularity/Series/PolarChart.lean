/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Series.CapGeometry
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Uniform bounds for the forward polar chart for the series of cones. -/

open Set Metric
open scoped ContDiff

namespace BoundaryLayers.Series

variable {D : ℕ}

private abbrev FrameData (D : ℕ) := Point (D + 1) × (Point D →L[ℝ] Point (D + 1))
private abbrev Polar (D : ℕ) := ℝ × Point D

private noncomputable def allCaps (w : FrameData D × Polar D) : Point (D + 1) :=
  √(1 - ‖w.2.1 • w.2.2‖ ^ 2) • w.1.1 + w.1.2 (w.2.1 • w.2.2)

private theorem allCaps_smooth :
    ContDiffOn ℝ ∞ (allCaps : FrameData D × Polar D → Point (D + 1))
      {w | ‖w.2.1 • w.2.2‖ < 1} := by
  intro w hw
  have hw' : ‖w.2.1 • w.2.2‖ < 1 := hw
  have ht : ContDiff ℝ ∞ (fun v : FrameData D × Polar D => v.2.1 • v.2.2) := by fun_prop
  have hsq : ContDiffAt ℝ ∞ (fun v : FrameData D × Polar D => 1 - ‖v.2.1 • v.2.2‖ ^ 2) w :=
    contDiffAt_const.sub ((contDiff_norm_sq ℝ).comp ht).contDiffAt
  have hp : 0 < 1 - ‖w.2.1 • w.2.2‖ ^ 2 := by
    exact sub_pos.mpr (by simpa only [one_pow] using pow_lt_pow_left₀ hw' (norm_nonneg _) two_ne_zero)
  have hν : ContDiffAt ℝ ∞ (fun v : FrameData D × Polar D => v.1.1) w := by fun_prop
  have hL : ContDiffAt ℝ ∞ (fun v : FrameData D × Polar D => v.1.2) w := by fun_prop
  exact (((hsq.sqrt hp.ne').smul hν).add (hL.clm_apply ht.contDiffAt)).contDiffWithinAt

/-- Derivatives of a cap chart on a fixed small polar box are bounded uniformly over the frame. -/
public theorem polar_chart_bound (D : ℕ) :
    ∃ A : ℕ → ℝ, (∀ j, 0 ≤ A j) ∧
      ∀ (ν : Point (D + 1)) (e : Point D →ₗᵢ[ℝ] Point (D + 1)),
        ‖ν‖ = 1 →
        let f := fun z : ℝ × Point D => capPoint ν e (z.1 • z.2)
        ContDiffOn ℝ ∞ f (Ioo 0 (1 / 4) ×ˢ {θ : Point D | ‖θ‖ < 2}) ∧
        ∀ j z, z ∈ Ioo 0 (1 / 4) ×ˢ {θ : Point D | ‖θ‖ < 2} →
          ‖iteratedFDeriv ℝ j f z‖ ≤ A j := by
  let U : Set (FrameData D × Polar D) := {w | ‖w.2.1 • w.2.2‖ < 1}
  have hU : IsOpen U :=
    isOpen_lt ((continuous_fst.comp continuous_snd).smul (continuous_snd.comp continuous_snd)).norm
      continuous_const
  let T : Set (FrameData D × Polar D) :=
    closedBall 0 1 ×ˢ (Icc 0 (1 / 4) ×ˢ closedBall 0 2)
  have hT : IsCompact T :=
    (isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hTU : T ⊆ U := by
    intro w hw
    change ‖w.2.1 • w.2.2‖ < 1
    have hrad : 0 ≤ w.2.1 ∧ w.2.1 ≤ 1 / 4 := hw.2.1
    have hθ : ‖w.2.2‖ ≤ 2 := mem_closedBall_zero_iff.mp hw.2.2
    rw [norm_smul, Real.norm_of_nonneg hrad.1]
    have h := mul_le_mul hrad.2 hθ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    linarith
  have hb (j : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ w ∈ T,
      ‖iteratedFDeriv ℝ j allCaps w‖ ≤ A := by
    have hj : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
    have hc : ContinuousOn (fun w : FrameData D × Polar D => ‖iteratedFDeriv ℝ j allCaps w‖) T := by
      intro w hw
      have hd : ContDiffAt ℝ ∞ allCaps w := allCaps_smooth.contDiffAt (hU.mem_nhds (hTU hw))
      have h := ContinuousAt.norm (f := iteratedFDeriv ℝ j (allCaps : FrameData D × Polar D → Point (D + 1)))
        (hd.continuousAt_iteratedFDeriv hj)
      exact h.continuousWithinAt
    obtain ⟨a, ha⟩ := hT.bddAbove_image hc
    exact ⟨max 0 a, le_max_left _ _, fun w hw => (ha (mem_image_of_mem _ hw)).trans (le_max_right _ _)⟩
  choose A hA ha using hb
  refine ⟨A, hA, ?_⟩
  intro ν e hν f
  let c : FrameData D × Polar D := ((ν, e.toContinuousLinearMap), 0)
  let L : Polar D →L[ℝ] FrameData D × Polar D := ContinuousLinearMap.inr ℝ _ _
  let g (z : Polar D) := c + L z
  let O := Ioo (0 : ℝ) (1 / 4) ×ˢ {θ : Point D | ‖θ‖ < 2}
  have hmap : MapsTo g O T := by
    intro z hz
    have hE : ‖e.toContinuousLinearMap‖ ≤ 1 :=
      e.toContinuousLinearMap.opNorm_le_bound zero_le_one fun y => by
        rw [LinearIsometry.coe_toContinuousLinearMap, e.norm_map, one_mul]
    have hg (z : Polar D) : g z = ((ν, e.toContinuousLinearMap), z) := by simp [g, c, L]
    rw [hg]
    exact ⟨mem_closedBall_zero_iff.mpr (by rw [Prod.norm_def, hν, max_le_iff]; exact ⟨le_rfl, hE⟩),
      ⟨hz.1.1.le, hz.1.2.le⟩, mem_closedBall_zero_iff.mpr hz.2.le⟩
  have hg : ContDiff ℝ ∞ g := contDiff_const.add L.contDiff
  have hf : f = allCaps ∘ g := by
    funext z
    simp [f, allCaps, g, c, L, capPoint]
  rw [hf]
  refine ⟨?_, ?_⟩
  · exact allCaps_smooth.comp hg.contDiffOn (fun z hz => hTU (hmap hz))
  · intro j z hz
    let G := fun w => allCaps (c + w)
    let S := (fun w => c + w) ⁻¹' U
    have hS : IsOpen S := hU.preimage (continuous_const.add continuous_id)
    have hG : ContDiffOn ℝ ∞ G S :=
      allCaps_smooth.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hx => hx)
    have hpre : IsOpen (L ⁻¹' S) := hS.preimage L.continuous
    have hmem : L z ∈ S := hTU (hmap hz)
    have hj : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
    have h := L.iteratedFDerivWithin_comp_right hG hS.uniqueDiffOn hpre.uniqueDiffOn hmem hj
    rw [iteratedFDerivWithin_of_isOpen j hpre hmem, iteratedFDerivWithin_of_isOpen j hS hmem] at h
    have hG' : iteratedFDeriv ℝ j G (L z) = iteratedFDeriv ℝ j allCaps (g z) :=
      iteratedFDeriv_comp_add_left j c (L z)
    change ‖iteratedFDeriv ℝ j (G ∘ L) z‖ ≤ _
    rw [h, hG']
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_fin]
    have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun z => by
      change ‖((0, z) : FrameData D × Polar D)‖ ≤ 1 * ‖z‖
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), one_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hL)).trans (ha j _ (hmap hz))

end BoundaryLayers.Series
