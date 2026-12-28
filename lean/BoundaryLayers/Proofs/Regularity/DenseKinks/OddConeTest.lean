/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Points
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! An odd test isolates the nonconstant part of the frozen Neumann
derivative. -/

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {d k : ℕ}

private theorem integral_comp_neg_point (f : Point k → ℝ) :
    (∫ z, f (-z)) = ∫ z, f z := by
  simpa [neg_one_smul] using Measure.integral_comp_smul volume f (-1 : ℝ)

private theorem mul_continuous_off_zero {g b : Point k → ℝ}
    (hg : ContinuousOn g ({0} : Set (Point k))ᶜ) (hb : Continuous b)
    (h₀ : 0 ∉ tsupport b) : Continuous (g * b) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    have he : (fun x => g x * b x) =ᶠ[𝓝 0] 0 := by
      filter_upwards [isClosed_tsupport b |>.isOpen_compl.mem_nhds h₀] with x hx
      simp [image_eq_zero_of_notMem_tsupport hx]
    exact continuousAt_const.congr he.symm
  · exact ((hg z hz).continuousAt (isOpen_compl_singleton.mem_nhds hz)).mul hb.continuousAt

/-- Distinct values at opposite points of the open unit ball can be detected
by an odd smooth test supported away from the origin. -/
public theorem exists_odd_cone_test (e : Point k →ₗᵢ[ℝ] Point d)
    {V : Point k → ℝ} (hV : ContinuousOn V ({0} : Set (Point k))ᶜ)
    {z₀ : Point k} (hz : z₀ ≠ 0) (hzn : ‖z₀‖ < 1) (hne : V z₀ ≠ V (-z₀)) :
    ∃ ψ : Point d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      tsupport ψ ⊆ Metric.ball 0 1 \ {0} ∧ (∀ x, ψ (-x) = -ψ x) ∧
      (∫ z in Metric.ball 0 1, ψ (e z)) = 0 ∧
      (∫ z in Metric.ball 0 1, V z * ψ (e z)) ≠ 0 := by
  let σ : ℝ := if 0 < V z₀ - V (-z₀) then 1 else -1
  let W (z : Point k) := σ * (V z - V (-z))
  have hW₀ : 0 < W z₀ := by
    unfold W σ
    split_ifs with ht
    · simpa using ht
    · have hne' : V z₀ - V (-z₀) ≠ 0 := sub_ne_zero.mpr hne
      simp only [neg_one_mul, neg_pos]
      exact lt_of_le_of_ne (le_of_not_gt ht) hne'
  have hVneg : ContinuousOn (fun x => V (-x)) ({0} : Set (Point k))ᶜ :=
    hV.comp continuous_neg.continuousOn (fun x hx => by simpa using hx)
  have hW : ContinuousOn W ({0} : Set (Point k))ᶜ :=
    continuousOn_const.mul (hV.sub hVneg)
  have hev : ∀ᶠ z in 𝓝 z₀, 0 < W z :=
    ((hW z₀ hz).continuousAt (isOpen_compl_singleton.mem_nhds hz)).tendsto.eventually (lt_mem_nhds hW₀)
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.mp hev
  let r := min (δ / 2) (min (‖z₀‖ / 2) ((1 - ‖z₀‖) / 2))
  have hzn₀ : 0 < ‖z₀‖ := norm_pos_iff.mpr hz
  have hr : 0 < r := by dsimp [r]; positivity
  have hrδ : r < δ := (min_le_left _ _).trans_lt (by linarith)
  have hrz : r < ‖z₀‖ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hr1 : r + ‖z₀‖ < 1 := by
    have hh : r ≤ (1 - ‖z₀‖) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let b : ContDiffBump (e z₀) := ⟨r / 2, r, by positivity, by linarith⟩
  let B (z : Point k) := b (e z)
  let ψ (x : Point d) := b x - b (-x)
  have hbc : Continuous b := b.continuous
  have hBc : Continuous B := hbc.comp e.continuous
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := b.contDiff.sub (b.contDiff.comp contDiff_neg)
  have hψodd (x : Point d) : ψ (-x) = -ψ x := by simp [ψ]
  have hsB : tsupport B ⊆ Metric.closedBall z₀ r := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    have h : e x ∈ Function.support b := hx
    rw [b.support_eq, Metric.mem_ball, e.dist_map] at h
    exact h.le
  have hBcpt : HasCompactSupport B := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hsB
  have hzeroB : 0 ∉ tsupport B := fun hz' => hrz.not_ge (by simpa using hsB hz')
  have hbpos (x : Point d) (hx : x ∈ Metric.closedBall (e z₀) r) : x ∈ Metric.ball 0 1 \ {0} := by
    rw [Metric.mem_closedBall] at hx
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      have hh := dist_triangle x (e z₀) 0
      rw [dist_zero_right, dist_zero_right, e.norm_map] at hh
      exact (hh.trans (add_le_add_left hx _)).trans_lt hr1
    · intro h
      have hx₀ : x = 0 := h
      rw [hx₀, dist_comm, dist_zero_right, e.norm_map] at hx
      exact hrz.not_ge hx
  have hψs : tsupport ψ ⊆ Metric.ball 0 1 \ {0} := by
    have hs : tsupport ψ ⊆ Metric.closedBall (e z₀) r ∪ (fun x : Point d => -x) ⁻¹' Metric.closedBall (e z₀) r := by
      apply closure_minimal _ (Metric.isClosed_closedBall.union
        (Metric.isClosed_closedBall.preimage continuous_neg))
      intro x hx
      by_contra! h
      have h1 : b x = 0 := b.zero_of_le_dist (le_of_lt (not_le.mp (fun hx => h (Or.inl hx))))
      have h2 : b (-x) = 0 := b.zero_of_le_dist (le_of_lt (not_le.mp (fun hx => h (Or.inr hx))))
      exact hx (by simp [ψ, h1, h2])
    intro x hx
    rcases hs hx with hx | hx
    · exact hbpos _ hx
    · simpa only [Metric.mem_ball, dist_zero_right, norm_neg, Set.mem_sdiff, mem_singleton_iff, neg_eq_zero]
        using hbpos (-x) hx
  have hVi : Integrable (fun z => V z * B z) :=
    (mul_continuous_off_zero hV hBc hzeroB).integrable_of_hasCompactSupport hBcpt.mul_left
  have hNi : Integrable ((fun z => V (-z)) * B) :=
    (mul_continuous_off_zero hVneg hBc hzeroB).integrable_of_hasCompactSupport hBcpt.mul_left
  have hWi : Integrable (W * B) :=
    (mul_continuous_off_zero hW hBc hzeroB).integrable_of_hasCompactSupport hBcpt.mul_left
  have hpos : 0 < ∫ z, W z * B z := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := z₀) (mul_continuous_off_zero hW hBc hzeroB) hWi
    · intro z
      by_cases hz' : B z = 0
      · simp [hz']
      · have hb : z ∈ tsupport B := subset_tsupport _ hz'
        have hdist : dist z z₀ ≤ r := hsB hb
        exact mul_nonneg (hδW (hdist.trans_lt hrδ)).le b.nonneg
    · have hb : 0 < B z₀ := b.pos_of_mem_ball (Metric.mem_ball_self hr)
      exact (mul_pos hW₀ hb).ne'
  have hpsiV : (∫ z, V z * ψ (e z)) = (∫ z, V z * B z) - (∫ z, V (-z) * B z) := by
    have hNi' : Integrable (fun z => V z * B (-z)) := by
      have hp := (Measure.measurePreserving_neg (volume : Measure (Point k))).integrable_comp_of_integrable hNi
      change Integrable (fun z => V (- -z) * B (-z)) volume at hp
      simpa only [neg_neg] using hp
    have heq : (fun z => V z * ψ (e z)) = fun z => V z * B z - V z * B (-z) := by
      funext z
      simp [ψ, B, map_neg, mul_sub]
    rw [heq, integral_sub hVi hNi']
    congr 1
    simpa only [neg_neg] using (integral_comp_neg_point (fun z => V (-z) * B z))
  have hpsi0 : (∫ z, ψ (e z)) = 0 := by
    have heq := integral_comp_neg_point (fun z => ψ (e z))
    simp_rw [map_neg e, hψodd, integral_neg] at heq
    linarith
  have hsz (z : Point k) (hz : z ∉ Metric.ball 0 1) : ψ (e z) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hh
    apply hz
    simpa only [Metric.mem_ball, dist_zero_right, e.norm_map] using (hψs hh).1
  refine ⟨ψ, hψ, hψs, hψodd, ?_, ?_⟩
  · rwa [setIntegral_eq_integral_of_forall_compl_eq_zero hsz]
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by simp [hsz z hz]), hpsiV]
    intro hz'
    have hWint : (∫ z, W z * B z) = σ * ((∫ z, V z * B z) - (∫ z, V (-z) * B z)) := by
      simp only [W, mul_assoc, sub_mul, integral_const_mul]
      congr 1
      exact integral_sub hVi hNi
    rw [hWint, hz', mul_zero] at hpos
    exact (lt_irrefl _ hpos)

end BoundaryLayers.DenseKinks
