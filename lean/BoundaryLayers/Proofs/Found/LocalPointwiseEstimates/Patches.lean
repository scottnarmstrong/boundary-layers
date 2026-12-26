/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Shared
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Subpatch selection and the normalized volume norm in PROOF §1.3.
The powers of the radius agree with SLN L8667–8674. -/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology NNReal

noncomputable section

namespace BoundaryLayers.LocalPointwise

/-- Choose a physical input ball with a fixed relative radius, a strict
margin inside the original ball, and room for the inner chart. -/
public theorem selectPatch {d : ℕ} {D : Set (Point d)} (hD : IsOpen D)
    {p x : Point d} {c ρ r : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hr : 0 < r)
    (hx : x ∈ closure D ∩ Metric.ball p (r / 2)) :
    ∃ (flat : Bool) (b : Point d) (R : ℝ),
      0 < R ∧ c ^ 2 * ρ * r / 16 ≤ R ∧ R ≤ ρ * r / 4 ∧
      Metric.closedBall b R ⊆ Metric.ball p r ∧
      (if flat then Metric.closedBall b R ⊆ D else b ∈ frontier D) ∧
      x ∈ Metric.ball b (c * (c * R)) := by
  have hc₂ : c ^ 2 ≤ 1 := by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hc₁)]
  have ht : 0 < c ^ 2 * ρ * r / 8 := by positivity
  have hrr : ρ * r ≤ r := mul_le_of_le_one_left hr.le hρ₁
  have hcρ : c ^ 2 * ρ * r ≤ ρ * r := by
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hρ.le hc₂) hr.le
  by_cases h : ∃ b ∈ frontier D, dist x b < c ^ 2 * ρ * r / 8
  · obtain ⟨b, hb, hxb⟩ := h
    refine ⟨false, b, ρ * r / 4, by positivity, by linarith, le_rfl, ?_, hb, ?_⟩
    · intro y hy
      have htri := (dist_triangle y b p).trans
        (add_le_add_right (dist_triangle b x p) _)
      rw [dist_comm b x] at htri
      exact Metric.mem_ball.mpr (by linarith [Metric.mem_closedBall.mp hy, Metric.mem_ball.mp hx.2])
    · apply Metric.mem_ball.mpr
      calc
        dist x b < c ^ 2 * ρ * r / 8 := hxb
        _ ≤ c * (c * (ρ * r / 4)) := by nlinarith
  · let R := c ^ 2 * ρ * r / 16
    have hR : 0 < R := by positivity
    have hRf (y : Point d) (hy : y ∈ Metric.closedBall x R) : y ∉ frontier D := by
      intro hyD
      apply h
      refine ⟨y, hyD, ?_⟩
      rw [dist_comm]
      have := Metric.mem_closedBall.mp hy
      dsimp [R] at this
      linarith
    have hsub : Metric.closedBall x R ⊆ D := by
      apply (convex_closedBall x R).isPreconnected.subset_of_closure_inter_subset hD
      · refine ⟨x, Metric.mem_closedBall_self hR.le, ?_⟩
        by_contra hn
        exact hRf x (Metric.mem_closedBall_self hR.le) (hD.frontier_eq ▸ ⟨hx.1, hn⟩)
      · intro y hy
        by_contra hn
        exact hRf y hy.2 (hD.frontier_eq ▸ ⟨hy.1, hn⟩)
    refine ⟨true, x, R, hR, le_rfl, by dsimp [R]; linarith, ?_, hsub,
      Metric.mem_ball_self (by positivity)⟩
    intro y hy
    have htri := dist_triangle y x p
    have hyx := Metric.mem_closedBall.mp hy
    dsimp [R] at hyx
    exact Metric.mem_ball.mpr (by linarith [Metric.mem_ball.mp hx.2])

/-- Finite value norm on a measurable piece of a compact set. -/
public theorem memLp_compact {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {S K : Set (Point d)} (hS : MeasurableSet S) (hK : IsCompact K) (hSK : S ⊆ K)
    {u : Point d → F} (hu : ContinuousOn u K) :
    MemLp u 2 (volume.restrict S) := by
  let : IsFiniteMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono hSK).trans_lt hK.measure_lt_top⟩
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hu
  exact MemLp.of_bound ((hu.mono hSK).aestronglyMeasurable hS) B
    ((ae_restrict_mem hS).mono fun x hx => hB x (hSK hx))

/-- Change of variables on the cap. The Jacobian contributes (a^{-d/2})
to the (L^2) norm. -/
public theorem pull_norm {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {S P : Set (Point d)} {a : ℝ} (ha : 0 < a)
    {Φ : Point d → Point d} (hΦ : MeasurableEmbedding Φ)
    (hmap : Measure.map Φ (volume.restrict S) =
      ENNReal.ofReal (a⁻¹ ^ d) • volume.restrict (Φ '' S))
    (hSP : Φ '' S ⊆ P) {u : Point d → F} (hu : MemLp u 2 (volume.restrict P)) :
    normLp 2 (volume.restrict S) (u ∘ Φ) ≤
      a ^ (-(d : ℝ) / 2) * normLp 2 (volume.restrict P) u := by
  have hμ : volume.restrict (Φ '' S) ≤ volume.restrict P := Measure.restrict_mono hSP le_rfl
  have hm := ENNReal.toReal_mono hu.eLpNorm_ne_top (eLpNorm_mono_measure u hμ)
  let c : ℝ≥0 := ⟨a⁻¹ ^ d, by positivity⟩
  have hc : (c : ℝ≥0∞) = ENNReal.ofReal (a⁻¹ ^ d) := by exact ENNReal.ofReal_eq_coe_nnreal (by positivity) |>.symm
  simp only [normLp, exponent]
  norm_num only [ENNReal.ofReal_ofNat]
  rw [← toReal_eLpNorm, ← hΦ.eLpNorm_map_measure, hmap, ← hc, toReal_eLpNorm]
  change lpNorm u 2 (c • volume.restrict (Φ '' S)) ≤ _
  rw [lpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top]
  have hp : (c : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ = a ^ (-(d : ℝ) / 2) := by
    change (a⁻¹ ^ d) ^ ((2 : ℝ≥0∞).toReal)⁻¹ = _
    rw [ENNReal.toReal_ofNat]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr ha.le), ← Real.rpow_neg_eq_inv_rpow]
    congr 1
    ring
  rw [NNReal.smul_def, NNReal.coe_rpow, hp]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

end BoundaryLayers.LocalPointwise
