/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Pole
public import BoundaryLayers.Proofs.Regularity.Graphs.Energy
import Mathlib.Analysis.Complex.Trigonometric
import all BoundaryLayers.Proofs.Regularity.Graphs.Energy

/-! Positive rescaling of the stable flow in the slow-pair lemma. -/

noncomputable section

namespace BoundaryLayers.SlowColumns

open Filter ContinuousLinearMap
open scoped Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

public theorem decays_shift_rescale (B : V →L[ℂ] V) {r C : ℝ} (hr : 0 < r) (hC : 0 < C)
    (a : ℝ) (hB : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp ((t : ℂ) • B)‖ ≤ C * Real.exp (-(t / C))) :
    Decays ((Complex.I * (a : ℂ)) • ContinuousLinearMap.id ℂ V + (r : ℂ) • B) := by
  intro v
  let g : V →L[ℂ] V := (Complex.I * (a : ℂ)) • ContinuousLinearMap.id ℂ V + (r : ℂ) • B
  change Tendsto (fun t : ℝ => NormedSpace.exp ((t : ℂ) • g) v) atTop (𝓝 0)
  have hflow (t : ℝ) :
      ‖NormedSpace.exp ((t : ℂ) • g) v‖ = ‖NormedSpace.exp (((r * t : ℝ) : ℂ) • B) v‖ := by
    let z : ℂ := (t : ℂ) * (Complex.I * (a : ℂ))
    let E := V →L[ℂ] V
    have hsplit : (t : ℂ) • g = algebraMap ℂ E z + (((r * t : ℝ) : ℂ) • B) := by
      simp only [g, smul_add, smul_smul, Complex.ofReal_mul, Algebra.algebraMap_eq_smul_one, z]
      rw [mul_comm (r : ℂ) (t : ℂ)]
      rfl
    have hball (A : E) : A ∈ Metric.eball (0 : E) (NormedSpace.expSeries ℂ E).radius := by
      rw [NormedSpace.expSeries_radius_eq_top]
      exact edist_lt_top _ _
    rw [hsplit, NormedSpace.exp_add_of_commute_of_mem_ball (Algebra.commutes z _)
      (hball _) (hball _),
      ← NormedSpace.algebraMap_exp_comm]
    change ‖NormedSpace.exp z • NormedSpace.exp (((r * t : ℝ) : ℂ) • B) v‖ = _
    rw [norm_smul, ← Complex.exp_eq_exp_ℂ, Complex.norm_exp]
    have hz : z.re = 0 := by simp [z, Complex.mul_re, Complex.mul_im]
    rw [hz, Real.exp_zero, one_mul]
  have hlim : Tendsto (fun t : ℝ => C * ‖v‖ * Real.exp (-(r / C) * t)) atTop (𝓝 0) := by
    have hn : -(r / C) < 0 := neg_neg_of_pos (div_pos hr hC)
    have he : Tendsto (fun t : ℝ => Real.exp (-(r / C) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg hn).mpr tendsto_id)
    have hc : Tendsto (fun _ : ℝ => C * ‖v‖) atTop (𝓝 (C * ‖v‖)) := tendsto_const_nhds
    simpa only [mul_zero] using hc.mul he
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [hflow]
  calc
    _ ≤ ‖NormedSpace.exp (((r * t : ℝ) : ℂ) • B)‖ * ‖v‖ := le_opNorm _ _
    _ ≤ (C * Real.exp (-(r * t / C))) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (hB _ (mul_nonneg hr.le ht)) (norm_nonneg _)
    _ = _ := by rw [show -(r * t / C) = -(r / C) * t by ring]; ring

public theorem positiveGraphBounds :
    ∃ c : ℕ, ∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
      [FiniteDimensional ℂ U] (K : ℝ) (M : U × U →L[ℂ] U × U) (X : U →L[ℂ] U),
      2 ≤ K → GraphDissipative K⁻¹ K M → GraphInvariant M X →
      (∀ u, 0 ≤ (inner ℂ u (X u)).re) →
      (∀ u, (K ^ c)⁻¹ * ‖u‖ ^ 2 ≤ (inner ℂ u (X u)).re) ∧
      ∀ t : ℝ, 0 ≤ t →
        ‖NormedSpace.exp ((t : ℂ) • graphGenerator M X)‖ ≤ K ^ c * Real.exp (-(t / K ^ c)) := by
  obtain ⟨c, hc⟩ := RegGraphSplit.proof
  refine ⟨c, ?_⟩
  intro U _ _ _ K M X hK hM hX hpos
  obtain ⟨A, A', B, B', C, hA, _, _, _, _, _, _, _, hAB, hflow⟩ := hc U K M hK hM
  have hEq : X = A := by
    apply ContinuousLinearMap.ext
    intro u
    let z := fun t => Graphs.flow M t (u, X u)
    have hd (t : ℝ) : HasDerivAt z (M (z t)) t := Graphs.derivFlow M t _
    have hs : Tendsto z atTop (𝓝 0) := Graphs.positiveGraphStable (by linarith) hM hX hpos u
    have hz := RegGraphUnique.proof U K M A hK hM hA
      (fun v => (mul_nonneg (by positivity) (sq_nonneg ‖v‖)).trans (hAB v).1)
      z ((continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn)
      (fun t _ => hd t) hs 0 (le_refl _)
    change (Graphs.flow M 0 (u, X u)).2 = A (Graphs.flow M 0 (u, X u)).1 at hz
    rwa [Graphs.flow_zero] at hz
  rw [hEq]
  exact ⟨fun u => (hAB u).1, fun t ht => (hflow t ht).1⟩

end BoundaryLayers.SlowColumns
