/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.Collar.CollarFacts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Smooth cut-off functions of a smooth bounded domain which vanish near the boundary, with the
bound `C / s` for the gradient. Used for the energy estimate, expansion paper, (I). -/

open Set Filter Metric
open scoped ContDiff Topology

namespace BoundaryLayers.Support

variable {d : ℕ} {Ω : SmoothDomain d}

private theorem exists_bound_deriv_transition :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, ‖deriv Real.smoothTransition t‖ ≤ M := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  rcases lt_or_ge t 0 with h0 | h0
  · have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h0] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [h.deriv_eq, deriv_const, norm_zero]
    exact le_max_right _ _
  rcases lt_or_ge 1 t with h1 | h1
  · have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h1] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [h.deriv_eq, deriv_const, norm_zero]
    exact le_max_right _ _
  exact (hM t ⟨h0, h1⟩).trans (le_max_left _ _)

/-- Cut-off functions `χ s`: zero at depth at most `s` and outside of the domain, one at depth at
least `2 s`. -/
public theorem exists_cutoff (Ω : SmoothDomain d) (hd : 2 ≤ d) (col : Collar Ω) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, 0 < s → 3 * s < col.radius → ∃ χ : Point d → ℝ,
      ContDiff ℝ ∞ χ ∧ (∀ x, ‖χ x‖ ≤ 1) ∧ (∀ x ∉ Ω.interior, χ =ᶠ[𝓝 x] fun _ => 0) ∧
      (∀ x ∈ Ω.interior, 2 * s ≤ Ω.dist x → χ x = 1) ∧
      (∀ x, ‖fderiv ℝ χ x‖ ≤ M / s) ∧ (∀ x ∈ Ω.interior, 3 * s ≤ Ω.dist x → fderiv ℝ χ x = 0) := by
  classical
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_transition
  refine ⟨M, hM0, fun s hs hsr => ?_⟩
  have hR := col.radius_pos
  have hne : Ω.boundary.Nonempty := Collar.nonempty_boundary Ω (by omega)
  have ho : IsOpen Ω.interior := Collar.isOpen_domain Ω
  have hdc : Continuous Ω.dist := continuous_infDist_pt _
  set χ : Point d → ℝ := fun x =>
    if x ∈ Ω.interior then Real.smoothTransition (Ω.dist x / s - 1) else 0 with hχ
  -- the three local forms of `χ`
  have hout : ∀ x ∉ Ω.interior, χ =ᶠ[𝓝 x] fun _ => 0 := by
    intro x hx
    by_cases hc : x ∈ closure Ω.interior
    · have hb : x ∈ Ω.boundary := by
        change x ∈ frontier Ω.interior
        rw [ho.frontier_eq]
        exact ⟨hc, hx⟩
      filter_upwards [ball_mem_nhds x hs] with y hy
      change (if y ∈ Ω.interior then _ else _) = (0 : ℝ)
      split_ifs
      · refine Real.smoothTransition.zero_of_nonpos ?_
        have h1 : Ω.dist y ≤ s := (infDist_le_dist_of_mem hb).trans (mem_ball.1 hy).le
        rw [sub_nonpos, div_le_one hs]
        exact h1
      · rfl
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
      change (if y ∈ Ω.interior then _ else _) = (0 : ℝ)
      rw [ite_eq_right fun h => hy (subset_closure h)]
  have hnear : ∀ x ∈ Ω.interior, Ω.dist x < 2 * col.radius →
      x ∈ thickening (2 * col.radius) Ω.boundary ∧
        χ =ᶠ[𝓝 x] fun y => Real.smoothTransition (col.depth y / s - 1) := by
    intro x hx hlt
    have hmem : x ∈ thickening (2 * col.radius) Ω.boundary :=
      (mem_thickening_iff_infDist_lt hne).2 hlt
    refine ⟨hmem, ?_⟩
    filter_upwards [ho.mem_nhds hx, isOpen_thickening.mem_nhds hmem] with y hy hy'
    change (if y ∈ Ω.interior then _ else _) = _
    rw [ite_eq_left hy, col.dist_eq_depth hy' (subset_closure hy)]
  have hfar : ∀ x ∈ Ω.interior, 2 * s < Ω.dist x → χ =ᶠ[𝓝 x] fun _ => 1 := by
    intro x hx hlt
    filter_upwards [ho.mem_nhds hx, (isOpen_lt continuous_const hdc).mem_nhds hlt] with y hy hy'
    change (if y ∈ Ω.interior then _ else _) = (1 : ℝ)
    rw [ite_eq_left hy]
    refine Real.smoothTransition.one_of_one_le ?_
    have h1 : 2 ≤ Ω.dist y / s := by
      rw [le_div_iff₀ hs]
      exact le_of_lt hy'
    linarith
  have hsmooth : ContDiff ℝ ∞ χ := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ Ω.interior
    swap
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hout x hx)
    by_cases hlt : Ω.dist x < 2 * col.radius
    · obtain ⟨hmem, he⟩ := hnear x hx hlt
      refine ContDiffAt.congr_of_eventuallyEq ?_ he
      exact Real.smoothTransition.contDiff.contDiffAt.comp x
        (((col.contDiffAt_depth hmem).div_const s).sub contDiffAt_const)
    · exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq (hfar x hx (by linarith))
  have hflat : ∀ x ∈ Ω.interior, 2 * s < Ω.dist x → fderiv ℝ χ x = 0 := fun x hx h => by
    rw [(hfar x hx h).fderiv_eq, fderiv_fun_const]
    rfl
  refine ⟨χ, hsmooth, fun x => ?_, hout, fun x hx h => ?_, fun x => ?_,
    fun x hx h => hflat x hx (by linarith)⟩
  · simp only [hχ]
    split_ifs
    · rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    · simp
  · simp only [hχ]
    rw [ite_eq_left hx]
    refine Real.smoothTransition.one_of_one_le ?_
    have h1 : 2 ≤ Ω.dist x / s := by
      rw [le_div_iff₀ hs]
      exact h
    linarith
  · have h0 : 0 ≤ M / s := div_nonneg hM0 hs.le
    by_cases hx : x ∈ Ω.interior
    swap
    · rw [(hout x hx).fderiv_eq, fderiv_fun_const]
      simpa using h0
    by_cases hlt : 2 * s < Ω.dist x
    · rw [hflat x hx hlt, norm_zero]
      exact h0
    obtain ⟨hmem, he⟩ := hnear x hx (by linarith)
    have hdep : HasFDerivAt col.depth (fderiv ℝ col.depth x) x :=
      ((col.contDiffAt_depth hmem).differentiableAt (by simp)).hasFDerivAt
    have hg : HasFDerivAt (fun y => col.depth y / s - 1) (s⁻¹ • fderiv ℝ col.depth x) x := by
      simp only [div_eq_inv_mul]
      exact (hdep.const_mul s⁻¹).sub_const 1
    have hst : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition (col.depth x / s - 1)) (col.depth x / s - 1) :=
      (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero) _).hasDerivAt
    have hcomp : HasFDerivAt (fun y => Real.smoothTransition (col.depth y / s - 1))
        (deriv Real.smoothTransition (col.depth x / s - 1) • s⁻¹ • fderiv ℝ col.depth x) x :=
      HasDerivAt.comp_hasFDerivAt (h₂ := Real.smoothTransition) x hst hg
    have h1 : ‖fderiv ℝ col.depth x‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
      rw [col.fderiv_depth hmem, norm_neg, one_mul]
      refine (norm_inner_le_norm _ _).trans_eq ?_
      rw [Collar.norm_normal_of_mem (col.foot_mem_boundary hmem), one_mul]
    rw [he.fderiv_eq, hcomp.fderiv, norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg hs.le,
      div_eq_mul_inv]
    refine mul_le_mul (hM _) ?_ (by positivity) hM0
    exact mul_le_of_le_one_right (by positivity) h1

end BoundaryLayers.Support
