/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.Flat.Max
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A smooth bounded domain in the plane with flat pieces of boundary, a cutoff on one of them and a
subharmonic barrier. Expansion paper, Section 10. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.Flat

/-- A smooth function which vanishes exactly on `[-1, 1]`. -/
def prof (s : ℝ) : ℝ := expNegInvGlue (s - 1) + expNegInvGlue (-s - 1)

/-- The level of the domain. -/
def lev : ℝ := expNegInvGlue 1

theorem prof_contDiff : ContDiff ℝ ∞ prof :=
  (expNegInvGlue.contDiff.comp (by fun_prop)).add (expNegInvGlue.contDiff.comp (by fun_prop))

theorem lev_pos : 0 < lev := expNegInvGlue.pos_of_pos one_pos

theorem prof_nonneg (s : ℝ) : 0 ≤ prof s :=
  add_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

theorem prof_neg (s : ℝ) : prof (-s) = prof s := by
  unfold prof
  rw [neg_neg, add_comm]

theorem prof_abs (s : ℝ) : prof |s| = prof s := by
  rcases abs_cases s with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]
  · rw [h, prof_neg]

theorem prof_zero {s : ℝ} (hs : |s| ≤ 1) : prof s = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  unfold prof
  rw [expNegInvGlue.zero_of_nonpos (by linarith), expNegInvGlue.zero_of_nonpos (by linarith),
    add_zero]

theorem prof_of_one_le {s : ℝ} (hs : 1 ≤ s) : prof s = expNegInvGlue (s - 1) := by
  unfold prof
  rw [expNegInvGlue.zero_of_nonpos (x := -s - 1) (by linarith), add_zero]

theorem glue_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) : expNegInvGlue x < expNegInvGlue y := by
  have hy : 0 < y := hx.trans hxy
  simp only [expNegInvGlue, not_le.2 hx, not_le.2 hy, ite_false]
  exact Real.exp_lt_exp.2 (neg_lt_neg (inv_strictAnti₀ hx hxy))

theorem prof_two : prof 2 = lev := by
  rw [prof_of_one_le one_le_two, lev]
  norm_num

theorem prof_lt {s : ℝ} (hs : |s| < 2) : prof s < lev := by
  rcases le_or_gt |s| 1 with h | h
  · rw [prof_zero h]
    exact lev_pos
  · rw [← prof_abs, prof_of_one_le h.le]
    exact glue_lt (by linarith) (by linarith)

theorem abs_le_two {s : ℝ} (hs : prof s ≤ lev) : |s| ≤ 2 := by
  by_contra h
  rw [not_le] at h
  rw [← prof_abs, prof_of_one_le (by linarith)] at hs
  exact absurd hs (not_le.2 (glue_lt one_pos (by linarith)))

theorem eq_two {s : ℝ} (hs : prof s = lev) (h : |s - 2| < 1 / 2) : s = 2 := by
  obtain ⟨h1, -⟩ := abs_lt.1 h
  rw [prof_of_one_le (by linarith), lev] at hs
  rcases lt_trichotomy s 2 with h2 | h2 | h2
  · exact absurd hs (glue_lt (by linarith) (by linarith)).ne
  · exact h2
  · exact absurd hs (glue_lt one_pos (by linarith)).ne'

theorem deriv_prof_zero {s : ℝ} (hs : |s| < 1) : deriv prof s = 0 := by
  have h : prof =ᶠ[𝓝 s] fun _ => 0 := by
    have : ∀ᶠ y in 𝓝 s, |y| < 1 :=
      continuous_abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds hs)
    filter_upwards [this] with y hy
    exact prof_zero hy.le
  rw [h.deriv_eq]
  simp

theorem deriv_prof_pos {s : ℝ} (hs : 1 < s) : 0 < deriv prof s := by
  have h : prof =ᶠ[𝓝 s] fun y => Real.exp (-(y - 1)⁻¹) := by
    filter_upwards [Ioi_mem_nhds hs] with y (hy : 1 < y)
    rw [prof_of_one_le hy.le]
    simp only [expNegInvGlue, not_le.2 (sub_pos.2 hy), ite_false]
  have h1 : HasDerivAt (fun y : ℝ => y - 1) 1 s := (hasDerivAt_id s).sub_const 1
  have h2 : HasDerivAt (fun y => Real.exp (-(y - 1)⁻¹))
      (Real.exp (-(s - 1)⁻¹) * -(-1 / (s - 1) ^ 2)) s := ((h1.inv (by linarith)).neg).exp
  rw [h.deriv_eq, h2.deriv]
  have h3 : 0 < (s - 1) ^ 2 := by
    have : 0 < s - 1 := by linarith
    positivity
  exact mul_pos (Real.exp_pos _) (by rw [neg_div, neg_neg]; exact div_pos one_pos h3)

theorem deriv_prof_ne {s : ℝ} (hs : 0 < prof s) : deriv prof s ≠ 0 := by
  have h1 : 1 < |s| := by
    by_contra h
    exact hs.ne' (prof_zero (not_lt.1 h))
  rcases lt_abs.1 h1 with h | h
  · exact (deriv_prof_pos h).ne'
  · have hd : DifferentiableAt ℝ prof (-s) :=
      (prof_contDiff.differentiable (by simp)).differentiableAt
    have h2 : deriv (fun y => prof (-y)) s = -deriv prof (-s) := deriv_comp_neg prof s
    have h3 : (fun y => prof (-y)) = prof := funext prof_neg
    rw [h3] at h2
    rw [h2]
    exact neg_ne_zero.2 (deriv_prof_pos h).ne'

/-- The tangent vector which belongs to the normal `ν`. -/
def perp (ν : Point 2) : Point 2 := vec ![-ν 1, ν 0]

theorem inner_two (x y : Point 2) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem perp_zero (ν : Point 2) : perp ν 0 = -ν 1 := rfl

theorem perp_one (ν : Point 2) : perp ν 1 = ν 0 := rfl

theorem sq_of_unit {ν : Point 2} (hν : ‖ν‖ = 1) : ν 0 * ν 0 + ν 1 * ν 1 = 1 := by
  rw [← inner_two, real_inner_self_eq_norm_sq, hν, one_pow]

theorem inner_perp {ν : Point 2} : inner ℝ ν (perp ν) = 0 := by
  rw [inner_two, perp_zero, perp_one]
  ring

theorem norm_sq_frame {ν : Point 2} (hν : ‖ν‖ = 1) (z : Point 2) :
    ‖z‖ ^ 2 = inner ℝ z ν ^ 2 + inner ℝ z (perp ν) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_two, inner_two, inner_two, perp_zero, perp_one]
  linear_combination (-(z 0 * z 0 + z 1 * z 1)) * sq_of_unit hν

/-- The point with coordinates `a`, `b` in the frame. -/
def pt (ν : Point 2) (α a b : ℝ) : Point 2 := (a - α) • ν + b • perp ν

theorem inner_pt_left {ν : Point 2} (hν : ‖ν‖ = 1) (α a b : ℝ) :
    inner ℝ (pt ν α a b) ν + α = a := by
  have h := sq_of_unit hν
  simp only [pt, inner_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perp_zero, perp_one]
  linear_combination (a - α) * h

theorem inner_pt_right {ν : Point 2} (hν : ‖ν‖ = 1) (α a b : ℝ) :
    inner ℝ (pt ν α a b) (perp ν) = b := by
  have h := sq_of_unit hν
  simp only [pt, inner_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perp_zero, perp_one]
  linear_combination b * h

/-- The defining function. -/
def rho (ν : Point 2) (α : ℝ) (x : Point 2) : ℝ :=
  prof (inner ℝ x ν + α) + prof (inner ℝ x (perp ν)) - lev

/-- The gradient of the defining function. -/
def grad (ν : Point 2) (α : ℝ) (x : Point 2) : Point 2 :=
  deriv prof (inner ℝ x ν + α) • ν + deriv prof (inner ℝ x (perp ν)) • perp ν

theorem rho_contDiff (ν : Point 2) (α : ℝ) : ContDiff ℝ ∞ (rho ν α) :=
  ((prof_contDiff.comp ((contDiff_id.inner ℝ contDiff_const).add contDiff_const)).add
    (prof_contDiff.comp (contDiff_id.inner ℝ contDiff_const))).sub contDiff_const

theorem rho_pt {ν : Point 2} (hν : ‖ν‖ = 1) (α a b : ℝ) :
    rho ν α (pt ν α a b) = prof a + prof b - lev := by
  rw [rho, inner_pt_left hν, inner_pt_right hν]

theorem fderiv_rho (ν : Point 2) (α : ℝ) (x v : Point 2) :
    fderiv ℝ (rho ν α) x v = inner ℝ (grad ν α x) v := by
  have hp : ∀ s, HasDerivAt prof (deriv prof s) s := fun s =>
    ((prof_contDiff.differentiable (by simp)).differentiableAt).hasDerivAt
  have hi : ∀ w : Point 2, HasFDerivAt (fun y : Point 2 => inner ℝ y w)
      (innerSL ℝ w) x := by
    intro w
    have h : (fun y : Point 2 => inner ℝ y w) = fun y => innerSL ℝ w y := by
      funext y
      exact real_inner_comm _ _
    rw [h]
    exact (innerSL ℝ w).hasFDerivAt
  have h1 := (hp _).comp_hasFDerivAt x ((hi ν).add_const α)
  have h2 := (hp _).comp_hasFDerivAt x (hi (perp ν))
  have h3 : HasFDerivAt (rho ν α) _ x := (h1.add h2).sub_const lev
  rw [h3.fderiv, grad]
  simp only [add_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul, inner_add_left, real_inner_smul_left]

theorem grad_ne {ν : Point 2} (hν : ‖ν‖ = 1) {α : ℝ} {x : Point 2} (hx : rho ν α x = 0) :
    grad ν α x ≠ 0 := by
  intro h
  have ha : inner ℝ (grad ν α x) ν = deriv prof (inner ℝ x ν + α) := by
    rw [grad, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm ν (perp ν), inner_perp, real_inner_self_eq_norm_sq, hν]
    ring
  have hb : inner ℝ (grad ν α x) (perp ν) = deriv prof (inner ℝ x (perp ν)) := by
    have h1 : inner ℝ (perp ν) (perp ν) = (1 : ℝ) := by
      rw [inner_two, perp_zero, perp_one]
      linear_combination sq_of_unit hν
    rw [grad, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_perp, h1]
    ring
  rw [h, inner_zero_left] at ha hb
  have h1 : prof (inner ℝ x ν + α) = 0 :=
    le_antisymm (not_lt.1 fun hp => deriv_prof_ne hp ha.symm) (prof_nonneg _)
  have h2 : prof (inner ℝ x (perp ν)) = 0 :=
    le_antisymm (not_lt.1 fun hp => deriv_prof_ne hp hb.symm) (prof_nonneg _)
  rw [rho, h1, h2] at hx
  linarith [lev_pos]

theorem abs_coord_lt {ν : Point 2} {α : ℝ} {x : Point 2} (hx : rho ν α x < 0) :
    |inner ℝ x ν + α| < 2 ∧ |inner ℝ x (perp ν)| < 2 := by
  have ha := prof_nonneg (inner ℝ x ν + α)
  have hb := prof_nonneg (inner ℝ x (perp ν))
  unfold rho at hx
  constructor
  · by_contra h
    have h1 : lev ≤ prof (inner ℝ x ν + α) := by
      rw [← prof_abs, ← prof_two]
      rw [prof_of_one_le one_le_two, prof_of_one_le (by linarith)]
      exact expNegInvGlue.monotone (by linarith)
    linarith
  · by_contra h
    have h1 : lev ≤ prof (inner ℝ x (perp ν)) := by
      rw [← prof_abs (inner ℝ x (perp ν)), ← prof_two]
      rw [prof_of_one_le one_le_two, prof_of_one_le (by linarith)]
      exact expNegInvGlue.monotone (by linarith)
    linarith

/-- The domain. Its boundary contains the segment `a = 2`, `|b| ≤ 1`, with outward normal `ν`. -/
def dom (ν : Point 2) (hν : ‖ν‖ = 1) (α : ℝ) : SmoothDomain 2 where
  interior := {x | rho ν α x < 0}
  nonempty := ⟨pt ν α 0 0, by
    rw [mem_ofPred_eq, rho_pt hν, prof_zero (by simp), add_zero, zero_sub, neg_lt_zero]
    exact lev_pos⟩
  bounded := by
    refine (Metric.isBounded_closedBall (x := (0 : Point 2)) (r := 4 + |α|)).subset fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    obtain ⟨ha, hb⟩ := abs_coord_lt hx
    have h1 : |inner ℝ x ν| ≤ 2 + |α| := by
      calc |inner ℝ x ν| = |(inner ℝ x ν + α) - α| := by rw [add_sub_cancel_right]
        _ ≤ |inner ℝ x ν + α| + |α| := abs_sub _ _
        _ ≤ 2 + |α| := by linarith
    have h2 := norm_sq_frame hν x
    have h3 : inner ℝ x ν ^ 2 ≤ (2 + |α|) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h4 : inner ℝ x (perp ν) ^ 2 ≤ 2 ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hb.le 2
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    nlinarith [abs_nonneg α]
  normal := fun x => ‖grad ν α x‖⁻¹ • grad ν α x
  definingFunction := by
    refine ⟨rho ν α, rho_contDiff ν α, rfl, fun x hx => ?_⟩
    have h0 : rho ν α x = 0 :=
      frontier_lt_subset_eq (rho_contDiff ν α).continuous continuous_const hx
    have hg := norm_pos_iff.2 (grad_ne hν h0)
    refine ⟨h0, norm_smul_inv_norm (𝕜 := ℝ) (grad_ne hν h0), ‖grad ν α x‖, hg, fun v => ?_⟩
    rw [fderiv_rho, real_inner_smul_left, mul_inv_cancel_left₀ hg.ne']

theorem mem_dom {ν : Point 2} {hν : ‖ν‖ = 1} {α : ℝ} {x : Point 2} :
    x ∈ (dom ν hν α).interior ↔ rho ν α x < 0 := Iff.rfl

theorem rho_boundary {ν : Point 2} {hν : ‖ν‖ = 1} {α : ℝ} {p : Point 2}
    (hp : p ∈ (dom ν hν α).boundary) : rho ν α p = 0 :=
  frontier_lt_subset_eq (rho_contDiff ν α).continuous continuous_const hp

theorem flat_mem_boundary {ν : Point 2} (hν : ‖ν‖ = 1) (α : ℝ) :
    pt ν α 2 0 ∈ (dom ν hν α).boundary := by
  have h0 : prof 0 = 0 := prof_zero (by simp)
  refine mem_boundary_of_closure ?_ ?_
  · have hc : Continuous fun t : ℝ => pt ν α (2 - t) 0 := by
      unfold pt
      fun_prop
    have ht : Tendsto (fun t : ℝ => pt ν α (2 - t) 0) (𝓝[>] 0) (𝓝 (pt ν α 2 0)) := by
      have := hc.tendsto 0
      rw [sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)]
      with t (ht0 : 0 < t) (ht1 : t < 1)
    rw [mem_dom, rho_pt hν, h0, add_zero, sub_neg]
    exact prof_lt (abs_lt.2 ⟨by linarith, by linarith⟩)
  · rw [mem_dom, rho_pt hν, h0, prof_two, add_zero, sub_self]
    exact lt_irrefl _

/-- Coordinates of boundary points near the centre of the flat piece. -/
theorem near_flat {ν : Point 2} {hν : ‖ν‖ = 1} {α : ℝ} {p : Point 2}
    (hp : p ∈ (dom ν hν α).boundary) (hd : dist p (pt ν α 2 0) < 1 / 2) :
    inner ℝ p ν + α = 2 ∧ |inner ℝ p (perp ν)| < 1 / 2 := by
  have h := norm_sq_frame hν (p - pt ν α 2 0)
  have ha : inner ℝ (p - pt ν α 2 0) ν = inner ℝ p ν + α - 2 := by
    rw [inner_sub_left]
    linarith [inner_pt_left hν α 2 0]
  have hb : inner ℝ (p - pt ν α 2 0) (perp ν) = inner ℝ p (perp ν) := by
    rw [inner_sub_left, inner_pt_right hν, sub_zero]
  rw [ha, hb, ← dist_eq_norm] at h
  have h1 : dist p (pt ν α 2 0) ^ 2 < (1 / 2) ^ 2 := pow_lt_pow_left₀ hd dist_nonneg two_ne_zero
  have h2 : |inner ℝ p ν + α - 2| < 1 / 2 :=
    abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (inner ℝ p (perp ν))]) (by norm_num)
  have h3 : |inner ℝ p (perp ν)| < 1 / 2 :=
    abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (inner ℝ p ν + α - 2)]) (by norm_num)
  refine ⟨eq_two ?_ h2, h3⟩
  have h0 := rho_boundary hp
  rw [rho, prof_zero (s := inner ℝ p (perp ν)) (by linarith)] at h0
  linarith

theorem flatPiece_dom {ν : Point 2} (hν : ‖ν‖ = 1) (α : ℝ) : FlatPiece (dom ν hν α) ν := by
  refine ⟨_, flat_mem_boundary hν α, 1 / 2, by norm_num, fun p hp hd => ?_⟩
  obtain ⟨ha, hb⟩ := near_flat hp hd
  have hg : grad ν α p = deriv prof 2 • ν := by
    rw [grad, ha, deriv_prof_zero (s := inner ℝ p (perp ν)) (by linarith), zero_smul, add_zero]
  have h2 : 0 < deriv prof 2 := deriv_prof_pos one_lt_two
  change ‖grad ν α p‖⁻¹ • grad ν α p = ν
  rw [hg, norm_smul, hν, mul_one, Real.norm_of_nonneg h2.le, inv_smul_smul₀ h2.ne']

/-- The cutoff on the flat piece. -/
def bump (ν : Point 2) (α : ℝ) : ContDiffBump (pt ν α 2 0) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

theorem bump_support {ν : Point 2} {hν : ‖ν‖ = 1} {α : ℝ} {p : Point 2}
    (hp : p ∈ (dom ν hν α).boundary) (h : bump ν α p ≠ 0) :
    inner ℝ p ν + α = 2 ∧ |inner ℝ p (perp ν)| < 1 / 2 := by
  refine near_flat hp ?_
  by_contra hc
  exact h ((bump ν α).zero_of_le_dist (not_lt.1 hc))

/-- The point at which the solutions are evaluated. -/
def x₀ (ν : Point 2) (α : ℝ) : Point 2 := pt ν α (2 - 1 / 32) 0

theorem x₀_mem {ν : Point 2} (hν : ‖ν‖ = 1) (α : ℝ) : x₀ ν α ∈ (dom ν hν α).interior := by
  rw [x₀, mem_dom, rho_pt hν, prof_zero (s := 0) (by simp), add_zero, sub_neg]
  exact prof_lt (abs_lt.2 ⟨by norm_num, by norm_num⟩)

/-- The centre of the barrier, outside of the domain. -/
def qc (ν : Point 2) (α : ℝ) : Point 2 := pt ν α (2 + 1 / 16) 0

/-- The barrier. -/
def wbar (ν : Point 2) (α : ℝ) (x : Point 2) : ℝ :=
  Real.exp (-(256 * ‖x - qc ν α‖ ^ 2)) - Real.exp (-4)

theorem wbar_contDiff (ν : Point 2) (α : ℝ) : ContDiff ℝ ∞ (wbar ν α) :=
  (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).const_smul (256 : ℝ)).neg.exp.sub
    contDiff_const

theorem lap_wbar (ν : Point 2) (α : ℝ) (x : Point 2) :
    lap (wbar ν α) x = Real.exp (-(256 * ‖x - qc ν α‖ ^ 2)) *
      (262144 * ‖x - qc ν α‖ ^ 2 - 1024) := by
  set z := x - qc ν α with hz
  have h1 : ∀ i : Fin 2, iteratedDeriv 2 (fun s : ℝ => wbar ν α (x + s • basis i)) 0 =
      Real.exp (-(256 * ‖z‖ ^ 2)) * (262144 * z i ^ 2 - 512) := by
    intro i
    have h2 : (fun s : ℝ => wbar ν α (x + s • basis i)) =
        fun s => Real.exp (-(256 * (‖z‖ ^ 2 + 2 * z i * s + s ^ 2))) - Real.exp (-4) := by
      funext s
      have hb1 : ‖(basis i : Point 2)‖ = 1 := by simp [basis]
      have hb2 : inner ℝ z (basis i : Point 2) = z i := by
        simp [basis, EuclideanSpace.inner_single_right]
      rw [wbar, show x + s • basis i - qc ν α = z + s • basis i by rw [hz]; abel,
        norm_add_sq_real, inner_smul_right, hb2, norm_smul, hb1, Real.norm_eq_abs, mul_one, sq_abs]
      ring_nf
    have hin : ∀ s : ℝ, HasDerivAt (fun s => -(256 * (‖z‖ ^ 2 + 2 * z i * s + s ^ 2)))
        (-(256 * (2 * z i + 2 * s))) s := by
      intro s
      have h := ((((hasDerivAt_id s).const_mul (2 * z i)).const_add (‖z‖ ^ 2)).add
        (hasDerivAt_pow 2 s)).const_mul 256 |>.neg
      simpa [Pi.add_def, Pi.neg_def] using h
    have h3 : deriv (fun s => Real.exp (-(256 * (‖z‖ ^ 2 + 2 * z i * s + s ^ 2))) -
        Real.exp (-4)) = fun s => Real.exp (-(256 * (‖z‖ ^ 2 + 2 * z i * s + s ^ 2))) *
          (-(256 * (2 * z i + 2 * s))) := by
      funext s
      exact ((hin s).exp.sub_const _).deriv
    have h4 : HasDerivAt (fun s : ℝ => -(256 * (2 * z i + 2 * s))) (-(256 * 2)) 0 := by
      have h := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * z i)).const_mul 256).neg
      simpa [Pi.neg_def] using h
    rw [h2, iteratedDeriv_succ, iteratedDeriv_one, h3, ((hin 0).exp.fun_mul h4).deriv]
    ring_nf
  have h5 : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_two]
    ring
  rw [lap, Fin.sum_univ_two, h1, h1, h5]
  ring

/-- The barrier gives the positivity of the harmonic function with the cutoff as boundary value. -/
theorem barrier {ν : Point 2} (hν : ‖ν‖ = 1) (α : ℝ) {s : Point 2 → ℝ}
    (hs : Harm (dom ν hν α) s) (hb : ∀ p ∈ (dom ν hν α).boundary, s p = bump ν α p) :
    0 < wbar ν α (x₀ ν α) ∧ wbar ν α (x₀ ν α) ≤ s (x₀ ν α) := by
  have hdist : ∀ a : ℝ, ‖pt ν α a 0 - qc ν α‖ = |a - (2 + 1 / 16)| := by
    intro a
    have : pt ν α a 0 - qc ν α = (a - (2 + 1 / 16)) • ν := by
      simp only [qc, pt, zero_smul, add_zero]
      rw [← sub_smul]
      congr 1
      ring
    rw [this, norm_smul, hν, mul_one, Real.norm_eq_abs]
  constructor
  · rw [wbar, x₀, hdist, sq_abs, sub_pos, Real.exp_lt_exp]
    norm_num
  have hsm : SmoothNear (closure (dom ν hν α).interior) fun x => wbar ν α x - s x := by
    obtain ⟨U, hU, hKU, h⟩ := hs.1
    exact ⟨U, hU, hKU, (wbar_contDiff ν α).contDiffOn.sub h⟩
  have hfar : ∀ x ∈ (dom ν hν α).interior, 1 / 16 ≤ ‖x - qc ν α‖ := by
    intro x hx
    obtain ⟨ha, -⟩ := abs_coord_lt (mem_dom.1 hx)
    have h1 : inner ℝ (x - qc ν α) ν = inner ℝ x ν + α - (2 + 1 / 16) := by
      rw [inner_sub_left, qc]
      linarith [inner_pt_left hν α (2 + 1 / 16) 0]
    have h2 := abs_real_inner_le_norm (x - qc ν α) ν
    rw [h1, hν, mul_one] at h2
    have h3 := (abs_lt.1 ha).2
    have h4 := neg_abs_le (inner ℝ x ν + α - (2 + 1 / 16))
    linarith
  have key := max_principle (dom ν hν α) hsm (M := 0) (fun x hx => ?_) (fun p hp => ?_)
    (x₀ ν α) (subset_closure (x₀_mem hν α))
  · linarith
  · rw [lap_sub (wbar_contDiff ν α).contDiffAt
      (contDiffAt_of_smoothNear hs.1 (subset_closure hx)), hs.2 x hx, sub_zero, lap_wbar]
    have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 16) (hfar x hx) 2
    exact mul_nonneg (Real.exp_pos _).le (by nlinarith)
  · rw [hb p hp, sub_nonpos]
    rcases le_or_gt (1 / 64) (‖p - qc ν α‖ ^ 2) with h | h
    · refine le_trans ?_ ((bump ν α).nonneg)
      rw [wbar, sub_nonpos, Real.exp_le_exp]
      linarith
    · have h1 : ‖p - qc ν α‖ < 1 / 8 := by
        have := abs_lt_of_sq_lt_sq (show ‖p - qc ν α‖ ^ 2 < (1 / 8) ^ 2 by
          norm_num at h ⊢; exact h) (by norm_num)
        rwa [abs_norm] at this
      have h2 : ‖qc ν α - pt ν α 2 0‖ = 1 / 16 := by
        have : qc ν α - pt ν α 2 0 = (1 / 16 : ℝ) • ν := by
          simp only [qc, pt, zero_smul, add_zero]
          rw [← sub_smul]
          congr 1
          ring
        rw [this, norm_smul, hν, mul_one, Real.norm_of_nonneg (by norm_num)]
      have h3 : p ∈ Metric.closedBall (pt ν α 2 0) (bump ν α).rIn := by
        rw [Metric.mem_closedBall]
        change dist p (pt ν α 2 0) ≤ 1 / 4
        have := dist_triangle p (qc ν α) (pt ν α 2 0)
        rw [dist_eq_norm p (qc ν α), dist_eq_norm (qc ν α), h2] at this
        linarith
      rw [(bump ν α).one_of_mem_closedBall h3, wbar]
      have h4 : Real.exp (-(256 * ‖p - qc ν α‖ ^ 2)) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_nonpos]
        positivity
      linarith [Real.exp_pos (-4)]

end BoundaryLayers.Flat
