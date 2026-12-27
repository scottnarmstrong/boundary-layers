/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.Domain
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LagrangeMultipliers
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.Convex

/-! The boundary of a smooth domain without convexity: the unit normal field, nearest points and the quadratic
estimate of the boundary. Expansion paper, Section 2.1. -/

@[expose] public section

open Set Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.Collar

variable {d : ℕ}

/-- `ρ` is a smooth defining function of `Ω`. -/
def Defines (Ω : SmoothDomain d) (ρ : Point d → ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧ Ω.interior = {x | ρ x < 0} ∧
    ∀ x ∈ frontier Ω.interior, ρ x = 0 ∧ ‖Ω.normal x‖ = 1 ∧
      ∃ c : ℝ, 0 < c ∧ ∀ v, fderiv ℝ ρ x v = c * inner ℝ (Ω.normal x) v

/-- The normalized gradient, the extension of the unit normal off the boundary. -/
def unitGrad (ρ : Point d → ℝ) (x : Point d) : Point d := ‖gradient ρ x‖⁻¹ • gradient ρ x

theorem exists_defines (Ω : SmoothDomain d) : ∃ ρ, Defines Ω ρ := Ω.definingFunction

theorem isOpen_domain (Ω : SmoothDomain d) : IsOpen Ω.interior := by
  obtain ⟨ρ, hρ, hset, -⟩ := exists_defines Ω
  rw [hset]
  exact isOpen_lt hρ.continuous continuous_const

theorem isCompact_boundary (Ω : SmoothDomain d) : IsCompact Ω.boundary :=
  Ω.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

theorem notMem_interior_of_mem_boundary {Ω : SmoothDomain d} {p : Point d} (hp : p ∈ Ω.boundary) :
    p ∉ Ω.interior := by
  have h : p ∈ frontier Ω.interior := hp
  rw [(isOpen_domain Ω).frontier_eq] at h
  exact h.2

theorem nonempty_boundary (Ω : SmoothDomain d) (hd : 1 ≤ d) : Ω.boundary.Nonempty := by
  have : Nontrivial (Point d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  refine nonempty_frontier_iff.2 ⟨Ω.nonempty, fun h => ?_⟩
  exact NormedSpace.unbounded_univ ℝ (Point d) (h ▸ Ω.bounded)

theorem exists_nearest {Ω : SmoothDomain d} (hne : Ω.boundary.Nonempty) (x : Point d) :
    ∃ q ∈ Ω.boundary, infDist x Ω.boundary = dist x q :=
  (isCompact_boundary Ω).exists_infDist_eq_dist hne x

variable {Ω : SmoothDomain d} {ρ : Point d → ℝ}

theorem Defines.differentiable (h : Defines Ω ρ) : Differentiable ℝ ρ :=
  h.1.differentiable (by simp)

theorem Defines.apply_boundary (h : Defines Ω ρ) {p : Point d} (hp : p ∈ Ω.boundary) : ρ p = 0 :=
  (h.2.2 p hp).1

theorem Defines.norm_normal (h : Defines Ω ρ) {p : Point d} (hp : p ∈ Ω.boundary) :
    ‖Ω.normal p‖ = 1 :=
  (h.2.2 p hp).2.1

theorem Defines.gradient_eq (h : Defines Ω ρ) {p : Point d} (hp : p ∈ Ω.boundary) :
    ∃ c : ℝ, 0 < c ∧ gradient ρ p = c • Ω.normal p := by
  obtain ⟨c, hc, hv⟩ := (h.2.2 p hp).2.2
  refine ⟨c, hc, ext_inner_right ℝ fun v => ?_⟩
  rw [inner_gradient_left, real_inner_smul_left, hv]

theorem Defines.unitGrad_eq (h : Defines Ω ρ) {p : Point d} (hp : p ∈ Ω.boundary) :
    unitGrad ρ p = Ω.normal p := by
  obtain ⟨c, hc, hg⟩ := h.gradient_eq hp
  rw [unitGrad, hg, norm_smul, h.norm_normal hp, Real.norm_of_nonneg hc.le, mul_one, smul_smul,
    inv_mul_cancel₀ hc.ne', one_smul]

theorem Defines.fderiv_ne_zero (h : Defines Ω ρ) {p : Point d} (hp : p ∈ Ω.boundary) :
    fderiv ℝ ρ p ≠ 0 := by
  obtain ⟨c, hc, hv⟩ := (h.2.2 p hp).2.2
  intro h0
  have := hv (Ω.normal p)
  rw [h0, real_inner_self_eq_norm_sq, h.norm_normal hp] at this
  simp at this
  linarith

/-- A zero of `ρ` at which `ρ` is not critical lies on the boundary. -/
theorem Defines.mem_boundary (h : Defines Ω ρ) {z : Point d} (h0 : ρ z = 0) (h1 : fderiv ℝ ρ z ≠ 0) :
    z ∈ Ω.boundary := by
  change z ∈ frontier Ω.interior
  rw [(isOpen_domain Ω).frontier_eq]
  refine ⟨?_, by rw [h.2.1]; simp [h0]⟩
  by_contra hz
  refine h1 (IsLocalMin.fderiv_eq_zero ?_)
  have : (closure Ω.interior)ᶜ ∈ 𝓝 z := isClosed_closure.isOpen_compl.mem_nhds hz
  filter_upwards [this] with y hy
  have hy' : y ∉ Ω.interior := fun hy' => hy (subset_closure hy')
  rw [h.2.1] at hy'
  rw [h0]
  exact not_lt.1 hy'

theorem Defines.isOpen_regular (h : Defines Ω ρ) : IsOpen {x | fderiv ℝ ρ x ≠ 0} :=
  isOpen_ne_fun (h.1.continuous_fderiv (by simp)) continuous_const

theorem Defines.gradient_ne_zero {x : Point d} (hx : fderiv ℝ ρ x ≠ 0) : gradient ρ x ≠ 0 := by
  intro h0
  refine hx (ContinuousLinearMap.ext fun v => ?_)
  rw [← inner_gradient_left, h0]
  simp

theorem Defines.contDiffAt_unitGrad (h : Defines Ω ρ) {x : Point d} (hx : fderiv ℝ ρ x ≠ 0) :
    ContDiffAt ℝ ∞ (unitGrad ρ) x := by
  have hg : ContDiff ℝ ∞ (gradient ρ) :=
    (InnerProductSpace.toDual ℝ (Point d)).symm.toContinuousLinearEquiv.contDiff.comp
      (h.1.fderiv_right (by simp))
  have hne := Defines.gradient_ne_zero hx
  exact ((hg.contDiffAt.norm ℝ hne).inv (norm_ne_zero_iff.2 hne)).smul hg.contDiffAt

theorem Defines.norm_unitGrad {x : Point d} (hx : fderiv ℝ ρ x ≠ 0) : ‖unitGrad ρ x‖ = 1 :=
  norm_smul_inv_norm (Defines.gradient_ne_zero hx)

/-- The derivative of a unit field is orthogonal to the field. -/
theorem Defines.inner_fderiv_unitGrad (h : Defines Ω ρ) {x : Point d} (hx : fderiv ℝ ρ x ≠ 0)
    (v : Point d) : inner ℝ (unitGrad ρ x) (fderiv ℝ (unitGrad ρ) x v) = 0 := by
  have hN := ((h.contDiffAt_unitGrad hx).differentiableAt (by simp)).hasFDerivAt
  have h1 := hN.norm_sq
  have h2 : (fun y => ‖unitGrad ρ y‖ ^ 2) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [h.isOpen_regular.mem_nhds hx] with y hy
    rw [Defines.norm_unitGrad hy, one_pow]
  have h3 := congrArg (fun L => L v) (h1.unique ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq h2))
  simpa using h3

/-- The vector from a nearest boundary point to `x` is normal. -/
theorem Defines.eq_add_smul_normal (h : Defines Ω ρ) {x q : Point d} (hq : q ∈ Ω.boundary)
    (hmin : ∀ z ∈ Ω.boundary, dist x q ≤ dist x z) :
    ∃ t : ℝ, x = q + t • Ω.normal q ∧ |t| = dist x q := by
  have hext : IsLocalExtrOn (fun z => inner ℝ (z - x) (z - x)) {z | ρ z = ρ q} q := by
    refine Or.inl ?_
    have hU := h.isOpen_regular.mem_nhds (h.fderiv_ne_zero hq)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with z hz hz0
    have hzb := h.mem_boundary (hz0.trans (h.apply_boundary hq)) hz
    have := hmin z hzb
    rw [dist_comm, dist_eq_norm, dist_comm, dist_eq_norm] at this
    change inner ℝ (q - x) (q - x) ≤ inner ℝ (z - x) (z - x)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    gcongr
  have hρs : HasStrictFDerivAt ρ (fderiv ℝ ρ q) q := h.1.contDiffAt.hasStrictFDerivAt (by simp)
  have h0 : HasStrictFDerivAt (fun z => z - x) (ContinuousLinearMap.id ℝ (Point d)) q :=
    (hasStrictFDerivAt_id q).sub_const x
  have hφ := h0.inner ℝ h0
  obtain ⟨a, b, hab, heq⟩ := hext.exists_multipliers_of_hasStrictFDerivAt_1d hρs hφ
  obtain ⟨c, hc, hv⟩ := (h.2.2 q hq).2.2
  have hb : b ≠ 0 := by
    intro hb
    rw [hb, zero_smul, add_zero] at heq
    rcases smul_eq_zero.1 heq with ha | hf
    · exact hab (by rw [ha, hb]; rfl)
    · exact h.fderiv_ne_zero hq hf
  have key : (a * c) • Ω.normal q + (2 * b) • (q - x) = 0 := by
    refine ext_inner_right ℝ fun v => ?_
    have := congrArg (fun L => L v) heq
    simp [hv, real_inner_comm v] at this
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_zero_left,
      real_inner_comm v (Ω.normal q), real_inner_comm v (q - x)]
    linear_combination this
  have hx : x = q + (a * c / (2 * b)) • Ω.normal q := by
    have h2b : (2 * b) ≠ 0 := mul_ne_zero two_ne_zero hb
    have := congrArg (fun w => (2 * b)⁻¹ • w) key
    simp only [smul_add, smul_smul, inv_mul_cancel₀ h2b, one_smul, smul_zero] at this
    rw [div_eq_inv_mul]
    rw [← sub_eq_zero, ← neg_eq_zero]
    refine Eq.trans ?_ this
    abel
  refine ⟨_, hx, ?_⟩
  conv_rhs => rw [dist_eq_norm]
  rw [show x - q = (a * c / (2 * b)) • Ω.normal q by rw [sub_eq_iff_eq_add']; exact hx,
    norm_smul, h.norm_normal hq, mul_one, Real.norm_eq_abs]

/-- The boundary stays quadratically close to its tangent planes, uniformly. -/
theorem Defines.quadratic (h : Defines Ω ρ) (hne : Ω.boundary.Nonempty) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p ∈ Ω.boundary, ∀ q ∈ Ω.boundary,
      |inner ℝ (Ω.normal p) (q - p)| ≤ K * ‖q - p‖ ^ 2 := by
  obtain ⟨R, hR⟩ := (isCompact_boundary Ω).isBounded.subset_closedBall 0
  have hD : ContDiff ℝ 1 (fderiv ℝ ρ) := h.1.fderiv_right (by simp)
  obtain ⟨M, hM⟩ := hD.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : Point d) R) (isCompact_closedBall _ _)
  have hg : Continuous fun x => ‖fderiv ℝ ρ x‖ := (h.1.continuous_fderiv (by simp)).norm
  obtain ⟨p0, hp0, hmin⟩ := (isCompact_boundary Ω).exists_isMinOn hne hg.continuousOn
  set c0 := ‖fderiv ℝ ρ p0‖ with hc0
  have hc0pos : 0 < c0 := norm_pos_iff.2 (h.fderiv_ne_zero hp0)
  refine ⟨M / c0, by positivity, fun p hp q hq => ?_⟩
  obtain ⟨c, hc, hv⟩ := (h.2.2 p hp).2.2
  have hcc : c0 ≤ c := by
    refine le_trans (hmin hp) (ContinuousLinearMap.opNorm_le_bound _ hc.le fun v => ?_)
    rw [hv, norm_mul, Real.norm_of_nonneg hc.le]
    gcongr
    refine (norm_inner_le_norm _ _).trans ?_
    rw [h.norm_normal hp, one_mul]
  have hseg : segment ℝ p q ⊆ closedBall (0 : Point d) R :=
    (convex_closedBall _ _).segment_subset (hR hp) (hR hq)
  have hmv : ‖ρ q - ρ p - fderiv ℝ ρ p (q - p)‖ ≤ (M * ‖q - p‖) * ‖q - p‖ := by
    refine (convex_segment p q).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ => h.differentiable z) (fun z hz => ?_)
      (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
    refine (hM.norm_sub_le (hseg hz) (hR hp)).trans ?_
    gcongr
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have : a • p + b • q - p = b • (q - p) := by
      rw [show a = 1 - b by linarith]; module
    rw [this, norm_smul, Real.norm_of_nonneg hb]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  rw [h.apply_boundary hp, h.apply_boundary hq, sub_self, zero_sub, norm_neg, hv, norm_mul,
    Real.norm_of_nonneg hc.le, Real.norm_eq_abs] at hmv
  rw [div_mul_eq_mul_div, le_div_iff₀ hc0pos]
  calc |inner ℝ (Ω.normal p) (q - p)| * c0
      ≤ |inner ℝ (Ω.normal p) (q - p)| * c := by gcongr
    _ = c * |inner ℝ (Ω.normal p) (q - p)| := mul_comm _ _
    _ ≤ M * ‖q - p‖ * ‖q - p‖ := hmv
    _ = M * ‖q - p‖ ^ 2 := by ring

end BoundaryLayers.Collar
