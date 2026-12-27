/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.Collar.Boundary

/-! Facts about an arbitrary collar: the depth is the signed distance, derivatives of the normal coordinates, and
segments to nearest boundary points. Expansion paper, Section 2.1. -/

open Set Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.Collar

variable {d : ℕ} {Ω : SmoothDomain d} (col : Collar Ω)

/-- The unit normal at the foot point. -/
@[expose] public def normalField (x : Point d) : Point d := Ω.normal (col.foot x)

public theorem boundary_nonempty_of_mem {δ : ℝ} {x : Point d} (hx : x ∈ thickening δ Ω.boundary) :
    Ω.boundary.Nonempty := by
  obtain ⟨z, hz, -⟩ := mem_thickening_iff.1 hx
  exact ⟨z, hz⟩

public theorem mem_thickening_of_mem_boundary {p : Point d} (hp : p ∈ Ω.boundary) :
    p ∈ thickening (2 * col.radius) Ω.boundary :=
  self_subset_thickening (by linarith [col.radius_pos]) _ hp

public theorem norm_normal_of_mem {p : Point d} (hp : p ∈ Ω.boundary) : ‖Ω.normal p‖ = 1 := by
  obtain ⟨ρ, hρ⟩ := exists_defines Ω
  exact hρ.norm_normal hp

/-! ### The foot point is the nearest point -/

/-- Every nearest boundary point is the foot, and the absolute depth is the distance to it. -/
public theorem foot_eq_of_nearest {x q : Point d} (hx : x ∈ thickening (2 * col.radius) Ω.boundary)
    (hq : q ∈ Ω.boundary) (hqd : infDist x Ω.boundary = dist x q) :
    col.foot x = q ∧ |col.depth x| = dist x q := by
  obtain ⟨ρ, hρ⟩ := exists_defines Ω
  obtain ⟨t, hxt, ht⟩ := hρ.eq_add_smul_normal (x := x) hq
    (fun z hz => hqd ▸ infDist_le_dist_of_mem hz)
  have hx' : x = q - (-t) • Ω.normal q := by rw [neg_smul, sub_neg_eq_add]; exact hxt
  have htr : |(-t)| < 2 * col.radius := by
    rw [abs_neg, ht, ← hqd]
    exact (mem_thickening_iff_infDist_lt (boundary_nonempty_of_mem hx)).1 hx
  obtain ⟨hf, hdp⟩ := col.inverse q hq (-t) htr
  rw [← hx'] at hf hdp
  exact ⟨hf, by rw [hdp, abs_neg, ht]⟩

public theorem abs_depth_eq_infDist {x : Point d} (hx : x ∈ thickening (2 * col.radius) Ω.boundary) :
    |col.depth x| = infDist x Ω.boundary := by
  have hne := boundary_nonempty_of_mem hx
  obtain ⟨q, hq, hqd⟩ := exists_nearest hne x
  rw [(col.foot_eq_of_nearest hx hq hqd).2, hqd]

public theorem dist_foot {x : Point d} (hx : x ∈ thickening (2 * col.radius) Ω.boundary) :
    dist x (col.foot x) = infDist x Ω.boundary := by
  have hne := boundary_nonempty_of_mem hx
  obtain ⟨q, hq, hqd⟩ := exists_nearest hne x
  rw [(col.foot_eq_of_nearest hx hq hqd).1, hqd]

public theorem foot_mem_boundary {x : Point d} (hx : x ∈ thickening (2 * col.radius) Ω.boundary) :
    col.foot x ∈ Ω.boundary :=
  (col.coordinates x hx).1

public theorem eq_foot_sub {x : Point d} (hx : x ∈ thickening (2 * col.radius) Ω.boundary) :
    x = col.foot x - col.depth x • col.normalField x :=
  (col.coordinates x hx).2.2.1

public theorem foot_of_mem_boundary {p : Point d} (hp : p ∈ Ω.boundary) : col.foot p = p := by
  have := (col.inverse p hp 0 (by simpa using col.radius_pos)).1
  simpa using this

public theorem depth_of_mem_boundary {p : Point d} (hp : p ∈ Ω.boundary) : col.depth p = 0 := by
  have := (col.inverse p hp 0 (by simpa using col.radius_pos)).2
  simpa using this

public theorem foot_foot {x : Point d} (hx : x ∈ thickening (2 * col.radius) Ω.boundary) :
    col.foot (col.foot x) = col.foot x :=
  col.foot_of_mem_boundary (col.foot_mem_boundary hx)

/-- The foot is constant along normals. -/
public theorem foot_sub_smul_normal {p : Point d} (hp : p ∈ Ω.boundary) {s : ℝ}
    (hs : |s| < 2 * col.radius) : col.foot (p - s • Ω.normal p) = p :=
  (col.inverse p hp s hs).1

public theorem dist_eq_depth {x : Point d} (hx : x ∈ thickening (2 * col.radius) Ω.boundary)
    (hc : x ∈ closure Ω.interior) : Ω.dist x = col.depth x := by
  change infDist x Ω.boundary = col.depth x
  rw [← col.abs_depth_eq_infDist hx]
  refine abs_of_nonneg ?_
  by_cases hi : x ∈ Ω.interior
  · exact ((col.coordinates x hx).2.2.2.1 hi).le
  · have hb : x ∈ Ω.boundary := by
      change x ∈ frontier Ω.interior
      rw [(isOpen_domain Ω).frontier_eq]
      exact ⟨hc, hi⟩
    rw [col.depth_of_mem_boundary hb]

/-! ### Smoothness and derivatives -/

public theorem contDiffAt_foot {x : Point d} (hx : x ∈ thickening (2 * col.radius) Ω.boundary) :
    ContDiffAt ℝ ∞ col.foot x :=
  col.smooth.1.contDiffAt (isOpen_thickening.mem_nhds hx)

public theorem contDiffAt_depth {x : Point d} (hx : x ∈ thickening (2 * col.radius) Ω.boundary) :
    ContDiffAt ℝ ∞ col.depth x :=
  col.smooth.2.contDiffAt (isOpen_thickening.mem_nhds hx)

private theorem normalField_eventuallyEq {ρ : Point d → ℝ} (hρ : Defines Ω ρ) {x : Point d}
    (hx : x ∈ thickening (2 * col.radius) Ω.boundary) :
    col.normalField =ᶠ[𝓝 x] fun y => unitGrad ρ (col.foot y) := by
  filter_upwards [isOpen_thickening.mem_nhds hx] with y hy
  exact (hρ.unitGrad_eq (col.foot_mem_boundary hy)).symm

public theorem contDiffAt_normalField {x : Point d}
    (hx : x ∈ thickening (2 * col.radius) Ω.boundary) : ContDiffAt ℝ ∞ col.normalField x := by
  obtain ⟨ρ, hρ⟩ := exists_defines Ω
  have h1 := hρ.contDiffAt_unitGrad (hρ.fderiv_ne_zero (col.foot_mem_boundary hx))
  exact (h1.comp x (col.contDiffAt_foot hx)).congr_of_eventuallyEq
    (col.normalField_eventuallyEq hρ hx)

public theorem contDiffOn_normalField :
    ContDiffOn ℝ ∞ col.normalField (thickening (2 * col.radius) Ω.boundary) :=
  fun _ hx => (col.contDiffAt_normalField hx).contDiffWithinAt

/-- The normal composed with the foot is smooth. -/
public theorem exists_smooth_normal :
    ∃ N : Point d → Point d, ContDiffOn ℝ ∞ N (thickening (2 * col.radius) Ω.boundary) ∧
      ∀ x ∈ thickening (2 * col.radius) Ω.boundary, N x = Ω.normal (col.foot x) :=
  ⟨col.normalField, col.contDiffOn_normalField, fun _ _ => rfl⟩

/-- The derivative of the foot maps into the tangent plane. -/
public theorem inner_normal_fderiv_foot {x : Point d}
    (hx : x ∈ thickening (2 * col.radius) Ω.boundary) (v : Point d) :
    inner ℝ (Ω.normal (col.foot x)) (fderiv ℝ col.foot x v) = 0 := by
  obtain ⟨ρ, hρ⟩ := exists_defines Ω
  have hf := ((col.contDiffAt_foot hx).differentiableAt (by simp)).hasFDerivAt
  have h1 := (hρ.differentiable (col.foot x)).hasFDerivAt.comp x hf
  have h2 : (ρ ∘ col.foot) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_thickening.mem_nhds hx] with y hy
    exact hρ.apply_boundary (col.foot_mem_boundary hy)
  have h3 := congrArg (fun L => L v)
    (h1.unique ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq h2))
  obtain ⟨c, hc, hv⟩ := (hρ.2.2 _ (col.foot_mem_boundary hx)).2.2
  have h4 : c * inner ℝ (Ω.normal (col.foot x)) (fderiv ℝ col.foot x v) = 0 := by
    rw [← hv]
    simpa using h3
  exact (mul_eq_zero.1 h4).resolve_left hc.ne'

/-- The gradient of the depth is the inward normal at the foot. -/
public theorem fderiv_depth {x : Point d} (hx : x ∈ thickening (2 * col.radius) Ω.boundary)
    (v : Point d) : fderiv ℝ col.depth x v = -inner ℝ (Ω.normal (col.foot x)) v := by
  obtain ⟨ρ, hρ⟩ := exists_defines Ω
  have hp := col.foot_mem_boundary hx
  have hreg := hρ.fderiv_ne_zero hp
  have hf := ((col.contDiffAt_foot hx).differentiableAt (by simp)).hasFDerivAt
  have hU := ((hρ.contDiffAt_unitGrad hreg).differentiableAt (by simp)).hasFDerivAt
  have hN := (hU.comp x hf).congr_of_eventuallyEq (col.normalField_eventuallyEq hρ hx)
  have hunit : ∀ y ∈ thickening (2 * col.radius) Ω.boundary,
      inner ℝ (col.normalField y) (col.normalField y) = (1 : ℝ) := fun y hy => by
    rw [real_inner_self_eq_norm_sq]
    change ‖Ω.normal (col.foot y)‖ ^ 2 = 1
    rw [hρ.norm_normal (col.foot_mem_boundary hy), one_pow]
  have heq : col.depth =ᶠ[𝓝 x] fun y => inner ℝ (col.foot y - y) (col.normalField y) := by
    filter_upwards [isOpen_thickening.mem_nhds hx] with y hy
    have : col.foot y - y = col.depth y • col.normalField y :=
      sub_eq_of_eq_add' (sub_eq_iff_eq_add.1 (col.eq_foot_sub hy).symm)
    rw [this, real_inner_smul_left, hunit y hy, mul_one]
  have hd := ((hf.sub (hasFDerivAt_id x)).inner ℝ hN).congr_of_eventuallyEq heq
  have hfx : col.foot x - x = col.depth x • col.normalField x :=
    sub_eq_of_eq_add' (sub_eq_iff_eq_add.1 (col.eq_foot_sub hx).symm)
  have hNx : col.normalField x = Ω.normal (col.foot x) := rfl
  have h0 : inner ℝ (col.normalField x)
      (fderiv ℝ (unitGrad ρ) (col.foot x) (fderiv ℝ col.foot x v)) = 0 := by
    rw [hNx, ← hρ.unitGrad_eq hp]
    exact hρ.inner_fderiv_unitGrad hreg _
  have h1 : inner ℝ (fderiv ℝ col.foot x v) (col.normalField x) = 0 := by
    rw [real_inner_comm]
    exact col.inner_normal_fderiv_foot hx v
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    Pi.sub_apply, id_eq, _root_.sub_apply, ContinuousLinearMap.coe_id', hfx]
  rw [real_inner_smul_left, h0, inner_sub_left, h1, mul_zero, zero_add, zero_sub, real_inner_comm,
    hNx]

/-- At a boundary point the derivative of the foot is the tangential projection. -/
public theorem fderiv_foot_of_mem_boundary {p : Point d} (hp : p ∈ Ω.boundary) (v : Point d) :
    fderiv ℝ col.foot p v = project (Ω.normal p) v := by
  have hx := col.mem_thickening_of_mem_boundary hp
  have hD := ((col.contDiffAt_depth hx).differentiableAt (by simp)).hasFDerivAt
  have hN := ((col.contDiffAt_normalField hx).differentiableAt (by simp)).hasFDerivAt
  have heq : col.foot =ᶠ[𝓝 p] fun y => y + col.depth y • col.normalField y := by
    filter_upwards [isOpen_thickening.mem_nhds hx] with y hy
    exact sub_eq_iff_eq_add.1 (col.eq_foot_sub hy).symm
  have hf := ((hasFDerivAt_id p).add (hD.smul hN)).congr_of_eventuallyEq heq
  have hn : col.normalField p = Ω.normal p := by
    rw [normalField, col.foot_of_mem_boundary hp]
  rw [hf.fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.coe_id', id_eq,
    ContinuousLinearMap.smulRight_apply, col.depth_of_mem_boundary hp,
    zero_smul, zero_add]
  rw [col.fderiv_depth hx, col.foot_of_mem_boundary hp, hn, project, neg_smul, ← sub_eq_add_neg]

/-! ### Bounds -/

private theorem exists_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Point d → F} (hf : ContDiffOn ℝ ∞ f (thickening (2 * col.radius) Ω.boundary)) (i : ℕ) :
    ∃ C : ℝ, ∀ x ∈ thickening col.radius Ω.boundary, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
  have hsub : cthickening col.radius Ω.boundary ⊆ thickening (2 * col.radius) Ω.boundary :=
    cthickening_subset_thickening' (by linarith [col.radius_pos])
      (by linarith [col.radius_pos]) _
  have hcont : ContinuousOn (iteratedFDeriv ℝ i f) (thickening (2 * col.radius) Ω.boundary) :=
    (hf.continuousOn_iteratedFDerivWithin (m := i) (mod_cast le_top)
      isOpen_thickening.uniqueDiffOn).congr
      (fun x hx => (iteratedFDerivWithin_of_isOpen i isOpen_thickening hx).symm)
  obtain ⟨C, hC⟩ := ((isCompact_boundary Ω).cthickening (r := col.radius)).exists_bound_of_continuousOn
    (hcont.mono hsub)
  exact ⟨C, fun x hx => hC x (thickening_subset_cthickening _ _ hx)⟩

public theorem exists_bound_foot (i : ℕ) :
    ∃ C : ℝ, ∀ x ∈ thickening col.radius Ω.boundary, ‖iteratedFDeriv ℝ i col.foot x‖ ≤ C :=
  col.exists_bound col.smooth.1 i

public theorem exists_bound_depth (i : ℕ) :
    ∃ C : ℝ, ∀ x ∈ thickening col.radius Ω.boundary, ‖iteratedFDeriv ℝ i col.depth x‖ ≤ C :=
  col.exists_bound col.smooth.2 i

public theorem exists_bound_normalField (i : ℕ) :
    ∃ C : ℝ, ∀ x ∈ thickening col.radius Ω.boundary, ‖iteratedFDeriv ℝ i col.normalField x‖ ≤ C :=
  col.exists_bound col.contDiffOn_normalField i

/-! ### Segments to nearest boundary points -/

public theorem add_smul_sub_mem_interior {x q : Point d} (hx : x ∈ Ω.interior)
    (hq : q ∈ Ω.boundary) (hqd : infDist x Ω.boundary = dist x q) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    x + t • (q - x) ∈ Ω.interior := by
  have hpos : 0 < dist x q := dist_pos.2 fun h => notMem_interior_of_mem_boundary hq (h ▸ hx)
  have hxb : x ∈ ball x (dist x q) := mem_ball_self hpos
  have hcover : ball x (dist x q) ⊆ Ω.interior ∪ (closure Ω.interior)ᶜ := by
    intro y hy
    by_cases hi : y ∈ Ω.interior
    · exact Or.inl hi
    · refine Or.inr fun hc => ?_
      have hb : y ∈ Ω.boundary := by
        change y ∈ frontier Ω.interior
        rw [(isOpen_domain Ω).frontier_eq]
        exact ⟨hc, hi⟩
      have h1 := infDist_le_dist_of_mem (x := x) hb
      rw [hqd, dist_comm x y] at h1
      exact (mem_ball.1 hy).not_ge h1
  have hsub : ball x (dist x q) ⊆ Ω.interior := by
    rcases (convex_ball x (dist x q)).isPreconnected.subset_or_subset (isOpen_domain Ω)
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) hcover
      with h | h
    · exact h
    · exact (h hxb (subset_closure hx)).elim
  refine hsub ?_
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1,
    ← dist_eq_norm, dist_comm q x]
  exact mul_lt_of_lt_one_left hpos ht.2

public theorem segment_nearest_subset_closure {x q : Point d} (hx : x ∈ closure Ω.interior)
    (hq : q ∈ Ω.boundary) (hqd : infDist x Ω.boundary = dist x q) :
    segment ℝ x q ⊆ closure Ω.interior := by
  by_cases hi : x ∈ Ω.interior
  · rw [segment_eq_image']
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.2.lt_or_eq with h1 | h1
    · exact subset_closure (add_smul_sub_mem_interior hi hq hqd ⟨ht.1, h1⟩)
    · have : x + t • (q - x) = q := by rw [h1, one_smul, add_sub_cancel]
      simp only [this]
      exact frontier_subset_closure hq
  · have hb : x ∈ Ω.boundary := by
      change x ∈ frontier Ω.interior
      rw [(isOpen_domain Ω).frontier_eq]
      exact ⟨hx, hi⟩
    rw [infDist_zero_of_mem hb] at hqd
    rw [← dist_eq_zero.1 hqd.symm, segment_same]
    exact singleton_subset_iff.2 hx

end BoundaryLayers.Collar
