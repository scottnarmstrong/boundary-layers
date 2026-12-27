/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.LayerCalculus.Basic

/-! The physical gradient of a layer. Expansion paper, (2.6). -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.LayerCalculus

public theorem _root_.BoundaryLayers.Expansion.LayerChain.proof : Expansion.LayerChain.Stmt := by
  intro d m Ω col hd ε ν S F hε hF x hx hdist i
  dsimp only
  have hr := col.radius_pos
  have hO : IsOpen Ω.interior := by
    obtain ⟨ρ, hρ, hset, -⟩ := Ω.definingFunction
    rw [hset]
    exact isOpen_lt hρ.continuous continuous_const
  have : NeZero d := ⟨by lia⟩
  have hne : Ω.boundary.Nonempty :=
    nonempty_frontier_iff.2 ⟨Ω.nonempty, fun h => NormedSpace.unbounded_univ ℝ (Point d) (h ▸ Ω.bounded)⟩
  have hxt : x ∈ thickening (2 * col.radius) Ω.boundary :=
    (mem_thickening_iff_infDist_lt hne).2 (by change Ω.dist x < _; linarith)
  have hdd : Ω.dist x = col.depth x := col.dist_eq_depth hxt (subset_closure hx)
  set p := col.foot x with hp
  have hpb : p ∈ Ω.boundary := col.foot_mem_boundary hxt
  set t := Ω.dist x / ε with ht
  have ht0 : 0 ≤ t := div_nonneg infDist_nonneg hε.le
  have hεt : ε * t = col.depth x := by rw [ht, mul_div_cancel₀ _ hε.ne', hdd]
  have hzmem : (p, ε⁻¹ • x, t) ∈ layerSet col := ⟨boundary_subset_region col hpb, ht0⟩
  have hF' : DifferentiableAt ℝ F (p, ε⁻¹ • x, t) :=
    (hF.smooth.contDiffAt_infty hzmem).differentiableAt (by simp)
  have h1 := ((col.contDiffAt_foot hxt).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun x : Point d => ε⁻¹ • x) (ε⁻¹ • ContinuousLinearMap.id ℝ (Point d)) x :=
    (hasFDerivAt_id x).const_smul ε⁻¹
  have h3 := (((col.contDiffAt_depth hxt).differentiableAt (by simp)).hasFDerivAt).mul_const ε⁻¹
  have he : (fun x => F (col.foot x, ε⁻¹ • x, Ω.dist x / ε)) =ᶠ[𝓝 x]
      (F ∘ fun x => (col.foot x, ε⁻¹ • x, col.depth x * ε⁻¹)) := by
    filter_upwards [hO.mem_nhds hx, isOpen_thickening.mem_nhds hxt] with y hy hyt
    change F (col.foot y, ε⁻¹ • y, Ω.dist y / ε) = F (col.foot y, ε⁻¹ • y, col.depth y * ε⁻¹)
    rw [col.dist_eq_depth hyt (subset_closure hy), div_eq_mul_inv]
  have htt : col.depth x * ε⁻¹ = t := by rw [ht, hdd, div_eq_mul_inv]
  have hF'' : HasFDerivAt F (fderiv ℝ F (p, ε⁻¹ • x, t))
      (col.foot x, ε⁻¹ • x, col.depth x * ε⁻¹) := by
    rw [htt]
    exact hF'.hasFDerivAt
  have h4 := hF''.comp x (h1.prodMk (h2.prodMk h3))
  have hderiv : derivCoord i (fun x => F (col.foot x, ε⁻¹ • x, Ω.dist x / ε)) x =
      fderiv ℝ F (p, ε⁻¹ • x, t)
        (fderiv ℝ col.foot x (basis i), ε⁻¹ • basis i, ε⁻¹ * -(Ω.normal p i)) := by
    unfold derivCoord
    rw [he.fderiv_eq, h4.fderiv]
    change fderiv ℝ F (p, ε⁻¹ • x, t)
      (fderiv ℝ col.foot x (basis i), ε⁻¹ • basis i, ε⁻¹ * fderiv ℝ col.depth x (basis i)) = _
    rw [col.fderiv_depth hxt]
    have : inner ℝ (Ω.normal (col.foot x)) (basis i) = Ω.normal p i := by
      rw [basis, EuclideanSpace.inner_single_right, one_mul]
      rfl
    rw [this]
  have hκ : col.κ (ε * t) = 1 := by
    refine col.κ_spec.1 _ ?_
    rw [hεt, ← hdd, abs_of_nonneg (show 0 ≤ Ω.dist x from infDist_nonneg)]
    exact hdist.le
  have hfoot : p - (ε * t) • Ω.normal p = x := by
    rw [hεt]
    exact (col.eq_foot_sub hxt).symm
  have hpp : col.foot p = p := col.foot_foot hxt
  unfold frozenD defect
  dsimp only
  rw [hderiv, hpp, hκ, hfoot, mul_one, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · simp [smul_inv_smul₀ hε.ne']
  · simp [mul_inv_cancel_left₀ hε.ne']
    try ring

end BoundaryLayers.LayerCalculus
