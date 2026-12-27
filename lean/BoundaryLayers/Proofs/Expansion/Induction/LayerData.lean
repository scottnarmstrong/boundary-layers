/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.Induction
public import BoundaryLayers.Proofs.Expansion.Stages.Basic
public import BoundaryLayers.Proofs.Expansion.LayerCalculus.Defect
public import BoundaryLayers.Proofs.Expansion.Induction.Transfer
import all BoundaryLayers.Proofs.Expansion.LayerCalculus.Defect

/-! The boundary values of the first layer on a piece: they are a trace field, and they are of size `q^l` on the
length `q³T`. Expansion paper, proof of Proposition 7.1, Step 1. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff Topology Nat

noncomputable section

namespace BoundaryLayers.Induction

variable {d m : ℕ} {Ω : SmoothDomain d} (col : Collar Ω)

/-- The point with the slow variable moved to its foot, for trace fields. -/
@[expose] public def footPair (z : Point d × Point d) : Point d × Point d := (col.foot z.1, z.2)

public theorem footPair_mem_closed {z : Point d × Point d} (hz : z.1 ∈ col.region) :
    footPair col z ∈ closure Ω.interior ×ˢ (univ : Set (Point d)) :=
  ⟨frontier_subset_closure (col.foot_mem_boundary (LayerCalculus.region_subset col hz)), mem_univ _⟩

public theorem smoothNear_footPair : SmoothNear (col.region ×ˢ univ) (footPair col) := by
  refine ⟨_, isOpen_base col, subset_rfl, ?_⟩
  exact (col.smooth.1.comp contDiffOn_fst fun _ h => LayerCalculus.region_subset col h.1).prodMk contDiffOn_snd

/-- Composition with the foot keeps a bound at one point, with a constant which does not depend on the length. -/
public theorem foot_bound (k : ℕ) : ∃ C > 0, ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ K : TwoScale d m,
    SmoothNear (closure Ω.interior ×ˢ univ) K → ∀ z : Point d × Point d, z.1 ∈ col.region → ∀ B : ℝ, 0 ≤ B →
      PointBound k s (col.foot z.1) B K →
      JetBound (slowScale d (Point d) s) k {z} (fun _ => C * B) (fun w => K (col.foot w.1, w.2)) := by
  obtain ⟨D, hD1, hD⟩ := LayerCalculus.footMap_jet col k
  refine ⟨k ! * D ^ k, mul_pos (by exact_mod_cast k.factorial_pos) (pow_pos (lt_of_lt_of_le one_pos hD1) k),
    fun s hs hs1 K sK z hz B hB h => ?_⟩
  -- the same statement for functions of the three variables of a layer field
  let π : Point d × Point d × ℝ →L[ℝ] Point d × Point d :=
    (ContinuousLinearMap.fst ℝ (Point d) (Point d × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ (Point d) ℝ).comp (ContinuousLinearMap.snd ℝ (Point d) (Point d × ℝ)))
  let ι : Point d × Point d →L[ℝ] Point d × Point d × ℝ :=
    (ContinuousLinearMap.fst ℝ (Point d) (Point d)).prod
      ((ContinuousLinearMap.snd ℝ (Point d) (Point d)).prod 0)
  have hπn : ‖π‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    change max ‖v.1‖ ‖v.2.1‖ ≤ max ‖v.1‖ (max ‖v.2.1‖ ‖v.2.2‖)
    exact max_le_max le_rfl (le_max_left _ _)
  have hιn : ‖ι‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    change max ‖v.1‖ (max ‖v.2‖ ‖(0 : ℝ)‖) ≤ max ‖v.1‖ ‖v.2‖
    rw [norm_zero, max_eq_left (norm_nonneg v.2)]
  set p := col.foot z.1 with hp
  have hpb : p ∈ Ω.boundary := col.foot_mem_boundary (LayerCalculus.region_subset col hz)
  have hpc : p ∈ closure Ω.interior := frontier_subset_closure hpb
  set z₃ : Point d × Point d × ℝ := (z.1, z.2, 0) with hz₃
  have hz₃m : z₃ ∈ layerSet col := ⟨hz, le_rfl⟩
  set w₃ := LayerCalculus.footMap col z₃ with hw₃
  have sK3 : SmoothNear {w₃} (fun w => K (π w)) :=
    SmoothNear.comp_mapsTo sK (Stages.smoothNear_of_contDiff π.contDiff) fun w hw => by
      rw [mem_singleton_iff.1 hw]
      exact ⟨hpc, mem_univ _⟩
  have h3 : JetBound (slowScale d (Point d × ℝ) s) k {w₃} (fun _ => B) (fun w => K (π w)) := by
    have h' : JetBound ((slowScale d (Point d) s).comp π) k ({p} ×ˢ univ) (fun _ => B) K :=
      JetBound.comp_dir_of_norm_le_one h π hπn
    have h'' := JetBound.comp_linear h' (LayerCalculus.mono_smoothNear sK (T := {p} ×ˢ univ) (by
      rintro w ⟨hw, -⟩
      exact ⟨mem_singleton_iff.1 hw ▸ hpc, mem_univ _⟩)) π (slowScale d (Point d × ℝ) s) (ContinuousLinearMap.ext fun _ => rfl)
    refine JetBound.mono_set h'' fun w hw => ?_
    rw [mem_singleton_iff.1 hw]
    exact ⟨rfl, mem_univ _⟩
  have sψ : SmoothNear {z₃} (LayerCalculus.footMap col) :=
    LayerCalculus.mono_smoothNear (LayerCalculus.smoothNear_footMap col) (singleton_subset_iff.2 hz₃m)
  have h4 := JetBound.comp_smooth h3 sK3 sψ (L' := slowScale d (Point d × ℝ) s)
    (fun w hw => by rw [mem_singleton_iff.1 hw]; rfl) hD1
    (fun i hi hik w hw => by rw [mem_singleton_iff.1 hw]; exact hD s hs hs1 i hi hik z₃ hz₃m)
  have s4 : SmoothNear {z₃} (fun w => K (π (LayerCalculus.footMap col w))) :=
    SmoothNear.comp_mapsTo (u := fun w => K (π w)) (ψ := LayerCalculus.footMap col) sK3 sψ fun w hw => by
      rw [mem_singleton_iff.1 hw]; rfl
  have h5 := JetBound.comp_linear (L := (slowScale d (Point d × ℝ) s).comp ι)
    (JetBound.comp_dir_of_norm_le_one h4 ι hιn) s4 ι (slowScale d (Point d) s)
    (ContinuousLinearMap.ext fun v => by
      change (s • v.1, v.2, (0 : ℝ)) = (s • v.1, v.2, (0 : ℝ))
      rfl)
  refine JetBound.mono_set h5 fun w hw => ?_
  rw [mem_singleton_iff.1 hw]
  rfl

end BoundaryLayers.Induction
