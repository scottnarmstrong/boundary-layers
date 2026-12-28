/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Points
import all BoundaryLayers.Proofs.Dio.SurfaceTails.BoundaryTail
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Surface measure of the exceptional normals. -/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace BoundaryLayers.DioMeasure

private theorem height_sum (d : ℕ) (p : ℝ) (hp : (d : ℝ) < p) :
    Summable (fun k : {k : Fin d → ℤ // PrimitiveVector k} => ‖lattice k.1‖ ^ (-p)) := by
  classical
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let L : Submodule ℤ (Point d) := Submodule.span ℤ (Set.range b)
  let e (z : Fin d → ℤ) : L := ZSpan.floor b (lattice z)
  have hre (z : Fin d → ℤ) (i : Fin d) : b.repr (e z : Point d) i = (z i : ℝ) := by
    rw [ZSpan.repr_floor_apply]
    simp [b, lattice, vec]
  have he (z : Fin d → ℤ) : (e z : Point d) = lattice z := by
    apply b.ext_elem
    intro i
    rw [hre]
    simp [b, lattice, vec]
  have hinj : Function.Injective e := by
    intro z w h
    funext i
    exact Int.cast_injective (α := ℝ) (by rw [← hre z i, h, hre])
  have hr : -p < - (Module.finrank ℤ L : ℝ) := by
    rw [ZLattice.rank ℝ L]
    simpa using neg_lt_neg hp
  have hprim : Function.Injective
      (Subtype.val : {k : Fin d → ℤ // PrimitiveVector k} → Fin d → ℤ) :=
    Subtype.val_injective
  have hs := (ZLattice.summable_norm_rpow L _ hr).comp_injective (hinj.comp hprim)
  convert hs using 1
  funext k
  rw [Function.comp_apply, Function.comp_apply,
    ← show ‖(e k.1 : Point d)‖ = ‖e k.1‖ from rfl, he]

private theorem complement_bound (D : ℕ) (Ω : Domain (D + 1)) (σ : ℝ)
    (hD : 1 ≤ D) (hσ : ((D : ℝ) + 1) / D < σ) :
    ∃ C : ℝ, ∀ κ, 0 < κ →
      surface Ω (boundary Ω \ diophantineSet Ω κ σ) ≤ ENNReal.ofReal (C * κ ^ D) := by
  classical
  let K := {k : Fin (D + 1) → ℤ // PrimitiveVector k}
  let w (k : K) := ‖lattice k.1‖ ^ (-(σ * D))
  have hD₀ : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hp : ((D + 1 : ℕ) : ℝ) < σ * D := by
    push_cast
    exact (div_lt_iff₀ hD₀).mp hσ
  have hw : Summable w := height_sum (D + 1) _ hp
  obtain ⟨A, hA, hcap⟩ := normal_cap_bound DomainSurfaceBall.proof (by omega : 2 ≤ D + 1) Ω
  refine ⟨A * (∑' k, w k), ?_⟩
  intro κ hκ
  let caps (k : K) := Ω.normal ⁻¹' Metric.ball (direction k.1) (κ * ‖lattice k.1‖ ^ (-σ))
  have hsub : boundary Ω \ diophantineSet Ω κ σ ⊆ ⋃ k, caps k := by
    intro x hx
    have hn : ¬ ∀ k, PrimitiveVector k → κ * ‖lattice k‖ ^ (-σ) ≤ ‖Ω.normal x - direction k‖ :=
      fun h => hx.2 ⟨hx.1, h⟩
    push Not at hn
    obtain ⟨k, hk, hdist⟩ := hn
    refine mem_iUnion.mpr ⟨⟨k, hk⟩, ?_⟩
    change dist (Ω.normal x) (direction k) < κ * ‖lattice k‖ ^ (-σ)
    rwa [dist_eq_norm]
  have hterm (k : K) : surface Ω (caps k) ≤ ENNReal.ofReal ((A * κ ^ D) * w k) := by
    have hnorm : 0 < ‖lattice k.1‖ := by
      apply norm_pos_iff.mpr
      intro he
      apply k.2.1
      funext i
      have hi := congrArg (fun x : Point (D + 1) => x i) he
      exact_mod_cast (show (k.1 i : ℝ) = 0 from hi)
    refine (hcap (direction k.1) _ (mul_pos hκ (Real.rpow_pos_of_pos hnorm _))).trans_eq ?_
    rw [Nat.add_sub_cancel, mul_pow, mul_assoc]
    congr 2
    dsimp only [w]
    rw [← Real.rpow_natCast (‖lattice k.1‖ ^ (-σ)) D, ← Real.rpow_mul hnorm.le, neg_mul]
  calc
    surface Ω (boundary Ω \ diophantineSet Ω κ σ) ≤ surface Ω (⋃ k, caps k) := measure_mono hsub
    _ ≤ ∑' k, surface Ω (caps k) := measure_iUnion_le _
    _ ≤ ∑' k, ENNReal.ofReal ((A * κ ^ D) * w k) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal ((A * (∑' k, w k)) * κ ^ D) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by dsimp only [w]; positivity)
        (hw.mul_left (A * κ ^ D)), tsum_mul_left]
      congr 1
      ring

end BoundaryLayers.DioMeasure

namespace BoundaryLayers

public theorem diophantineSet_compl_measure : PointExpansion.Measure.Stmt := by
  intro D Ω σ hD hσ
  obtain ⟨C, hC⟩ := DioMeasure.complement_bound D Ω σ hD hσ
  refine ⟨⟨C, fun κ hκ _ => hC κ hκ⟩, ?_⟩
  let bad : Set (Point (D + 1)) :=
    {x | x ∈ boundary Ω ∧ ¬ ∃ κ, 0 < κ ∧ κ ≤ 1 ∧ x ∈ diophantineSet Ω κ σ}
  have hcont : Continuous (fun t : ℝ => ENNReal.ofReal (C * t ^ D)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow D))
  have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal (C * t ^ D)) (𝓝[>] 0) (𝓝 0) := by
    have h := hcont.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
    simpa [ContinuousWithinAt, zero_pow (by omega : D ≠ 0)] using h
  have hnull : surface Ω bad = 0 := by
    apply le_antisymm _ bot_le
    apply ge_of_tendsto hlim
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
      nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0), hsmall] with t ht ht1
    have hsub : bad ⊆ boundary Ω \ diophantineSet Ω t σ :=
      fun x hx => ⟨hx.1, fun hx' => hx.2 ⟨t, ht, ht1.le, hx'⟩⟩
    exact (measure_mono hsub).trans (hC t ht)
  have hgood : ∀ᵐ x ∂surface Ω, x ∉ bad := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hnull
  filter_upwards [ae_surface_boundary Ω, hgood] with x hx hx'
  by_contra h
  exact hx' ⟨hx, h⟩

end BoundaryLayers
