/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Series.CapInverse
public import BoundaryLayers.Proofs.Regularity.Series.Cutoff
public import BoundaryLayers.Proofs.Regularity.Series.Slope
public import BoundaryLayers.Proofs.Regularity.Cone.Derivatives

import all BoundaryLayers.Proofs.Regularity.Series.Slope

/-! Cap cone identities for the series of cones. -/

open Set Metric Filter
open scoped ContDiff RealInnerProductSpace Topology

namespace BoundaryLayers.Series

variable {D : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {ν : Point (D + 1)} {e : Point D →ₗᵢ[ℝ] Point (D + 1)}

/-- The chart used in a cone has unit angular coordinate. -/
public theorem coneCoords_mem {y : Point D} (hy : y ≠ 0) :
    (‖y‖, ‖y‖⁻¹ • y) ∈ polarDomain (Point D) := by
  have hp : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have h : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne']
  exact ⟨hp, by norm_num [h]⟩

/-- At a unit point of the positive hemisphere the cone subtracts the cut off difference. -/
public theorem capCone_cutoff {n : Point (D + 1)} (hν : ‖ν‖ = 1)
    (he : ∀ y, ⟪ν, e y⟫ = 0) (hn : ‖n‖ = 1) (hpos : 0 < ⟪ν, n⟫)
    (ε : ℝ) (f : Point (D + 1) → V) :
    capCone ν e (cutoffProfile ε (fun z => f (capPoint ν e (z.1 • z.2))) (f ν)) n =
      polarCutoff ε (‖e.toContinuousLinearMap.adjoint n‖,
        ‖e.toContinuousLinearMap.adjoint n‖⁻¹ • e.toContinuousLinearMap.adjoint n) • (f n - f ν) := by
  let y := e.toContinuousLinearMap.adjoint n
  have hcap : capPoint ν e y = n := capPoint_adjoint hν he hn hpos
  rw [capCone, ite_eq_left hpos]
  change cone 0 _ y = _
  by_cases hy : y = 0
  · have hnv : n = ν := by
      rw [← hcap, hy, capPoint, norm_zero, zero_pow two_ne_zero, sub_zero, Real.sqrt_one,
        one_smul, map_zero, add_zero]
    simp [cone, hy, hnv]
  · have hy₀ : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    simp only [cone, sub_zero, cutoffProfile]
    rw [smul_comm ‖y‖ (polarCutoff ε (‖y‖, ‖y‖⁻¹ • y)),
      smul_smul ‖y‖ ‖y‖⁻¹, mul_inv_cancel₀ hy₀, one_smul, smul_smul,
      mul_inv_cancel₀ hy₀, one_smul, hcap]

/-- A nonzero cap cone lies within four cap radii of its pole. -/
public theorem capCone_eq_zero_of_far {n : Point (D + 1)} (hν : ‖ν‖ = 1)
    (he : ∀ y, ⟪ν, e y⟫ = 0) (hn : ‖n‖ = 1) {ε : ℝ} (hε : 0 < ε)
    (hfar : 4 * ε ≤ ‖n - ν‖) {B : ℝ × Point D → V}
    (hB : ∀ z ∈ polarDomain (Point D), 2 * ε ≤ z.1 → B z = 0) :
    capCone ν e B n = 0 := by
  rw [capCone]
  split_ifs with h
  · let y := e.toContinuousLinearMap.adjoint n
    have hcap : capPoint ν e y = n := capPoint_adjoint hν he hn h
    have hy : ‖y‖ ≤ 1 := by
      have hnorm := e.toContinuousLinearMap.adjoint.le_opNorm n
      rw [ContinuousLinearMap.adjoint.norm_map, hn, mul_one] at hnorm
      exact hnorm.trans (e.toContinuousLinearMap.opNorm_le_bound zero_le_one fun z => by
        rw [LinearIsometry.coe_toContinuousLinearMap, e.norm_map, one_mul])
    have hd := dist_capPoint_le (e := e) hν hy
    rw [hcap] at hd
    have hh : 2 * ε ≤ ‖y‖ := by linarith
    have hy' : y ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [cone, sub_zero, hB _ (coneCoords_mem hy') hh, smul_zero]
  · rfl

/-- Evaluation of a cap cone commutes with continuous linear maps. -/
public theorem map_capCone {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (J : V →L[ℝ] W) (B : ℝ × Point D → V) (n : Point (D + 1)) :
    J (capCone ν e B n) = capCone ν e (J ∘ B) n := by
  simp only [capCone]
  split_ifs <;> simp [cone, map_smul]

/-- A rapidly decaying profile is summable after evaluating its cones at a fixed direction. -/
public theorem capCone_hasSum {I : Type*} {B : I → ℝ × Point D → V}
    {B₀ : ℝ × Point D → V} (hB : ∀ z ∈ polarDomain (Point D), HasSum (fun i => B i z) (B₀ z))
    (n : Point (D + 1)) :
    HasSum (fun i => capCone ν e (B i) n) (capCone ν e B₀ n) := by
  simp only [capCone]
  split_ifs with h
  · let y := e.toContinuousLinearMap.adjoint n
    by_cases hy : y = 0
    · change HasSum (fun i => cone 0 (B i) y) (cone 0 B₀ y)
      simp [cone, hy]
    · simpa only [cone, sub_zero] using (hB _ (coneCoords_mem hy)).const_smul ‖y‖
  · exact hasSum_zero

end BoundaryLayers.Series
