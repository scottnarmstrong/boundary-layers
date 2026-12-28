/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.FrozenCone
import BoundaryLayers.Proofs.Regularity.Symbol.Scalar
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Degree-one extension of the Neumann cone and its spatial derivative. -/

open Filter Set ContinuousLinearMap
open scoped Topology BigOperators

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {D : ℕ}

local notation "P" => Point (D + 1)

@[expose] public def neumannConeComponent (H : Tensor (D + 1) 1)
    (Q : Fin (D + 1) → P →L[ℝ] P →L[ℝ] ℝ) (n : P)
    (i j : Fin (D + 1)) (z : P) : ℝ :=
  -neumannPrefactor H n i 0 0 * Q j z z / √(angularDiscriminant H n z)

public theorem neumannConeComponent_smul (H : Tensor (D + 1) 1)
    (Q : Fin (D + 1) → P →L[ℝ] P →L[ℝ] ℝ) (n : P)
    (i j : Fin (D + 1)) (z : P) {r : ℝ} (hr : 0 < r) :
    neumannConeComponent H Q n i j (r • z) = r * neumannConeComponent H Q n i j z := by
  simp only [neumannConeComponent, angularDiscriminant_smul, map_smul, smul_apply,
    smul_eq_mul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp [hr.ne']

private theorem bilinear_diag_line (B : P →L[ℝ] P →L[ℝ] ℝ) (z w : P) :
    HasDerivAt (fun t : ℝ => B (z + t • w) (z + t • w)) (B w z + B z w) 0 := by
  have h (x y : P) : HasDerivAt (fun t : ℝ => B x (z + t • y)) (B x y) 0 := by
    have hh : HasDerivAt (fun t : ℝ => z + t • y) y 0 := by
      have hf := (hasDerivAt_const (0 : ℝ) z).add ((hasDerivAt_id (0 : ℝ)).smul_const y)
      change HasDerivAt (fun t : ℝ => z + t • y) (0 + 1 • y) 0 at hf
      simpa only [zero_add, one_smul] using hf
    exact (B x).hasFDerivAt.comp_hasDerivAt 0 hh
  have hh := (h z w).add ((hasDerivAt_id (0 : ℝ)).mul (h w w))
  have h' := hh.congr_of_eventuallyEq (Eventually.of_forall fun t => by
    change B (z + t • w) (z + t • w) = B z (z + t • w) + t * B w (z + t • w)
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring)
  simpa only [id_eq, zero_smul, add_zero, zero_mul, one_mul, add_comm (B z w)] using h'

public theorem neumannConeComponent_hasDerivAt
    {H : Tensor (D + 1) 1} (Q : Fin (D + 1) → P →L[ℝ] P →L[ℝ] ℝ)
    (n : P) (i j : Fin (D + 1)) {z : P} (w : P) (hpos : 0 < angularDiscriminant H n z) :
    HasDerivAt (fun t : ℝ => neumannConeComponent H Q n i j (z + t • w))
      (-neumannPrefactor H n i 0 0 *
        ((Q j w z + Q j z w) / √(angularDiscriminant H n z) -
          Q j z z * angularDiscriminantSlope H n z w / (2 * √(angularDiscriminant H n z) ^ 3))) 0 := by
  have h := (cone_quotient_hasDerivAt (bilinear_diag_line (Q j) z w)
    (angularDiscriminant_hasDerivAt H n z w)
    (show 0 < angularDiscriminant H n (z + (0 : ℝ) • w) by simpa only [zero_smul, add_zero] using hpos)).const_mul
    (-neumannPrefactor H n i 0 0)
  convert h using 1
  · funext t
    simp only [neumannConeComponent, div_eq_mul_inv]
    ring
  · simp only [zero_smul, add_zero]

public theorem neumannConeComponent_contDiffOn
    {H : Tensor (D + 1) 1} (Q : Fin (D + 1) → P →L[ℝ] P →L[ℝ] ℝ)
    (n : P) (i j : Fin (D + 1)) {s : Set P} (hs : ∀ z ∈ s, 0 < angularDiscriminant H n z) :
    ContDiffOn ℝ 1 (neumannConeComponent H Q n i j) s := by
  have hR : ContDiff ℝ 1 (angularDiscriminant H n) := by
    unfold angularDiscriminant
    simp only [← scalarBilinear_apply]
    exact (contDiff_const.mul (((scalarBilinear H).contDiff).clm_apply contDiff_id)).sub
      (((scalarBilinear H n).contDiff).pow 2)
  have hP : ContDiff ℝ 1 (fun z => -neumannPrefactor H n i 0 0 * Q j z z) :=
    contDiff_const.mul ((Q j).contDiff.clm_apply contDiff_id)
  exact hP.contDiffOn.div (hR.contDiffOn.sqrt (fun z hz => (hs z hz).ne'))
    (fun z hz => (Real.sqrt_pos.2 (hs z hz)).ne')

public theorem frozenNeumannValue_smul (H : Tensor (D + 1) 1)
    (Q : Fin (D + 1) → P →L[ℝ] P →L[ℝ] ℝ) (n z : P) {r : ℝ} (hr : 0 < r) :
    frozenNeumannValue H Q n (r • z) = frozenNeumannValue H Q n z := by
  have hR (w : P) : angularDiscriminantSlope H n (r • z) w =
      r * angularDiscriminantSlope H n z w := by
    simp only [angularDiscriminantSlope, ← scalarBilinear_apply, map_smul, smul_apply, smul_eq_mul]
    ring
  unfold frozenNeumannValue
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [hR, angularDiscriminant_smul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le,
    map_smul, smul_apply, smul_eq_mul]
  rw [← mul_add, mul_div_mul_left _ _ hr.ne', mul_pow]
  rw [show r * (r * Q j z z) * (r * angularDiscriminantSlope H n z (tangent n i j)) =
    r ^ 3 * (Q j z z * angularDiscriminantSlope H n z (tangent n i j)) by ring]
  rw [mul_left_comm 2, mul_div_mul_left _ _ (pow_ne_zero 3 hr.ne')]

public theorem frozenNeumannValue_continuousOn (H : Tensor (D + 1) 1)
    (Q : Fin (D + 1) → P →L[ℝ] P →L[ℝ] ℝ) (n : P) {s : Set P}
    (hs : ∀ z ∈ s, 0 < angularDiscriminant H n z) :
    ContinuousOn (frozenNeumannValue H Q n) s := by
  have hR : Continuous (angularDiscriminant H n) := by
    unfold angularDiscriminant
    simp only [← scalarBilinear_apply]
    exact (continuous_const.mul ((scalarBilinear H).continuous.clm_apply continuous_id)).sub
      ((scalarBilinear H n).continuous.pow 2)
  have hRs (w : P) : Continuous (fun z => angularDiscriminantSlope H n z w) := by
    simp only [angularDiscriminantSlope, ← scalarBilinear_apply]
    exact (continuous_const.mul (((scalarBilinear H) w).continuous.add
      ((scalarBilinear H).continuous.clm_apply continuous_const))).sub
      ((continuous_const.mul ((scalarBilinear H) n).continuous).mul continuous_const)
  have hrt := Real.continuous_sqrt.comp hR
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  exact continuousOn_const.mul
    (((((Q j (tangent n i j)).continuous.add
      ((Q j).continuous.clm_apply continuous_const))).continuousOn.div hrt.continuousOn
          (fun z hz => (Real.sqrt_pos.2 (hs z hz)).ne')).sub
      ((((Q j).continuous.clm_apply continuous_id).mul (hRs (tangent n i j))).continuousOn.div
        (continuous_const.mul (hrt.pow 3)).continuousOn (fun z hz => by
          have hp := Real.sqrt_pos.2 (hs z hz)
          positivity)))

end BoundaryLayers.DenseKinks
