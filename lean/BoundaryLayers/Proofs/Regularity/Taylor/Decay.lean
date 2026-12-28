/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Ball.Modes
public import BoundaryLayers.Proofs.Regularity.LocalForm.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The height majorant. -/

open scoped BigOperators

noncomputable section

namespace BoundaryLayers.Taylor

public abbrev Primitive (D : ℕ) := {k : Fin (D + 1) → ℤ // PrimitiveVector k}

@[expose] public def decay (D : ℕ) (σ : ℝ) (l : ℕ) : ℕ := D + 3 + ⌈σ * l⌉₊

@[expose] public def heightWeight {D : ℕ} (k : Primitive D) : ℝ :=
  (‖lattice k.1‖ ^ (D + 3))⁻¹

@[expose] public def radius {D : ℕ} (κ σ : ℝ) (k : Primitive D) : ℝ :=
  κ * ‖lattice k.1‖ ^ (-σ)

public theorem radius_pos {D : ℕ} {κ σ : ℝ} (hκ : 0 < κ) (k : Primitive D) :
    0 < radius κ σ k :=
  mul_pos hκ (Real.rpow_pos_of_pos (zero_lt_one.trans_le (Ball.lattice_norm_ge k.2.1)) _)

public theorem height_summable (D : ℕ) : Summable (heightWeight (D := D)) :=
  LocalForm.summable_height (D + 1)

public theorem radius_weight {D : ℕ} {κ σ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hσ : 0 ≤ σ) (k : Primitive D) {i l : ℕ} (hi : i ≤ l) :
    ((radius κ σ k / 8)⁻¹) ^ i * (‖lattice k.1‖ ^ decay D σ l)⁻¹ ≤
      (8 : ℝ) ^ l * (κ ^ l)⁻¹ * heightWeight k := by
  let h := ‖lattice k.1‖
  have h1 : 1 ≤ h := Ball.lattice_norm_ge k.2.1
  have h0 : 0 < h := zero_lt_one.trans_le h1
  have hσi : σ * i ≤ (⌈σ * l⌉₊ : ℝ) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) hσ).trans (Nat.le_ceil _)
  have hpow : h ^ (σ * i) ≤ h ^ ⌈σ * l⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 hσi
  have hκinv : 1 ≤ κ⁻¹ := (one_le_inv₀ hκ).mpr hκ1
  have hscale : 1 ≤ 8 * κ⁻¹ := by nlinarith
  have hh : (radius κ σ k / 8)⁻¹ = (8 * κ⁻¹) * h ^ σ := by
    change (κ * h ^ (-σ) / 8)⁻¹ = _
    simp [Real.rpow_neg h0.le, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  rw [hh, mul_pow, ← Real.rpow_natCast (h ^ σ) i, ← Real.rpow_mul h0.le]
  change (8 * κ⁻¹) ^ i * h ^ (σ * i) * (h ^ decay D σ l)⁻¹ ≤ _
  have hN : h ^ decay D σ l = h ^ (D + 3) * h ^ ⌈σ * l⌉₊ := pow_add _ _ _
  rw [hN, mul_inv]
  calc
    _ ≤ (8 * κ⁻¹) ^ l * h ^ ⌈σ * l⌉₊ * ((h ^ (D + 3))⁻¹ * (h ^ ⌈σ * l⌉₊)⁻¹) := by
      gcongr
    _ = _ := by
      rw [mul_pow]
      simp only [inv_pow]
      let p := h ^ ⌈σ * l⌉₊
      have hp : p ≠ 0 := pow_ne_zero _ h0.ne'
      change (8 : ℝ) ^ l * (κ ^ l)⁻¹ * p * ((h ^ (D + 3))⁻¹ * p⁻¹) =
        (8 : ℝ) ^ l * (κ ^ l)⁻¹ * (h ^ (D + 3))⁻¹
      calc
        _ = ((8 : ℝ) ^ l * (κ ^ l)⁻¹ * (h ^ (D + 3))⁻¹) * (p * p⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hp, mul_one]

public theorem radius_inv_le_eps_inv {D : ℕ} {κ σ : ℝ} (hκ : 0 < κ) (k : Primitive D) (l : ℕ) :
    (radius κ σ k)⁻¹ ^ l ≤ (radius κ σ k / 8)⁻¹ ^ l := by
  have hd := radius_pos hκ k (σ := σ)
  exact pow_le_pow_left₀ (inv_nonneg.mpr hd.le) (inv_anti₀ (by positivity) (by linarith)) _

end BoundaryLayers.Taylor
