/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lip.Bridge
import BoundaryLayers.Proofs.Lip.DipoleValue.Paths

/-! The fixed-domain scalar envelope of PROOF §3.3, replacing the kernel bound
of SZ16 L459–469. -/

public section

open Set
open BoundaryLayers.LipValuePaths

noncomputable section

namespace BoundaryLayers

private theorem scalar_power_integral {d : ℕ} (hd : 2 ≤ d) {L r : ℝ}
    (hL : 1 ≤ L) (hr : 0 < r) :
    (∫ t in r..(r + 2 * L), t ^ (1 - (d : ℝ))) ≤ (1 + Real.log (2 * L)) *
      (if d = 2 then 1 + Real.log (2 + r⁻¹) else 1 + r ^ (2 - (d : ℝ))) := by
  have hL0 : 0 < 2 * L := by linarith
  have hlogL : 0 ≤ Real.log (2 * L) := Real.log_nonneg (by linarith)
  by_cases h : d = 2
  · subst d
    simp only [Nat.cast_ofNat, show 1 - (2 : ℝ) = -1 by norm_num, ite_true, Real.rpow_neg_one]
    rw [integral_inv_of_pos hr (by linarith)]
    have hinv : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
    have hlogr : 0 ≤ Real.log (2 + r⁻¹) := Real.log_nonneg (by linarith)
    have hdiv : (r + 2 * L) / r ≤ (2 * L) * (2 + r⁻¹) := by
      rw [add_div, div_self hr.ne', div_eq_mul_inv]
      nlinarith
    calc
      _ ≤ Real.log ((2 * L) * (2 + r⁻¹)) :=
        Real.log_le_log (div_pos (by linarith) hr) hdiv
      _ ≤ _ := by
        rw [Real.log_mul hL0.ne' (by positivity)]
        nlinarith [mul_nonneg hlogL hlogr]
  · rw [ite_eq_right h]
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
    refine (integral_power_tail hr (by linarith) (by linarith : 1 - (d : ℝ) ≤ -2)).trans ?_
    rw [show 1 - (d : ℝ) + 1 = 2 - (d : ℝ) by ring]
    have hb := Real.rpow_nonneg hr.le (2 - (d : ℝ))
    nlinarith [mul_nonneg hlogL hb]

theorem LipScalarDecayToAnchor.proof : LipScalarDecayToAnchor.Stmt := by
  intro d Ω hd
  obtain ⟨L, κ, ρ, K, hL, hκ, hρ, hK, hκK, hpath⟩ := fixed_paths Ω hd
  let σ := 1 - (d : ℝ)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hσ : σ ≤ 0 := by dsimp [σ]; linarith
  let C := κ ^ σ * (1 + Real.log (2 * L))
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos hκ _) (by
    have := Real.log_nonneg (show 1 ≤ 2 * L by linarith)
    linarith)
  refine ⟨ρ, K, C, hρ, hK, hC, ?_⟩
  intro p hp
  obtain ⟨z, hz, hpz, hpaths⟩ := hpath p hp
  refine ⟨z, hz, hpz, ?_⟩
  intro m a M u ha _ hM hu hg y hy r hr
  dsimp only [r] at hr ⊢
  obtain ⟨w, hw, hyw, hwz, hs⟩ := hpaths y hy
  have hfar : 4 * a ≤ κ * dist p y := by
    calc
      4 * a = κ * (K * a) := by rw [← mul_assoc, hκK]
      _ ≤ _ := mul_le_mul_of_nonneg_left hr hκ.le
  have hr0 : 0 < dist p y := (mul_pos (by linarith : 0 < K) ha).trans_le hr
  refine (fixed_integral ha hM hσ hκ (by linarith) hfar Ω.convex.closure hy
    (subset_closure hw) (subset_closure hz) hyw hwz hu hg hs).trans ?_
  calc
    _ ≤ (M * κ ^ σ) * ((1 + Real.log (2 * L)) *
        (if d = 2 then 1 + Real.log (2 + (dist p y)⁻¹) else 1 + (dist p y) ^ (2 - (d : ℝ)))) :=
      mul_le_mul_of_nonneg_left (scalar_power_integral hd hL hr0) (by positivity)
    _ = _ := by dsimp [C, σ]; ring

end BoundaryLayers
