/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.RotateContract

/-! Uniform depth estimates for the contracted, rotated modes. -/

open Filter MeasureTheory Set
open scoped Topology

namespace BoundaryLayers.ConeGreen

open RationalLimit

variable {d m : ℕ}

local notation "depth" => (volume.restrict (Ioi (0 : ℝ)))

public theorem rotated_tail_bound (n w : Point d) (j : PhaseMode d)
    {g : ℝ → PhaseGrad d m} (hg : MemLp g 2 depth)
    {C κ : ℝ}
    (h : ∀ s : ℝ, 0 ≤ s → (∫ t in Ioi s, ‖g t‖ ^ 2) ≤ C * Real.exp (-(κ * s))) :
    ∀ s : ℝ, 0 ≤ s → (∫ t in Ioi s, ‖rotatedContract n w j g t‖ ^ 2) ≤
      (‖phaseContractCLM (m := m) w‖ ^ 2 * C) * Real.exp (-(κ * s)) := by
  intro s hs
  have hg' := hg.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi hs) le_rfl)
  exact (rotatedContract_square_le n w j hg').trans
    ((mul_le_mul_of_nonneg_left (h s hs) (sq_nonneg _)).trans_eq (mul_assoc _ _ _).symm)

public theorem uniform_flux_depth {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {q : ℝ → U} {qR : ℕ → ℝ → U}
    (hq : MemLp q 2 depth) (hqR : ∀ R, MemLp (qR R) 2 depth)
    {C κ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ)
    (hB : ∀ R s, 0 ≤ s → (∫ t in Ioi s, ‖qR R t‖ ^ 2) ≤ C * Real.exp (-(κ * s)))
    (hlim : Tendsto (fun R => ∫ t in Ioi (0 : ℝ), ‖qR R t - q t‖ ^ 2) atTop (𝓝 0)) :
    IntegrableOn q (Ioi 0) ∧ (∀ R, IntegrableOn (qR R) (Ioi 0)) ∧
      (∫ t in Ioi (0 : ℝ), ‖q t‖) ≤ Real.sqrt (2 * C) / (1 - Real.exp (-(κ / 2))) ∧
      (∀ R, (∫ t in Ioi (0 : ℝ), ‖qR R t‖) ≤ Real.sqrt (2 * C) / (1 - Real.exp (-(κ / 2)))) ∧
      Tendsto (fun R => ∫ t in Ioi (0 : ℝ), ‖qR R t - q t‖) atTop (𝓝 0) := by
  obtain ⟨hi, hqb, _⟩ := tendsto_integral_depth hq hqR hC hκ hB hlim
  have hbi R := integrable_depth_tail (hqR R) hC hκ (hB R) 0 le_rfl
  refine ⟨hi, fun R => (hbi R).1, hqb, ?_, tendsto_integral_norm_depth hq hqR hC hκ hB hlim⟩
  intro R
  have hp : 0 ≤ 1 - Real.exp (-(κ / 2)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have h := (hbi R).2
  simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one] at h
  exact h.trans (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hp)

/-- A square bound passes to the depth limit with a fixed factor. -/
public theorem limit_square_bound {U : Type*} [NormedAddCommGroup U]
    {q : ℝ → U} {qR : ℕ → ℝ → U}
    (hq : MemLp q 2 depth) (hqR : ∀ R, MemLp (qR R) 2 depth)
    {C : ℝ} (hB : ∀ R, (∫ t in Ioi (0 : ℝ), ‖qR R t‖ ^ 2) ≤ C)
    (hlim : Tendsto (fun R => ∫ t in Ioi (0 : ℝ), ‖qR R t - q t‖ ^ 2) atTop (𝓝 0)) :
    (∫ t in Ioi (0 : ℝ), ‖q t‖ ^ 2) ≤ 2 * C := by
  apply ge_of_tendsto (by simpa only [mul_zero, zero_add] using (hlim.const_mul 2).add_const (2 * C))
  refine Eventually.of_forall fun R => ?_
  have ha := (hqR R).integrable_norm_pow (p := 2) (by decide)
  have hd := ((hqR R).sub hq).integrable_norm_pow (p := 2) (by decide)
  simp only [Pi.sub_apply] at hd
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), 2 * ‖qR R t - q t‖ ^ 2 + 2 * ‖qR R t‖ ^ 2 := by
      refine integral_mono (hq.integrable_norm_pow (p := 2) (by decide))
        ((hd.const_mul 2).add (ha.const_mul 2)) fun t => ?_
      have hn := norm_sub_le (qR R t) (qR R t - q t)
      rw [sub_sub_cancel] at hn
      exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (add_sq_le.trans_eq (by ring))
    _ ≤ _ := by
      rw [integral_add (hd.const_mul 2) (ha.const_mul 2), integral_const_mul, integral_const_mul]
      linarith [hB R]

end BoundaryLayers.ConeGreen
