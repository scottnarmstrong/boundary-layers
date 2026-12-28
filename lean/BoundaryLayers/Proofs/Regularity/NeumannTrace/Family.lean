/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.NeumannTrace.Outputs
public import BoundaryLayers.Proofs.Regularity.NeumannTrace.Estimates
public import BoundaryLayers.Proofs.Regularity.ConeSum.NeumannInputs
import BoundaryLayers.Proofs.Regularity.ConeSum.Geometry
import all BoundaryLayers.Proofs.Regularity.Outputs.Diag

/-! Weighted estimates for the normal-dependent Neumann input. -/

noncomputable section

namespace BoundaryLayers.NeumannTrace

open ConeSum ContinuousLinearMap

variable {D m : ℕ}

local notation "d" => (D + 1)
local notation "P" => Point d
local notation "G" => PhaseGrad d m
local notation "V" => PhaseSeq d G

public theorem family_good_lip
    {e : PhaseMode d → Point D →ₗᵢ[ℝ] P} (he : IsFrame e) (hD : 1 ≤ D)
    {T K₀ : TangentIndex d → P → V} {C : TangentIndex d → ℕ → ℕ → ℕ → ℝ}
    {B : TangentIndex d → PhaseMode d → ℝ × Point D → V}
    (hT : ∀ a, SphereSeries (C a) e (K₀ a) (B a) (T a))
    (s : ℕ) :
    let Y := fun n : P => ∑ a, tangentCoeff a n • T a n
    ∃ M ≥ 0, ∀ n n', Diophantine n → ‖n'‖ = 1 → ∀ j,
      ‖Y n j - Y n' j‖ ≤ M * ‖n - n'‖ * (phaseWeight 1 (s : ℤ) j)⁻¹ := by
  classical
  intro Y
  choose L hL hLip using fun a => good_lipschitz (hT a) hD he s
  have hdata (a : TangentIndex d) : ∃ A ≥ 0, ∀ n, ‖n‖ = 1 → ∀ j,
      ‖T a n j‖ ≤ A * (phaseWeight 1 (s : ℤ) j)⁻¹ := by
    obtain ⟨A, Z, _, hZ, hAZ, _⟩ := array_expansion (hT a) hD he s
    refine ⟨max A 0, le_max_right _ _, fun n hn j => ?_⟩
    have h := (lp.norm_apply_le_norm two_ne_zero (Z n) j).trans ((hAZ n hn).trans (le_max_left A (0 : ℝ)))
    rw [hZ n hn j, norm_smul, Real.norm_of_nonneg (RegOutputsAux.weight_pos _ _).le] at h
    rw [← div_eq_mul_inv, le_div_iff₀ (RegOutputsAux.weight_pos _ _), mul_comm]
    exact h
  choose A hA hA' using hdata
  let M := ∑ a, ‖tangentCoeff a‖ * (L a + A a)
  refine ⟨M, Finset.sum_nonneg (fun a _ => mul_nonneg (norm_nonneg _) (add_nonneg (hL a) (hA a))), ?_⟩
  intro n n' hn hn' j
  have heq :
      Y n j - Y n' j = ∑ a, (tangentCoeff a n • (T a n j - T a n' j) +
        tangentCoeff a (n - n') • T a n' j) := by
    simp only [Y, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [smul_sub, map_sub, sub_smul]
    abel
  rw [heq]
  refine (norm_sum_le _ _).trans ?_
  simp only [M, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have hc : ‖tangentCoeff a n‖ ≤ ‖tangentCoeff a‖ := by
    simpa only [hn.1, mul_one] using (tangentCoeff a).le_opNorm n
  have h₁ := hLip a n n' hn hn' j
  have h₂ := hA' a n' hn' j
  calc
    _ ≤ ‖tangentCoeff a‖ * (L a * ‖n - n'‖ * (phaseWeight 1 (s : ℤ) j)⁻¹) +
        (‖tangentCoeff a‖ * ‖n - n'‖) * (A a * (phaseWeight 1 (s : ℤ) j)⁻¹) :=
      add_le_add (mul_le_mul hc h₁ (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul ((tangentCoeff a).le_opNorm _) h₂ (norm_nonneg _) (by positivity))
    _ = _ := by ring

public theorem family_slow_variation
    {e : PhaseMode d → Point D →ₗᵢ[ℝ] P} (he : IsFrame e) (hD : 1 ≤ D)
    {T K₀ : TangentIndex d → P → V} {C : TangentIndex d → ℕ → ℕ → ℕ → ℝ}
    {B : TangentIndex d → PhaseMode d → ℝ × Point D → V}
    (hT : ∀ a, SphereSeries (C a) e (K₀ a) (B a) (T a))
    {ν : P} (hν : ‖ν‖ = 1) (s : ℕ) :
    ∃ M ≥ 0, ∀ n, Diophantine n → ∀ j, (∀ a, T a ν j = 0) →
      ‖(∑ a, tangentCoeff a n • T a n : V) j - (∑ a, tangentCoeff a ν • T a n : V) j‖ ≤
        M * ‖n - ν‖ ^ 2 * (phaseWeight 1 (s : ℤ) j)⁻¹ := by
  choose L hL hLip using fun a => good_lipschitz (hT a) hD he s
  let M := ∑ a, ‖tangentCoeff a‖ * L a
  refine ⟨M, Finset.sum_nonneg (fun a _ => mul_nonneg (norm_nonneg _) (hL a)), ?_⟩
  intro n hn j hz
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, ← Finset.sum_sub_distrib, ← sub_smul]
  refine (norm_sum_le _ _).trans ?_
  simp only [M, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← map_sub, norm_smul]
  have h := hLip a n ν hn hν j
  rw [hz a, sub_zero] at h
  calc
    _ ≤ (‖tangentCoeff a‖ * ‖n - ν‖) * (L a * ‖n - ν‖ * (phaseWeight 1 (s : ℤ) j)⁻¹) :=
      mul_le_mul ((tangentCoeff a).le_opNorm _) h (norm_nonneg _) (by positivity)
    _ = _ := by ring

end BoundaryLayers.NeumannTrace
