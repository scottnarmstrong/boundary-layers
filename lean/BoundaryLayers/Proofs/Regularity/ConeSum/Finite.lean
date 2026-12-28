/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeSum.Common
public import BoundaryLayers.Statements.Regularity.Limit
import BoundaryLayers.Proofs.Regularity.Outputs.Diag

/-! Passing the operator estimates to scalar pairings. -/

noncomputable section

open Filter Topology

namespace BoundaryLayers.ConeSum

/-- Fixed scalar pairings inherit the bounds used for dyadic summation. -/
public theorem fixedPairing {D b : ℕ} {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)}
    {p : ℕ → ℕ} {q : ℕ → ℕ → ℕ}
    (G : ℕ → Point (D + 1) → PhaseSeq (D + 1) F →L[ℂ] PhaseSeq (D + 1) F)
    (x y : PhaseSeq (D + 1) F)
    (hP : ∀ R : ℕ, 2 ≤ R → PoleBound (R : ℝ) b p q e (fun n => G R (‖n‖⁻¹ • n)))
    (h0 : ∃ C, ∀ n, ‖n‖ = 1 → ‖G 2 n x‖ ≤ C)
    (hC : ∀ N : ℕ, ∃ C, ∀ (n : Point (D + 1)) (R R' : ℕ),
      ‖n‖ = 1 → 1 ≤ R → R ≤ R' →
        ‖G R' n x - G R n x‖ ≤ C * ((R : ℝ) ^ N)⁻¹) :
    let f : ℕ → Point (D + 1) → ℝ :=
      fun i n => (inner ℂ y (G (2 ^ (i + 1)) (‖n‖⁻¹ • n) x)).re
    ∃ (p' : ℕ → ℕ) (q' : ℕ → ℕ → ℕ) (δ : ℕ → ℝ),
      (∀ i, PoleBound ((2 : ℝ) ^ (i + 1)) b p' q' e (f i)) ∧
      (∀ n, ‖n‖ = 1 → ‖f 0 n‖ ≤ δ 0) ∧
      ∀ N i n, ‖n‖ = 1 → ‖f (i + 1) n - f i n‖ ≤ δ N * (((2 : ℝ) ^ (i + 1)) ^ N)⁻¹ := by
  let J : PhaseSeq (D + 1) F →L[ℝ] ℝ :=
    Complex.reCLM.comp ((innerSL ℂ y).restrictScalars ℝ)
  have hJ (z : PhaseSeq (D + 1) F) : ‖J z‖ ≤ ‖y‖ * ‖z‖ :=
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm y z)
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (‖y‖ * ‖x‖) (one_lt_two (α := ℝ))
  obtain ⟨C, hC₀⟩ := h0
  choose B hB using hC
  let δ : ℕ → ℝ := fun N => ‖y‖ * (max C 0 + max (B N) 0)
  refine ⟨fun j => p j + a, fun j t => q j t + a, δ, ?_, ?_, ?_⟩
  · intro i
    let R := 2 ^ (i + 1)
    have hR : 2 ≤ R := Nat.le_self_pow (Nat.succ_ne_zero i) 2
    have hc (V : PhaseSeq (D + 1) F →L[ℂ] PhaseSeq (D + 1) F) :
        ‖J (V x)‖ ≤ (R : ℝ) ^ a * ‖V‖ := by
      calc
        _ ≤ ‖y‖ * (‖V‖ * ‖x‖) :=
          (hJ _).trans (mul_le_mul_of_nonneg_left (V.le_opNorm x) (norm_nonneg _))
        _ = (‖y‖ * ‖x‖) * ‖V‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (ha.le.trans (pow_le_pow_left₀ zero_le_two (by exact_mod_cast hR) _)) (ContinuousLinearMap.opNorm_nonneg V)
    have h := RegOutputsAux.poleBound_eval (hP R hR) J x hc
    simpa [R, J] using h
  · intro n hn
    change ‖J (G 2 (‖n‖⁻¹ • n) x)‖ ≤ _
    rw [hn, inv_one, one_smul]
    exact (hJ _).trans (mul_le_mul_of_nonneg_left
      ((hC₀ n hn).trans ((le_max_left _ _).trans (le_add_of_nonneg_right (le_max_right _ _))))
      (norm_nonneg _))
  · intro N i n hn
    change ‖J (G (2 ^ (i + 1 + 1)) (‖n‖⁻¹ • n) x) -
      J (G (2 ^ (i + 1)) (‖n‖⁻¹ • n) x)‖ ≤ _
    rw [← map_sub, hn, inv_one, one_smul]
    have hle : 2 ^ (i + 1) ≤ 2 ^ (i + 1 + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ _)
    refine (hJ _).trans ((mul_le_mul_of_nonneg_left
      (hB N n _ _ hn Nat.one_le_two_pow hle) (norm_nonneg _)).trans ?_)
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((le_max_left _ _).trans (le_add_of_nonneg_left (le_max_right _ _))) (norm_nonneg _))
      (by positivity)

end BoundaryLayers.ConeSum
