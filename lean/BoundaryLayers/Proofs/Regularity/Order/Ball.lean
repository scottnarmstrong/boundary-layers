/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Order.Interfaces
public import BoundaryLayers.Statements.Regularity.Ball
import all BoundaryLayers.Proofs.Regularity.Order.Ordinary
import all BoundaryLayers.Proofs.Regularity.Order.Polar
import BoundaryLayers.Proofs.Regularity.Ball.Assembly

/-! Kernel bounds near a rational direction with a scaled pole bound. -/

open Set

namespace BoundaryLayers.Order

open Ball

public theorem BallPole.of_inputs (h : RegPoleValue.Stmt) : BallPole := by
  intro D m _
  obtain ⟨q, hq⟩ := ordinary_bounds_scale (d := D + 1) (m := m)
  obtain ⟨b, p, hb, hp⟩ := polar_estimates_scale (D := D) (m := m) h
  let c := 9 + 3 * (D + 1)
  refine ⟨c * b, fun j => c * p j, q, Nat.mul_pos (by dsimp [c]; omega) hb, ?_⟩
  intro ell M a hell hM L e R hL he hR
  let Q : ℝ := 2 ^ a * R
  have hB : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
  have hR' : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hRQ : (R : ℝ) ≤ Q := by
    dsimp [Q]
    nlinarith [mul_nonneg (sub_nonneg.mpr hB) (show 0 ≤ (R : ℝ) by positivity)]
  have hQ : 2 ≤ Q := hR'.trans hRQ
  have hQ1 : 1 ≤ Q := by linarith
  have hMQ : max ell⁻¹ M ≤ Q := hM.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  let K := Q ^ c
  have hQK : Q ≤ K := le_self_pow₀ hQ1 (by dsimp [c]; omega)
  have hK : 128 * Q ^ 2 ≤ K := by
    have h7 : (128 : ℝ) ≤ Q ^ 7 :=
      (by norm_num : (128 : ℝ) = 2 ^ 7).le.trans (pow_le_pow_left₀ (by norm_num) hQ _)
    have hf := mul_le_mul_of_nonneg_right h7 (sq_nonneg Q)
    rw [← pow_add] at hf
    exact hf.trans (pow_le_pow_right₀ hQ1 (by dsimp [c]; omega))
  have hcard : ((modeBall (D + 1) R).card : ℝ) ≤ K := by
    have hcard' : ((modeBall (D + 1) R).card : ℝ) ≤ (R : ℝ) ^ (3 * (D + 1)) := by
      exact_mod_cast modeBall_card_le (d := D + 1) R hR
    exact hcard'.trans ((pow_le_pow_left₀ (by positivity) hRQ _).trans
      (pow_le_pow_right₀ hQ1 (by dsimp [c]; omega)))
  have hCK := hMQ.trans hQK
  have hEK : K⁻¹ ≤ ell :=
    (inv_le_comm₀ (by positivity) hell).2 ((le_max_left _ _).trans hCK)
  have hpol (k : PhaseMode (D + 1)) (hk : PrimitiveVector k) (hkQ : ‖lattice k‖ ≤ Q) :=
    hp L R k (e k) Q K ell M hR hRQ hk.1 hkQ (he k) hK hcard
      ((le_max_right _ _).trans hCK) hEK hell hL
  have hsub (l : ℕ) : {x : Point (D + 1) | x ∈ shell (D + 1) ∧
      ∀ k, PrimitiveVector k → ‖lattice k‖ ≤ Q → (Q ^ l)⁻¹ < ‖unitNormal x - direction k‖}
      ⊆ away R (1 / 2) 2 (Q ^ l)⁻¹ :=
    fun _ hx => ⟨hx.1, fun k hk hkR => hx.2 k hk (hkR.trans hRQ)⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro x _
    exact congrArg (ballFlux L R) (unitNormal_idem x).symm
  · intro k hk hkQ
    rw [pow_mul]
    exact pb_powerBase (K := Q) (c := c) (hpol k hk hkQ).1
  · intro k hk hkQ y hy
    rw [pow_mul] at hy ⊢
    exact ((hpol k hk hkQ).2.2 y hy).1
  · intro l
    exact pb_subset (hq L R l Q ell M hQ hRQ hell hMQ hL).1 (hsub l)
  · intro x _
    exact congrArg (ballGradient L R) (unitNormal_idem x).symm
  · intro k hk hkQ
    rw [pow_mul]
    exact pb_powerBase (K := Q) (c := c) (hpol k hk hkQ).2.1
  · intro k hk hkQ y hy
    rw [pow_mul] at hy ⊢
    exact ((hpol k hk hkQ).2.2 y hy).2
  · intro l
    exact pb_subset (hq L R l Q ell M hQ hRQ hell hMQ hL).2 (hsub l)

end BoundaryLayers.Order
