/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Ball

/-! Finite Fourier arrays. -/

namespace BoundaryLayers.Ball

variable {d : ℕ} {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

public theorem extend_apply (S : Finset (PhaseMode d)) (u : ModeArray S H) (k : PhaseMode d) :
    arrayExtend S H u k = if hk : k ∈ S then u ⟨k, hk⟩ else 0 := by
  classical
  simp only [arrayExtend, sum_apply, lp.coeFn_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply, PiLp.proj_apply]
  split_ifs with hk
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : S)]
    · exact lp.single_apply_self ..
    · intro j _ hj
      exact lp.single_apply_ne _ _ _ (fun h => hj (Subtype.ext h.symm))
    · simp
  · apply Finset.sum_eq_zero
    intro j _
    exact lp.single_apply_ne _ _ _ (fun h => hk (h ▸ j.2))

private theorem extend_inner_left (S : Finset (PhaseMode d)) (u : ModeArray S H)
    (v : PhaseSeq d H) : inner ℂ (arrayExtend S H u) v = ∑ k : S, inner ℂ (u k) (v k) := by
  classical
  simp only [arrayExtend, sum_apply, ContinuousLinearMap.comp_apply,
    lp.singleContinuousLinearMap_apply, PiLp.proj_apply, sum_inner, lp.inner_single_left]

public theorem extend_inner (S : Finset (PhaseMode d)) (u v : ModeArray S H) :
    inner ℂ (arrayExtend S H u) (arrayExtend S H v) = inner ℂ u v := by
  rw [extend_inner_left, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [extend_apply, dite_eq_left k.2]

public theorem extend_norm (S : Finset (PhaseMode d)) (u : ModeArray S H) :
    ‖arrayExtend S H u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), extend_inner]

public theorem restrict_apply [CompleteSpace H] (S : Finset (PhaseMode d))
    (u : PhaseSeq d H) (k : S) : arrayRestrict S H u k = u k := by
  let v : ModeArray S H := WithLp.toLp 2 (fun j => u j)
  have h (w : ModeArray S H) : inner ℂ w (arrayRestrict S H u) = inner ℂ w v := by
    rw [arrayRestrict, ContinuousLinearMap.adjoint_inner_right, extend_inner_left, PiLp.inner_apply]
  rw [ext_inner_left ℂ h]

public theorem extend_norm_le (S : Finset (PhaseMode d)) : ‖arrayExtend S H‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by rw [extend_norm, one_mul]

public theorem restrict_norm_le [CompleteSpace H] (S : Finset (PhaseMode d)) :
    ‖arrayRestrict S H‖ ≤ 1 := by
  rw [arrayRestrict, LinearIsometryEquiv.norm_map]
  exact extend_norm_le S

public theorem extend_restrict_extend [CompleteSpace H] {S T : Finset (PhaseMode d)}
    (hST : S ⊆ T) (u : ModeArray S H) :
    arrayExtend T H (arrayRestrict T H (arrayExtend S H u)) = arrayExtend S H u := by
  apply Subtype.ext
  funext k
  change arrayExtend T H (arrayRestrict T H (arrayExtend S H u)) k = arrayExtend S H u k
  rw [extend_apply T]
  by_cases hk : k ∈ T
  · rw [dite_eq_left hk, restrict_apply]
  · rw [dite_eq_right hk, extend_apply S, dite_eq_right fun h => hk (hST h)]

public theorem restrict_extend_norm [CompleteSpace H] {S T : Finset (PhaseMode d)}
    (hST : S ⊆ T) (u : ModeArray S H) : ‖arrayRestrict T H (arrayExtend S H u)‖ = ‖u‖ := by
  rw [← extend_norm T, extend_restrict_extend hST, extend_norm]

public theorem diag_apply (S : Finset (PhaseMode d)) (T : PhaseMode d → H →L[ℂ] H')
    (u : ModeArray S H) (k : S) : arrayDiag S T u k = T k (u k) := rfl

public theorem diag_norm_le (S : Finset (PhaseMode d)) (T : PhaseMode d → H →L[ℂ] H')
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ k ∈ S, ‖T k‖ ≤ C) : ‖arrayDiag S T‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [diag_apply, ← mul_pow]
  gcongr
  exact (T k).le_of_opNorm_le (h k k.2) _

public theorem diag_lower (S : Finset (PhaseMode d)) (T : PhaseMode d → H →L[ℂ] H')
    {C : ℝ} (h : ∀ k ∈ S, ∀ v, C * ‖v‖ ≤ ‖T k v‖) (u : ModeArray S H) :
    C * ‖u‖ ≤ ‖arrayDiag S T u‖ := by
  by_cases hC : 0 ≤ C
  · apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    rw [diag_apply, ← mul_pow]
    gcongr
    exact h k k.2 _
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC) (norm_nonneg _)).trans (norm_nonneg _)

end BoundaryLayers.Ball
