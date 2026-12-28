/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Tail
public import BoundaryLayers.Proofs.Regularity.BallLimit.Layer

/-! The shifted cell equation on the retained modes. -/

open ContinuousLinearMap

namespace BoundaryLayers.RegSlowBlock

open BallLimit

variable {d m R : ℕ} {j : PhaseMode d}
  {L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)}
  {T : PhaseGrad d m →L[ℂ] PhaseGrad d m} {ell M : ℝ}

private theorem shifted_orthogonal
    (E Q : ModeArray (modeBall d R) (PhaseGrad d m))
    (hE : ∀ k : modeBall d R, k.val ≠ j → ∃ u,
      E k = Complex.I • phaseNormal (phaseFreq k.val - phaseFreq j) u)
    (hQ : ∀ k : modeBall d R, k.val ≠ j → phaseContract (phaseFreq k.val - phaseFreq j) (Q k) = 0)
    (hj : j ∈ modeBall d R) :
    inner ℂ E Q = inner ℂ (E ⟨j, hj⟩) (Q ⟨j, hj⟩) := by
  rw [PiLp.inner_apply, Finset.sum_eq_single (⟨j, hj⟩ : modeBall d R)]
  · intro k _ hk
    have hk' : k.val ≠ j := fun h => hk (Subtype.ext h)
    obtain ⟨u, hu⟩ := hE k hk'
    rw [hu, inner_smul_left, inner_phaseNormal, hQ k hk', inner_zero_right, mul_zero]
  · simp

private theorem shifted_witness (hj : j ∈ modeBall d R) (hT : ShiftedTensor L R j T)
    (ζ : PhaseGrad d m) :
    ∃ E : ModeArray (modeBall d R) (PhaseGrad d m),
      E ⟨j, hj⟩ = ζ ∧ T ζ = coeffB L _ E ⟨j, hj⟩ ∧
      (∀ k : modeBall d R, k.val ≠ j → ∃ u,
        E k = Complex.I • phaseNormal (phaseFreq k.val - phaseFreq j) u) ∧
      ∀ k : modeBall d R, k.val ≠ j → phaseContract (phaseFreq k.val - phaseFreq j) (coeffB L _ E k) = 0 := by
  obtain ⟨E, χ, hEj, hE, hzero, hEq, hQ⟩ := hT ζ
  let F := arrayRestrict (modeBall d R) _ E
  have hf (k : modeBall d R) : F k = E k.val := restrict_apply _ _ _
  have hEF : arrayExtend (modeBall d R) _ F = E := by
    apply lp.ext
    funext k
    by_cases hk : k ∈ modeBall d R
    · rw [extend_of_mem _ _ hk, hf]
    · rw [extend_of_notMem _ _ hk, hzero k hk fun h => hk (h.symm ▸ hj)]
  refine ⟨F, (hf _).trans hEj, ?_, fun k hk => ⟨χ k, (hf k).trans (hE k k.2 hk)⟩, ?_⟩
  · rw [coeffB_apply, hEF]
    exact hEq
  · intro k hk
    rw [coeffB_apply, hEF]
    exact hQ k k.2 hk

public theorem shifted_accretive (hL : PhaseAccretive ell M L) (hell : 0 ≤ ell)
    (hj : j ∈ modeBall d R) (hT : ShiftedTensor L R j T) :
    PhaseAccretive ell ‖T‖ T := by
  refine ⟨le_rfl, fun ζ => ?_⟩
  obtain ⟨E, hE, hTζ, hgrad, hflux⟩ := shifted_witness hj hT ζ
  rw [hTζ, ← hE, ← shifted_orthogonal E _ hgrad hflux hj]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hell) (coeffB_accretive hL.2 _ E)
  rw [PiLp.norm_sq_eq_of_L2 _ E]
  exact Finset.single_le_sum (fun k _ => sq_nonneg ‖E k‖) (Finset.mem_univ (⟨j, hj⟩ : modeBall d R))

public theorem shifted_eq (hL : PhaseAccretive ell M L) (hell : 0 < ell)
    (hj : j ∈ modeBall d R) (hT : ShiftedTensor L R j T)
    (E : ModeArray (modeBall d R) (PhaseGrad d m))
    (hgrad : ∀ k : modeBall d R, k.val ≠ j → ∃ u,
      E k = Complex.I • phaseNormal (phaseFreq k.val - phaseFreq j) u)
    (hflux : ∀ k : modeBall d R, k.val ≠ j →
      phaseContract (phaseFreq k.val - phaseFreq j) (coeffB L _ E k) = 0) :
    coeffB L _ E ⟨j, hj⟩ = T (E ⟨j, hj⟩) := by
  obtain ⟨F, hF, hTj, hFg, hFq⟩ := shifted_witness hj hT (E ⟨j, hj⟩)
  have hDg (k : modeBall d R) (hk : k.val ≠ j) :
      ∃ u, (E - F) k = Complex.I • phaseNormal (phaseFreq k.val - phaseFreq j) u := by
    obtain ⟨u, hu⟩ := hgrad k hk
    obtain ⟨v, hv⟩ := hFg k hk
    refine ⟨u - v, ?_⟩
    change E k - F k = Complex.I • normalMap (phaseFreq k.val - phaseFreq j) (u - v)
    rw [map_sub, smul_sub, hu, hv]
    rfl
  have hDq (k : modeBall d R) (hk : k.val ≠ j) :
      phaseContract (phaseFreq k.val - phaseFreq j) (coeffB L _ (E - F) k) = 0 := by
    rw [map_sub]
    change phaseContract (phaseFreq k.val - phaseFreq j) (coeffB L _ E k - coeffB L _ F k) = 0
    rw [← adjoint_normalMap, map_sub, adjoint_normalMap, adjoint_normalMap, hflux k hk, hFq k hk, sub_zero]
  have hD := coeffB_accretive hL.2 _ (E - F)
  rw [shifted_orthogonal _ _ hDg hDq hj] at hD
  have hz : (E - F) ⟨j, hj⟩ = 0 := sub_eq_zero.mpr hF.symm
  rw [hz, inner_zero_left, Complex.zero_re] at hD
  have hnorm : ‖E - F‖ = 0 := by
    by_contra hne
    exact (not_lt_of_ge hD) (mul_pos hell (sq_pos_of_ne_zero hne))
  calc
    _ = coeffB L _ F ⟨j, hj⟩ := by rw [sub_eq_zero.mp (norm_eq_zero.mp hnorm)]
    _ = _ := hTj.symm

end BoundaryLayers.RegSlowBlock
