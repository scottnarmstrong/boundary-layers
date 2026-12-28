/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowBlock.Cell
public import BoundaryLayers.Proofs.Regularity.SlowBlock.Rows
public import BoundaryLayers.Proofs.Regularity.SlowBlock.Symbol

/-! The shifted cell equations at radius zero. -/

open ContinuousLinearMap

namespace BoundaryLayers.RegSlowBlock

open Ball

variable {d m R : ℕ} {ν b : Point d}
  {L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)}
  {T : PhaseGrad d m →L[ℂ] PhaseGrad d m}
  {j : PhaseMode d} {ell M : ℝ}

private theorem shifted_project (k j : PhaseMode d) (ν : Point d)
    (hj : phaseFreq j = phaseA ν j • ν) :
    phaseFreq k - phaseFreq j =
      project ν (phaseFreq k) - (phaseA ν j - phaseA ν k) • ν := by
  rw [hj, project, sub_smul]
  change phaseFreq k - phaseA ν j • ν =
    phaseFreq k - phaseA ν k • ν - (phaseA ν j • ν - phaseA ν k • ν)
  abel

public theorem center_symbol
    (hL : PhaseAccretive ell M L) (hell : 0 < ell) (hν : ‖ν‖ = 1)
    (hB : j ∈ modeBall d R) (hT : ShiftedTensor L R j T)
    (hfreq : phaseFreq j = phaseA ν j • ν) (hα : phaseA ν j ≠ 0)
    (hb : b ≠ 0) (hνb : inner ℝ ν b = 0) {p : ℝ} (hp : 0 < p)
    (Λ : PhaseVec (Fin m) →L[ℂ] PhaseVec (Fin m)) (hΛ : ∀ v, 0 ≤ (inner ℂ v (Λ v)).re)
    (hrows : ∀ v, ∃ (U H : ModeArray (nonzeroModes d R) (PhaseVec (Fin m)))
      (W : ModeArray (modeBall d R) (PhaseVec (Fin m)))
      (E : ModeArray (modeBall d R) (PhaseGrad d m)),
      let Q := BallLimit.coeffB L _ E
      let Ψ := fun k : modeBall d R => arrayExtend (nonzeroModes d R) _ U k.val
      let Φ := fun k : modeBall d R => arrayExtend (nonzeroModes d R) _ H k.val
      (∀ k, E k = (if k.val = j then Complex.I • phaseNormal (p • b) v else
          Complex.I • phaseNormal (project ν (phaseFreq k.val)) (Ψ k)) - phaseNormal ν (W k)) ∧
      (∀ k, phaseContract ν (Q k) = Φ k) ∧
      (∀ k : modeBall d R, k.val ≠ j → k.val ≠ 0 →
        W k = (Complex.I * ((phaseA ν j - phaseA ν k.val : ℝ) : ℂ)) • Ψ k) ∧
      (∀ k : modeBall d R, k.val ≠ 0 →
        Complex.I • phaseContract (project ν (phaseFreq k.val)) (Q k) =
          (Complex.I * ((phaseA ν j - phaseA ν k.val : ℝ) : ℂ)) • Φ k) ∧
      Φ ⟨j, hB⟩ = Λ v ∧ Complex.I • phaseContract (p • b) (Q ⟨j, hB⟩) = Λ (W ⟨j, hB⟩)) :
    Λ = (p : ℂ) • symbol T ν b := by
  classical
  refine symbol_scaled_of_mode_equations (shifted_accretive hL hell.le hB hT) hell hν hb hνb hp Λ hΛ
    (fun v => ?_) (fun a u => normal_smul_left a b u) (fun a E => contract_smul_left a b E)
  obtain ⟨U, H, W, E, hgrad, hnorm, hWu, hQh, hh, hq⟩ := hrows v
  let Q := BallLimit.coeffB L _ E
  have hEg (k : modeBall d R) (hk : k.val ≠ j) :
      ∃ u, E k = Complex.I • phaseNormal (phaseFreq k.val - phaseFreq j) u := by
    rw [hgrad k, ite_eq_right hk, shifted_project k.val j ν hfreq]
    by_cases hk0 : k.val = 0
    · have h0 : project ν (phaseFreq k.val) = 0 := by simp [hk0, phaseFreq_zero, project]
      have hα' : phaseA ν k.val = 0 := by simp [hk0, phaseA, phaseFreq_zero]
      let a : ℂ := Complex.I * (phaseA ν j : ℂ)
      have ha : a ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hα)
      refine ⟨a⁻¹ • W k, ?_⟩
      rw [h0, hα', sub_zero, BallLimit.phaseNormal_zero_left, smul_zero, zero_sub,
        zero_sub, ← neg_smul, normal_smul_left, Complex.ofReal_neg, neg_smul, smul_neg, smul_smul]
      change -normalMap ν (W k) = -(a • normalMap ν (a⁻¹ • W k))
      rw [map_smul, smul_smul, mul_inv_cancel₀ ha, one_smul]
    · refine ⟨arrayExtend (nonzeroModes d R) _ U k.val, ?_⟩
      rw [hWu k hk hk0, normal_sub_left, smul_sub, normal_smul_left, smul_smul]
      change _ - normalMap ν (_ • _) = _ - _
      rw [map_smul]
      rfl
  have hQorth (k : modeBall d R) (_ : k.val ≠ j) :
      phaseContract (phaseFreq k.val - phaseFreq j) (Q k) = 0 := by
    rw [shifted_project k.val j ν hfreq, contract_sub_left, contract_smul_left, hnorm]
    apply sub_eq_zero.mpr
    by_cases hk0 : k.val = 0
    · have hkJ : k.val ∉ nonzeroModes d R := fun h => (mem_nonzeroModes.mp h).1 hk0
      have hz : phaseContract (0 : Point d) (Q k) = 0 := by
        apply PiLp.ext
        intro i
        simp [phaseContract]
      have hb0 : project ν (phaseFreq k.val) = 0 := by simp [hk0, phaseFreq_zero, project]
      change phaseContract (project ν (phaseFreq k.val)) (Q k) =
        ((phaseA ν j - phaseA ν k.val : ℝ) : ℂ) • arrayExtend _ _ H k.val
      rw [hb0, hz, BallLimit.extend_of_notMem _ _ hkJ, smul_zero]
    · apply smul_right_injective _ Complex.I_ne_zero
      exact (hQh k hk0).trans (smul_smul _ _ _).symm
  have hcell := shifted_eq hL hell hB hT E hEg hQorth
  have hEj : E ⟨j, hB⟩ = Complex.I • phaseNormal (p • b) v - phaseNormal ν (W ⟨j, hB⟩) := by
    rw [hgrad, ite_eq_left rfl]
  refine ⟨W ⟨j, hB⟩, ?_, ?_⟩
  · rw [← hEj, ← hcell]
    exact (hnorm ⟨j, hB⟩).trans hh
  · rw [← hEj, ← hcell]
    exact hq

end BoundaryLayers.RegSlowBlock
