/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Ball.Polar
public import BoundaryLayers.Proofs.Regularity.BallLimit.Layer

/-! Fourier rows of the pole layer. -/

open ContinuousLinearMap

namespace BoundaryLayers.RegSlowBlock

open Ball

variable {d m R : ℕ} {n : Point d}
  {L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)}

public theorem normal_smul_left (a : ℝ) (n : Point d) (u : PhaseVec (Fin m)) :
    phaseNormal (a • n) u = (a : ℂ) • phaseNormal n u := by
  apply PiLp.ext
  intro i
  change ((a * n i.1 : ℝ) : ℂ) * u i.2 = (a : ℂ) * ((n i.1 : ℂ) * u i.2)
  rw [Complex.ofReal_mul, mul_assoc]

public theorem normal_sub_left (n b : Point d) (u : PhaseVec (Fin m)) :
    phaseNormal (n - b) u = phaseNormal n u - phaseNormal b u := by
  apply PiLp.ext
  intro i
  change ((n i.1 - b i.1 : ℝ) : ℂ) * u i.2 = (n i.1 : ℂ) * u i.2 - (b i.1 : ℂ) * u i.2
  rw [Complex.ofReal_sub, sub_mul]

public theorem contract_smul_left (a : ℝ) (n : Point d) (E : PhaseGrad d m) :
    phaseContract (a • n) E = (a : ℂ) • phaseContract n E := by
  apply PiLp.ext
  intro i
  change ∑ j, ((a * n j : ℝ) : ℂ) * E (j, i) = (a : ℂ) * ∑ j, (n j : ℂ) * E (j, i)
  simp only [Complex.ofReal_mul, mul_assoc, Finset.mul_sum]

public theorem contract_sub_left (n b : Point d) (E : PhaseGrad d m) :
    phaseContract (n - b) E = phaseContract n E - phaseContract b E := by
  apply PiLp.ext
  intro i
  change ∑ j, ((n j - b j : ℝ) : ℂ) * E (j, i) =
    (∑ j, (n j : ℂ) * E (j, i)) - ∑ j, (b j : ℂ) * E (j, i)
  simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]

public theorem normal_adjoint_row {S : Finset (PhaseMode d)}
    (E : ModeArray (modeBall d R) (PhaseGrad d m)) (k : modeBall d R) :
    ContinuousLinearMap.adjoint (ballOps L R S n).normal E k = phaseContract n (E k) := by
  change ContinuousLinearMap.adjoint (arrayDiag (modeBall d R) fun _ => normalMap n) E k = _
  rw [BallLimit.adjoint_diag]
  exact BallLimit.adjoint_normalMap n (E k)

public theorem embed_adjoint_row {S : Finset (PhaseMode d)} (hS : S ⊆ modeBall d R)
    (W : ModeArray (modeBall d R) (PhaseVec (Fin m))) (k : S) :
    ContinuousLinearMap.adjoint (ballOps L R S n).embed W k = W ⟨k.val, hS k.2⟩ := by
  change ContinuousLinearMap.adjoint ((arrayRestrict (modeBall d R) _).comp (arrayExtend S _)) W k = _
  rw [adjoint_comp, arrayRestrict, adjoint_adjoint]
  change arrayRestrict S _ (arrayExtend (modeBall d R) _ W) k = _
  rw [Ball.restrict_apply, BallLimit.extend_of_mem _ _ (hS k.2)]

public theorem tangent_adjoint_row {S : Finset (PhaseMode d)} (hS : S ⊆ modeBall d R)
    (E : ModeArray (modeBall d R) (PhaseGrad d m)) (k : S) :
    ContinuousLinearMap.adjoint (ballOps L R S n).tangent E k =
      -(Complex.I • phaseContract (project n (phaseFreq k.val)) (E ⟨k.val, hS k.2⟩)) := by
  change ContinuousLinearMap.adjoint ((arrayRestrict (modeBall d R) _).comp
    ((arrayExtend S _).comp (arrayDiag S fun i => Complex.I • normalMap (project n (phaseFreq i))))) E k = _
  rw [adjoint_comp, adjoint_comp, arrayRestrict, adjoint_adjoint, BallLimit.adjoint_diag]
  change ContinuousLinearMap.adjoint (Complex.I • normalMap (m := m) (project n (phaseFreq k.val)))
    (arrayRestrict S _ (arrayExtend (modeBall d R) _ E) k) = _
  rw [Ball.restrict_apply, BallLimit.extend_of_mem _ _ (hS k.2), map_smulₛₗ, Complex.conj_I, smul_apply,
    BallLimit.adjoint_normalMap, neg_smul]

public theorem embed_row {S : Finset (PhaseMode d)} (u : ModeArray S (PhaseVec (Fin m)))
    (k : modeBall d R) :
    (ballOps L R S n).embed u k = arrayExtend S _ u k.val :=
  Ball.restrict_apply _ _ _

public theorem phase_project_row {S : Finset (PhaseMode d)} {j : PhaseMode d} (hj : j ∈ S)
    (u : ModeArray S (PhaseVec (Fin m))) :
    ContinuousLinearMap.adjoint (Ball.oneMode S j) ((ballOps L R S n).phase u) =
      (Complex.I * (phaseA n j : ℂ)) • ContinuousLinearMap.adjoint (Ball.oneMode S j) u := by
  rw [oneMode_adjoint_apply, oneMode_adjoint_apply, BallLimit.extend_of_mem _ _ hj,
    BallLimit.extend_of_mem _ _ hj, phase_apply]

end BoundaryLayers.RegSlowBlock
