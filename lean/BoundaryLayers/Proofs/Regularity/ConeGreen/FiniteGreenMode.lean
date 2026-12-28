/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.FiniteSlope
public import BoundaryLayers.Proofs.Regularity.ConeGreen.RecoveredDepth
public import BoundaryLayers.Proofs.Regularity.ConeGreen.DirichletFlux
public import BoundaryLayers.Proofs.Regularity.ConeGreen.PhasePart
public import BoundaryLayers.Proofs.Regularity.ConeGreen.RotateContract

/-! Canonical finite Green modes for the Dirichlet pairing. -/

open MeasureTheory Set

namespace BoundaryLayers.ConeGreen

open Ball RationalLimit

variable {d m : ℕ}

public theorem phaseRotation_inner (n : Point d) (j : PhaseMode d) (t : ℝ)
    (a b : PhaseVec (Fin m)) :
    inner ℂ (phaseRotation n j t • a) (phaseRotation n j t • b) = inner ℂ a b := by
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, RCLike.conj_mul]
  rw [norm_phaseRotation]
  norm_num

@[expose] public noncomputable def finiteDepthMode
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n : Point d) (x : PhaseSeq d (PhaseVec (Fin m))) (j : PhaseMode d) (t : ℝ) :
    PhaseVec (Fin m) :=
  finitePhasePart L R n x j t - rotatedContract n n j (fun s => ballDirichletGradient L R n x s j) t

@[expose] public noncomputable def finiteGreenMode
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n ω : Point d) (x y : PhaseSeq d (PhaseVec (Fin m))) (j : PhaseMode d) (t : ℝ) : ℝ :=
  (inner ℂ (finiteDepthMode (ContinuousLinearMap.adjoint L) R n y j t)
    (rotatedContract n ω j (fun s => ballDirichletFlux L R n x s j) t)).re +
  (inner ℂ (finiteDepthMode L R n x j t)
    (rotatedContract n ω j (fun s => ballDirichletFlux (ContinuousLinearMap.adjoint L) R n y s j) t)).re

public theorem finiteGreenMode_off
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n ω : Point d) (x y : PhaseSeq d (PhaseVec (Fin m))) {j : PhaseMode d}
    (hj : j ∉ modeBall d R) (t : ℝ) :
    finiteGreenMode L R n ω x y j t = 0 := by
  simp only [finiteGreenMode, rotatedContract, ballDirichletFlux, BallLimit.extend_of_notMem _ _ hj,
    map_zero, smul_zero, inner_zero_right, Complex.zero_re, add_zero]

end BoundaryLayers.ConeGreen
