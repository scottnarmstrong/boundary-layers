/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Ball.PoleAlgebra
public import BoundaryLayers.Proofs.Regularity.BallLimit.Arrays

/-! The potential and flux equations for one retained mode. -/

open ContinuousLinearMap

namespace BoundaryLayers.BallSlope

open Ball

variable {d m R : ℕ} {S : Finset (PhaseMode d)} (n : Point d)
  (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))

local notation "U" => ModeArray S (PhaseVec (Fin m))
local notation "G" => ModeArray (modeBall d R) (PhaseGrad d m)
local notation "o" => ballOps L R S n

public theorem adjoint_ball_tangent (hS : S ⊆ modeBall d R) (q : G) (j : S) :
    (ContinuousLinearMap.adjoint (o).tangent q) j =
      -Complex.I • phaseContract (project n (phaseFreq j)) (q ⟨j, hS j.2⟩) := by
  let V := PhaseVec (Fin m)
  have hcomp : (o).tangent.comp (Ball.oneMode S j) =
      (Ball.oneMode (modeBall d R) j).comp (Complex.I • (normalMap (m := m) (project n (phaseFreq j)))) := by
    apply ContinuousLinearMap.ext
    intro v
    exact tangent_oneMode L R n j.2 v
  have ha := congrArg (fun T : V →L[ℂ] G => ContinuousLinearMap.adjoint T q) hcomp
  simp only [adjoint_comp, comp_apply] at ha
  rw [oneMode_adjoint_apply, oneMode_adjoint_apply, extend_apply, extend_apply,
    dite_eq_left j.2, dite_eq_left (hS j.2)] at ha
  rw [ha, map_smulₛₗ, Complex.conj_I, smul_apply, BallLimit.adjoint_normalMap]

public theorem modal_potential (hS : S ⊆ modeBall d R) (z : U × U) (j : S) :
    ((o).generator z).1 j = (Complex.I * (phaseA n j : ℂ)) • z.1 j +
      (o).slope z ⟨j, hS j.2⟩ := by
  change ((o).phase z.1 + ContinuousLinearMap.adjoint (o).embed ((o).slope z)) j = _
  rw [PiLp.add_apply, phase_apply]
  change _ + (ContinuousLinearMap.adjoint (includeArray S (modeBall d R)) ((o).slope z)) j = _
  rw [include_adjoint_apply, dite_eq_left (hS j.2)]

public theorem modal_flux (hS : S ⊆ modeBall d R) (z : U × U) (j : S) :
    ((o).generator z).2 j = (Complex.I * (phaseA n j : ℂ)) • z.2 j +
      Complex.I • phaseContract (project n (phaseFreq j)) ((o).flux z ⟨j, hS j.2⟩) := by
  change ((o).phase z.2 - ContinuousLinearMap.adjoint (o).tangent ((o).flux z)) j = _
  rw [PiLp.sub_apply, phase_apply, adjoint_ball_tangent n L hS, neg_smul, sub_neg_eq_add]

public theorem ball_adjoint_coeff :
    (ballOps (ContinuousLinearMap.adjoint L) R S n).coeff = ContinuousLinearMap.adjoint (o).coeff := by
  unfold ballOps arrayRestrict
  dsimp only
  rw [adjoint_comp, adjoint_comp, adjoint_adjoint, comp_assoc]

public theorem accretive_adjoint {ell M : ℝ} (h : PhaseAccretive ell M L) :
    PhaseAccretive ell M (ContinuousLinearMap.adjoint L) := by
  refine ⟨?_, fun x => ?_⟩
  · simpa only [LinearIsometryEquiv.norm_map] using h.1
  · rw [adjoint_inner_right, ← inner_conj_symm (𝕜 := ℂ) (L x) x, Complex.conj_re]
    exact h.2 x

end BoundaryLayers.BallSlope
