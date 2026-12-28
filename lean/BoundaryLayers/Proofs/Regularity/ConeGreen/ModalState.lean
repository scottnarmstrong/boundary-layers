/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.PolePotential
public import BoundaryLayers.Proofs.Regularity.ConeGreen.Mixed
import all BoundaryLayers.Proofs.Regularity.BallExact.Exact

/-! Modal recovery of the finite fixed-phase derivative from the gradient and the potential. -/

namespace BoundaryLayers.ConeGreen

open Ball BallSlope RationalLimit

variable {d m R : ℕ} {S : Finset (PhaseMode d)}
  (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)) (n : Point d)

public theorem ball_slope_coordinate (hn : ‖n‖ = 1)
    (z : ModeArray S (PhaseVec (Fin m)) × ModeArray S (PhaseVec (Fin m))) (j : modeBall d R) :
    (ballOps L R S n).slope z j =
      -phaseContractCLM n ((ballOps L R S n).gradient z j) := by
  let o := ballOps L R S n
  have hg : o.gradient z j = o.tangent z.1 j - phaseNormal n (o.slope z j) := by
    change (o.tangent z.1 - o.normal (o.slope z)) j = _
    rw [PiLp.sub_apply]
    change _ - arrayDiag _ (fun _ => normalMap n) (o.slope z) j = _
    rw [diag_apply]
    rfl
  have hN (u : PhaseVec (Fin m)) : phaseContract n (phaseNormal n u) = u := by
    rw [BallExact.contract_normal, real_inner_self_eq_norm_sq, hn]
    simp only [one_pow, Complex.ofReal_one, one_smul]
  have ht : phaseContractCLM n (o.tangent z.1 j) = 0 := by
    rw [tangent_apply]
    split_ifs with hj
    · rw [map_smul, phaseContractCLM_apply]
      change Complex.I • phaseContract n (phaseNormal (project n (phaseFreq j)) (z.1 ⟨j, hj⟩)) = _
      rw [BallExact.contract_normal, project, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hn]
      simp only [one_pow, mul_one, sub_self, Complex.ofReal_zero, zero_smul, smul_zero]
    · rw [map_zero]
  change o.slope z j = -phaseContractCLM n (o.gradient z j)
  rw [hg, map_sub, ht, phaseContractCLM_apply, hN, zero_sub, neg_neg]

/-- Both terms of the fixed-phase derivative occur in a retained mode. The phase term is
absent in modes with no potential coordinate. -/
public theorem ball_fixedDepth_coordinate (hn : ‖n‖ = 1)
    (z : ModeArray S (PhaseVec (Fin m)) × ModeArray S (PhaseVec (Fin m))) (j : modeBall d R) :
    fixedDepth (ballOps L R S n) z j =
      (Complex.I * (phaseA n j : ℂ)) • arrayExtend S _ z.1 j -
        phaseContractCLM n ((ballOps L R S n).gradient z j) := by
  let o := ballOps L R S n
  change (o.slope z + o.embed (o.phase z.1)) j = _
  rw [PiLp.add_apply, ball_slope_coordinate L n hn]
  have he : o.embed (o.phase z.1) j =
      (Complex.I * (phaseA n j : ℂ)) • arrayExtend S _ z.1 j := by
    change includeArray S (modeBall d R) (o.phase z.1) j = _
    rw [include_apply, extend_apply]
    split_ifs with hj
    · exact phase_apply L R n z.1 ⟨j, hj⟩
    · rw [smul_zero]
  rw [he, sub_eq_add_neg, add_comm]

end BoundaryLayers.ConeGreen
