/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.Mixed
import BoundaryLayers.Proofs.Regularity.BallLimit.Arrays

/-! Modewise expansion of the finite mixed Green integrand. -/

namespace BoundaryLayers.ConeGreen

open Ball ContinuousLinearMap

variable {d m R : ℕ} {S : Finset (PhaseMode d)}

public theorem normalArray_inner_modes (ω : Point d)
    (a : ModeArray (modeBall d R) (PhaseVec (Fin m)))
    (q : ModeArray (modeBall d R) (PhaseGrad d m)) :
    inner ℂ (normalArray ω a) q =
      ∑ j : modeBall d R, inner ℂ (a j) (phaseContract ω (q j)) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change inner ℂ (arrayDiag _ (fun _ => normalMap ω) a j) (q j) = _
  rw [Ball.diag_apply, ← adjoint_inner_right, BallLimit.adjoint_normalMap]

/-- In each finite mode, the Green integrand pairs the depth derivative with the
spatially contracted flux. -/
public theorem finite_mixed_modes (ω : Point d)
    (o p : LayerOps (ModeArray S (PhaseVec (Fin m)))
      (ModeArray (modeBall d R) (PhaseVec (Fin m))) (ModeArray (modeBall d R) (PhaseGrad d m)))
    (z w : ModeArray S (PhaseVec (Fin m)) × ModeArray S (PhaseVec (Fin m))) :
    (mixedIntegrand o p (normalArray ω) z w).re =
      ∑ j : modeBall d R,
        ((inner ℂ (fixedDepth p w j) (phaseContract ω (o.flux z j))).re +
          (inner ℂ (fixedDepth o z j) (phaseContract ω (p.flux w j))).re) := by
  unfold mixedIntegrand
  rw [Complex.add_re, ← Complex.conj_re (inner ℂ (p.flux w) (normalArray ω (fixedDepth o z))),
    inner_conj_symm, normalArray_inner_modes, normalArray_inner_modes]
  rw [Complex.re_sum, Complex.re_sum, Finset.sum_add_distrib]

end BoundaryLayers.ConeGreen
