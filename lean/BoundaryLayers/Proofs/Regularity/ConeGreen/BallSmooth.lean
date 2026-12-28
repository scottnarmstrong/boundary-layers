/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.Mixed
import all BoundaryLayers.Proofs.Regularity.ConeGreen.Mixed
import BoundaryLayers.Proofs.Regularity.BallSlope.NeumannTools
import BoundaryLayers.Proofs.Regularity.Ball.Layer
public import BoundaryLayers.Proofs.Regularity.Ball.Coordinates
public import BoundaryLayers.Proofs.Regularity.Ball.Away

/-! Continuity of the fixed-phase depth derivative for the finite-layer families. -/

open ContinuousLinearMap
open scoped Topology

namespace BoundaryLayers.ConeGreen

open Ball BallSlope

variable {d m R : ℕ}

/-- The fixed-phase depth operator is continuous at a unit normal. -/
public theorem ball_fixedDepth_continuousAt {ell M : ℝ} {ν : Point d}
    (hν : ‖ν‖ = 1) (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (hell : 0 < ell) (hL : PhaseAccretive ell M L) :
    ContinuousAt (fun n => fixedDepthMap (ballOps L R (nonzeroModes d R) (unitNormal n))) ν := by
  let S := nonzeroModes d R
  let U := ModeArray S (PhaseVec (Fin m))
  let o := fun n => ballOps L R S (unitNormal n)
  let K := 1 + max M 0 + ell⁻¹ + 4 * Real.pi * R
  have hR : 0 ≤ 4 * Real.pi * (R : ℝ) := by positivity
  have hEll : 0 ≤ ell⁻¹ := inv_nonneg.mpr hell.le
  have hMax : 0 ≤ max M 0 := le_max_right _ _
  have hK : 0 < K := by dsimp [K]; linarith
  have hFreq : 4 * Real.pi * (R : ℝ) ≤ K := by dsimp [K]; linarith
  have hM : M ≤ K := by dsimp [K]; linarith [le_max_left M 0]
  have hiK : K⁻¹ ≤ ell := (inv_le_comm₀ hK hell).2 (by dsimp [K]; linarith)
  have hSmall : ∀ᶠ n in 𝓝 ν, ‖n‖ ≠ 0 :=
    continuous_norm.continuousAt.eventually_ne (by rw [hν]; exact one_ne_zero)
  have hLayer {n : Point d} (hn : ‖n‖ ≠ 0) : (o n).IsLayer K :=
    ball_layer L R S _ (unitNormal_norm (norm_ne_zero_iff.mp hn)) (nonzeroModes_subset _ _) hFreq hM hiK hL
  have hC : (o ν).coeff.IsInvertible :=
    coercive_invertible hK (hLayer (by rw [hν]; exact one_ne_zero)).accretive
  have hQ := (layer_smooth_at (R := R) hν L hell hL).2.2.continuousAt
  have hN : ContinuousAt (unitNormal (d := d)) ν :=
    (continuous_norm.continuousAt.inv₀ (by rw [hν]; exact one_ne_zero)).smul continuousAt_id
  have hNa : ContinuousAt (fun n => ContinuousLinearMap.adjoint (o n).normal) ν :=
    (ContinuousLinearMap.adjoint.continuous.continuousAt.comp
      ((normalArray (R := R) (m := m)).continuous.continuousAt.comp hN))
  have hcont : ContinuousAt (fun n => (ContinuousLinearMap.adjoint (o n).normal).comp
      ((fullPhase (o ν)).comp (ContinuousLinearMap.fst ℂ U U) - (o ν).coeff.inverse.comp (o n).flux)) ν :=
    hNa.clm_comp (continuousAt_const.sub (continuousAt_const.clm_comp hQ))
  refine hcont.congr ?_
  filter_upwards [hSmall] with n hn
  have hfull : fullPhase (o ν) = fullPhase (o n) := ball_fullPhase L _ _
  have hleft : (ContinuousLinearMap.adjoint (o n).normal).comp (o n).normal =
      ContinuousLinearMap.id ℂ _ := by
    apply (ContinuousLinearMap.inner_map_map_iff_adjoint_comp_self _).mp
    let e : _ →ₗᵢ[ℂ] _ := ⟨(o n).normal.toLinearMap, (hLayer hn).normal_norm⟩
    exact e.inner_map_map
  apply ContinuousLinearMap.ext
  intro z
  have hg : (o ν).coeff.inverse ((o n).flux z) = (o n).gradient z :=
    hC.inverse_apply_self _
  change (ContinuousLinearMap.adjoint (o n).normal)
    (fullPhase (o ν) z.1 - (o ν).coeff.inverse ((o n).flux z)) = fixedDepth (o n) z
  rw [hg, hfull, gradient_eq, sub_sub_cancel,
    ← comp_apply, hleft, ContinuousLinearMap.id_apply]

end BoundaryLayers.ConeGreen
