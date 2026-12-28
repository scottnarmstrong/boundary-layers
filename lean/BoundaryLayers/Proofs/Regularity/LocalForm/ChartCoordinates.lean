/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.LocalForm.Polar

/-! Smooth evaluation maps for the centered and the smooth parts of the local form. -/

open Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BoundaryLayers.LocalForm

variable {D : ℕ}

/-- The angular variable of a projected difference, in the coordinates of the frame. -/
@[expose] public def capEval (L : Point (D + 1) →L[ℝ] Point D)
    (r : ℝ) (z : Point (D + 1)) : ℝ × Point D :=
  (r * ‖z‖, ‖z‖⁻¹ • L z)

public theorem capEval_smooth :
    ContDiffOn ℝ ∞ (fun p : ℝ × ((Point (D + 1) →L[ℝ] Point D) × Point (D + 1)) =>
      capEval p.2.1 p.1 p.2.2) {p | p.2.2 ≠ 0} := by
  intro p hp
  have hz : ContDiffAt ℝ ∞ (fun q : ℝ × ((Point (D + 1) →L[ℝ] Point D) × Point (D + 1)) =>
      ‖q.2.2‖) p := (contDiffAt_snd.snd).norm ℝ hp
  have hinv := hz.inv (norm_ne_zero_iff.mpr hp)
  have happ (q : ℝ × ((Point (D + 1) →L[ℝ] Point D) × Point (D + 1))) :
      ContDiffAt ℝ ∞ (fun p : ℝ × ((Point (D + 1) →L[ℝ] Point D) × Point (D + 1)) =>
        p.2.1 p.2.2) q := by fun_prop
  exact ((contDiffAt_fst.mul hz).prodMk (hinv.smul (happ p))).contDiffWithinAt

public theorem capEval_mem {ν : Point (D + 1)} {e : Point D →ₗᵢ[ℝ] Point (D + 1)}
    (hν : ‖ν‖ = 1) (he : ∀ s, ⟪ν, e s⟫ = 0) {r : ℝ} (hr : 0 < r)
    {z : Point (D + 1)} (hz : z ≠ 0) (horiz : ⟪ν, z⟫ = 0) :
    capEval e.toContinuousLinearMap.adjoint r z ∈ polarDomain (Point D) := by
  have hL := adjoint_norm_project hν he z
  rw [project, horiz, zero_smul, sub_zero] at hL
  have hrad := norm_pos_iff.mpr hz
  have hω : ‖‖z‖⁻¹ • e.toContinuousLinearMap.adjoint z‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, hL, inv_mul_cancel₀ hrad.ne']
  exact ⟨mul_pos hr hrad, by norm_num [capEval, hω]⟩

/-- Cut off in squared radius, so the chart cutoff is smooth even at the center. -/
@[expose] public def radialCutoff (r q : ℝ) : ℝ :=
  Real.smoothTransition ((r ^ 2 - q) / (r ^ 2 - (r / 2) ^ 2))

public theorem radialCutoff_smooth (r : ℝ) : ContDiff ℝ ∞ (radialCutoff r) := by
  unfold radialCutoff
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

public theorem radialCutoff_zero {r q : ℝ} (_hr : 0 < r) (hq : r ^ 2 ≤ q) :
    radialCutoff r q = 0 := by
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by nlinarith [sq_pos_of_pos _hr]))

public theorem radialCutoff_one {r q : ℝ} (hr : 0 < r) (hq : q ≤ (r / 2) ^ 2) :
    radialCutoff r q = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by nlinarith [sq_pos_of_pos hr])]
  linarith

end BoundaryLayers.LocalForm
