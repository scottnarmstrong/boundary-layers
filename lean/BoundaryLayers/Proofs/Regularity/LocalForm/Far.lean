/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.LocalForm.ChartCoordinates
public import BoundaryLayers.Proofs.Regularity.LocalForm.Uniform

/-! Uniformly regular cap coordinates away from their poles in the local form. -/

open Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BoundaryLayers.LocalForm

variable {D : ℕ}

/-- The distance to the positive pole is bounded by twice the projected radius. -/
public theorem dist_le_project_radius {ν n : Point (D + 1)}
    {e : Point D →ₗᵢ[ℝ] Point (D + 1)} (hν : ‖ν‖ = 1) (hn : ‖n‖ = 1)
    (he : ∀ s, ⟪ν, e s⟫ = 0) (hpos : 0 < ⟪ν, n⟫) :
    ‖n - ν‖ ≤ 2 * ‖project ν n‖ := by
  let y := e.toContinuousLinearMap.adjoint n
  have hy : ‖y‖ ≤ 1 := by
    have h := e.toContinuousLinearMap.adjoint.le_opNorm n
    rw [ContinuousLinearMap.adjoint.norm_map, hn, mul_one] at h
    exact h.trans (e.toContinuousLinearMap.opNorm_le_bound zero_le_one (fun z => by
      rw [LinearIsometry.coe_toContinuousLinearMap, e.norm_map, one_mul]))
  have hh := Series.dist_capPoint_le (e := e) hν hy
  rw [Series.capPoint_adjoint hν he hn hpos, adjoint_norm_project hν he] at hh
  exact hh

/-- The scalar weight and evaluation coordinates for the smooth part of one cap. -/
@[expose] public def farData (n : Point D → Point (D + 1)) (φ : Point D → ℝ) (r : ℝ)
    (p : Point D × ((Point (D + 1) × (Point (D + 1) →L[ℝ] Point D)) × (Point D × ℝ))) :
    ℝ × (ℝ × Point D) :=
  let y := p.1
  let ν := p.2.1.1
  let L := p.2.1.2
  let a := p.2.2.1
  let t := p.2.2.2
  let Z := project ν (n y)
  (φ y * (1 - t * radialCutoff r (‖y - a‖ ^ 2)) *
      Real.smoothTransition (4 * ⟪ν, n y⟫ - 2) * ‖Z‖, capEval L 1 Z)

/-- This evaluation is smooth on the open region where the projected radius is positive. -/
public theorem farData_contDiffOn {n : Point D → Point (D + 1)} {U : Set (Point D)}
    (_hU : IsOpen U) (hn : ContDiffOn ℝ ∞ n U) {φ : Point D → ℝ} (hφ : ContDiff ℝ ∞ φ) (r : ℝ) :
    ContDiffOn ℝ ∞ (farData n φ r)
      {p | p.1 ∈ U ∧ project p.2.1.1 (n p.1) ≠ 0} := by
  let W : Set (Point D × ((Point (D + 1) × (Point (D + 1) →L[ℝ] Point D)) × (Point D × ℝ))) :=
    {p | p.1 ∈ U ∧ project p.2.1.1 (n p.1) ≠ 0}
  have hn' : ContDiffOn ℝ ∞ (n ∘ Prod.fst) W := hn.comp contDiff_fst.contDiffOn
    (fun _ hp => hp.1)
  have hν : ContDiffOn ℝ ∞ (fun p : Point D × ((Point (D + 1) ×
      (Point (D + 1) →L[ℝ] Point D)) × (Point D × ℝ)) => p.2.1.1) W := by fun_prop
  have hh := hν.inner ℝ hn'
  have hZ : ContDiffOn ℝ ∞ (fun p => project p.2.1.1 (n p.1)) W :=
    hn'.sub (hh.smul hν)
  have hrZ : ContDiffOn ℝ ∞ (fun p => ‖project p.2.1.1 (n p.1)‖) W :=
    hZ.norm ℝ (fun _ hp => hp.2)
  have hq := capEval_smooth (D := D) |>.comp
    ((contDiff_const (c := (1 : ℝ))).contDiffOn.prodMk
      ((show ContDiffOn ℝ ∞ (fun p => p.2.1.2) W by fun_prop).prodMk hZ))
    (fun _ (hp : _ ∈ W) => hp.2)
  have hdist : ContDiffOn ℝ ∞ (fun p : Point D × ((Point (D + 1) ×
      (Point (D + 1) →L[ℝ] Point D)) × (Point D × ℝ)) => ‖p.1 - p.2.2.1‖ ^ 2) W :=
    (contDiff_norm_sq ℝ).comp_contDiffOn (by fun_prop)
  have hcut := (radialCutoff_smooth r).comp_contDiffOn hdist
  have hpos := Real.smoothTransition.contDiff.comp_contDiffOn
    (((contDiffOn_const (c := (4 : ℝ))).mul hh).sub (contDiffOn_const (c := (2 : ℝ))))
  have ht : ContDiffOn ℝ ∞ (fun p : Point D × ((Point (D + 1) ×
      (Point (D + 1) →L[ℝ] Point D)) × (Point D × ℝ)) => p.2.2.2) W := by fun_prop
  exact ((((hφ.comp contDiff_fst).contDiffOn.mul (contDiffOn_const.sub (ht.mul hcut))).mul
    hpos).mul hrZ).prodMk hq

end BoundaryLayers.LocalForm
