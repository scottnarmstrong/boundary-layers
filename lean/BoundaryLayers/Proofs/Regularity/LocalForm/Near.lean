/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.LocalForm.ChartCoordinates
public import BoundaryLayers.Proofs.Regularity.LocalForm.Uniform

/-! Smooth evaluation in the coordinates of a genuine center in the local form. -/

open Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BoundaryLayers.LocalForm

variable {D : ℕ}

/-- The scalar weight and evaluation coordinates for the centered part of one cap. -/
@[expose] public def nearData (n : Point D → Point (D + 1)) (φ : Point D → ℝ) (r : ℝ)
    (p : (ℝ × Point D) × (Point D × (Point (D + 1) →L[ℝ] Point D))) : ℝ × (ℝ × Point D) :=
  let z := p.1
  let a := p.2.1
  let Z := centerVector n ((a, z.2), z.1)
  (φ (a + z.1 • z.2) * radialCutoff r (z.1 ^ 2) * ‖Z‖, capEval p.2.2 z.1 Z)

/-- The centered evaluation map is smooth through radius zero on the strip of nonvanishing differences. -/
public theorem nearData_contDiffOn {n : Point D → Point (D + 1)}
    {W : Set ((Point D × Point D) × ℝ)} (hn : ContDiffOn ℝ ∞ (centerVector n) W)
    (hW : ∀ p ∈ W, centerVector n p ≠ 0) {φ : Point D → ℝ} (hφ : ContDiff ℝ ∞ φ) (r : ℝ) :
    ContDiffOn ℝ ∞ (nearData n φ r)
      ((fun p : (ℝ × Point D) × (Point D × (Point (D + 1) →L[ℝ] Point D)) =>
        ((p.2.1, p.1.2), p.1.1)) ⁻¹' W) := by
  let H := (ℝ × Point D) × (Point D × (Point (D + 1) →L[ℝ] Point D))
  let f : H → (Point D × Point D) × ℝ := fun p => ((p.2.1, p.1.2), p.1.1)
  let V := f ⁻¹' W
  have hz : ContDiffOn ℝ ∞ (centerVector n ∘ f) V :=
    hn.comp (by dsimp [f]; fun_prop) (mapsTo_preimage _ _)
  have hz0 (p : H) (hp : p ∈ V) : (centerVector n ∘ f) p ≠ 0 := hW _ hp
  have hz' := hz.norm ℝ hz0
  have hf : ContDiffOn ℝ ∞ (fun p : H => p.1.1) V := by fun_prop
  have hg : ContDiffOn ℝ ∞ (fun p : H => p.2.2) V := by fun_prop
  have hE := capEval_smooth (D := D) |>.comp (hf.prodMk (hg.prodMk hz)) hz0
  have hχ := (radialCutoff_smooth r).comp_contDiffOn (hf.pow 2)
  have hφ' : ContDiffOn ℝ ∞ (fun p : H => φ (p.2.1 + p.1.1 • p.1.2)) V :=
    hφ.comp_contDiffOn (by fun_prop)
  exact ((hφ'.mul hχ).mul hz').prodMk hE

end BoundaryLayers.LocalForm
