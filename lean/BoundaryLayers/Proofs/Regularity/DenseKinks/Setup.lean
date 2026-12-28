/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Points
public import BoundaryLayers.Statements.Regularity.Analytic
import all BoundaryLayers.Proofs.Kink.CoefficientAndInputRegularity.CoefficientInput

/-! Coefficients and boundary inputs for the example. -/

open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {d : ℕ}

public theorem coefficient_elliptic {a : Point d → ℝ} {η S : ℝ}
    (ha : ∀ y, |a y| ≤ S) (hη : |η| * S < 1 / 2) :
    Elliptic (1 / 2) (denseCoefficient a η) := by
  refine ⟨by norm_num, fun y ξ => ?_⟩
  rw [denseCoefficient, isotropic_energy]
  have hp : |η * a y| < 1 / 2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (ha y) (abs_nonneg η)).trans_lt hη
  have hb := abs_lt.mp hp
  have hn : 0 ≤ gradientNormSq ξ :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun α _ => sq_nonneg _
  exact ⟨mul_le_mul_of_nonneg_right (by linarith [hb.1]) hn,
    mul_le_mul_of_nonneg_right (by norm_num; linarith [hb.2]) hn⟩

public theorem isotropic_smooth {a : Point d → ℝ} (ha : TorusSmooth a) :
    SmoothCoefficients (Kink.isotropic a) := by
  refine ⟨fun y z => ?_, fun i j α β => ?_⟩
  · funext i j
    simp [Kink.isotropic, ha.2 y z]
  · by_cases h : i = j
    · have hab : α = β := Subsingleton.elim _ _
      subst β
      simpa [Kink.isotropic, h] using ha.1
    · simpa [Kink.isotropic, h] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : Point d => (0 : ℝ)))

public theorem coefficient_smooth {a : Point d → ℝ} (ha : TorusSmooth a) (η : ℝ) :
    SmoothCoefficients (denseCoefficient a η) := by
  apply isotropic_smooth
  refine ⟨contDiff_const.add (contDiff_const.mul ha.1), fun y z => ?_⟩
  exact congrArg (fun s => 1 + η * s) (ha.2 y z)

public theorem coefficient_adjoint (a : Point d → ℝ) (η : ℝ) :
    adjoint (denseCoefficient a η) = denseCoefficient a η := by
  funext y i j
  ext α β
  have hab : α = β := Subsingleton.elim _ _
  subst β
  by_cases h : i = j
  · subst j
    simp [adjoint, denseCoefficient, Kink.isotropic]
  · simp [adjoint, denseCoefficient, Kink.isotropic, h, Ne.symm h]

public theorem coefficient_affine (a : Point d → ℝ) (η : ℝ) :
    affineFamily (Kink.isotropic (fun _ : Point d => 1)) (Kink.isotropic a) η =
      denseCoefficient a η := by
  funext y i j
  ext α β
  have hab : α = β := Subsingleton.elim _ _
  subst β
  by_cases h : i = j <;> simp [affineFamily, denseCoefficient, Kink.isotropic, h]

private theorem periodic_fderiv {a : Point d → ℝ} (ha : TorusSmooth a)
    (y : Point d) (z : Fin d → ℤ) :
    fderiv ℝ a (y + lattice z) = fderiv ℝ a y := by
  rw [← fderiv_comp_add_right, show (fun x => a (x + lattice z)) = a from
    funext (fun x => ha.2 x z)]

public theorem dirichlet_input_smooth {a : Point d → ℝ} (ha : TorusSmooth a) (u : Point d) :
    SmoothDatum (denseDirichlet a u) := by
  constructor
  · apply (contDiff_piLp 2).2
    intro i
    exact (((ha.1.fderiv_right (by simp)).comp contDiff_snd).clm_apply contDiff_const).neg
  · intro x y z
    simp only [denseDirichlet, periodic_fderiv ha y z]

public theorem neumann_input_smooth {a : Point d → ℝ} (ha : TorusSmooth a) (u : Point d) :
    SmoothDatum (denseNeumann a u) := by
  constructor
  · apply (contDiff_piLp 2).2
    intro i
    exact (contDiff_const.mul
      (((ha.1.fderiv_right (by simp)).comp contDiff_snd).clm_apply contDiff_const)).neg
  · intro x y z
    simp only [denseNeumann, periodic_fderiv ha y z]

end BoundaryLayers.DenseKinks
