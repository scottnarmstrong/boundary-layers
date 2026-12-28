/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.Setup
import BoundaryLayers.Proofs.Regularity.Ball.Layer
import BoundaryLayers.Proofs.Cell.Poisson.Main
import all BoundaryLayers.Proofs.Regularity.CellAnalytic.Main
import all BoundaryLayers.Proofs.Cell.Poisson.Poisson
import all BoundaryLayers.Proofs.Cell.Fourier.Fourier

/-! The scalar Dirichlet input and differentiated test. -/

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {d : ℕ}

/-- The microscopic Dirichlet datum, with its constant slow argument removed. -/
@[expose] public def dirichletProfile (a : Point d → ℝ) (u : Point d) : Field d 1 :=
  fun y => denseDirichlet a u (0, y)

public theorem dirichletProfile_smooth {a : Point d → ℝ} (ha : TorusSmooth a) (u : Point d) :
    TorusSmooth (dirichletProfile a u) := by
  have h := dirichlet_input_smooth ha u
  exact ⟨h.1.comp (contDiff_const.prodMk contDiff_id), h.2 0⟩

public theorem dirichletProfile_slice {a : Point d → ℝ} (ha : TorusSmooth a)
    (u : Point d) (j : PhaseMode d) :
    phaseSlice (dirichletProfile a u) j 0 = -Complex.I * (inner ℝ (phaseFreq j) u : ℂ) *
      cellCoeff (fun y => (a y : ℂ)) j := by
  have hA : TorusSmooth (fun y => (a y : ℂ)) :=
    ⟨Complex.ofRealCLM.contDiff.comp ha.1, fun y z => congrArg Complex.ofReal (ha.2 y z)⟩
  have h := TorusFourierDerivative.proof d _ hA u j
  have hder (y : Point d) : fderiv ℝ (fun z => (a z : ℂ)) y u = (fderiv ℝ a y u : ℂ) := by
    change fderiv ℝ (Complex.ofRealCLM ∘ a) y u = _
    rw [fderiv_comp y Complex.ofRealCLM.differentiableAt (ha.1.differentiable (by simp) y),
      Complex.ofRealCLM.fderiv, ContinuousLinearMap.comp_apply]
    rfl
  simp_rw [hder] at h
  change cellCoeff (fun y => ((-fderiv ℝ a y u : ℝ) : ℂ)) j = _
  have hneg : ∀ v : Point d → ℂ, cellCoeff (fun y => -v y) j = -cellCoeff v j := by
    intro v
    simp only [cellCoeff, average, mul_neg, integral_neg]
  rw [show (fun y => ((-fderiv ℝ a y u : ℝ) : ℂ)) = fun y => -(fderiv ℝ a y u : ℂ) by
    funext y
    exact Complex.ofReal_neg _, hneg, h]
  simp only [cellSymbol, phaseFreq, real_inner_smul_left, Complex.ofReal_mul]
  ring

/-- The derivative of the phase test is the normalized periodic Poisson solve. -/
public theorem dirichlet_test_variation_exists {a : Point d → ℝ} (ha : TorusSmooth a)
    (ν : Point d) :
    ∃ p : Field d 1, TorusSmooth p ∧ phaseSlice p 0 = 0 ∧ ∀ j : PhaseMode d, j ≠ 0 →
      phaseSlice p j 0 = -Complex.I * ((inner ℝ ν (phaseFreq j) / ‖phaseFreq j‖ ^ 2 : ℝ) : ℂ) *
        cellCoeff (fun y => (a y : ℂ)) j := by
  let f : Field d 1 := fun y => -dirichletProfile a ν y
  have hfs : TorusSmooth f := by
    have h := dirichletProfile_smooth ha ν
    exact ⟨h.1.neg, fun y z => congrArg Neg.neg (h.2 y z)⟩
  have hfint : Integrable f (torus d) := ((TorusSmoothData.proof d f hfs).1 []).2
  have hslice (j : PhaseMode d) : phaseSlice f j 0 =
      Complex.I * (inner ℝ (phaseFreq j) ν : ℂ) * cellCoeff (fun y => (a y : ℂ)) j := by
    have h := CellAnalytic.slice_smul (-1) (dirichletProfile a ν) j
    simp only [neg_one_smul] at h
    change phaseSlice f j = _ at h
    rw [h]
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_one,
      dirichletProfile_slice ha, neg_mul, one_mul, neg_neg]
  have hfmean : average f = 0 := by
    apply PiLp.ext
    intro α
    have : α = 0 := Subsingleton.elim _ _
    subst α
    have h := hslice 0
    rw [CellAnalytic.slice_mean hfint, Ball.phaseFreq_zero] at h
    simpa using h
  obtain ⟨C, _, hsolve⟩ := TorusPoisson.proof d 1
  obtain ⟨p, hp, hP, _, _⟩ := hsolve f ⟨hfs, hfint, hfmean⟩
  refine ⟨p, hp.1, ?_, ?_⟩
  · apply PiLp.ext
    intro α
    rw [CellAnalytic.slice_mean hp.2.1, hp.2.2]
    simp
  · intro j hj
    rw [CellAnalytic.poisson_mode hp.1 hP j hj, hslice, real_inner_comm (phaseFreq j) ν]
    have hfreq : laplaceFrequency j = ‖phaseFreq j‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      rfl
    rw [hfreq]
    simp only [div_eq_mul_inv, inv_neg]
    push_cast
    ring

end BoundaryLayers.DenseKinks
