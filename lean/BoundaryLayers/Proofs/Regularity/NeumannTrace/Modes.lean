/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.ConeTerms
import all BoundaryLayers.Proofs.Cell.Poisson.Poisson
import BoundaryLayers.Proofs.Regularity.RationalLimit.Geometry
import BoundaryLayers.Proofs.Regularity.SlowSolution.Modes
import BoundaryLayers.Proofs.Regularity.BallSlope.NeumannTools

/-! Normalization and tangential frequencies of the trace modes. -/

open MeasureTheory

noncomputable section

namespace BoundaryLayers.NeumannTrace

variable {d m : ℕ}

public theorem traceMode_zero (H : Tensor d m) (k : PhaseMode d)
    (J : Point d → Vec (Fin d × Fin m)) (ω : Point d) :
    traceMode H k J ω 0 = 0 := by
  have h : slowFreq 0 ω = 0 := by simp [slowFreq]
  have hz : phaseContract (0 : Point d) (phaseSlice J (0 : PhaseMode d)) = 0 := by
    apply PiLp.ext
    intro a
    simp [phaseContract]
  simp [traceMode, fluxMode, h, hz]

public theorem slice_zero {f : Field d m} (hf : Integrable f (torus d)) (hmean : average f = 0) :
    phaseSlice f 0 = 0 := by
  apply PiLp.ext
  intro a
  let E := Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) a)
  change cellCoeff (fun y => E (f y)) 0 = 0
  rw [coeff_zero]
  change (∫ y, E (f y) ∂torus d) = 0
  rw [E.integral_comp_comm hf]
  change E (average f) = 0
  rw [hmean, map_zero]

public theorem projection_zero_iff {k j : PhaseMode d} (hk : PrimitiveVector k) :
    project (direction k) (phaseFreq j) = 0 ↔ ∃ c : ℤ, j = c • k := by
  constructor
  · intro h
    have hz : project (direction k) (lattice j) = 0 := by
      rw [RationalLimit.project_phaseFreq] at h
      exact (smul_eq_zero.mp h).resolve_left (by positivity)
    apply SlowSolutionProof.parallel_mode hk
    refine ⟨inner ℝ (direction k) (lattice j) * ‖lattice k‖⁻¹, ?_⟩
    simpa only [project, sub_eq_zero, direction, smul_smul] using hz
  · rintro ⟨c, rfl⟩
    rw [BallSlope.slow_frequency c hk.1, Ball.project_smul, Ball.project_smul]
    have hν := Ball.direction_unit hk.1
    simp [project, hν]

end BoundaryLayers.NeumannTrace
