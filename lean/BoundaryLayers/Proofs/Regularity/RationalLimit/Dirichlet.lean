/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Tail
import all BoundaryLayers.Proofs.Phase.InputNormsAndTestSolvability.InputSolve

/-! Exact Dirichlet solvability. -/

noncomputable section

namespace BoundaryLayers.RationalLimit

variable {d m : ℕ}

public theorem dirichlet_exists (hd : 2 ≤ d) {ell : ℝ} {A : Coeff d m}
    (hA : SmoothCoefficients A) (he : Elliptic ell A) {n : Point d} (hn : ‖n‖ = 1)
    {g : Field d m} (hg : TorusSmooth g) : ∃ v, DirichletLift A n g v := by
  obtain ⟨M, hM, hbound⟩ := RateCoefficientFinite.proof A 0 hA
  obtain ⟨_, _, hsolve⟩ := LiftForcedSolve.proof d 0 hd m ell M he.1 hM.le
  obtain ⟨v, hv, _⟩ := hsolve A he hA hbound .dirichlet n hn
    (by simp) g 0 hg (by simp) zeroFlux
  exact ⟨v, by simpa [LiftForced, DirichletLift, LiftEquation] using hv.2⟩

end BoundaryLayers.RationalLimit
