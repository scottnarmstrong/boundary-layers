/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Phase.Layer

/-! Uniform integrated gradients and bounded potentials. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace BoundaryLayers

/-- NOTE §5. Integrated moving gradient, with a fixed input loss depending only on d.
The coefficient order depends on d,s; constants also on m,ell,M.
Used by PhaseLayerEstimates. -/
def PhaseGradientL1.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ loss : ℕ, ∀ s : ℤ, ∃ r : ℕ,
    ∀ (m : ℕ) (ell M : ℝ), 0 < m → 0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ (A : Coeff d m), SmoothCoefficients A → Elliptic ell A → CoefficientBound r M A →
    ∀ (n : Point d) (g : PhaseInput d m) (v : LiftFunction d m),
      Diophantine n → PhaseSolves A n g v →
      LpBound 1 (volume.restrict (Ioi (0 : ℝ)))
        (fun t => phaseNorm s (phaseE n v t)) (C * phaseInputNorm (s + loss) g)

/-- NOTE §5. Integrating the inward derivative in fixed phase coordinates bounds the
potential, including its constant mode. Used by PhaseLayerEstimates. -/
def PhaseBoundedPotential.Stmt : Prop :=
  ∀ {d m : ℕ} (n : Point d) (v : LiftFunction d m) (s : ℤ),
    ‖n‖ = 1 → LiftClass n v →
    Integrable (fun t => phaseNorm s (phaseE n v t)) (volume.restrict (Ioi (0 : ℝ))) →
    ∀ t ≥ 0, phaseNorm s (phaseU n v t) ≤ phaseNorm s (phaseU n v 0) +
      (∫ z in Ioi (0 : ℝ), phaseNorm s (phaseE n v z))

/-- NOTE §§3–5. All the phase norms needed for reciprocity, with a single fixed
input loss depending only on d. The coefficient order depends on d,s; the constant
also on m,ell,M. Used by PhaseDirichletPair and PhaseNeumannPair. -/
def PhaseLayerEstimates.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ loss : ℕ, ∀ s : ℤ, ∃ r : ℕ,
    ∀ (m : ℕ) (ell M : ℝ), 0 < m → 0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ (A : Coeff d m), SmoothCoefficients A → Elliptic ell A → CoefficientBound r M A →
    ∀ (n : Point d) (g : PhaseInput d m) (v : LiftFunction d m),
      Diophantine n → PhaseSolves A n g v →
      PhaseLayerBound s n v (C * phaseInputNorm (s + loss) g) ∧
      phaseNorm s (phaseNormalizedFlux A n v) ≤ C * phaseInputNorm (s + loss) g

end BoundaryLayers
