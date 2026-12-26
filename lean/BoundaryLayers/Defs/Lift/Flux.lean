/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Layers

/-! Smooth fluxes on the half-cylinder and the power weight in the depth. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ContDiff ENNReal

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- Smooth phase-periodic data with unweighted energy of every derivative. PROOF §§7.1–7.5. -/
def LiftFluxData (G : Fin d → LiftFunction d m) : Prop :=
  ∀ i, SmoothNear (cylinder d) (G i) ∧
    (∀ t ≥ 0, Periodic (fun θ => G i (θ, t))) ∧
    ∀ r, MemLp (iteratedFDeriv ℝ r (G i)) 2 (cylinderMeasure d)

/-- Euclidean stacking of the ambient spatial and system slots. PROOF §§7.1–7.5. -/
def liftStack (G : Fin d → LiftFunction d m) (z : Point d × ℝ) : Vec (Fin d × Fin m) :=
  vec fun i => G i.1 z i.2

/-- Power weight with respect to the shared cylinder measure. PROOF §§7.4–7.5. -/
def liftPowerMeasure (d : ℕ) (β : ℝ) : Measure (Point d × ℝ) :=
  (cylinderMeasure d).withDensity (fun z => ENNReal.ofReal (z.2 ^ β))

end BoundaryLayers
