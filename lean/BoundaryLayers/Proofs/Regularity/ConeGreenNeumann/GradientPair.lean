/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.SquarePair

/-! The square depth integral of a modal function. -/

open MeasureTheory Set

noncomputable section

namespace BoundaryLayers.ConeGreenNeumann

variable {U : Type*} [NormedAddCommGroup U]

@[expose] public def squareNorm (u : ℝ → U) : ℝ :=
  ∫ t in Ioi (0 : ℝ), ‖u t‖ ^ 2

end BoundaryLayers.ConeGreenNeumann
