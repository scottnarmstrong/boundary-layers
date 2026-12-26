/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Bdry.Correctors
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The explicit Laplace gradient and the skew potential of the total flux defect. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- PROOF §5.2. The gradient kernel with distributional divergence equal to the
positive Dirac mass. The denominator is the surface area of the unit sphere. -/
def bdryLaplaceGradient (x : Point d) : Point d :=
  (((d : ℝ) * (volume (Metric.ball (0 : Point d) 1)).toReal)⁻¹ *
    ‖x‖ ^ (-(d : ℝ))) • x

/-- PROOF §5.2. The skew potential computed by convolving the zero extension of the
entire flux on the domain with the explicit gradient kernel. -/
def bdrySkewPotential (Ω : Domain d) (B : FluxField d m)
    (l i : Fin d) (x : Point d) : Value m :=
  ∫ y, bdryLaplaceGradient (x - y) l • fluxRow B i y -
    bdryLaplaceGradient (x - y) i • fluxRow B l y ∂bulk Ω

/-- PROOF §§5.1–5.3. The flux defect of a curved-domain corrector column. -/
def bdryFluxDefect (A : Coeff d m) (H : Tensor d m) (U : Corrector d m)
    (ε : ℝ) (k : Fin d) (β : Fin m) : FluxField d m :=
  fun x => actOnGradient (oscillating A ε) (gradVec (U k β)) x - affineFlux H k β x

end BoundaryLayers
