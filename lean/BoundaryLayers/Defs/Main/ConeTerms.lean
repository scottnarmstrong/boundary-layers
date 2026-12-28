/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Cones
public import BoundaryLayers.Defs.Regularity.Tail
public import BoundaryLayers.Defs.Trace.Faces

/-! The terms of the cone formula: the form in Green's identity for two layers, and the energies of the single modes. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- The form in Green's identity for two layers with different normals, in the direction `ω` of the difference of the
normals. The function `v` is a layer with normal `ν` for the coefficient `A`, and `v'` is one for the adjoint
coefficient. Here `(ν, 1)` is the direction of the depth at a fixed point of the coefficient. This is a linear function
of `ω`. -/
def layerGreen (A : Coeff d m) (ν ω : Point d) (v v' : LiftFunction d m) : ℝ :=
  -∫ t in Ioi (0 : ℝ), average fun θ =>
    inner ℝ (fderiv ℝ v' (θ, t) (ν, 1)) (∑ i, ω i • liftFlux A ν v i (θ, t)) +
    inner ℝ (∑ i, ω i • liftFlux (adjoint A) ν v' i (θ, t)) (fderiv ℝ v (θ, t) (ν, 1))

/-- The energy in the mode `c k` of the solution of the homogenized equation with the boundary values `φ`, tested with
the boundary values `ψ`: the length of the frequency times `ψ_c† Λ_c φ_c`, where `Λ_c` is the Dirichlet-to-Neumann
matrix for this mode. -/
def valueTerm (H : Tensor d m) (k : Fin d → ℤ) (φ ψ : Field d m) (ω : Point d) (c : ℤ) : ℂ :=
  ‖phaseFreq (c • k)‖ * inner ℂ (phaseSlice ψ (c • k))
    (symbol (tensorMap H) (direction k) (slowFreq c ω) (phaseSlice φ (c • k)))

/-- The flux `q_c = i ξ_c · J_c` in the mode `c k`, divided by the length of the frequency, for the current `J`. Here
`ξ_c` is the unit frequency `slowFreq c ω`, so this is a linear function of `ω` for each `c`. -/
def fluxMode (k : Fin d → ℤ) (J : Point d → Vec (Fin d × Fin m)) (ω : Point d) (c : ℤ) : PhaseVec (Fin m) :=
  Complex.I • phaseContract (slowFreq c ω) (phaseSlice J (c • k))

/-- The boundary value `Λ_c⁻¹ q_c` in the mode `c k` of the solution of the homogenized equation whose flux through the
boundary is the divergence of the current `J`. -/
def traceMode (H : Tensor d m) (k : Fin d → ℤ) (J : Point d → Vec (Fin d × Fin m)) (ω : Point d) (c : ℤ) :
    PhaseVec (Fin m) :=
  ContinuousLinearMap.inverse (symbol (tensorMap H) (direction k) (slowFreq c ω)) (fluxMode k J ω c)

/-- The energy in the mode `c k` of this solution, tested with the current `J'`. -/
def fluxTerm (H : Tensor d m) (k : Fin d → ℤ) (J J' : Point d → Vec (Fin d × Fin m)) (ω : Point d) (c : ℤ) : ℂ :=
  ‖phaseFreq (c • k)‖ * inner ℂ (fluxMode k J' ω c) (traceMode H k J ω c)

end BoundaryLayers
