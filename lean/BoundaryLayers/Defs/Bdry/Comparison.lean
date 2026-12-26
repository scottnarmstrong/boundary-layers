/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Bdry.Correctors
public import BoundaryLayers.Defs.Dio.Graph

/-! Carriers for the boundary comparison with a tangent half-space. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- PROOF §6.3. The flux of a physical layer plus the rescaled cell flux defect. -/
def flatTotalDefect (A : Coeff d m) (H : Tensor d m) (χ : Corrector d m)
    (ε : ℝ) (k : Fin d) (β : Fin m) (v : Field d m) : FluxField d m :=
  fun x => vec fun (i, α) =>
    (fluxDefect A H χ i k β (ε⁻¹ • x) + flux (oscillating A ε) v i x) α

/-- PROOF §6.3. The graph primitive integrates the tangential flux in the inward coordinate. -/
def graphFluxPrimitive (p n : Point d) (E : Point (d - 1) →ₗᵢ[ℝ] Point d)
    (h : Point (d - 1) → ℝ) (Q : FluxField d m) (a : Fin (d - 1))
    (z : Point (d - 1)) : Value m :=
  ∫ t in (0 : ℝ)..h z, ∑ i, E (basis a) i • fluxRow Q i (p + E z - t • n)

/-- PROOF §§6.1 and 6.3–6.4. The conormal on normal affine inputs, with the specified
normal also used for the flux contraction. -/
def bdryNormalFactor (A : Coeff d m) (U : Corrector d m) (n : Point d)
    (β : Fin m) (x : Point d) : Value m :=
  ∑ k, n k • conormal A n (U k β) x

end BoundaryLayers
