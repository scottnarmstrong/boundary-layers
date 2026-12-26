/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Cell.GalerkinSpaces.GalerkinSpaces
import BoundaryLayers.Proofs.Cell.FourierNorms.Main

namespace BoundaryLayers

/-- The real nonzero modes are nested and closed under coordinate differentiation.
AKMP L443–452 and SLN L733–735. -/
public theorem TorusGalerkinSpace.proof : TorusGalerkinSpace.Stmt := by
  intro d m N
  refine ⟨cellModes_finiteDimensional d m N, cellModes_closed (N := N),
    fun Q hNQ => Submodule.span_mono ?_⟩
  rintro u ⟨z, β, hz, hN, hu⟩
  exact ⟨z, β, hz, hN.trans (Nat.cast_le.mpr hNQ), hu⟩

/-- The finite-dimensional periodic problem has a solution at every cutoff.
SLN L721–754. -/
public theorem TorusGalerkinExists.proof : TorusGalerkinExists.Stmt :=
  TorusGalerkinExists.of_inputs TorusPoincare.proof

end BoundaryLayers
