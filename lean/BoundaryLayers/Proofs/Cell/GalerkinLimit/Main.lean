/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Galerkin
public import BoundaryLayers.Statements.Cell.Solve
import BoundaryLayers.Proofs.Cell.Fourier.Main
import BoundaryLayers.Proofs.Cell.FourierNorms.Main
import BoundaryLayers.Proofs.Cell.GalerkinLimit.PeriodicSolve
import BoundaryLayers.Proofs.Cell.GalerkinSpaces.Main
import BoundaryLayers.Proofs.Cell.VariationalJets.Main

/-! Smooth compactness and the normalized periodic solve for the cell equations
of SLN L839–865 and SZ17 L491–498. -/

namespace BoundaryLayers

public theorem TorusSmoothCompact.proof : TorusSmoothCompact.Stmt :=
  TorusSmoothCompact.of_inputs TorusFourierDecay.proof TorusFourierInversion.proof
    TorusFourierSynthesis.proof

public theorem TorusGalerkinLimit.proof : TorusGalerkinLimit.Stmt :=
  TorusGalerkinLimit.of_inputs TorusGalerkinSpace.proof TorusFourierInversion.proof

public theorem TorusPeriodicSolve.proof : TorusPeriodicSolve.Stmt :=
  TorusPeriodicSolve.of_inputs TorusGalerkinSpace.proof TorusGalerkinExists.proof
    TorusVariationalBounds.proof TorusPoincare.proof TorusSobolev.proof
    TorusFourierDecay.proof TorusFourierInversion.proof TorusFourierSynthesis.proof

end BoundaryLayers
