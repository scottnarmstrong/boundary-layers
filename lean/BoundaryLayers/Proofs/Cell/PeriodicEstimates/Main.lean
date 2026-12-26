/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Solve
import BoundaryLayers.Proofs.Cell.PeriodicEstimates.PeriodicEstimates
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.PeriodicParts.Main
import BoundaryLayers.Proofs.Cell.Fourier.Main
import BoundaryLayers.Proofs.Cell.FourierNorms.Main
import BoundaryLayers.Proofs.Cell.VariationalJets.Main

/-! Energy, uniqueness and smooth bounds for normalized periodic solutions.
See SZ16 L121–126, SLN L839–855, and SZ17 L491–498. -/

namespace BoundaryLayers

public theorem TorusPeriodicEnergy.proof : TorusPeriodicEnergy.Stmt :=
  TorusPeriodicEnergy.of_inputs TorusSmoothData.proof TorusInnerIBP.proof TorusPoincare.proof

public theorem TorusPeriodicUnique.proof : TorusPeriodicUnique.Stmt :=
  TorusPeriodicUnique.of_inputs TorusSmoothData.proof TorusInnerIBP.proof TorusPoincare.proof
    TorusFourierInversion.proof

public theorem TorusPeriodicBounds.proof : TorusPeriodicBounds.Stmt :=
  TorusPeriodicBounds.of_inputs TorusSmoothData.proof TorusAverageDeriv.proof TorusInnerIBP.proof
    TorusPoincare.proof TorusSobolev.proof TorusVariationalBounds.proof

end BoundaryLayers
