/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Data.ProjectedNormalComparison.NormalTrace
public import BoundaryLayers.Statements.Data.Comparison
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import BoundaryLayers.Proofs.Cell.CellColumns.Main
import BoundaryLayers.Proofs.Cell.FirstFlux.Main
import BoundaryLayers.Proofs.Data.AmbientComparisonEquationAndForcingBounds.Difference
import BoundaryLayers.Proofs.Data.WeightedConormalExtensionAndTrace.ConormalExtension
import BoundaryLayers.Proofs.Data.WeightedConormalExtensionAndTrace.Main
import BoundaryLayers.Proofs.Lift.ForcedProfiles.Assembly
import BoundaryLayers.Proofs.Lift.NeumannPhysicalGradient.Assembly
import BoundaryLayers.Proofs.Lift.PhysicalDuality.Assembly
import BoundaryLayers.Proofs.Lift.PowerWeight.Assembly
import BoundaryLayers.Proofs.Lift.TailDecay.Main

namespace BoundaryLayers

/-- The proof of `DataLayerTrace` is assembled from the background theorems in
`DataLayerTrace.of_inputs`. -/
public theorem DataLayerTrace.proof : DataLayerTrace.Stmt :=
  DataLayerTrace.of_inputs DataDifferenceEquation.proof DataDifferenceBounds.proof
    DataConormalExtension.proof DataForcedTrace.proof CellAdjointCoefficients.proof
    CellCorrectorBounds.proof CellFluxDefectBounds.proof CellFluxPotential.proof
    LiftHomogeneousEnergy.proof LiftDirichletGradient.proof LiftNeumannGradient.proof
    LiftDecay.proof LiftPowerEstimate.proof

end BoundaryLayers
