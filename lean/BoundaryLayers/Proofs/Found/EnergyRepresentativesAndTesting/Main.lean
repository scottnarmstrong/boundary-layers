/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Found.EnergyRepresentativesAndTesting.EnergyReconstruction
import BoundaryLayers.Proofs.Found.ConvexPoincareAndHardy.PoincareHardy
import BoundaryLayers.Proofs.Found.SmoothAndCompactEnergyDensity.Main

namespace BoundaryLayers

/-- Reconstruct a local potential in the energy completion. See SLN L558–565 and L629–637. -/
public theorem EnergyReconstruct.proof : EnergyReconstruct.Stmt :=
  EnergyReconstruct.of_inputs ConvexMeanPoincare.proof CapZeroPoincare.proof SmoothLocalEnergy.proof

/-- Extend the volume-load identity to energy representatives. See SLN L581–591. -/
public theorem EnergyTestVolume.proof : EnergyTestVolume.Stmt :=
  EnergyTestVolume.of_inputs ConvexMeanPoincare.proof CapZeroPoincare.proof SmoothLocalEnergy.proof

end BoundaryLayers
