/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Cell.FourierNorms.Synthesis
import BoundaryLayers.Proofs.Cell.FourierNorms.FourierNorms
import BoundaryLayers.Proofs.Cell.Fourier.Main

/-! Periodic Fourier synthesis and norm estimates from AKMP L421–468,
SZ17 L753–766, and SLN L744–773. -/

namespace BoundaryLayers

public theorem TorusSobolev.proof : TorusSobolev.Stmt :=
  TorusSobolev.of_inputs TorusFourierDerivative.proof TorusParseval.proof
    TorusFourierInversion.proof

public theorem TorusPoincare.proof : TorusPoincare.Stmt :=
  TorusPoincare.of_inputs TorusParseval.proof TorusFourierDerivative.proof

end BoundaryLayers
