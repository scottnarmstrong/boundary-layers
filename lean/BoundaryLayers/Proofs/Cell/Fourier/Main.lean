/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Cell.Fourier.Fourier
import BoundaryLayers.Proofs.Cell.PeriodicParts.Main

/-! Unit-cell Fourier calculus for the expansion and differentiation in AKMP L421–468. -/

namespace BoundaryLayers

public theorem TorusFourierDerivative.proof : TorusFourierDerivative.Stmt :=
  TorusFourierDerivative.of_inputs TorusAverageDeriv.proof TorusCharacterCalc.proof

public theorem TorusParseval.proof : TorusParseval.Stmt :=
  TorusParseval.haar

public theorem TorusFourierDecay.proof : TorusFourierDecay.Stmt :=
  TorusFourierDecay.of_inputs TorusAverageDeriv.proof TorusCharacterCalc.proof

public theorem TorusFourierInversion.proof : TorusFourierInversion.Stmt :=
  TorusFourierInversion.of_inputs TorusAverageDeriv.proof TorusCharacterCalc.proof

end BoundaryLayers
