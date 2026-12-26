/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Cell.ProjectedFourier.ProjectedFourier
import BoundaryLayers.Proofs.Cell.Fourier.Main

namespace BoundaryLayers

/-- Projected plane averaging for smooth periodic data and a compactly supported test.
AKMP L421–468. -/
public theorem TorusPlaneAveraging.proof : TorusPlaneAveraging.Stmt :=
  TorusPlaneAveraging.of_inputs TorusFourierDecay.proof TorusFourierInversion.proof

/-- Two additional phase derivatives control the projected small divisor.
SZ16 L1029–1036. -/
public theorem TorusTangentialControl.proof : TorusTangentialControl.Stmt :=
  TorusTangentialControl.of_inputs TorusFourierDerivative.proof TorusParseval.proof

/-- The projected phase gradient bounds the negative-order norm.
SZ16 L789–812, L1029–1035 and PROOF §7.3. -/
public theorem TorusTangentialNegativeBound.proof : TorusTangentialNegativeBound.Stmt :=
  TorusTangentialNegativeBound.of_inputs TorusFourierDerivative.proof TorusParseval.proof

end BoundaryLayers
