/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Data.GoodSetsAndExponentReduction.Measurable
import BoundaryLayers.Proofs.Dio.SurfaceTails.Main

namespace BoundaryLayers

/-- Surface measurability using the full-measure good locus of SZ16 L2722–2737. -/
public theorem DataMeasurableFromPairs.proof : DataMeasurableFromPairs.Stmt :=
  DataMeasurableFromPairs.of_inputs DioBoundaryTail.proof

end BoundaryLayers
