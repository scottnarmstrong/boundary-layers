/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Dio.TangentGraphQuadrature.GraphReplacement
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.SurfaceArea

namespace BoundaryLayers

/-- Tangent-plane quadrature with the slow weight evaluated on the inward graph.
AKMP L1489–1516 and L1664–1675. -/
public theorem DioGraphIntegralError.proof {d : ℕ} : DioGraphIntegralError.Stmt (d := d) :=
  DioGraphIntegralError.of_inputs GraphSurfaceArea.proof

end BoundaryLayers
