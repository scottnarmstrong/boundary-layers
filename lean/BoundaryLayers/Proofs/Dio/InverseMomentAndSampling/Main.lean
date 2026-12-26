/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Dio.InverseMomentAndSampling.InverseSampling
import BoundaryLayers.Proofs.Dio.SurfaceTails.Main
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main

namespace BoundaryLayers

variable {d : ℕ}

/-- The global inverse moment from SZ16 L2730–2737 and L2748–2763. -/
public theorem DioInverseMoment.proof : DioInverseMoment.Stmt (d := d) :=
  DioInverseMoment.of_inputs DioBoundaryTail.proof DomainSurfaceBall.proof

/-- Good-point sampling from AKMP L507–525 and L633–637 and SZ16 L2722–2746. -/
public theorem DioGoodSample.proof : DioGoodSample.Stmt (d := d) :=
  DioGoodSample.of_inputs DioBoundaryTail.proof DioSurfaceBallLower.proof

end BoundaryLayers
