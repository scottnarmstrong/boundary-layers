/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Dio.BoundaryCoverAndCutoffs.RateCover
import BoundaryLayers.Proofs.Dio.InverseMomentAndSampling.Main
import BoundaryLayers.Proofs.Dio.MomentsOfTheCover.SizeEstimates
import BoundaryLayers.Proofs.Dio.ScaleAndFiniteBallGeometry.Main
import BoundaryLayers.Proofs.Dio.SurfaceTails.Main
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main

namespace BoundaryLayers

variable {d : ℕ}

/-- The boundary cover and size tail of PROOF §6.4, using SZ16 L2722–2737. -/
public theorem DioBoundaryCover.proof : DioBoundaryCover.Stmt (d := d) :=
  DioBoundaryCover.of_inputs DioScaleFacts.proof DioBallSelect.proof DioGoodSample.proof
    DioSurfaceBallLower.proof DioBoundaryTail.proof DomainSurfaceBall.proof

/-- The partition of unity with scale-dependent derivative bounds from AKMP L686–752. -/
public theorem DioPartition.proof : DioPartition.Stmt (d := d) :=
  DioPartition.of_inputs DioBallOverlap.proof

/-- The rate cover of PROOF §6.4, using ball size estimates in place of SZ16 L2914–2965. -/
public theorem DioRateCover.proof : DioRateCover.Stmt (d := d) :=
  DioRateCover.of_inputs DioScaleFacts.proof DioBallSelect.proof DioBallOverlap.proof
    DioGoodSample.proof DioSurfaceBallLower.proof DioBoundaryTail.proof DomainSurfaceBall.proof
    DioCollarVolume.proof DioSquaredWeight.proof

end BoundaryLayers
