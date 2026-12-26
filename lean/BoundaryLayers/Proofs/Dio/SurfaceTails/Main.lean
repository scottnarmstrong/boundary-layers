/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Dio.SurfaceTails.BoundaryTail
import BoundaryLayers.Proofs.Dio.CertificateAndArithmeticTail.NormalArithmetic
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main

namespace BoundaryLayers

variable {d : ℕ}

/-- AKMP L633–637 and SZ16 L2739–2746. -/
public theorem DioSurfaceBallLower.proof : DioSurfaceBallLower.Stmt (d := d) :=
  DioSurfaceBallLower.of_inputs DomainClassCharts.proof GraphSurfaceArea.proof

/-- AKMP L510–527 and SZ16 L2722–2737. -/
public theorem DioBoundaryTail.proof : DioBoundaryTail.Stmt (d := d) :=
  DioBoundaryTail.of_inputs DioKappaFacts.proof DioTailFromCaps.proof DomainSurfaceBall.proof

/-- AKMP L495–512. -/
public theorem DioSphereTail.proof : DioSphereTail.Stmt (d := d) :=
  DioSphereTail.of_inputs DioKappaFacts.proof DioTailFromCaps.proof DomainSurfaceBall.proof
    UnitBallDomain.proof

end BoundaryLayers
