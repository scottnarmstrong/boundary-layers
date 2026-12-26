/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Dio.TranslatedPlaneAveraging.PlaneMean
import BoundaryLayers.Proofs.Cell.ProjectedFourier.Main
import BoundaryLayers.Proofs.Dio.CertificateAndArithmeticTail.NormalArithmetic

namespace BoundaryLayers

/-- Translated plane oscillation estimate. AKMP L421–468 and L1552–1586. -/
public theorem DioOscillation.proof : DioOscillation.Stmt :=
  DioOscillation.of_inputs TorusPlaneAveraging.proof (fun d => DioKappaFacts.proof (d := d))

/-- Localized plane averaging on the support ball. AKMP L1552–1590 and PROOF §6.4. -/
public theorem DioPlaneAverage.proof : DioPlaneAverage.Stmt :=
  DioPlaneAverage.of_inputs TorusPlaneAveraging.proof (fun d => DioKappaFacts.proof (d := d))

end BoundaryLayers
