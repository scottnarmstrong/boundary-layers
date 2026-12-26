/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Main.Sharp.Main
public import BoundaryLayers.Statements.Main.Lipschitz
import BoundaryLayers.Proofs.Kink.CoefficientAndInputRegularity.CoefficientInput
import BoundaryLayers.Proofs.Kink.GoodNormalDatumBounds.Assembly
import BoundaryLayers.Proofs.Kink.LaminateCellColumns.Assembly
import BoundaryLayers.Proofs.Kink.NoDifferentiableRepresentative.Sphere
import BoundaryLayers.Proofs.Kink.PeriodicPrimitive.Assembly

namespace BoundaryLayers

/-- The proof of the sharpness example is assembled in Lipschitz.Sharp.of_inputs. -/
public theorem Lipschitz.Sharp.proof : Lipschitz.Sharp.Stmt :=
  Lipschitz.Sharp.of_inputs KinkCoefficient.proof KinkPrimitive.proof KinkCells.proof
    KinkInputSmooth.proof KinkBallNormal.proof KinkDirichletDataBounds.proof
    KinkNeumannDataBounds.proof KinkSphereNoDerivative.proof

end BoundaryLayers
