/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Cell.Poisson.Poisson
import BoundaryLayers.Proofs.Cell.Fourier.Main
import BoundaryLayers.Proofs.Cell.FourierNorms.Synthesis

namespace BoundaryLayers

/-- The normalized periodic Poisson solve used in SLN L1969–1979. -/
public theorem TorusPoisson.proof : TorusPoisson.Stmt :=
  TorusPoisson.of_inputs TorusFourierDerivative.proof TorusFourierDecay.proof
    TorusFourierInversion.proof TorusFourierSynthesis.proof

/-- A normalized periodic divergence primitive for SZ16 L3769–3778. -/
public theorem TorusMeanZeroDivergence.proof : TorusMeanZeroDivergence.Stmt :=
  TorusMeanZeroDivergence.of_inputs TorusFourierDerivative.proof TorusFourierDecay.proof
    TorusFourierInversion.proof TorusFourierSynthesis.proof

/-- The smooth normalized skew potential of SLN L1956–2002. -/
public theorem TorusSkewPotential.proof : TorusSkewPotential.Stmt :=
  TorusSkewPotential.of_inputs TorusFourierDerivative.proof TorusFourierDecay.proof
    TorusFourierInversion.proof TorusFourierSynthesis.proof

end BoundaryLayers
