/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Trial
import BoundaryLayers.Proofs.Cell.FourierNorms.Main
import BoundaryLayers.Proofs.Cell.VariationalJets.VariationalJets

/-! Uniform variational derivative bounds for the periodic cell problems of
SZ17 L147–175 and L491–504. See PROOF §2 and §8. -/

namespace BoundaryLayers

public theorem TorusVariationalBounds.proof : TorusVariationalBounds.Stmt :=
  TorusVariationalBounds.of_inputs TorusPoincare.proof

end BoundaryLayers
