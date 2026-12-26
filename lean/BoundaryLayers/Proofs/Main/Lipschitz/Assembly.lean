/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Main.Lipschitz.Main
public import BoundaryLayers.Statements.Main.Lipschitz
import BoundaryLayers.Proofs.Trace.GoodLocusDirichletData.Assembly
import BoundaryLayers.Proofs.Trace.GoodLocusNeumannData.Assembly
import BoundaryLayers.Proofs.Trace.Representative.GoodDense

namespace BoundaryLayers

/-- The proof of the Dirichlet endpoint is assembled in Lipschitz.Dirichlet.of_inputs. -/
public theorem Lipschitz.Dirichlet.proof : Lipschitz.Dirichlet.Stmt :=
  Lipschitz.Dirichlet.of_inputs TraceDirichletDataPairs.proof TraceGoodRepresentative.proof

/-- The proof of the Neumann endpoint is assembled in Lipschitz.Neumann.of_inputs. -/
public theorem Lipschitz.Neumann.proof : Lipschitz.Neumann.Stmt :=
  Lipschitz.Neumann.of_inputs TraceNeumannDataPairs.proof TraceGoodRepresentative.proof

end BoundaryLayers
