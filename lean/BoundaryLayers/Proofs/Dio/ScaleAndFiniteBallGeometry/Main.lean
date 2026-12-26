/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Dio.ScaleAndFiniteBallGeometry.BallSelection
import BoundaryLayers.Proofs.Dio.CertificateAndArithmeticTail.NormalArithmetic

/-! PROOF §6.4 uses the bound on the certificate from SZ16 L2722–2728. -/

namespace BoundaryLayers

public theorem DioScaleFacts.proof {d : ℕ} : DioScaleFacts.Stmt (d := d) :=
  DioScaleFacts.of_inputs DioKappaFacts.proof

end BoundaryLayers
