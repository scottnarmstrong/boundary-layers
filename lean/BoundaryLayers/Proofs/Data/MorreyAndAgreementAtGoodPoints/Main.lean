/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Data.MorreyAndAgreementAtGoodPoints.Holder
public import BoundaryLayers.Proofs.Data.MorreyAndAgreementAtGoodPoints.Morrey
import BoundaryLayers.Proofs.Data.MollificationInCharts.Main

namespace BoundaryLayers

/-- The continuous representative at every good point, SZ17 L302–304. -/
public theorem DataHolderFromPairs.proof : DataHolderFromPairs.Stmt :=
  DataHolderFromPairs.of_inputs DataChartMollify.proof

end BoundaryLayers
