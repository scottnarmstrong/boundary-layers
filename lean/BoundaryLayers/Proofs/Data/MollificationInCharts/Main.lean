/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Data.MollificationInCharts.Mollify
public import BoundaryLayers.Proofs.Data.MollificationInCharts.ChartMollify
import BoundaryLayers.Proofs.Data.GoodSetsAndExponentReduction.Main
import BoundaryLayers.Proofs.Dio.InverseMomentAndSampling.Main

namespace BoundaryLayers

/-- Mollification on a finite graph cover. PROOF §7.6 and SZ17 L1125–1139, L1156–1183. -/
public theorem DataChartMollify.proof : DataChartMollify.Stmt :=
  DataChartMollify.of_inputs DataMeasurableFromPairs.proof DioInverseMoment.proof

end BoundaryLayers
