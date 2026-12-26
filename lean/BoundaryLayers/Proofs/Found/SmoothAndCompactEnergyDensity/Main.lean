/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Found.SmoothAndCompactEnergyDensity.Density
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import BoundaryLayers.Proofs.Found.InwardCollarAndStripGeometry.Cutoff
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

open MeasureTheory

namespace BoundaryLayers

/-- Local weak gradients and Dirichlet zero extension. See SZ16 L1359–1364. -/
public theorem SmoothLocalEnergy.proof : SmoothLocalEnergy.Stmt :=
  SmoothLocalEnergy.of_inputs DomainDivergence.proof

/-- Membership in the gradient completion. See SLN L272–287 and L2312–2325. -/
public theorem SmoothEnergyMembership.proof : SmoothEnergyMembership.Stmt :=
  SmoothEnergyMembership.of_inputs CollarCutoff.proof

/-- The component and stacked weak-gradient tests use the same signed identity.
See SLN L272–301 and the Neumann formulation in SZ16 L110–126. -/
public theorem MainWeakGradientBridge.proof : MainWeakGradientBridge.Stmt := by
  intro d m Ω u W
  constructor
  · rintro ⟨hu, hW, htest⟩
    refine ⟨hu, fun i => MemLp.of_eval_piLp fun α => hW.eval_piLp (i, α), ?_⟩
    intro i φ hs hc hsub
    exact htest i φ ⟨hs, hc, fun _ => hsub⟩
  · rintro ⟨hu, hW, htest⟩
    refine ⟨hu, MemLp.of_eval_piLp fun i => (hW i.1).eval_piLp i.2, ?_⟩
    intro i φ hφ
    exact htest i φ hφ.1 hφ.2.1 (hφ.2.2 rfl)

/-- Compact tests with the optional mean constraint. See SLN L272–301. -/
public theorem CompactTestDensity.proof : CompactTestDensity.Stmt :=
  compactTestDensity

end BoundaryLayers
