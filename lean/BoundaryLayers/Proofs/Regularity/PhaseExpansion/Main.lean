/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Phase
import all BoundaryLayers.Proofs.Regularity.PhaseExpansion.Rational
import all BoundaryLayers.Proofs.Regularity.PhaseExpansion.Irrational

/-! Phase expansions for kernels represented by cone series. -/

namespace BoundaryLayers

public theorem RegPhaseExpansion.proof : RegPhaseExpansion.Stmt := by
  intro D hD
  obtain ⟨o, c, h⟩ := PhaseExpansionProof.phase_rational D hD
  refine ⟨o, c, fun C W _ _ _ e K₀ B K he hK => ?_⟩
  obtain ⟨hs, hr⟩ := h C W he hK
  exact ⟨hs, hr, fun n hn hirr => PhaseExpansionProof.irrational_phase hD he hK hn hirr⟩

end BoundaryLayers
