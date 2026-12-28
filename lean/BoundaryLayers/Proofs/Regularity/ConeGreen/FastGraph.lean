/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.DirichletFrame

/-! Graph membership of a decaying fast state. -/

open Filter
open scoped Topology

namespace BoundaryLayers.ConeGreen

open Ball BallSlope

public theorem fast_graph_of_decay {d m R : ℕ} {ell M : ℝ}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (hL : PhaseAccretive ell M L) (hell : 0 < ell) {n : Point d} (hn : ‖n‖ = 1)
    {S : Finset (PhaseMode d)} (hS : S ⊆ modeBall d R)
    (hspec : ∀ j ∈ S, project n (phaseFreq j) ≠ 0)
    {v h : ModeArray S (PhaseVec (Fin m))}
    (ht : Tendsto (evolve (ballOps L R S n).generator (v, h)) atTop (𝓝 0)) :
    h = forwardGraph (ballOps L R S n).generator v := by
  obtain ⟨K, hK, hd⟩ := ball_dissipative hL hell hn hS hspec
  have hp := forward_unique hK hd (z := evolve (ballOps L R S n).generator (v, h)) (evolve_deriv _ _) ht
  rwa [evolve_zero] at hp

end BoundaryLayers.ConeGreen
