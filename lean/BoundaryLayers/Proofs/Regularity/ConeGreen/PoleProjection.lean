/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.FastGraph

/-! Identification of the projected decaying state at the pole. -/

open Filter ContinuousLinearMap
open scoped Topology

namespace BoundaryLayers.ConeGreen

open Ball BallSlope

variable {d m R : ℕ} {ell M : ℝ} (n : Point d)
  (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))

local notation "F" => activeModes R n
local notation "J" => nonzeroModes d R
local notation "U" => ModeArray J (PhaseVec (Fin m))
local notation "V" => ModeArray F (PhaseVec (Fin m))
local notation "ι" => (includeArray F J : V →L[ℂ] U)
local notation "π" => ContinuousLinearMap.adjoint ι

public theorem pole_projection (x : PhaseSeq d (PhaseVec (Fin m)))
    (hL : PhaseAccretive ell M L) (hell : 0 < ell) (hn : ‖n‖ = 1) {v h : U}
    (hdec : Tendsto (evolve (ballOps L R J n).generator (v, h)) atTop (𝓝 0))
    {X : V →L[ℂ] V}
    (hproj : ∀ t, let z := evolve (ballOps L R J n).generator (v, h) t
      (π z.1, π z.2) = evolve (ballOps L R F n).generator
        (arrayRestrict F _ x, X (arrayRestrict F _ x)) t ∧ z.2 = ι (π z.2)) :
    ∀ t, let z := evolve (ballOps L R J n).generator (v, h) t
      (π z.1, π z.2) = ballState L R n x t ∧ z.2 = ι (π z.2) := by
  let f := arrayRestrict F (PhaseVec (Fin m)) x
  let Z := evolve (ballOps L R F n).generator (f, X f)
  have hP : Continuous (fun z : U × U => (π z.1, π z.2)) :=
    ((π).continuous.comp continuous_fst).prodMk ((π).continuous.comp continuous_snd)
  have hlim : Tendsto Z atTop (𝓝 0) := by
    have h := ((hP.tendsto (0 : U × U)).comp hdec).congr (fun t => (hproj t).1)
    simpa only [Prod.fst_zero, Prod.snd_zero, map_zero, Prod.mk_zero_zero] using h
  have hgraph := fast_graph_of_decay L hL hell hn
    (fun _ hj => (Finset.mem_filter.mp hj).1) (fun j hj => (Finset.mem_filter.mp hj).2) hlim
  intro t
  refine ⟨(hproj t).1.trans ?_, (hproj t).2⟩
  change evolve (ballOps L R F n).generator (f, X f) t = _
  rw [hgraph]
  rfl

end BoundaryLayers.ConeGreen
