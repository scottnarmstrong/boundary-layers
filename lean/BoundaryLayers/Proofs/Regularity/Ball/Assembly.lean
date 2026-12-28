/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Ball.Ordinary
public import BoundaryLayers.Proofs.Regularity.Ball.Polar

/-! The two boundary solves. -/

namespace BoundaryLayers

open Ball

public theorem RegBallPole.of_inputs (h : RegPoleValue.Stmt) : RegBallPole.Stmt := by
  intro D m ell M _ hell _
  obtain ⟨q, hq⟩ := ordinary_bounds (d := D + 1) (m := m) ell M hell
  obtain ⟨b, p, hb, hp⟩ := polar_bounds (D := D) (m := m) h ell M hell
  refine ⟨b, p, q, hb, ?_⟩
  intro L e R hL he hR
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro x _
    exact congrArg (ballFlux L R) (unitNormal_idem x).symm
  · intro k hk hkR
    exact (hp L R k (e k) hR hk.1 hkR (he k) hL).1
  · intro k hk hkR y hy
    exact ((hp L R k (e k) hR hk.1 hkR (he k) hL).2.2 y hy).1
  · intro a
    exact (hq L R a hR hL).1
  · intro x _
    exact congrArg (ballGradient L R) (unitNormal_idem x).symm
  · intro k hk hkR
    exact (hp L R k (e k) hR hk.1 hkR (he k) hL).2.1
  · intro k hk hkR y hy
    exact ((hp L R k (e k) hR hk.1 hkR (he k) hL).2.2 y hy).2
  · intro a
    exact (hq L R a hR hL).2

end BoundaryLayers
