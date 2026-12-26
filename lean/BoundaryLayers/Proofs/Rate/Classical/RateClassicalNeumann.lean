/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.Problems
public import BoundaryLayers.Statements.Found.Solvability
import BoundaryLayers.Proofs.Rate.Classical.RateCoefficientFinite

/-! The compatible smooth conormal problem of SZ16 L3471–3486,
with the compatibility sign of SLN L611–636. -/

open MeasureTheory Set

namespace BoundaryLayers

/-- Specialize the bounded-domain solver with the given force and conormal datum. -/
public theorem RateClassicalNeumann.of_inputs (hsolve : BoundedSmoothSolve.Stmt) :
    RateClassicalNeumann.Stmt := by
  intro d m Ω A ell F g hd hE hA hF hg hcompat
  obtain ⟨M, hM, hbound⟩ := rateScaledCoeffZero Ω hA
  obtain ⟨_, _, solve⟩ := hsolve (m := m) Ω ell M hd hE.1 hM
  obtain ⟨u, hu, heq, hbc, hmean, _, _, _, _, huniq⟩ :=
    solve A .conormal F g hE hA hbound hF hg (fun _ => hcompat.2.2)
  refine ⟨u, ⟨hu, heq, hbc, hmean rfl⟩, ?_⟩
  intro v hv
  exact huniq v hv.1 hv.2.1 hv.2.2.1 (fun _ => hv.2.2.2.2)

end BoundaryLayers
