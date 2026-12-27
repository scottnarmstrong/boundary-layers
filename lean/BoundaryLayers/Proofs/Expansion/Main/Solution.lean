/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.Domain
public import BoundaryLayers.Statements.Main.Expansion

/-! The Dirichlet problem has exactly one smooth solution at each scale. Expansion paper, (I). -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

namespace BoundaryLayers

public theorem Expansion.SolutionExists.of_inputs (hsolve : Expansion.DomainSolve.Stmt) :
    Expansion.SolutionExists.Stmt := by
  intro d m Ω ell A hd hA hAs f g hf hg ε _
  have hB : Elliptic ell (oscillating A ε) := ⟨hA.1, fun y ξ => hA.2 (ε⁻¹ • y) ξ⟩
  have hBs : SmoothCoeffNear (closure Ω.interior) (oscillating A ε) := by
    intro i j α β
    exact ⟨univ, isOpen_univ, subset_univ _,
      ((hAs.2 i j α β).comp (contDiff_const_smul (R := ℝ) ε⁻¹)).contDiffOn⟩
  have hdiag : ∀ h : TwoScale d m, SmoothDatum h →
      SmoothNear (closure Ω.interior) fun x => h (x, ε⁻¹ • x) := fun h hh =>
    ⟨univ, isOpen_univ, subset_univ _,
      (hh.1.comp (contDiff_id.prodMk (contDiff_const_smul (R := ℝ) ε⁻¹))).contDiffOn⟩
  obtain ⟨u, hu, heq, htr, huniq⟩ := hsolve Ω ell (oscillating A ε) hd hB hBs _ _
    (hdiag f hf) (hdiag g hg)
  refine ⟨u, ⟨hu, fun x hx => heq hx, fun p hp => htr hp⟩, fun u' hu' => ?_⟩
  exact huniq u' hu'.smooth (fun x hx => hu'.equation x hx) fun p hp => hu'.trace p hp

end BoundaryLayers
