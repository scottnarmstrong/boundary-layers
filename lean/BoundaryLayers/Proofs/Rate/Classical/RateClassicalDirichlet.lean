/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.Problems
public import BoundaryLayers.Statements.Found.Solvability
import BoundaryLayers.Proofs.Rate.Classical.RateCoefficientFinite
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! The smooth Dirichlet problem of AKMP L163–196 and SZ16 L200–204,
using the bounded-domain solver corresponding to SLN L540–569. -/

open Function Set Filter
open scoped ContDiff Topology

namespace BoundaryLayers

private theorem extendDatum {d m : ℕ} (Ω : Domain d) {g : Field d m}
    (hg : SmoothNear (boundary Ω) g) :
    ∃ G : Field d m, ContDiff ℝ ∞ G ∧ EqOn G g (boundary Ω) := by
  obtain ⟨U, hU, hsub, hs⟩ := hg
  have hclosure : IsCompact (closure Ω.interior) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure Ω.bounded.closure
  have hK : IsCompact (boundary Ω) :=
    hclosure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨V, hV, hKV, hVU, _⟩ := exists_open_between_and_isCompact_closure hK hU hsub
  obtain ⟨χ, hχ, _, hsupport, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
      hV (s := V) (t := boundary Ω) isClosed_frontier hKV
  refine ⟨fun x => χ x • g x, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.smul (hs.contDiffAt (hU.mem_nhds hx))
    · have hxV : x ∈ (closure V)ᶜ := fun h => hx (hVU h)
      apply (contDiffAt_const (c := (0 : Value m))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxV] with y hy
      have hyχ : χ y = 0 := by
        apply notMem_support.mp
        rw [hsupport]
        exact fun h => hy (subset_closure h)
      simp [hyχ]
  · intro x hx
    simp [(hone x).mp hx]

/-- Solve with an extension of the boundary datum and transport uniqueness by the trace. -/
public theorem RateClassicalDirichlet.of_inputs (hsolve : BoundedSmoothSolve.Stmt) :
    RateClassicalDirichlet.Stmt := by
  intro d m Ω A ell g hd hE hA hg
  obtain ⟨G, hG, htrace⟩ := extendDatum Ω hg
  obtain ⟨M, hM, hbound⟩ := rateScaledCoeffZero Ω hA
  obtain ⟨_, _, solve⟩ := hsolve (m := m) Ω ell M hd hE.1 hM
  have hzero : SmoothNear (closure Ω.interior) (0 : Field d m) :=
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  have hGnear : SmoothNear (closure Ω.interior) G :=
    ⟨univ, isOpen_univ, subset_univ _, hG.contDiffOn⟩
  obtain ⟨u, hu, heq, hbc, _, _, _, _, _, huniq⟩ :=
    solve A .dirichlet 0 G hE hA hbound hzero hGnear (by intro h; cases h)
  have hbc' : EqOn u G (boundary Ω) := hbc
  refine ⟨u, ⟨hu, heq, hbc'.trans htrace⟩, ?_⟩
  intro v hv
  exact huniq v hv.1 hv.2.1 (hv.2.2.trans htrace.symm) (by intro h; cases h)

end BoundaryLayers
