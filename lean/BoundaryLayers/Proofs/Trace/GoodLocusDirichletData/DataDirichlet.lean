/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Trace.Data
import BoundaryLayers.Proofs.Data.FormulaBoundsAndExistence.InputSizes

/-! NOTE §2, SZ17 L279–285 and L665–693, AKMP L1598–1607.
The uniform phase kernel estimate replaces the Diophantine loss in SZ17.
 -/

open MeasureTheory Set
open scoped BigOperators ENNReal Matrix

noncomputable section

namespace BoundaryLayers

open DataFormula

public theorem TraceDirichletDataPairs.of_inputs (hK : TraceDirichletKernel.Stmt)
    (hP : TracePhasePair.Stmt) : TraceDirichletDataPairs.Stmt := by
  intro d hd
  obtain ⟨k, hk⟩ := hK d hd
  refine ⟨k, ?_⟩
  intro m Ω ell M hm
  let ell' := if 0 < ell then ell else 1
  let M' := max M 0
  have he' : 0 < ell' := by dsimp [ell']; split <;> positivity
  obtain ⟨C, hC, hker⟩ := hk m ell' M' hm he' (le_max_right _ _)
  obtain ⟨L, hL, hnormal⟩ := normal_lipschitz Ω
  obtain ⟨D, hD, hpair⟩ := hP d Ω hd (Fin m) (Fin m)
  let B := C * max 1 L
  have hB : 0 < B := mul_pos hC (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨D * B, mul_pos hD hB, ?_⟩
  intro A χ χstar H g u he hs hb hc hg hu
  have hEll : Elliptic ell' A := by simpa [ell', he.1] using he
  have hBound : CoefficientBound k M' A := fun r hr θ hθ i j α β =>
    (hb r hr θ hθ i j α β).trans (le_max_left _ _)
  have hK' := hker A χ χstar H hEll hs hBound hc
  classical
  have hw (x : Point d) : ∃ V : CylinderCorrector d m,
      x ∈ boundary Ω → Diophantine (Ω.normal x) →
      DirichletLayers A χstar (Ω.normal x) V ∧
      u x = average (dirichletIntegrand A H χstar V (Ω.normal x) (fun θ => g (x, θ))) := by
    by_cases hx : x ∈ boundary Ω
    · obtain ⟨_, V, hV, _, hformula⟩ := hu.2 x hx
      exact ⟨V, fun _ _ => ⟨hV,hformula⟩⟩
    · exact ⟨0, fun h _ => (hx h).elim⟩
  choose V hV using hw
  let K := fun x θ => dirichletMultiplier A H χstar (V x) (Ω.normal x) θ
  apply hpair g K u B hg hB.le
  · intro x hx hn
    exact (hV x hx hn).2
  · intro x hx hn α β
    have h := (hK' (Ω.normal x) (Ω.normal x) (V x) (V x) hn hn
      (hV x hx hn).1 (hV x hx hn).1 α β).1
    exact ⟨h.1, h.2.trans (le_mul_of_one_le_right hC.le (le_max_left _ _))⟩
  · intro x hx hn y hy hn' α β
    have h := (hK' (Ω.normal x) (Ω.normal y) (V x) (V y) hn hn'
      (hV x hx hn).1 (hV y hy hn').1 α β).2
    refine ⟨h.1, h.2.trans ?_⟩
    calc
      C * ‖Ω.normal x - Ω.normal y‖ ≤ C * (L * dist x y) :=
        mul_le_mul_of_nonneg_left (hnormal x hx y hy) hC.le
      _ ≤ C * (max 1 L * dist x y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg) hC.le
      _ = B * dist x y := by simp [B, mul_assoc]

end BoundaryLayers
