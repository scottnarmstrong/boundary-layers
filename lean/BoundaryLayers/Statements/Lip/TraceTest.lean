/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Lip.Energy

/-! Testing the raw Neumann load against an adjoint trace. -/

@[expose] public section

open MeasureTheory Set
open scoped Topology

noncomputable section

namespace BoundaryLayers

/-- PROOF §6.2. The raw conormal term pairs with the actual adjoint trace.
This identity uses no quantitative constant. -/
def LipNeumannTraceTest.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m), 2 ≤ d →
    SmoothCoeffNear (closure Ω.interior) A →
    ∀ (F q u φ t : Field d m) (U W : FluxField d m),
      MemLp F 2 (bulk Ω) → MemLp q 2 (surface Ω) →
      HasWeakGradientOn Ω.interior u U → EnergyGradient .conormal Ω.interior U →
      (∀ v : Field d m, SmoothNear (closure Ω.interior) v →
        (∫ x, gradientPair A U (gradVec v) x ∂bulk Ω) =
          ∫ y, inner ℝ (q y) (v y) ∂surface Ω) →
      HasWeakGradientOn Ω.interior φ W →
      EnergyEquation .conormal Ω.interior (adjoint A)
        (volumeLoad Ω.interior F 0) W →
      LipTrace (closure Ω.interior) Ω.interior (surface Ω) φ t →
      Integrable (fun x => inner ℝ (u x) (F x)) (bulk Ω) ∧
      Integrable (fun y => inner ℝ (q y) (t y)) (surface Ω) ∧
      (∫ x, inner ℝ (u x) (F x) ∂bulk Ω) =
        ∫ y, inner ℝ (q y) (t y) ∂surface Ω

end BoundaryLayers
