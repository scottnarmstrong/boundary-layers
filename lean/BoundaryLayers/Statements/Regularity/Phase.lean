/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Phase
public import BoundaryLayers.Statements.Regularity.Kernel

/-! Expansions of the kernels at the rational directions with all derivatives in the phase. -/

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace BoundaryLayers

/-- Every kernel with the structure of `KernelSeries` has expansions at the rational directions with all derivatives in
the phase. The constant for the order `l` and for the derivatives of order `s` uses finitely many of the bounds `C`. -/
def RegPhaseExpansion.Stmt : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∃ (o : ℕ → ℕ → ℕ) (c : ℕ → ℕ → ℝ), ∀ (C : ℕ → ℕ → ℝ) (W : Type) [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1))
    (K₀ : Point (D + 1) × Point (D + 1) → W) (B : (Fin (D + 1) → ℤ) → (ℝ × Point D) × Point (D + 1) → W)
    (K : Point (D + 1) → Point (D + 1) → W), IsFrame e → KernelSeries C e K₀ B K →
    PhaseExpansion (fun l s => c l s * ∑ i ∈ Finset.range (o l s), ∑ N ∈ Finset.range (o l s), |C i N|) K

end BoundaryLayers
