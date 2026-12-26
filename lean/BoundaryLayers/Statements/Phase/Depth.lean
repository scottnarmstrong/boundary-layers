/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Phase.Spectrum

/-! The real Fourier integral and the annular depth estimate. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal FourierTransform

noncomputable section

namespace BoundaryLayers

/-- NOTE §5. Classical L¹∩L² Fourier integrals agree with Plancherel in norm.
Used by PhaseDepthAnnulus and PhaseAxisL1. -/
def PhaseFourierL1L2.Stmt : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (u : ℝ → H), Integrable u → MemLp u 2 volume →
    MemLp (𝓕 u) 2 volume ∧ normLp 2 volume (𝓕 u) = normLp 2 volume u

/-- NOTE §5. The depth annulus has L¹ mass bounded by a Fourier translation
increment. The constant is numerical. Used by PhaseAxisL1. -/
def PhaseDepthAnnulus.Stmt : Prop :=
  ∃ C > 0, ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : ℝ → H), Integrable E → MemLp E 2 volume →
    ∀ R > 0, let u := (4 * R)⁻¹
      (∫ t in {t : ℝ | R ≤ |t| ∧ |t| < 2 * R}, ‖E t‖) ≤
        C * Real.sqrt R * normLp 2 volume (fun τ => (𝓕 E) (τ + u) - (𝓕 E) τ)

end BoundaryLayers
