/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Phase.Spectrum
import all BoundaryLayers.Proofs.Expansion.Decay.FreePart

/-! Fourier translation back to the lifted phase. -/

open MeasureTheory Filter

noncomputable section

namespace BoundaryLayers.RationalLimit

variable {d : ℕ}

public theorem phase_removal {ι : Type} [Fintype ι] {u : Point d × ℝ → Vec ι}
    {t : ℝ} (hu : TorusSmooth (fun θ => u (θ,t))) (n : Point d) (k : PhaseMode d) :
    Complex.exp (-(Complex.I * ((phaseA n k * t : ℝ) : ℂ))) • phaseMoving n u t k =
      phaseSlice (fun θ => u (θ,t)) k := by
  have hchar : Complex.exp (-(Complex.I * ((phaseA n k * t : ℝ) : ℂ))) =
      cellCharacter (-k) (t • n) := by
    rw [Decay.character_real, phaseA, phaseFreq, real_inner_smul_right]
    have hneg : lattice (-k) = -lattice k := by
      apply PiLp.ext
      intro i
      simp [lattice, vec]
    rw [hneg, inner_neg_left, real_inner_smul_right, real_inner_comm n (lattice k)]
    congr 1
    push_cast
    ring
  apply PiLp.ext
  intro a
  rw [hchar]
  let g := fun y : Point d => cellCharacter (-k) y * (u (y,t) a : ℂ)
  have hc : Continuous g :=
    (Decay.continuous_character (-k)).mul (Complex.continuous_ofReal.comp
      ((EuclideanSpace.proj a).continuous.comp hu.1.continuous))
  have hp : Periodic g := fun y j => by
    dsimp [g]
    rw [Decay.periodic_character (-k) y j, show u (y + lattice j,t) = u (y,t) from hu.2 y j]
  change cellCharacter (-k) (t • n) *
      (∫ y, cellCharacter (-k) y * (u (y + t • n,t) a : ℂ) ∂torus d) = average g
  rw [← integral_const_mul, ← Decay.average_add hc hp (t • n)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change _ = cellCharacter (-k) (y + t • n) * _
  rw [Decay.character_add]
  ring

end BoundaryLayers.RationalLimit
