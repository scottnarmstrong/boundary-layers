/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Phase.Layer
public import BoundaryLayers.Defs.Cell.Potentials

/-! The constant-coefficient single-mode adjoint test, in fixed phase coordinates. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- Constant tensor acting on a complex gradient block. NOTE §4. -/
def phaseTensor (H : Tensor d m) (e : PhaseGrad d m) : PhaseGrad d m :=
  WithLp.toLp 2 fun a => ∑ j : Fin d, ∑ β : Fin m, (H a.1 j a.2 β : ℂ) * e (j, β)

/-- Projected gradient of the unrotated envelope of a single Fourier mode. NOTE §4. -/
def phaseProbeE (n : Point d) (k : PhaseMode d) (u : ℝ → PhaseVec (Fin m))
    (t : ℝ) : PhaseGrad d m :=
  Complex.I • phaseNormal (project n (phaseFreq k)) (u t) - phaseNormal n (deriv u t)

/-- Constant-coefficient equation and qualitative finite energy of the test envelope.
NOTE §4. -/
def PhaseProbe (H : Tensor d m) (n : Point d) (k : PhaseMode d)
    (u : ℝ → PhaseVec (Fin m)) : Prop :=
  SmoothNear (Ici (0 : ℝ)) u ∧
  MemLp u 2 (volume.restrict (Ioi (0 : ℝ))) ∧
  MemLp (phaseProbeE n k u) 2 (volume.restrict (Ioi (0 : ℝ))) ∧
  MemLp (deriv (phaseProbeE n k u)) 2 (volume.restrict (Ioi (0 : ℝ))) ∧
  ∀ t > 0, Complex.I • phaseContract (project n (phaseFreq k))
    (phaseTensor H (phaseProbeE n k u t)) =
      phaseContract n (deriv (fun t => phaseTensor H (phaseProbeE n k u t)) t)

/-- All the quantitative norms of the test gradient used by the two-scale pairing.
NOTE §4. -/
def PhaseProbeBound (n : Point d) (k : PhaseMode d) (u : ℝ → PhaseVec (Fin m))
    (C : ℝ) : Prop :=
  let p := phaseP n k
  let e := phaseProbeE n k u
  ‖e 0‖ ≤ C * p ∧
  LpBound 2 (volume.restrict (Ioi (0 : ℝ))) e (C * Real.sqrt p) ∧
  LpBound 2 (volume.restrict (Ioi (0 : ℝ))) (deriv e) (C * p * Real.sqrt p)

/-- Complexification of a real Euclidean array. NOTE §4. -/
def phaseComplex {ι : Type} [Fintype ι] (v : Vec ι) : PhaseVec ι :=
  WithLp.toLp 2 (fun i => (v i : ℂ))

/-- First corrector acting on a complex gradient. NOTE §4. -/
def phaseChiAct (χ : Corrector d m) (y : Point d) (e : PhaseGrad d m) :
    PhaseVec (Fin m) :=
  WithLp.toLp 2 (fun α => ∑ j, ∑ β, (χ j β y α : ℂ) * e (j, β))

/-- The skew flux potential acting on a complex gradient. NOTE §4. -/
def phasePhiAct (Φ : FluxPotential d m) (l i : Fin d) (y : Point d) (e : PhaseGrad d m) :
    PhaseVec (Fin m) :=
  WithLp.toLp 2 (fun α => ∑ j, ∑ β, (Φ l i j β y α : ℂ) * e (j, β))

/-- Single-mode potential and gradient in the original lifted coordinates. NOTE §4. -/
def phaseProbeField (k : PhaseMode d) (u : ℝ → PhaseVec (Fin m))
    (z : Point d × ℝ) : PhaseVec (Fin m) :=
  cellCharacter k z.1 • u z.2

/-- Single-mode gradient in the original lifted coordinates. NOTE §4. -/
def phaseProbeGradient (n : Point d) (k : PhaseMode d) (u : ℝ → PhaseVec (Fin m))
    (z : Point d × ℝ) : PhaseGrad d m :=
  cellCharacter k z.1 • phaseProbeE n k u z.2

/-- The exact remainder of the corrected probe flux, linear in the lifted derivatives
of its single-mode gradient. NOTE §4. -/
def phaseProbeR (A : Coeff d m) (χ : Corrector d m) (Φ : FluxPotential d m)
    (n : Point d) (e : Point d × ℝ → PhaseGrad d m) (z : Point d × ℝ) : PhaseGrad d m :=
  let y := z.1 - z.2 • n
  phaseTensor (A y) (WithLp.toLp 2 (fun a : Fin d × Fin m =>
    phaseChiAct χ y (liftDeriv n a.1 e z) a.2)) -
    WithLp.toLp 2 (fun a : Fin d × Fin m =>
      ∑ l, phasePhiAct Φ l a.1 y (liftDeriv n l e z) a.2)

/-- Skew face contraction of the probe flux. NOTE §4. -/
def phaseProbeFace (Φ : FluxPotential d m) (n : Point d) (y : Point d)
    (e : PhaseGrad d m) : PhaseGrad d m :=
  WithLp.toLp 2 (fun a : Fin d × Fin m => ∑ l, (n l : ℂ) * phasePhiAct Φ l a.1 y e a.2)

/-- Complexified original-coordinate lifted gradient. NOTE §4. -/
def phaseLiftE (n : Point d) (v : LiftFunction d m) (z : Point d × ℝ) : PhaseGrad d m :=
  WithLp.toLp 2 (fun a : Fin d × Fin m => (liftDeriv n a.1 v z a.2 : ℂ))

end BoundaryLayers
