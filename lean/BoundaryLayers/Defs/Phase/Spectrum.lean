/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Cell.Torus
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import BoundaryLayers.Defs.Main.BoundaryNorms

/-! Fourier coefficients of layers, for the proof in NOTE. Each mode is one Euclidean complex block.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace BoundaryLayers

abbrev PhaseMode (d : ℕ) := Fin d → ℤ
abbrev PhaseVec (ι : Type) [Fintype ι] := EuclideanSpace ℂ ι
abbrev PhaseSeq (d : ℕ) (F : Type*) [NormedAddCommGroup F] :=
  lp (fun _ : PhaseMode d => F) 2
abbrev PhaseGrad (d m : ℕ) := PhaseVec (Fin d × Fin m)

variable {d m : ℕ}

/-- Angular lattice frequency. NOTE §3. -/
def phaseFreq (k : PhaseMode d) : Point d := (2 * Real.pi) • lattice k

/-- Length of the tangential frequency. NOTE §3. -/
def phaseP (n : Point d) (k : PhaseMode d) : ℝ := ‖project n (phaseFreq k)‖

/-- Depth centre of a frequency. NOTE §5. -/
def phaseA (n : Point d) (k : PhaseMode d) : ℝ := inner ℝ n (phaseFreq k)

/-- Real-line frequency in Mathlib's Fourier normalization, NOTE §5.
The transform variable is cycles per unit depth, rather than radians. -/
def phaseXi (n : Point d) (k : PhaseMode d) (τ : ℝ) : Point d :=
  if k = 0 then n else phaseFreq k - (2 * Real.pi * τ) • n

/-- Multiplication by a real spatial vector on the system slots. NOTE §5. -/
def phaseNormal (n : Point d) (f : PhaseVec (Fin m)) : PhaseGrad d m :=
  WithLp.toLp 2 (fun a : Fin d × Fin m => (n a.1 : ℂ) * f a.2)

/-- Spatial contraction, without a conjugation since the spatial vector is real. NOTE §5. -/
def phaseContract (n : Point d) (e : PhaseGrad d m) : PhaseVec (Fin m) :=
  WithLp.toLp 2 (fun α => ∑ i : Fin d, (n i : ℂ) * e (i, α))

/-- The orthogonal projection at a frequency, including the constant mode. NOTE §5. -/
def phaseProj (n : Point d) (k : PhaseMode d) (τ : ℝ) (e : PhaseGrad d m) :
    PhaseGrad d m :=
  (‖phaseXi n k τ‖ ^ 2)⁻¹ •
    phaseNormal (phaseXi n k τ) (phaseContract (phaseXi n k τ) e)

/-- Scaled polynomial multiplier. NOTE §3. -/
def phaseWeight (eps : ℝ) (s : ℤ) (k : PhaseMode d) : ℝ :=
  (1 + eps * ‖lattice k‖) ^ s

/-- A weighted spectrum is specified by its entries. NOTE §3. -/
def PhaseRep {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (eps : ℝ) (s : ℤ) (u : PhaseMode d → F) (x : PhaseSeq d F) : Prop :=
  ∀ k, x k = phaseWeight eps s k • u k

/-- Sobolev norm of a mode array. Its use requires square summability. NOTE §§3–6. -/
def phaseNorm {F : Type*} [NormedAddCommGroup F] (s : ℤ) (u : PhaseMode d → F) : ℝ :=
  Real.sqrt (∑' k, (phaseWeight 1 s k * ‖u k‖) ^ 2)

/-- Complex block of Fourier coefficients of a real periodic slice. NOTE §3. -/
def phaseSlice {ι : Type} [Fintype ι] (u : Point d → Vec ι) (k : PhaseMode d) :
    PhaseVec ι :=
  WithLp.toLp 2 (fun a => cellCoeff (fun y => (u y a : ℂ)) k)

/-- The coefficients of the gradient in coordinates moving with the normal. NOTE §3. -/
def phaseMoving {ι : Type} [Fintype ι] (n : Point d) (u : Point d × ℝ → Vec ι)
    (t : ℝ) (k : PhaseMode d) : PhaseVec ι :=
  phaseSlice (fun y => u (y + t • n, t)) k

/-- Bounded coercive operator on a complex Hilbert space. NOTE §§3, 5. -/
def PhaseAccretive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ell M : ℝ) (A : H →L[ℂ] H) : Prop :=
  ‖A‖ ≤ M ∧ ∀ x, ell * ‖x‖ ^ 2 ≤ (inner ℂ x (A x)).re

/-- Projected trace source. NOTE §5. -/
def phaseAxisF (n : Point d) (k : PhaseMode d) (τ : ℝ) (f : PhaseVec (Fin m)) :
    PhaseGrad d m :=
  phaseNormal n f - phaseProj n k τ (phaseNormal n f)

/-- Projected flux source, with input the normalized conormal h/p. NOTE §5. -/
def phaseAxisR (n : Point d) (k : PhaseMode d) (τ : ℝ) (q : PhaseVec (Fin m)) :
    PhaseGrad d m :=
  (Complex.I * (phaseP n k / ‖phaseXi n k τ‖ ^ 2 : ℝ)) •
    phaseNormal (phaseXi n k τ) q

/-- Both projected equations, with the normalized conormal as input. NOTE §5. -/
def PhaseAxisEq (n : Point d)
    (A : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (f q : PhaseMode d → PhaseVec (Fin m)) (G : ℝ → PhaseSeq d (PhaseGrad d m)) : Prop :=
  ∀ τ k, G τ k - phaseProj n k τ (G τ k) = phaseAxisF n k τ (f k) ∧
    phaseProj n k τ (A (G τ) k) = phaseAxisR n k τ (q k)

/-- Translation increment at a tangential frequency of length p. NOTE §5. -/
def phaseModulus (p u : ℝ) : ℝ := min (Real.sqrt p) (u / Real.sqrt p)

end BoundaryLayers
