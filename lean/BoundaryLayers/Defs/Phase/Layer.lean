/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Phase.Spectrum
public import BoundaryLayers.Defs.Lift.Boundary
public import BoundaryLayers.Defs.Trace.Faces

/-! Moving-coordinate layer data and their phase norms. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- Moving trace potential. NOTE §3. -/
def phaseU (n : Point d) (v : LiftFunction d m) (t : ℝ) :
    PhaseMode d → PhaseVec (Fin m) := phaseMoving n v t

/-- Moving lifted gradient spectrum. NOTE §3. -/
def phaseE (n : Point d) (v : LiftFunction d m) (t : ℝ) :
    PhaseMode d → PhaseGrad d m :=
  phaseMoving n (fun z => vec fun a : Fin d × Fin m => liftDeriv n a.1 v z a.2) t

/-- Moving lifted flux spectrum. NOTE §3. -/
def phaseQ (A : Coeff d m) (n : Point d) (v : LiftFunction d m) (t : ℝ) :
    PhaseMode d → PhaseGrad d m :=
  phaseMoving n (fun z => vec fun a : Fin d × Fin m => liftFlux A n v a.1 z a.2) t

/-- Fourier matrix of multiplication by a coefficient. NOTE §3. -/
def phaseKernel (A : Coeff d m) (k : PhaseMode d) :
    PhaseGrad d m →L[ℂ] PhaseGrad d m :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d × Fin m))
    (Matrix.of (fun (a b : Fin d × Fin m) => cellCoeff
      (fun y => (A y a.1 b.1 a.2 b.2 : ℂ)) k))

/-- Weighted multiplication operator, specified on single modes. NOTE §3. -/
def PhaseKernelRep (A : Coeff d m) (eps : ℝ) (s : ℤ)
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)) : Prop :=
  ∀ j k x, (L (lp.single 2 j x)) k =
    (phaseWeight eps s k / phaseWeight eps s j) • phaseKernel A (k - j) x

/-- Boundary projected energy norm, for Dirichlet traces. NOTE §3. -/
def phaseTraceEnergy (n : Point d) (s : ℤ) (f : PhaseMode d → PhaseVec (Fin m)) : ℝ :=
  Real.sqrt (∑' k, phaseP n k * (phaseWeight 1 s k * ‖f k‖) ^ 2)

/-- Boundary projected energy norm for conormals (zero mode omitted). NOTE §3. -/
def phaseFluxEnergy (n : Point d) (s : ℤ) (h : PhaseMode d → PhaseVec (Fin m)) : ℝ :=
  Real.sqrt (∑' k, (phaseWeight 1 s k * ‖h k‖) ^ 2 / phaseP n k)

/-- A Dirichlet datum or the primitives of a tangential conormal datum. NOTE §§3–6. -/
abbrev PhaseInput (d m : ℕ) := Sum (Field d m) (Fin d → Fin d → Field d m)

/-- Use the existing lifted problem for either kind of datum. NOTE §§3–6. -/
def PhaseSolves (A : Coeff d m) (n : Point d) (g : PhaseInput d m)
    (v : LiftFunction d m) : Prop :=
  match g with
  | .inl f => TorusSmooth f ∧ DirichletLift A n f v
  | .inr w => (∀ i j, TorusSmooth (w i j)) ∧ NeumannLift A n (liftTangentDatum n w) v

/-- Sobolev norm of the actual input (the primitives in the conormal case). NOTE §§3–6. -/
def phaseInputNorm (s : ℤ) (g : PhaseInput d m) : ℝ :=
  match g with
  | .inl f => phaseNorm s (phaseSlice f)
  | .inr w => ∑ i, ∑ j, phaseNorm s (phaseSlice (w i j))

/-- Normalized conormal, set to zero at the zero mode. NOTE §§4, 5. -/
def phaseNormalizedFlux (A : Coeff d m) (n : Point d) (v : LiftFunction d m) :
    PhaseMode d → PhaseVec (Fin m) :=
  fun k => (phaseP n k)⁻¹ • phaseSlice (traceFlux A n v) k

/-- A quantitative layer estimate in a phase Sobolev norm. NOTE §§5, 6.
The Sobolev norms are used for smooth periodic slices with genuine spectra. -/
def PhaseLayerBound (s : ℤ) (n : Point d) (v : LiftFunction d m) (B : ℝ) : Prop :=
  (∀ t ≥ 0, phaseNorm s (phaseU n v t) ≤ B) ∧
  LpBound 1 (volume.restrict (Ioi (0 : ℝ))) (fun t => phaseNorm s (phaseE n v t)) B ∧
  LpBound 2 (volume.restrict (Ioi (0 : ℝ))) (fun t => phaseNorm s (phaseE n v t)) B

/-- The outward face pairing of two real fields, used only for smooth periodic slices.
NOTE §6. -/
def phasePair {ι : Type} [Fintype ι] (f g : Point d → Vec ι) : ℝ :=
  average (fun y => inner ℝ (f y) (g y))

end BoundaryLayers
