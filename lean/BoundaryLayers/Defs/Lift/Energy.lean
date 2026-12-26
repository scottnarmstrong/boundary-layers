/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Lift.Cylinder

/-! The gradient completion and weak coordinate jets for the cylinder. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- Smooth periodic profiles whose restrictions vanish above a finite depth.
For Dirichlet testing the trace is zero. PROOF §7.1. -/
def LiftTest (bc : BoundaryCondition) (v : LiftFunction d m) : Prop :=
  SmoothNear (cylinder d) v ∧ (∀ t ≥ 0, Periodic (fun θ => v (θ, t))) ∧
    (∃ R : ℝ, ∀ θ t, R ≤ t → v (θ, t) = 0) ∧
    (bc = .dirichlet → ∀ θ, v (θ, 0) = 0)

/-- Hilbert space containing the projected-gradient completion. PROOF §§7.1 and 7.4. -/
abbrev LiftLp (d m : ℕ) := Lp (Vec (Fin d × Fin m)) 2 (cylinderMeasure d)

/-- Closure in unweighted `L²` of projected gradients of test profiles. PROOF §§7.1 and 7.4. -/
def liftEnergySpace (bc : BoundaryCondition) (n : Point d) : Submodule ℝ (LiftLp d m) :=
  (Submodule.span ℝ {w | ∃ v : LiftFunction d m, LiftTest bc v ∧
    ∃ h : MemLp (liftStack (fun i => liftDeriv n i v)) 2 (cylinderMeasure d),
      w = h.toLp (liftStack (fun i => liftDeriv n i v))}).topologicalClosure

/-- The variational equation with a matched volume flux, including its conormal in N.
PROOF §§7.1 and 7.4. -/
def LiftEnergyEq (bc : BoundaryCondition) (A : Coeff d m) (n : Point d)
    (G W : LiftLp d m) : Prop :=
  W ∈ liftEnergySpace bc n ∧
  ∀ Z ∈ liftEnergySpace bc n,
    Integrable (fun z => inner ℝ (liftAct A n W z) (Z z)) (cylinderMeasure d) ∧
    Integrable (fun z => inner ℝ (G z) (Z z)) (cylinderMeasure d) ∧
    (∫ z, inner ℝ (liftAct A n W z) (Z z) ∂cylinderMeasure d) =
      ∫ z, inner ℝ (G z) (Z z) ∂cylinderMeasure d

/-- Constant coordinate directions on phase-depth space, with `none` the inward depth.
PROOF §7.1. -/
def liftAxis (i : Option (Fin d)) : Point d × ℝ :=
  i.elim (0, 1) (fun j => (basis j, 0))

/-- Directional derivatives in the full phase and depth coordinates. PROOF §§7.1 and 7.5. -/
def liftDerivs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    List (Option (Fin d)) → ((Point d × ℝ) → E) → (Point d × ℝ) → E
  | [], f => f
  | i :: w, f => fun z => fderiv ℝ (liftDerivs w f) z (liftAxis i)

/-- A weak coordinate derivative on the open cylinder.
Tests are periodic in phase and supported between two positive heights. PROOF §7.1. -/
def LiftWeakStep (i : Option (Fin d)) (W V : LiftLp d m) : Prop :=
  ∀ ψ : Point d × ℝ → Vec (Fin d × Fin m), SmoothNear (cylinder d) ψ →
    (∀ t ≥ 0, Periodic (fun θ => ψ (θ, t))) →
    (∃ a b : ℝ, 0 < a ∧ ∀ θ t, t ∉ Icc a b → ψ (θ, t) = 0) →
    Integrable (fun z => inner ℝ (W z) (fderiv ℝ ψ z (liftAxis i))) (cylinderMeasure d) ∧
    Integrable (fun z => inner ℝ (V z) (ψ z)) (cylinderMeasure d) ∧
    (∫ z, inner ℝ (W z) (fderiv ℝ ψ z (liftAxis i)) ∂cylinderMeasure d) =
      -(∫ z, inner ℝ (V z) (ψ z) ∂cylinderMeasure d)

/-- Sum of the unweighted norms of the smooth flux jets through order `r`. PROOF §7.1. -/
def liftFluxJet (G : Fin d → LiftFunction d m) (r : ℕ) : ℝ :=
  ∑ i, ∑ j : Fin (r + 1), normLp 2 (cylinderMeasure d) (iteratedFDeriv ℝ j.val (G i))

/-- A half-open dyadic slab, in the inward depth variable. PROOF §7.4. -/
def liftSlab (d : ℕ) (j : ℤ) : Set (Point d × ℝ) :=
  {z | z.2 ∈ Ico ((2 : ℝ) ^ j) (2 ^ (j + 1))}

/-- Unweighted local norm on a dyadic slab. PROOF §7.4. -/
def liftSlabNorm (j : ℤ) (W : LiftLp d m) : ℝ :=
  normLp 2 ((cylinderMeasure d).restrict (liftSlab d j)) W

end BoundaryLayers
