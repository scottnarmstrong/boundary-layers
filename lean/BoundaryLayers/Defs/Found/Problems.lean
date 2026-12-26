/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Found.Geometry
public import BoundaryLayers.Defs.Main.Problems
public import Mathlib.MeasureTheory.Function.L2Space

/-! Differential and energy carriers for PROOF §§1–5 and §8. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- Boundary test convention. On full space use `conormal`. PROOF §§1.2–1.3. -/
inductive BoundaryCondition where
  | dirichlet
  | conormal

/-- Stack the system gradient in Euclidean coordinates. PROOF §§1.1–1.3. -/
def gradVec (u : Field d m) (x : Point d) : Vec (Fin d × Fin m) :=
  vec fun i => derivCoord i.1 u x i.2

/-- Gradient of a weak or classical vector field, with its entries supplied as functions.
PROOF §§1.2–1.3. -/
abbrev FluxField (d m : ℕ) := Point d → Vec (Fin d × Fin m)

/-- The spatial component of a flux. PROOF §§1.2, 5.2 and 5.3. -/
def fluxRow (G : FluxField d m) (i : Fin d) (x : Point d) : Value m :=
  vec fun α => G x (i, α)

/-- Divergence of a flux. PROOF §§1.2, 3.3 and 5.3. -/
def fluxDiv (G : FluxField d m) (x : Point d) : Value m :=
  ∑ i, derivCoord i (fluxRow G i) x

/-- Contract a supplied flux with the outward normal. For the coefficient flux this
agrees with `conormal`. PROOF §§1.2, 5.3 and 8.1. -/
def normalFlux (n : Point d → Point d) (G : FluxField d m) (x : Point d) : Value m :=
  ∑ i, n x i • fluxRow G i x

/-- A coefficient tensor applied to a supplied Euclidean gradient. PROOF §§1.2 and 2.1. -/
def actOnGradient (A : Coeff d m) (W : FluxField d m) (x : Point d) :
    Vec (Fin d × Fin m) :=
  vec fun (i, α) => ∑ j, ∑ β, A x i j α β * W x (j, β)

/-- Sum of coordinate products in the variational form. PROOF §§1.2, 2.1 and 3.1. -/
def gradientPair (A : Coeff d m) (W V : FluxField d m) (x : Point d) : ℝ :=
  inner ℝ (actOnGradient A W x) (V x)

/-- Smooth coefficients on a specified patch or domain. PROOF §§1.2–1.3. -/
def SmoothCoeffNear (S : Set (Point d)) (A : Coeff d m) : Prop :=
  ∀ i j α β, SmoothNear S (fun x => A x i j α β)

/-- Scaled derivative bounds on the full coefficient entries, including order zero.
This also controls the skew part of the tensor. PROOF §§1.2–1.3 and 5.3. -/
def ScaledCoeffBound (k : ℕ) (r : ℝ) (S : Set (Point d)) (M : ℝ) (A : Coeff d m) : Prop :=
  ∀ i j α β, ScaledDerivBound k r S M (fun x => A x i j α β)

/-- Classical boundary equation on the named set. PROOF §§1.2–1.3. -/
def HasBoundaryCondition (bc : BoundaryCondition) (S : Set (Point d))
    (n : Point d → Point d) (A : Coeff d m) (u g : Field d m) : Prop :=
  match bc with
  | .dirichlet => EqOn u g S
  | .conormal => ∀ x ∈ S, conormal A (n x) u x = g x

/-- Compact smooth tests. Dirichlet tests are supported strictly inside the domain.
PROOF §§1.2, 2.1 and 3.1. -/
def EnergyTest (bc : BoundaryCondition) (D : Set (Point d)) (v : Field d m) : Prop :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ (bc = .dirichlet → tsupport v ⊆ D)

/-- The energy subspace viewed as the closure of compact test gradients in `L²`.
PROOF §§1.2, 2.1–2.2 and 3.1–3.3. -/
def EnergyGradient (bc : BoundaryCondition) (D : Set (Point d)) (W : FluxField d m) : Prop :=
  ∃ hw : MemLp W 2 (volume.restrict D),
    hw.toLp W ∈ closure {v : Lp (Vec (Fin d × Fin m)) 2 (volume.restrict D) |
      ∃ φ : Field d m, EnergyTest bc D φ ∧
        ∃ hφ : MemLp (gradVec φ) 2 (volume.restrict D), v = hφ.toLp (gradVec φ)}

/-- Averages are used on positive finite-volume sets. PROOF §§1.1, 2.1 and 5.2. -/
def volumeMean {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set (Point d)) (u : Point d → F) : F :=
  (volume S).toReal⁻¹ • (∫ x in S, u x)

/-- Weak gradient in `L²` on a set. Restrict to bounded caps to express local `H¹`.
PROOF §§1.2–1.3 and 5.2. -/
def HasWeakGradientOn (D : Set (Point d)) (u : Field d m) (W : FluxField d m) : Prop :=
  MemLp u 2 (volume.restrict D) ∧ MemLp W 2 (volume.restrict D) ∧
  ∀ i (φ : Field d m), EnergyTest .dirichlet D φ →
    Integrable (fun x => inner ℝ (u x) (derivCoord i φ x)) (volume.restrict D) ∧
    Integrable (fun x => inner ℝ (fluxRow W i x) (φ x)) (volume.restrict D) ∧
    (∫ x in D, inner ℝ (u x) (derivCoord i φ x)) =
      -(∫ x in D, inner ℝ (fluxRow W i x) (φ x))

/-- A linear load on compact tests bounded by the gradient seminorm.
PROOF §§1.2 and 2.1–2.2. -/
def BoundedEnergyLoad (bc : BoundaryCondition) (D : Set (Point d))
    (ℓ : Field d m → ℝ) (M : ℝ) : Prop :=
  (∀ u v, EnergyTest bc D u → EnergyTest bc D v → ℓ (u + v) = ℓ u + ℓ v) ∧
  (∀ (a : ℝ) u, EnergyTest bc D u → ℓ (a • u) = a * ℓ u) ∧
  ∀ u, EnergyTest bc D u → |ℓ u| ≤ M * normLp 2 (volume.restrict D) (gradVec u)

/-- An energy representative on every bounded patch, with Dirichlet zero trace encoded
by the weak gradient of the zero extension across the true boundary. PROOF §1.2. -/
def LocalEnergyRepresentative (bc : BoundaryCondition) (D : Set (Point d))
    (u : Field d m) (W : FluxField d m) : Prop :=
  ∀ p : Point d, ∀ R : ℝ, 0 < R →
    HasWeakGradientOn (D ∩ Metric.ball p R) u W ∧
    (bc = .dirichlet → HasWeakGradientOn (Metric.ball p R) (D.indicator u) (D.indicator W))

/-- Equation for the gradient before smoothing. The right-hand side may include a trace
term defined on the compact tests. PROOF §§1.2 and 2.1–2.2. -/
def EnergyEquation (bc : BoundaryCondition) (D : Set (Point d)) (A : Coeff d m)
    (ℓ : Field d m → ℝ) (W : FluxField d m) : Prop :=
  EnergyGradient bc D W ∧
  ∀ φ : Field d m, EnergyTest bc D φ →
    Integrable (gradientPair A W (gradVec φ)) (volume.restrict D) ∧
    (∫ x in D, gradientPair A W (gradVec φ) x) = ℓ φ

/-- A volume source and a weak flux source, with the signs `f - div G` and
`n · G` in the classical equation. PROOF §§1.2, 2.2, 3.3 and 8.1. -/
def volumeLoad (D : Set (Point d)) (f : Field d m) (G : FluxField d m) (φ : Field d m) : ℝ :=
  (∫ x in D, inner ℝ (f x) (φ x)) + ∫ x in D, inner ℝ (G x) (gradVec φ x)

/-- Weak local solution with homogeneous Dirichlet trace or natural Neumann data.
The latter is encoded by the flux source, including its boundary term. PROOF §§1.2–1.3. -/
def PatchWeakEquation (bc : BoundaryCondition) (D : Set (Point d)) (p : Point d) (r : ℝ)
    (A : Coeff d m) (f : Field d m) (G : FluxField d m) (u : Field d m)
    (W : FluxField d m) : Prop :=
  HasWeakGradientOn (D ∩ Metric.ball p r) u W ∧
  (bc = .dirichlet →
    HasWeakGradientOn (Metric.ball p r) (D.indicator u) (D.indicator W)) ∧
  ∀ φ : Field d m, EnergyTest bc D φ → tsupport φ ⊆ Metric.ball p r →
    Integrable (gradientPair A W (gradVec φ)) (volume.restrict (D ∩ Metric.ball p r)) ∧
    Integrable (fun x => inner ℝ (f x) (φ x)) (volume.restrict (D ∩ Metric.ball p r)) ∧
    Integrable (fun x => inner ℝ (G x) (gradVec φ x))
      (volume.restrict (D ∩ Metric.ball p r)) ∧
    (∫ x in D ∩ Metric.ball p r, gradientPair A W (gradVec φ) x) =
      volumeLoad (D ∩ Metric.ball p r) f G φ

/-- Pointwise second Fréchet derivative for the classical `H²` estimate.
PROOF §§1.3, 2.1 and 5.3. -/
def hessian (u : Field d m) (x : Point d) := iteratedFDeriv ℝ 2 u x

end BoundaryLayers
