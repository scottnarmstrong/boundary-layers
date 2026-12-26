/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Bdry.Duality
public import BoundaryLayers.Defs.Dio.Cover

/-! Data size and testing region for the boundary averaging proof. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff BigOperators Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- PROOF §§6.4 and 8.1. One slow derivative and at most (k) fast derivatives.
The derivatives in the two groups are taken separately. -/
def RateDatumBound {ι : Type*} [Fintype ι] (Ω : Domain d) (k : ℕ)
    (g : BoundaryInput d ι) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ x ∈ boundary Ω, ∀ θ : Point d,
    ‖fderiv ℝ (fun z => g (z, θ)) x‖ ≤ B ∧
    ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun y => g (x, y)) θ‖ ≤ B

/-- PROOF §6.4. Open region for compact volume tests. The difference from the
complement of the open padded region is contained in finitely many spheres. -/
def rateTestRegion (Ω : Domain d) (S : Finset (Point d)) (a : Point d → ℝ)
    (p : Point d → Point d) : Set (Point d) :=
  Ω.interior \ ⋃ x ∈ (S : Set (Point d)), Metric.closedBall (p x) (3 * a x)

/-- PROOF §§6.2 and 6.4. Volume normalization of the adjoint force.
On a padded ball the conormal branch retains a constant source. -/
def rateAdjointSource (Ω : Domain d) (bc : BoundaryCondition) (F : Field d m) : Field d m :=
  match bc with
  | .dirichlet => F
  | .conormal => fun x => F x - volumeMean Ω.interior F

/-- PROOF §6.4. The three test amplitudes required before multiplying by a
partition cutoff. In the conormal case, the first component is the surface-centered
adjoint trace and the second is the stacked gradient. -/
def rateTestWeight (Ω : Domain d) (bc : BoundaryCondition) (φ : Field d m) :
    Point d → (Value m × Vec (Fin d × Fin m)) :=
  fun x => match bc with
    | .dirichlet => (fderiv ℝ φ x (Ω.normal x), 0)
    | .conormal => (centerSurface Ω φ x, gradVec φ x)

/-- PROOF §6.4. Common loss in the comparison and graph steps.
The cap covers patch sizes above the square root of the microscopic scale. -/
def ratePatchWeight (ε a : ℝ) : ℝ := min 1 (a ^ 2 / ε)

/-- PROOF §6.4. The five patch errors after removing the common area and data
factors. The logarithm comes from the Neumann comparison. -/
def ratePatchBudget (ε a δ α : ℝ) (N : ℕ) : ℝ :=
  Real.sqrt ε * bdryLog ε + 3 * ratePatchWeight ε a +
    ε ^ ((N : ℝ) * δ) + a ^ α

/-- PROOF §§6.4–6.5. The unnormalized Dirichlet mean is the primal
normal block applied to the effective trace. -/
def rateEffectiveD (Ω : Domain d) (H : Tensor d m) (gbar : Field d m) : Field d m :=
  fun x => vec ((normalBlock H (Ω.normal x)).mulVec (fun β => gbar x β))

/-- PROOF §§6.4–6.5. Contraction by the normal recovers the raw Neumann mean
from the effective tangential array. -/
def rateEffectiveN (Ω : Domain d) (gbar : Point d → Vec (NeumannIndex d m))
    (k : Fin d) (x : Point d) : Value m :=
  vec fun α => ∑ j, Ω.normal x j * gbar x (j, k, α)

/-- PROOF §6.4. The Dirichlet and Neumann first-order limit pairings,
both expressed with the positive integrand convention of the adjoint expansion. -/
def rateLimitD (Ω : Domain d) (H : Tensor d m) (gbar φ : Field d m) (x : Point d) : ℝ :=
  inner ℝ (gbar x) (conormal (adjoint (fun _ => H)) (Ω.normal x) φ x)

/-- PROOF §6.4. This first-order Neumann integrand enters the duality
formula with a minus sign. -/
def rateLimitN (Ω : Domain d) (gbar : Point d → Vec (NeumannIndex d m))
    (φ : Field d m) (x : Point d) : ℝ :=
  inner ℝ (gbar x) (bdryTangentialArray Ω φ x)

open Classical in
/-- PROOF §6.4, used by the three averaging estimates. The partition and the
homogenized adjoint use the same covering balls and the same source. -/
def RateBoundaryTests {d m : ℕ} (Ω : Domain d) (H : Tensor d m)
    (bc : BoundaryCondition) (F φ : Field d m) (ε δ A W : ℝ) (B : ℕ) (J : ℕ → ℝ)
    (P : DioCoverData Ω univ (ε ^ (1 - δ)) A)
    (ψ : Point d → Point d → ℝ) : Prop :=
  ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
  tsupport F ⊆ rateTestRegion Ω P.centers P.scale P.tangentPoint ∧
  BdryTestSolution Ω bc (adjoint (fun _ => H)) (rateAdjointSource Ω bc F) φ ∧
  (∀ y ∈ boundary Ω, (∑ x ∈ P.centers, ψ x y) = 1) ∧
  (∀ x ∈ P.centers, ContDiff ℝ ∞ (ψ x) ∧
    tsupport (ψ x) ⊆ Metric.ball x (P.scale x / 20) ∧
    (∀ y, ψ x y ∈ Icc (0 : ℝ) 1) ∧
    ∀ j y, P.scale x ^ j * ‖iteratedFDeriv ℝ j (ψ x) y‖ ≤ J j) ∧
  (∀ z, (P.centers.filter fun x => z ∈ Metric.ball x (P.scale x / 5)).card ≤ B) ∧
  (∑ x ∈ P.centers, ratePatchWeight ε (P.scale x) ^ 2 * P.scale x ^ (d - 1)) ≤
    W * ε ^ (min 1 ((d - 1 : ℕ) / (2 : ℝ)) - 3 * δ)

end BoundaryLayers
