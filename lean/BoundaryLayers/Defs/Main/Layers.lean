/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Problems

/-! Inward half-space problems and the boundary data formulas. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal NNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ} {ι : Type*}

/-- A lifted field depending on ambient phase θ and inward depth t. SZ17, (2.7)–(2.8). -/
abbrev LiftFunction (d m : ℕ) := Point d × ℝ → Value m
/-- One lifted corrector column for each affine direction and input system component. SZ17, (2.12). -/
abbrev CylinderCorrector (d m : ℕ) := Fin d → Fin m → LiftFunction d m

/-- The closed phase-depth cylinder t ≥ 0, with phase in ambient Euclidean space. SZ17, (2.7). -/
def cylinder (d : ℕ) : Set (Point d × ℝ) := {z | 0 ≤ z.2}

/-- Product measure on one phase cell and positive inward depth. SZ17, (2.9). -/
def cylinderMeasure (d : ℕ) : Measure (Point d × ℝ) :=
  (torus d).prod (volume.restrict (Ioi 0))

/-- The lifted derivative in ambient direction i, given by the i-th coordinate of P_n ∇θ − n ∂t for outward unit
normal n. SZ17, (2.8). -/
def liftDeriv (n : Point d) (i : Fin d) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (v : Point d × ℝ → F)
    (z : Point d × ℝ) : F :=
  fderiv ℝ v z (project n (basis i), -n i)

/-- Lifted flux in direction i with derivative index j and coefficient evaluated at θ − tn, the phase at inward
depth t. SZ17, (2.7)–(2.8). -/
def liftFlux (A : Coeff d m) (n : Point d) (v : LiftFunction d m) (i : Fin d)
    (z : Point d × ℝ) : Value m :=
  vec fun α => ∑ j, ∑ β, A (z.1 - z.2 • n) i j α β * liftDeriv n j v z β

/-- The smooth periodic lifted energy class: periodicity at each nonnegative depth and square integrability of the
lifted gradient and all its derivatives. SZ17, Lemma 2.3. -/
def LiftClass (n : Point d) (v : LiftFunction d m) : Prop :=
  SmoothNear (cylinder d) v ∧
  (∀ t ≥ 0, Periodic (fun θ => v (θ, t))) ∧
  ∀ i r, MemLp (iteratedFDeriv ℝ r (liftDeriv n i v)) 2 (cylinderMeasure d)

/-- The homogeneous divergence equation for the lifted flux at every positive depth. SZ17, (2.7). -/
def LiftEquation (A : Coeff d m) (n : Point d) (v : LiftFunction d m) : Prop :=
  ∀ θ (t : ℝ), 0 < t → (∑ i, liftDeriv n i (liftFlux A n v i) (θ, t)) = 0

/-- A lifted Dirichlet solution in the smooth periodic energy class with prescribed phase trace at depth zero.
SZ17, (2.7). -/
def DirichletLift (A : Coeff d m) (n : Point d) (φ : Field d m)
    (v : LiftFunction d m) : Prop :=
  LiftClass n v ∧ LiftEquation A n v ∧ ∀ θ, v (θ, 0) = φ θ

/-- A unit normal satisfying the lattice projection lower bound κ |z|^(−2) for all nonzero integer vectors z, with
some κ > 0. SZ17, (1.11); SZ16, (3.3). -/
def Diophantine (n : Point d) : Prop :=
  ‖n‖ = 1 ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ z : Fin d → ℤ, z ≠ 0 →
    κ * ‖lattice z‖ ^ (-2 : ℝ) ≤ ‖project n (lattice z)‖

/-- A lifted Neumann solution in the energy class with bounded values, square-integrable full phase derivatives,
zero mean trace and prescribed outward conormal at depth zero. SZ17, (3.3) and Lemma 3.1. -/
def NeumannLift (A : Coeff d m) (n : Point d) (b : Field d m)
    (v : LiftFunction d m) : Prop :=
  LiftClass n v ∧ LiftEquation A n v ∧ MemLp v ⊤ (cylinderMeasure d) ∧
  (∀ i, MemLp (fun (z : Point d × ℝ) => fderiv ℝ v z (basis i, 0))
    2 (cylinderMeasure d)) ∧
  Integrable (fun θ => v (θ, 0)) (torus d) ∧ average (fun θ => v (θ, 0)) = 0 ∧
  ∀ θ, (∑ i, n i • liftFlux A n v i (θ, 0)) = b θ

/-- Adjoint Dirichlet layer columns for a unit outward normal: each trace cancels its adjoint cell corrector and
the solution is unique on the closed cylinder. SZ17, (2.12); AKMP, Definition 6.2. -/
def DirichletLayers (A : Coeff d m) (χstar : Corrector d m) (n : Point d)
    (V : CylinderCorrector d m) : Prop :=
  ‖n‖ = 1 ∧
  ∀ k β, DirichletLift (adjoint A) n (fun θ => -χstar k β θ) (V k β) ∧
    ∀ W, DirichletLift (adjoint A) n (fun θ => -χstar k β θ) W →
      EqOn W (V k β) (cylinder d)

/-- The normal slope matrix of the adjoint affine-plus-corrector field. The depth derivative is subtracted because
depth increases inward. SZ17, (2.13); AKMP, (6.13). -/
def normalSlope (χstar : Corrector d m) (V : CylinderCorrector d m)
    (n : Point d) (θ : Point d) : Block m :=
  1 + Matrix.of fun α β => ∑ k, n k *
    (fderiv ℝ (χstar k β) θ n α - fderiv ℝ (V k β) (θ, 0) (0, 1) α)

/-- Transpose the microscopic adjoint normal flux and multiply on the left by the inverse primal homogenized normal
block. This gives the corrected matrix order in SZ17, (2.13), with the inward-side convention of AKMP, (6.13). -/
def dirichletMultiplier (A : Coeff d m) (H : Tensor d m)
    (χstar : Corrector d m) (V : CylinderCorrector d m) (n θ : Point d) : Block m :=
  (normalBlock H n)⁻¹ * (normalSlope χstar V n θ).transpose * normalBlock (A θ) n

/-- Apply the Dirichlet multiplier to the microscopic datum at a given phase. AKMP, (6.13). -/
def dirichletIntegrand (A : Coeff d m) (H : Tensor d m)
    (χstar : Corrector d m) (V : CylinderCorrector d m)
    (n : Point d) (g : Field d m) (θ : Point d) : Value m :=
  vec fun α => (dirichletMultiplier A H χstar V n θ).mulVec (fun β => g θ β) α

/-- Characterize bounded effective Dirichlet data at every boundary point by an integrable phase average of the
multiplier times the datum, with invertible normal block and existing unique adjoint layers. AKMP, (6.13); SZ17,
(2.13). -/
def DirichletData (Ω : Domain d) (A : Coeff d m) (H : Tensor d m)
    (χstar : Corrector d m) (g : BoundaryInput d (Fin m)) (gbar : Field d m) : Prop :=
  MemLp gbar ⊤ (surface Ω) ∧
  ∀ x ∈ boundary Ω, IsUnit (normalBlock H (Ω.normal x)).det ∧ ∃ V,
    DirichletLayers A χstar (Ω.normal x) V ∧
    Integrable (dirichletIntegrand A H χstar V (Ω.normal x) (fun θ => g (x, θ))) (torus d) ∧
    gbar x = average (dirichletIntegrand A H χstar V (Ω.normal x) (fun θ => g (x, θ)))

/-- The outward conormal prescribed for an adjoint layer column is minus the normal component of the adjoint cell
flux defect. SZ16, (1.14); SZ17, (3.7). -/
def neumannLiftDatum (A : Coeff d m) (H : Tensor d m) (χstar : Corrector d m)
    (n : Point d) (k : Fin d) (β : Fin m) (θ : Point d) : Value m :=
  vec fun α => ∑ i, n i *
    (H k i β α - flux (adjoint A) (fun y => affine k β y + χstar k β y) i θ α)

/-- Adjoint Neumann layer columns at a Diophantine outward normal, with normalized trace mean and uniqueness on the
cylinder. SZ17, (3.7) and Lemma 3.1. -/
def NeumannLayers (A : Coeff d m) (H : Tensor d m) (χstar : Corrector d m)
    (n : Point d) (V : CylinderCorrector d m) : Prop :=
  Diophantine n ∧
  ∀ k β, NeumannLift (adjoint A) n (neumannLiftDatum A H χstar n k β) (V k β) ∧
    ∀ W, NeumannLift (adjoint A) n (neumannLiftDatum A H χstar n k β) W →
      EqOn W (V k β) (cylinder d)

/-- The integrand for the effective Neumann test covector in direction k. Pair the microscopic array with
tangential derivatives of the affine field plus adjoint cell and layer correctors. SZ16, (6.2). -/
def neumannMeanIntegrand (χstar : Corrector d m) (V : CylinderCorrector d m)
    (n : Point d) (g : Point d → Vec (NeumannIndex d m)) (k : Fin d) (θ : Point d) :
    Value m :=
  vec fun β => ∑ i, ∑ j, ∑ α, g θ (i, j, α) *
    (fderiv ℝ (fun y => affine k β y + χstar k β y + V k β (y, 0))
      θ (tangent n i j)) α

/-- The effective Neumann prefactor (sum_i n_i H_ji) H_nn^(-1), obtained by transposing the full adjoint product.
This corrects the spatial and component order in SZ16, (6.9), and SZ17, (3.6). -/
def neumannPrefactor (H : Tensor d m) (n : Point d) (j : Fin d) : Block m :=
  (∑ i, n i • H j i) * (normalBlock H n)⁻¹

/-- Characterize bounded effective Neumann arrays by the corrected phase averages at all Diophantine boundary
points, asserting that these have full surface measure, with invertible normal block and existing unique layers.
SZ16, (6.2) and (6.9); SZ17, (3.6). -/
def NeumannData (Ω : Domain d) (A : Coeff d m) (H : Tensor d m)
    (χstar : Corrector d m) (g : BoundaryInput d (NeumannIndex d m))
    (gbar : Point d → Vec (NeumannIndex d m)) : Prop :=
  MemLp gbar ⊤ (surface Ω) ∧ (∀ᵐ x ∂surface Ω, Diophantine (Ω.normal x)) ∧
  ∀ x ∈ boundary Ω, Diophantine (Ω.normal x) →
    IsUnit (normalBlock H (Ω.normal x)).det ∧ ∃ V,
    NeumannLayers A H χstar (Ω.normal x) V ∧
    (∀ k, Integrable (neumannMeanIntegrand χstar V (Ω.normal x) (fun θ => g (x, θ)) k)
      (torus d)) ∧
    ∀ j k γ, gbar x (j, k, γ) = (neumannPrefactor H (Ω.normal x) j).mulVec
      (fun β => average (neumannMeanIntegrand χstar V (Ω.normal x) (fun θ => g (x, θ)) k) β) γ

end BoundaryLayers
