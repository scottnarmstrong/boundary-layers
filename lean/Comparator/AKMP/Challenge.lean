/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

/-!
# Boundary layers in periodic homogenization: the theorem of Armstrong, Kuusi, Mourrat and Prange

S. Armstrong, T. Kuusi, J.-C. Mourrat and C. Prange, *Quantitative analysis of boundary layers in periodic homogenization*,
arXiv:1607.06716v2, Theorem 1 (`AKMP.Theorem11`): the homogenized Dirichlet data, their regularity, and the rates in `L^q`.

The file imports only Mathlib. It defines every notion which the statements use and states the theorems; the only `sorry`s are
those in place of their proofs, which are in `Solution.lean`. The definitions and statements are copied word for word from the
library, from the files named above each part. `docs/theorems.md` explains them, and `docs/differences.md` lists the
differences from the printed theorems.
-/

@[expose] public section

noncomputable section

namespace BoundaryLayersComparator

/-! ## From `BoundaryLayers/Defs/Main/Geometry.lean` -/

section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal NNReal Topology

variable {d m : ℕ} {ι : Type*}

/-- Finite real coordinate vectors with the Euclidean norm. AKMP, Section 1.2. -/
abbrev Vec (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι

/-- Ambient Euclidean space of dimension d. AKMP, (1.2). -/
abbrev Point (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Euclidean space of m system components. SZ16, (1.2). -/
abbrev Value (m : ℕ) := Vec (Fin m)

/-- A vector-valued field on ambient space. SZ16, (1.2). -/
abbrev Field (d m : ℕ) := Point d → Value m

/-- Assemble real coordinates into a Euclidean vector. AKMP, Section 1.2. -/
def vec [Fintype ι] (f : ι → ℝ) : Vec ι := WithLp.toLp 2 f

/-- The unit coordinate vector in direction i. AKMP, Section 1.2. -/
def basis (i : Fin d) : Point d := EuclideanSpace.single i 1

/-- Smoothness on an open neighborhood of the given set, including its boundary when the set is closed. SZ16,
Section 9. -/
def SmoothNear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Set E) (f : E → F) : Prop :=
  ∃ U : Set E, IsOpen U ∧ S ⊆ U ∧ ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) f U

/-- A nonempty bounded convex domain with a smooth defining function and an outward unit normal on its boundary.
The uniform quadratic supporting-plane inequality expresses positive curvature, the meaning of strict convexity
used here. AKMP, (1.2); SZ16, Theorem 1.1. -/
structure Domain (d : ℕ) where
  interior : Set (Point d)
  nonempty : interior.Nonempty
  bounded : Bornology.IsBounded interior
  convex : Convex ℝ interior
  normal : Point d → Point d
  smoothNormal : SmoothNear (frontier interior) normal
  definingFunction : ∃ ρ : Point d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) ρ ∧ interior = {x | ρ x < 0} ∧
    ∀ x ∈ frontier interior, ρ x = 0 ∧ ‖normal x‖ = 1 ∧
      ∃ c : ℝ, 0 < c ∧ ∀ v, fderiv ℝ ρ x v = c * inner ℝ (normal x) v
  uniformConvexity : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ frontier interior, ∀ y ∈ closure interior,
    c * ‖x - y‖ ^ 2 ≤ inner ℝ (normal x) (x - y)

/-- The topological boundary of the domain. AKMP, (1.2). -/
def boundary (Ω : Domain d) : Set (Point d) := frontier Ω.interior

/-- Euclidean-normalized Hausdorff measure of dimension d − 1 restricted to the boundary. AKMP, Section 1.2. -/
def surface (Ω : Domain d) : Measure (Point d) :=
  (Measure.euclideanHausdorffMeasure (d - 1)).restrict (boundary Ω)

/-- Lebesgue measure restricted to the interior. AKMP, Theorem 1. -/
def bulk (Ω : Domain d) : Measure (Point d) := volume.restrict Ω.interior

/-- Orthogonal projection onto the tangent plane when n is a unit normal. SZ17, (2.8). -/
def project (n v : Point d) : Point d := v - inner ℝ n v • n

/-- Embed integer coordinate vectors into Euclidean space. SZ17, (1.11). -/
def lattice (z : Fin d → ℤ) : Point d := vec fun i => (z i : ℝ)

/-- Period one in every coordinate. AKMP, (1.5). -/
def Periodic {F : Type*} (f : Point d → F) : Prop := ∀ y z, f (y + lattice z) = f y

/-- The half-open unit cube representing one period. SZ17, (1.2). -/
def cell (d : ℕ) : Set (Point d) := {y | ∀ i, y i ∈ Ico (0 : ℝ) 1}

/-- Torus integration realized as volume on the unit cube. SZ16, (1.7). -/
def torus (d : ℕ) : Measure (Point d) := volume.restrict (cell d)

/-- The integral over the unit cell, which has volume one. This formula requires integrability to represent a mean.
SZ16, (1.7). -/
def average {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Point d → F) : F := ∫ y, f y ∂torus d

end

/-! ## From `BoundaryLayers/Defs/Main/Cells.lean` -/

section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal NNReal Topology

variable {d m : ℕ} {ι : Type*}

/-- A real matrix acting on the m system components. SZ17, (2.13). -/
abbrev Block (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

/-- The coefficient blocks: entry (i,j,α,β) sends derivative j of component β to flux i of component α. SZ17, (1.1)
and Section 1. -/
abbrev Tensor (d m : ℕ) := Fin d → Fin d → Block m

/-- A spatially varying tensor of coefficient blocks. SZ17, Section 1. -/
abbrev Coeff (d m : ℕ) := Point d → Tensor d m

/-- An array of cell-corrector columns indexed by affine direction k and input component β. SZ17, Section 2. -/
abbrev Corrector (d m : ℕ) := Fin d → Fin m → Field d m

/-- The quadratic form of the tensor used by the divergence-form operator. SZ16, (1.4). -/
def energyForm (A : Coeff d m) (y : Point d) (ξ : Fin d → Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ α, ∑ β, ξ i α * A y i j α β * ξ j β

/-- The squared Euclidean norm of the full system gradient. SZ16, (1.4). -/
def gradientNormSq (ξ : Fin d → Fin m → ℝ) : ℝ :=
  ∑ i, ∑ α, (ξ i α) ^ 2

/-- Two-sided quadratic form bounds with positive parameter ell, without a symmetry assumption. Coercivity uses the
tensor of the operator, resolving the spatial index order in AKMP, (1.3). SZ16, (1.4); SZ17, (1.1). -/
def Elliptic (ell : ℝ) (A : Coeff d m) : Prop :=
  0 < ell ∧ ∀ y ξ, ell * gradientNormSq ξ ≤ energyForm A y ξ ∧
    energyForm A y ξ ≤ ell⁻¹ * gradientNormSq ξ

/-- Smoothness of every coefficient entry and periodicity in all spatial coordinates. SZ17, (1.2)–(1.3). -/
def SmoothCoefficients (A : Coeff d m) : Prop :=
  Periodic A ∧ ∀ i j α β, ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun y => A y i j α β)

/-- The adjoint tensor, interchanging both spatial indices and both system indices. SZ17, Section 2. -/
def adjoint (A : Coeff d m) : Coeff d m := fun y i j => (A y j i).transpose

/-- The derivative in coordinate direction i, expressed through the Fréchet derivative. SZ17, Section 1. -/
def derivCoord {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) (u : Point d → F) (x : Point d) : F := fderiv ℝ u x (basis i)

/-- Flux in direction i: sum over derivative index j and input component β. SZ16, (1.2). -/
def flux (A : Coeff d m) (u : Field d m) (i : Fin d) (x : Point d) : Value m :=
  vec fun α => ∑ j, ∑ β, A x i j α β * derivCoord j u x β

/-- The operator minus the divergence of the flux. SZ16, (1.2). -/
def ellipticOp (A : Coeff d m) (u : Field d m) (x : Point d) : Value m :=
  - ∑ i, derivCoord i (flux A u i) x

/-- Conormal derivative, obtained by contracting the flux with the outward unit normal. SZ16, (1.1). -/
def conormal (A : Coeff d m) (n : Point d) (u : Field d m) (x : Point d) : Value m :=
  ∑ i, n i • flux A u i x

/-- The rescaled coefficient A(x/ε) at positive scale ε. SZ17, Section 1. -/
def oscillating (A : Coeff d m) (ε : ℝ) : Coeff d m := fun x => A (ε⁻¹ • x)

/-- The affine cell field y_k e_β for direction k and input component β. SZ17, Section 2. -/
def affine (k : Fin d) (β : Fin m) (y : Point d) : Value m := y k • basis β

/-- The cell equations for smooth periodic zero-mean columns: the affine field plus its corrector is A-harmonic.
This predicate specifies the columns. SZ17, Section 2. -/
def IsCorrector (A : Coeff d m) (χ : Corrector d m) : Prop :=
  ∀ k β, ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (χ k β) ∧ Periodic (χ k β) ∧
    Integrable (χ k β) (torus d) ∧ average (χ k β) = 0 ∧
    ∀ y, ellipticOp A (fun z => affine k β z + χ k β z) y = 0

/-- The homogenized tensor formula, integrating the corrected flux over the cell. The first spatial index is the
flux direction. SZ17, Section 2. -/
def effective (A : Coeff d m) (χ : Corrector d m) : Tensor d m :=
  fun i k => Matrix.of fun α β =>
    average fun y => flux A (fun z => affine k β z + χ k β z) i y α

/-- The matrix obtained by contracting both spatial indices with n. SZ17, (2.13). -/
def normalBlock (A : Tensor d m) (n : Point d) : Block m :=
  Matrix.of fun α β => ∑ i, ∑ j, n i * A i j α β * n j

/-- The cell identities for given primal and adjoint correctors and effective tensor, including uniqueness,
integrable fluxes, the adjoint averaging identity, ellipticity and invertible unit-normal blocks. Existence is
asserted in the main theorems. SZ17, Section 2. -/
def HasCells (A : Coeff d m) (χ χstar : Corrector d m) (H : Tensor d m) : Prop :=
  IsCorrector A χ ∧ IsCorrector (adjoint A) χstar ∧
  (∀ χ', IsCorrector A χ' → χ' = χ) ∧
  (∀ χ', IsCorrector (adjoint A) χ' → χ' = χstar) ∧
  (∀ i k α β,
    Integrable (fun y => flux A (fun z => affine k β z + χ k β z) i y α) (torus d)) ∧
  (∀ i k α β,
    Integrable (fun y => flux (adjoint A) (fun z => affine k β z + χstar k β z) i y α)
      (torus d)) ∧
  H = effective A χ ∧
  (fun _ : Point d => effective (adjoint A) χstar) = adjoint (fun _ => H) ∧
  ∃ c > 0, Elliptic c (fun _ => H) ∧ ∀ n, ‖n‖ = 1 → IsUnit (normalBlock H n).det

end

/-! ## From `BoundaryLayers/Defs/Main/BoundaryNorms.lean` -/

section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal NNReal Topology

variable {d m : ℕ} {ι : Type*}

/-- Boundary input as a vector-valued function of slow position x and fast position y. AKMP, (1.1). -/
abbrev BoundaryInput (d : ℕ) (ι : Type*) [Fintype ι] := Point d × Point d → Vec ι

/-- Convert a real Lebesgue exponent to the extended nonnegative real exponent used for norms. AKMP, Theorem 1. -/
def exponent (p : ℝ) : ℝ≥0∞ := ENNReal.ofReal p

/-- The real-valued L^p norm formula, used with the corresponding membership condition. AKMP, Theorem 1. -/
def normLp {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    (p : ℝ) (μ : Measure X) (u : X → F) : ℝ := lpNorm u (exponent p) μ

/-- Weak L^p membership: almost-everywhere strong measurability and a distribution bound C t^(−p) for positive t.
AKMP, Proposition 6.4. -/
def WeakLp {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    (p : ℝ) (μ : Measure X) (u : X → F) : Prop :=
  AEStronglyMeasurable u μ ∧ ∃ C : ℝ≥0, ∀ t : ℝ, 0 < t →
    μ {x | t < ‖u x‖} ≤ (C : ℝ≥0∞) * ENNReal.ofReal (t ^ (-p))

/-- Standard surface Sobolev integrand for W^{s,1}, with exponent d − 1 + s in the denominator. AKMP,
Proposition 6.4. -/
def boundaryFractionalIntegrand [Fintype ι] (s : ℝ) (u : Point d → Vec ι)
    (xy : Point d × Point d) : ℝ :=
  ‖u xy.1 - u xy.2‖ / dist xy.1 xy.2 ^ ((d : ℝ) - 1 + s)

/-- Membership in boundary W^{s,1}, requiring integrability of the field and the Slobodeckij integrand on the
product surface. AKMP, Proposition 6.4. -/
def BoundaryWsOne [Fintype ι] (Ω : Domain d) (s : ℝ) (u : Point d → Vec ι) : Prop :=
  Integrable u (surface Ω) ∧
  Integrable (boundaryFractionalIntegrand s u) ((surface Ω).prod (surface Ω))

/-- Surface divergence as the trace of the derivative restricted to tangential directions. SZ16, Section 1. -/
def surfaceDiv (Ω : Domain d) (X : Point d → Point d) (x : Point d) : ℝ :=
  ∑ i, inner ℝ (project (Ω.normal x) (basis i)) (derivCoord i X x)

/-- Extract the ambient gradient row for output component α. SZ17, Section 2. -/
def row [Fintype ι] (G : Vec (ι × Fin d)) (α : ι) : Point d := vec fun i => G (α, i)

/-- Project an ambient test vector field onto the tangent plane at each boundary point. SZ17, Section 2. -/
def tangentField (Ω : Domain d) (Y : Point d → Point d) (x : Point d) : Point d :=
  project (Ω.normal x) (Y x)

/-- The weak tangential gradient, with one tangent row for each output component, specified by surface integration
by parts against smooth projected tests. Both field and gradient are integrable. SZ17, Section 2. -/
def TangentialGradient [Fintype ι] (Ω : Domain d) (u : Point d → Vec ι)
    (G : Point d → Vec (ι × Fin d)) : Prop :=
  Integrable u (surface Ω) ∧ Integrable G (surface Ω) ∧
  (∀ᵐ x ∂surface Ω, ∀ α, inner ℝ (row (G x) α) (Ω.normal x) = 0) ∧
  ∀ α (Y : Point d → Point d), ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) Y →
    Integrable (fun x => u x α * surfaceDiv Ω (tangentField Ω Y) x) (surface Ω) ∧
    Integrable (fun x => inner ℝ (row (G x) α) (tangentField Ω Y x)) (surface Ω) ∧
    (∫ x, u x α * surfaceDiv Ω (tangentField Ω Y) x ∂surface Ω) =
      -(∫ x, inner ℝ (row (G x) α) (tangentField Ω Y x) ∂surface Ω)

/-- Smoothness in both arguments and period one in the fast argument. AKMP, (1.4)–(1.5). -/
def SmoothDatum [Fintype ι] (g : BoundaryInput d ι) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) g ∧ ∀ x, Periodic (fun y => g (x, y))

/-- The oscillating boundary datum g(x,x/ε), for positive ε. AKMP, (1.1). -/
def diagonalDatum [Fintype ι] (g : BoundaryInput d ι) (ε : ℝ) (x : Point d) : Vec ι :=
  g (x, ε⁻¹ • x)

end

/-! ## From `BoundaryLayers/Defs/Main/Problems.lean` -/

section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal NNReal Topology

variable {d m : ℕ} {ι : Type*}

/-- Classical homogeneous Dirichlet solution, smooth on a neighborhood of the closed domain, with the prescribed
trace. AKMP, (1.1); SZ16, (1.10). -/
def ClassicalDirichlet (Ω : Domain d) (A : Coeff d m) (g u : Field d m) : Prop :=
  SmoothNear (closure Ω.interior) u ∧ EqOn (ellipticOp A u) 0 Ω.interior ∧
  EqOn u g (boundary Ω)

/-- Bounded Dirichlet solution of the constant-coefficient problem by transposition. Against smooth adjoint tests
vanishing on the boundary, the volume integral equals minus the pairing of the datum with the outward adjoint
conormal. AKMP, (1.7). -/
def BoundedDirichlet (Ω : Domain d) (H : Tensor d m) (g u : Field d m) : Prop :=
  MemLp g ⊤ (surface Ω) ∧ MemLp u ⊤ (bulk Ω) ∧
  ∀ φ : Field d m, SmoothNear (closure Ω.interior) φ → EqOn φ 0 (boundary Ω) →
    Integrable (fun x => inner ℝ (u x) (ellipticOp (adjoint (fun _ => H)) φ x)) (bulk Ω) ∧
    Integrable (fun x => inner ℝ (g x)
      (conormal (adjoint (fun _ => H)) (Ω.normal x) φ x)) (surface Ω) ∧
    (∫ x, inner ℝ (u x) (ellipticOp (adjoint (fun _ => H)) φ x) ∂bulk Ω) =
      -(∫ x, inner ℝ (g x) (conormal (adjoint (fun _ => H)) (Ω.normal x) φ x) ∂surface Ω)

end

/-! ## From `BoundaryLayers/Defs/Main/Layers.lean` -/

section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal NNReal Topology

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

end

/-! ## From `BoundaryLayers/Defs/Main/Convergence.lean` -/

section

open MeasureTheory Set
open scoped BigOperators ENNReal ContDiff

variable {d m : ℕ}

/-- Existence and uniqueness almost everywhere of a bounded homogenized Dirichlet solution and existence and
uniqueness on the closure of classical microscopic solutions at every 0 < ε ≤ 1. AKMP, (1.1) and (1.7). -/
def DirichletProblems (Ω : Domain d) (A : Coeff d m) (H : Tensor d m)
    (g : BoundaryInput d (Fin m)) (gbar : Field d m) : Prop :=
  (∃ u₀, BoundedDirichlet Ω H gbar u₀ ∧
    ∀ v, BoundedDirichlet Ω H gbar v → v =ᵐ[bulk Ω] u₀) ∧
  ∀ ε ∈ Ioc (0 : ℝ) 1, ∃ u, ClassicalDirichlet Ω (oscillating A ε) (diagonalDatum g ε) u ∧
    ∀ v, ClassicalDirichlet Ω (oscillating A ε) (diagonalDatum g ε) v →
      EqOn v u (closure Ω.interior)

/-- For each real q ≥ 2 and loss δ > 0, a positive constant independent of 0 < ε ≤ 1 and of the solutions bounds
the qth power of the L^q error by C ε^(base−δ), with L^q membership. AKMP, Theorem 1 and (1.9). -/
def DirichletRate (Ω : Domain d) (A : Coeff d m) (H : Tensor d m)
    (g : BoundaryInput d (Fin m)) (gbar : Field d m) (base : ℝ) : Prop :=
  ∀ q δ : ℝ, 2 ≤ q → 0 < δ → ∃ C > 0,
  ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ u u₀,
    ClassicalDirichlet Ω (oscillating A ε) (diagonalDatum g ε) u →
    BoundedDirichlet Ω H gbar u₀ →
    MemLp (fun x => u x - u₀ x) (exponent q) (bulk Ω) ∧
      (normLp q (bulk Ω) (fun x => u x - u₀ x)) ^ q ≤ C * ε ^ (base - δ)

/-- Base exponents of the powered L^q error: 1/3 for d = 2, 2/3 for d = 3, and 1 above dimension three. AKMP,
Theorem 1. -/
def akmpBase (d : ℕ) : ℝ := if d = 2 then 1 / 3 else if d = 3 then 2 / 3 else 1

end

/-! ## From `BoundaryLayers/Statements/Main/AKMP.lean` -/

section

open MeasureTheory Set
open scoped BigOperators ENNReal ContDiff

/-- AKMP, Theorem 1: existence of cell objects, bounded effective Dirichlet data and unique solutions, fractional
W^{s,1} regularity for 0 < s < 2/3 in the plane and weak L^{2(d−1)/3} tangential gradient above it. The powered L^q
error for real q ≥ 2 has base 1/3, 2/3 or 1 in dimensions two, three or higher, with any positive loss and 0 < ε ≤
1. The proof uses the inward tangent half-space and the operator tensor for coercivity, as well as the explicit
data formula (6.13). -/
def AKMP.Theorem11.Stmt : Prop :=
  ∀ (d m : ℕ), 2 ≤ d → 0 < m →
  ∀ (ell : ℝ), ell < 1 → ∀ (Ω : Domain d) (A : Coeff d m) (g : BoundaryInput d (Fin m)),
    Elliptic ell A → SmoothCoefficients A → SmoothDatum g →
    ∃ χ χstar H gbar, HasCells A χ χstar H ∧
      DirichletData Ω A H χstar g gbar ∧ DirichletProblems Ω A H g gbar ∧
      (d = 2 → ∀ s : ℝ, 0 < s → s < 2 / 3 → BoundaryWsOne Ω s gbar) ∧
      (2 < d → ∃ G, TangentialGradient Ω gbar G ∧ WeakLp (2 * ((d : ℝ) - 1) / 3)
        (surface Ω) G) ∧
      DirichletRate Ω A H g gbar (akmpBase d)

end

/-! ## The theorems. The proofs are in `Solution.lean`. -/

theorem AKMP.Theorem11.proof : AKMP.Theorem11.Stmt := sorry

end BoundaryLayersComparator
