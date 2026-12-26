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
# Boundary layers in periodic homogenization: the theorems of Shen and Zhuge on Neumann problems

Z. Shen and J. Zhuge, *Boundary layers in periodic homogenization of Neumann problems*, arXiv:1610.05273v2.

* `SZ16.Theorem12`: Theorem 1.2, regularity of the homogenized Dirichlet data and the optimal rates for `d = 2, 3`.
* `SZ16.Theorem11`: Theorem 1.1, the Neumann problem for `d ≥ 3`, with the means of the zeroth-order data subtracted.
* `SZ16.Theorem11Compatible`: Solution and rate clauses of Theorem 1.1 for data which satisfy the compatibility condition, without subtraction.
* `SZ16.Theorem91`: Theorem 9.1, the higher-order rate for the Neumann problem with data which do not oscillate.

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

/-- The tangential vector n_i e_j − n_j e_i for the outward normal n. SZ16, (1.1). -/
def tangent (n : Point d) (i j : Fin d) : Point d :=
  n i • basis j - n j • basis i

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

/-- The two spatial indices i,j of a tangential flux array, followed by its system component. SZ16, (1.1). -/
abbrev NeumannIndex (d m : ℕ) := Fin d × Fin d × Fin m

/-- Boundary input as a vector-valued function of slow position x and fast position y. AKMP, (1.1). -/
abbrev BoundaryInput (d : ℕ) (ι : Type*) [Fintype ι] := Point d × Point d → Vec ι

/-- Convert a real Lebesgue exponent to the extended nonnegative real exponent used for norms. AKMP, Theorem 1. -/
def exponent (p : ℝ) : ℝ≥0∞ := ENNReal.ofReal p

/-- The real-valued L^p norm formula, used with the corresponding membership condition. AKMP, Theorem 1. -/
def normLp {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    (p : ℝ) (μ : Measure X) (u : X → F) : ℝ := lpNorm u (exponent p) μ

/-- Membership in L^p together with an upper bound for the norm. SZ16, (1.8). -/
def LpBound {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    (p : ℝ) (μ : Measure X) (u : X → F) (B : ℝ) : Prop :=
  MemLp u (exponent p) μ ∧ normLp p μ u ≤ B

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

/-- A bound for the inhomogeneous W^{s,1} norm, the sum of the L^1 norm and the Slobodeckij integral. AKMP,
Proposition 6.4 and Remark 6.5. -/
def BoundaryWsOneBound [Fintype ι] (Ω : Domain d) (s : ℝ) (u : Point d → Vec ι)
    (B : ℝ) : Prop :=
  BoundaryWsOne Ω s u ∧
  (∫ x, ‖u x‖ ∂surface Ω) +
    (∫ xy, boundaryFractionalIntegrand s u xy ∂(surface Ω).prod (surface Ω)) ≤ B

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

/-- Membership in W^{1,p} with the inhomogeneous norm (L^p norm of the field plus L^p norm of its weak tangential
gradient) bounded by B. SZ17, (1.8)–(1.9). -/
def BoundaryWOneBound [Fintype ι] (Ω : Domain d) (p : ℝ)
    (u : Point d → Vec ι) (B : ℝ) : Prop :=
  MemLp u (exponent p) (surface Ω) ∧ ∃ G, TangentialGradient Ω u G ∧
    MemLp G (exponent p) (surface Ω) ∧
    normLp p (surface Ω) u + normLp p (surface Ω) G ≤ B

/-- Smoothness in both arguments and period one in the fast argument. AKMP, (1.4)–(1.5). -/
def SmoothDatum [Fintype ι] (g : BoundaryInput d ι) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) g ∧ ∀ x, Periodic (fun y => g (x, y))

/-- The oscillating boundary datum g(x,x/ε), for positive ε. AKMP, (1.1). -/
def diagonalDatum [Fintype ι] (g : BoundaryInput d ι) (ε : ℝ) (x : Point d) : Vec ι :=
  g (x, ε⁻¹ • x)

/-- The set of values of the norm of g(x,y) as x ranges over the boundary with y fixed. SZ17, (1.8). -/
def boundaryValues [Fintype ι] (Ω : Domain d) (g : BoundaryInput d ι) (y : Point d) :
    Set ℝ :=
  (fun x => ‖g (x, y)‖) '' boundary Ω

/-- The set of norms of the slow tangential derivative at fixed fast position, using Euclidean gradient rows. SZ17,
(1.8). -/
def boundaryDerivativeValues [Fintype ι] (Ω : Domain d)
    (g : BoundaryInput d ι) (y : Point d) : Set ℝ :=
  (fun x => ‖vec (fun (b : ι × Fin d) =>
    (fderiv ℝ (fun z => g (z, y)) x (project (Ω.normal x) (basis b.2))) b.1)‖) '' boundary Ω

/-- The boundary is nonempty and both sets used for the slow C¹ norm are bounded above for each fast position in
the cell. SZ17, (1.8). -/
def HasBoundaryC1Sizes [Fintype ι] (Ω : Domain d) (g : BoundaryInput d ι) : Prop :=
  (boundary Ω).Nonempty ∧
    ∀ y ∈ cell d, BddAbove (boundaryValues Ω g y) ∧ BddAbove (boundaryDerivativeValues Ω g y)

/-- The slow C¹ norm formula: the sum of the suprema of the field norm and tangential derivative norm at fixed fast
position. SZ17, (1.8). -/
def c1Size [Fintype ι] (Ω : Domain d) (g : BoundaryInput d ι) (y : Point d) : ℝ :=
  sSup (boundaryValues Ω g y) + sSup (boundaryDerivativeValues Ω g y)

/-- The supremum over the fast cell of the slow C¹ norm. SZ16, (1.9) and (1.17). -/
def supC1 [Fintype ι] (Ω : Domain d) (g : BoundaryInput d ι) : ℝ :=
  sSup (c1Size Ω g '' cell d)

/-- An entrywise uniform C^k bound on the fast cell, for Fréchet derivatives of orders zero through k. SZ17,
Theorems 1.1 and 1.2. -/
def CoefficientBound (k : ℕ) (M : ℝ) (A : Coeff d m) : Prop :=
  ∀ r ≤ k, ∀ y ∈ cell d, ∀ i j α β,
    ‖iteratedFDeriv ℝ r (fun z => A z i j α β) y‖ ≤ M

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

/-- Classical Neumann solution with volume source F, outward conormal g, smoothness near the closed domain and zero
volume mean. SZ16, (1.1) and (9.1). -/
def ClassicalNeumann (Ω : Domain d) (A : Coeff d m) (F g u : Field d m) : Prop :=
  SmoothNear (closure Ω.interior) u ∧ EqOn (ellipticOp A u) F Ω.interior ∧
  (∀ x ∈ boundary Ω, conormal A (Ω.normal x) u x = g x) ∧
  Integrable u (bulk Ω) ∧ ∫ x, u x ∂bulk Ω = 0

/-- An L² field with L² weak coordinate derivatives, characterized by integration by parts against smooth compactly
supported interior tests. SZ16, Section 1. -/
def HasWeakGradient (Ω : Domain d) (u : Field d m) (D : Fin d → Field d m) : Prop :=
  MemLp u 2 (bulk Ω) ∧ (∀ i, MemLp (D i) 2 (bulk Ω)) ∧
  ∀ i (φ : Field d m), ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ → tsupport φ ⊆ Ω.interior →
    Integrable (fun x => inner ℝ (u x) (derivCoord i φ x)) (bulk Ω) ∧
    Integrable (fun x => inner ℝ (D i x) (φ x)) (bulk Ω) ∧
    (∫ x, inner ℝ (u x) (derivCoord i φ x) ∂bulk Ω) =
      -(∫ x, inner ℝ (D i x) (φ x) ∂bulk Ω)

/-- Pair the flux formed from a weak gradient D with a test gradient, contracting derivative index j with H_ij.
SZ16, Section 1. -/
def weakFluxPairing (H : Tensor d m) (D : Fin d → Field d m) (φ : Field d m)
    (x : Point d) : ℝ :=
  ∑ i, ∑ j, ∑ α, ∑ β, H i j α β * D j x β * derivCoord i φ x α

/-- A zero-volume-mean variational H¹ Neumann solution with L² source F. The flux tested against gradients equals
the volume source pairing plus the boundary functional b. SZ16, (1.6) and (9.3). -/
def WeakNeumann (Ω : Domain d) (H : Tensor d m) (F : Field d m)
    (b : Field d m → ℝ) (u : Field d m) : Prop :=
  MemLp F 2 (bulk Ω) ∧ Integrable u (bulk Ω) ∧ (∫ x, u x ∂bulk Ω) = 0 ∧
  ∃ D, HasWeakGradient Ω u D ∧
    ∀ φ : Field d m, SmoothNear (closure Ω.interior) φ →
      Integrable (fun x => inner ℝ (F x) (φ x)) (bulk Ω) ∧
      Integrable (fun x => weakFluxPairing H D φ x) (bulk Ω) ∧
      (∫ x, weakFluxPairing H D φ x ∂bulk Ω) =
        (∫ x, inner ℝ (F x) (φ x) ∂bulk Ω) + b φ

/-- Sum of tangential derivatives of array components g_ij along n_i e_j − n_j e_i. For oscillating data the
derivative acts on the whole diagonal datum. SZ16, (1.1). -/
def TangentialDatum (Ω : Domain d) (g : Point d → Vec (NeumannIndex d m))
    (x : Point d) : Value m :=
  vec fun α => ∑ i, ∑ j, (fderiv ℝ g x (tangent (Ω.normal x) i j)) (i, j, α)

/-- The boundary functional for zero-order load g0 and the tangential derivative of an array g, integrated by parts
onto the smooth test. SZ16, (1.6) and Section 6. -/
def neumannBoundary (Ω : Domain d) (g0 : Field d m)
    (g : Point d → Vec (NeumannIndex d m)) (φ : Field d m) : ℝ :=
  (∫ x, inner ℝ (g0 x) (φ x) ∂surface Ω) -
    ∫ x, ∑ i, ∑ j, ∑ α, g x (i, j, α) *
      (fderiv ℝ φ x (tangent (Ω.normal x) i j)) α ∂surface Ω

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

end

/-! ## From `BoundaryLayers/Defs/Main/HigherOrder.lean` -/

section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal NNReal Topology

variable {d m : ℕ} {ι : Type*}

/-- The corrected microscopic cell flux minus its homogenized column. SZ16, (9.5). -/
def fluxDefect (A : Coeff d m) (H : Tensor d m) (χ : Corrector d m)
    (i k : Fin d) (β : Fin m) (y : Point d) : Value m :=
  flux A (fun z => affine k β z + χ k β z) i y - vec fun α => H i k α β

/-- The array of flux-potential columns, with the first two indices reserved for the skew pair. SZ16, (9.6). -/
abbrev FluxPotential (d m : ℕ) := Fin d → Fin d → Corrector d m

/-- Second cell-corrector columns indexed by two spatial directions and an input component. SZ16, (9.7). -/
abbrev SecondCorrector (d m : ℕ) := Fin d → Corrector d m

/-- Smooth periodic zero-mean skew flux potentials whose divergence in the first index gives the flux defect. SZ16,
(9.6). -/
def HasFluxPotential (A : Coeff d m) (H : Tensor d m) (χ : Corrector d m)
    (Φ : FluxPotential d m) : Prop :=
  (∀ l i k β, ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (Φ l i k β) ∧ Periodic (Φ l i k β) ∧
    Integrable (Φ l i k β) (torus d) ∧ average (Φ l i k β) = 0 ∧
    Φ l i k β = -(Φ i l k β)) ∧
  ∀ i k β y, fluxDefect A H χ i k β y = ∑ l, derivCoord l (Φ l i k β) y

/-- The flux contribution A_iℓ χ_k from the slow derivative of the first corrector. SZ16, (9.7). -/
def secondFlux (A : Coeff d m) (χ : Corrector d m) (i k l : Fin d)
    (β : Fin m) (y : Point d) : Value m :=
  vec fun α => ∑ γ, A y i l α γ * χ k β y γ

/-- The second-order cell equations for smooth periodic zero-mean columns, with source given by the flux defect
plus the divergence of the first-corrector flux. SZ16, (9.7). -/
def HasSecondCorrectors (A : Coeff d m) (H : Tensor d m) (χ : Corrector d m)
    (ψ : SecondCorrector d m) : Prop :=
  ∀ k l β, ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (ψ k l β) ∧ Periodic (ψ k l β) ∧
    Integrable (ψ k l β) (torus d) ∧ average (ψ k l β) = 0 ∧
    ∀ y, ellipticOp A (ψ k l β) y =
      fluxDefect A H χ k l β y + ∑ i, derivCoord i (secondFlux A χ i k l β) y

/-- The microscopic third-order coefficient: flux potential minus first- and second-corrector flux terms in the
indicated index order. SZ16, (9.10). -/
def thirdOrderIntegrand (A : Coeff d m) (χ : Corrector d m) (Φ : FluxPotential d m)
    (ψ : SecondCorrector d m) (k i l : Fin d) (α β : Fin m) (y : Point d) : ℝ :=
  Φ k i l β y α - secondFlux A χ i k l β y α - flux A (ψ k l β) i y α

/-- The cell average defining the third-order tensor. SZ16, (9.10). -/
def thirdOrderCoefficient (A : Coeff d m) (χ : Corrector d m) (Φ : FluxPotential d m)
    (ψ : SecondCorrector d m) (k i l : Fin d) : Block m :=
  Matrix.of fun α β => average (thirdOrderIntegrand A χ Φ ψ k i l α β)

/-- The negative contraction of the averaged third-order tensor with third derivatives of the leading solution.
SZ16, (9.3). -/
def higherSource (c : Fin d → Fin d → Fin d → Block m) (u : Field d m)
    (x : Point d) : Value m :=
  vec fun α => - ∑ k, ∑ i, ∑ l, ∑ β,
    c k i l α β * derivCoord k (derivCoord i (derivCoord l u)) x β

/-- The first-order oscillating corrector term χ(x/ε) applied to the gradient of u, before multiplication by ε.
SZ16, (9.2). -/
def firstOrderTerm (χ : Corrector d m) (ε : ℝ) (u : Field d m) (x : Point d) : Value m :=
  ∑ k, ∑ β, derivCoord k u x β • χ k β (ε⁻¹ • x)

/-- The sum of essential suprema on the interior of Fréchet derivatives of orders zero through k. SZ16, (9.2) and
(9.4). -/
def smoothWInfty (Ω : Domain d) (k : ℕ) (u : Field d m) : ℝ :=
  ∑ r ∈ Finset.range (k + 1), lpNorm (iteratedFDeriv ℝ r u) ⊤ (bulk Ω)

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

/-- Base exponents of the unpowered L² error: 1/4 in the plane and 1/2 otherwise. SZ16, (1.8) and (1.18); PROOF
§6.4 for planar Neumann convergence. -/
def lowDimensionalBase (d : ℕ) : ℝ := if d = 2 then 1 / 4 else 1 / 2

/-- In dimensions two and three, the L² Dirichlet error is bounded by C ε^(base−σ) for every σ > 0, with C uniform
in 0 < ε < 1 and in the solutions. SZ16, (1.18). -/
def LowDimensionalRate (Ω : Domain d) (A : Coeff d m) (H : Tensor d m)
    (g : BoundaryInput d (Fin m)) (gbar : Field d m) : Prop :=
  (d = 2 ∨ d = 3) → ∀ σ : ℝ, 0 < σ → ∃ C > 0,
    ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ u u₀,
      ClassicalDirichlet Ω (oscillating A ε) (diagonalDatum g ε) u →
      BoundedDirichlet Ω H gbar u₀ →
      LpBound 2 (bulk Ω) (fun x => u x - u₀ x)
        (C * ε ^ (lowDimensionalBase d - σ))

/-- The surface integral divided by surface area, for integrable data and positive finite area. Used to enforce the
compatibility of SZ16, (1.1) and (1.6). -/
def surfaceMean (Ω : Domain d) (h : Field d m) : Value m :=
  ((surface Ω) univ).toReal⁻¹ • ∫ x, h x ∂surface Ω

/-- Subtract the surface mean from a zero-order load. This enforces the compatibility required by SZ16, (1.1) and
(1.6). -/
def centerSurface (Ω : Domain d) (h : Field d m) : Field d m :=
  fun x => h x - surfaceMean Ω h

/-- The cell average of the zero-order boundary datum at each slow position. SZ16, (1.7). -/
def averageFlux (g0 : BoundaryInput d (Fin m)) : Field d m :=
  fun x => average fun y => g0 (x, y)

/-- The tangential derivative of the oscillating array, plus a specified zero-order load h. SZ16, (1.1). -/
def oscillatingFlux (Ω : Domain d) (g : BoundaryInput d (NeumannIndex d m))
    (h : Field d m) (ε : ℝ) : Field d m :=
  fun x => TangentialDatum Ω (diagonalDatum g ε) x + h x

/-- The oscillating zero-order datum with its surface mean removed, to enforce compatibility in SZ16, (1.1). -/
def centeredOscillatingLoad (Ω : Domain d) (g0 : BoundaryInput d (Fin m)) (ε : ℝ) :
    Field d m :=
  centerSurface Ω (diagonalDatum g0 ε)

/-- The fast average of the zero-order datum with its surface mean removed, to enforce compatibility in SZ16,
(1.6). -/
def centeredAverageLoad (Ω : Domain d) (g0 : BoundaryInput d (Fin m)) : Field d m :=
  centerSurface Ω (averageFlux g0)

/-- The inputs needed for mean subtraction: positive finite area, integrable phase slices at boundary points, and
integrable average and oscillating loads (for 0 < ε < 1). SZ16, (1.1) and (1.7). -/
def HasCenteringInputs (Ω : Domain d) (g0 : BoundaryInput d (Fin m)) : Prop :=
  0 < (surface Ω) univ ∧ (surface Ω) univ < ⊤ ∧
  (∀ x ∈ boundary Ω, Integrable (fun y => g0 (x, y)) (torus d)) ∧
  Integrable (averageFlux g0) (surface Ω) ∧
  ∀ ε ∈ Ioo (0 : ℝ) 1, Integrable (diagonalDatum g0 ε) (surface Ω)

/-- Integrable zero-order loads with zero boundary integrals, both for the averaged datum and at each 0 < ε < 1.
These are the compatibility conditions for SZ16, (1.1) and (1.6). -/
def CompatibleOscillatingFlux (Ω : Domain d) (g0 : BoundaryInput d (Fin m)) : Prop :=
  Integrable (averageFlux g0) (surface Ω) ∧ (∫ x, averageFlux g0 x ∂surface Ω) = 0 ∧
  ∀ ε ∈ Ioo (0 : ℝ) 1, Integrable (diagonalDatum g0 ε) (surface Ω) ∧
    (∫ x, diagonalDatum g0 ε x ∂surface Ω) = 0

/-- Existence and uniqueness of normalized Neumann solutions for integrable zero-order loads and a bounded
effective array: weak in the homogenized problem, classical at each specified scale. SZ16, (1.1) and (1.6). -/
def NeumannProblems (Ω : Domain d) (A : Coeff d m) (H : Tensor d m)
    (g : BoundaryInput d (NeumannIndex d m)) (h : ℝ → Field d m) (h₀ : Field d m)
    (gbar : Point d → Vec (NeumannIndex d m)) (scales : Set ℝ) : Prop :=
  Integrable h₀ (surface Ω) ∧ MemLp gbar ⊤ (surface Ω) ∧
  (∃ u₀, WeakNeumann Ω H 0 (neumannBoundary Ω h₀ gbar) u₀ ∧
    ∀ v, WeakNeumann Ω H 0 (neumannBoundary Ω h₀ gbar) v → v =ᵐ[bulk Ω] u₀) ∧
  ∀ ε ∈ scales, Integrable (h ε) (surface Ω) ∧
    ∃ u, ClassicalNeumann Ω (oscillating A ε) 0 (oscillatingFlux Ω g (h ε) ε) u ∧
      ∀ v, ClassicalNeumann Ω (oscillating A ε) 0 (oscillatingFlux Ω g (h ε) ε) v →
        EqOn v u (closure Ω.interior)

/-- The L² Neumann error bound C ε^(base−σ), for each 0 < σ < base with C uniform in the solutions and 0 < ε < 1.
SZ16, (1.8); PROOF §6.4 in dimension two. -/
def NeumannRate (Ω : Domain d) (A : Coeff d m) (H : Tensor d m)
    (g : BoundaryInput d (NeumannIndex d m)) (h : ℝ → Field d m) (h₀ : Field d m)
    (gbar : Point d → Vec (NeumannIndex d m)) (base : ℝ) : Prop :=
  ∀ σ ∈ Ioo (0 : ℝ) base, ∃ C > 0, ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ u u₀,
    ClassicalNeumann Ω (oscillating A ε) 0 (oscillatingFlux Ω g (h ε) ε) u →
    WeakNeumann Ω H 0 (neumannBoundary Ω h₀ gbar) u₀ →
    LpBound 2 (bulk Ω) (fun x => u x - u₀ x) (C * ε ^ (base - σ))

/-- Integrability of the volume source and outward conormal load, with the sum of their integrals zero for the
negative-divergence equation. SZ16, (9.1). -/
def NeumannCompatibility (Ω : Domain d) (F g : Field d m) : Prop :=
  Integrable F (bulk Ω) ∧ Integrable g (surface Ω) ∧
    (∫ x, F x ∂bulk Ω) + (∫ x, g x ∂surface Ω) = 0

/-- The boundary functional pairing an ordinary outward conormal load with a test function. SZ16, (9.3). -/
def fluxPairing (Ω : Domain d) (g φ : Field d m) : ℝ :=
  ∫ x, inner ℝ (g x) (φ x) ∂surface Ω

/-- The L² error after subtracting the leading solution and both order-ε terms, bounded by C(σ) ε^(3/2−σ) times the
W^{3,∞} norm of the leading solution. The derivatives through order three are essentially bounded; 0 < σ < 1/2 and
0 < ε < 1. SZ16, (9.2). -/
def HigherRate (Ω : Domain d) (A : Coeff d m)
    (χ : Corrector d m) (C : ℝ → ℝ) (F g u₀ vbl : Field d m) : Prop :=
  (∀ r ≤ 3, MemLp (iteratedFDeriv ℝ r u₀) ⊤ (bulk Ω)) ∧
  ∀ σ ∈ Ioo (0 : ℝ) (1 / 2), ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ u,
    ClassicalNeumann Ω (oscillating A ε) F g u →
    LpBound 2 (bulk Ω) (fun x => u x - u₀ x - ε • firstOrderTerm χ ε u₀ x - ε • vbl x)
      (C σ * ε ^ (3 / 2 - σ) * smoothWInfty Ω 3 u₀)

/-- The uniform W^{1,q} estimate for effective Dirichlet data, 1 ≤ q < d − 1, using the fast supremum of the slow
C¹ norm. Fix d,m,k, domain, ellipticity parameter, q and the coefficient bound before C; the bound holds for all
admissible coefficients and data. SZ16, (1.17). -/
def DirichletSobolevEstimate (d m k : ℕ) : Prop :=
  ∀ (Ω : Domain d) (ell q M : ℝ), 1 ≤ q → q < (d : ℝ) - 1 →
  ∃ C > 0, ∀ (A : Coeff d m) (g : BoundaryInput d (Fin m)) χ χstar H gbar,
    Elliptic ell A → SmoothCoefficients A → CoefficientBound k M A → SmoothDatum g →
    HasCells A χ χstar H → DirichletData Ω A H χstar g gbar →
    HasBoundaryC1Sizes Ω g ∧ BddAbove (c1Size Ω g '' cell d) ∧ BoundaryWOneBound Ω q gbar (C * supC1 Ω g)

/-- The planar quantitative W^{s,1} estimate for effective Dirichlet data, 0 < s < 1, with the same fast supremum
and uniformity in coefficients and data as the Sobolev estimate. C may depend on s and the fixed domain. AKMP,
Remark 6.5; SZ16, Theorem 1.2. -/
def DirichletFractionalEstimate (d m k : ℕ) : Prop :=
  d = 2 → ∀ (Ω : Domain d) (ell M s : ℝ), s ∈ Ioo 0 1 →
  ∃ C > 0, ∀ (A : Coeff d m) (g : BoundaryInput d (Fin m)) χ χstar H gbar,
    Elliptic ell A → SmoothCoefficients A → CoefficientBound k M A → SmoothDatum g →
    HasCells A χ χstar H → DirichletData Ω A H χstar g gbar →
    HasBoundaryC1Sizes Ω g ∧ BddAbove (c1Size Ω g '' cell d) ∧
      BoundaryWsOneBound Ω s gbar (C * supC1 Ω g)

/-- The uniform W^{1,q} estimate for effective Neumann arrays, 1 ≤ q < d − 1, using the fast supremum of the slow
C¹ norm of the array. C may depend on d,m,k, domain, ellipticity parameter, q and coefficient bound. SZ16, (1.9). -/
def NeumannSobolevEstimate (d m k : ℕ) : Prop :=
  ∀ (Ω : Domain d) (ell q M : ℝ), 1 ≤ q → q < (d : ℝ) - 1 →
  ∃ C > 0, ∀ (A : Coeff d m) (g : BoundaryInput d (NeumannIndex d m)) χ χstar H gbar,
    Elliptic ell A → SmoothCoefficients A → CoefficientBound k M A → SmoothDatum g →
    HasCells A χ χstar H → NeumannData Ω A H χstar g gbar →
    HasBoundaryC1Sizes Ω g ∧ BddAbove (c1Size Ω g '' cell d) ∧ BoundaryWOneBound Ω q gbar (C * supC1 Ω g)

end

/-! ## From `BoundaryLayers/Statements/Main/SZ16.lean` -/

section

open MeasureTheory Set
open scoped BigOperators ENNReal ContDiff

/-- SZ16, Theorem 1.2: a derivative order k ≥ 1 depending only on d gives uniform data bounds in W^{1,q} for 1 ≤ q
< d − 1, and in the plane in W^{s,1} for 0 < s < 1. Constants may depend on the domain. The statement asserts
cells, effective Dirichlet data and unique solutions, and L² rates with base 1/4 or 1/2 in dimensions two or three,
for any positive loss and 0 < ε < 1. The planar quantitative fractional clause extends AKMP, Remark 6.5. Strict
convexity is read as positive boundary curvature. -/
def SZ16.Theorem12.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ k : ℕ, 1 ≤ k ∧ ∀ m : ℕ, 0 < m →
    DirichletSobolevEstimate d m k ∧ DirichletFractionalEstimate d m k ∧
    ∀ (Ω : Domain d) (ell : ℝ) (A : Coeff d m) (g : BoundaryInput d (Fin m)),
      Elliptic ell A → SmoothCoefficients A → SmoothDatum g →
      ∃ χ χstar H gbar, HasCells A χ χstar H ∧
        DirichletData Ω A H χstar g gbar ∧ DirichletProblems Ω A H g gbar ∧
        LowDimensionalRate Ω A H g gbar

/-- SZ16, Theorem 1.1 in d ≥ 3: a derivative order k ≥ 1 depending only on d gives uniform W^{1,q} bounds for 1 ≤ q
< d − 1, with domain-dependent constants. The effective Neumann array uses the corrected matrix order in (6.9).
Cells, existence and uniqueness of normalized solutions and the L² rate ε^(1/2−σ) for 0 < σ < 1/2 and 0 < ε < 1 are
asserted after subtracting the surface means of the zero-order loads to ensure compatibility. Strict convexity is
read as positive boundary curvature. -/
def SZ16.Theorem11.Stmt : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ k : ℕ, 1 ≤ k ∧ ∀ m : ℕ, 0 < m →
    NeumannSobolevEstimate d m k ∧
    ∀ (Ω : Domain d) (ell : ℝ) (A : Coeff d m)
      (g0 : BoundaryInput d (Fin m)) (g : BoundaryInput d (NeumannIndex d m)),
      Elliptic ell A → SmoothCoefficients A → SmoothDatum g0 → SmoothDatum g →
      HasCenteringInputs Ω g0 ∧
      ∃ χ χstar H gbar, HasCells A χ χstar H ∧ NeumannData Ω A H χstar g gbar ∧
        NeumannProblems Ω A H g (centeredOscillatingLoad Ω g0)
          (centeredAverageLoad Ω g0) gbar (Ioo 0 1) ∧
        NeumannRate Ω A H g (centeredOscillatingLoad Ω g0)
          (centeredAverageLoad Ω g0) gbar (1 / 2)

/-- The solution and rate clauses of SZ16, Theorem 1.1 for d ≥ 3, using the corrected effective array (6.9) and the
original loads. Compatibility is assumed at each 0 < ε < 1 and for the limit load. Cells and normalized solutions
exist, with uniqueness and L² error bounded by C ε^(1/2−σ) for 0 < σ < 1/2. The separate regularity estimate is in
SZ16.Theorem11.Stmt. The domain has positive curvature; the rate constant may depend on it. -/
def SZ16.Theorem11Compatible.Stmt : Prop :=
  ∀ (d m : ℕ), 3 ≤ d → 0 < m →
  ∀ (Ω : Domain d) (ell : ℝ) (A : Coeff d m)
    (g0 : BoundaryInput d (Fin m)) (g : BoundaryInput d (NeumannIndex d m)),
    Elliptic ell A → SmoothCoefficients A → SmoothDatum g0 → SmoothDatum g →
    CompatibleOscillatingFlux Ω g0 →
    ∃ χ χstar H gbar, HasCells A χ χstar H ∧ NeumannData Ω A H χstar g gbar ∧
      NeumannProblems Ω A H g (diagonalDatum g0) (averageFlux g0) gbar (Ioo 0 1) ∧
      NeumannRate Ω A H g (diagonalDatum g0) (averageFlux g0) gbar (1 / 2)

/-- SZ16, Theorem 9.1: in d ≥ 3, cells, skew flux potentials, second cell correctors and positive rate and flux-
bound constants can be fixed before the smooth compatible source and conormal data. The leading and boundary-layer
solutions have zero volume mean. The layer solves (9.3) with the third-order cell source and an integrable L^q
conormal for 1 < q < d − 1. The corrected L² error is bounded as in (9.2) for 0 < σ < 1/2 and 0 < ε < 1. Existence
and uniqueness in the stated solution classes are included. Strict convexity means positive boundary curvature.
Compatibility is the vanishing sum of the volume and outward conormal integrals. -/
def SZ16.Theorem91.Stmt : Prop :=
  ∀ (d m : ℕ), 3 ≤ d → 0 < m → ∀ (Ω : Domain d) (ell : ℝ) (A : Coeff d m),
    Elliptic ell A → SmoothCoefficients A →
    ∃ χ χstar H Φ ψ, ∃ C K : ℝ → ℝ,
      HasCells A χ χstar H ∧ HasFluxPotential A H χ Φ ∧ HasSecondCorrectors A H χ ψ ∧
      (∀ k i l α β, Integrable (thirdOrderIntegrand A χ Φ ψ k i l α β) (torus d)) ∧
      (∀ σ ∈ Ioo (0 : ℝ) (1 / 2), 0 < C σ) ∧
      (∀ q ∈ Ioo (1 : ℝ) ((d : ℝ) - 1), 0 < K q) ∧
      ∀ F g : Field d m,
        SmoothNear (closure Ω.interior) F → SmoothNear (boundary Ω) g →
        NeumannCompatibility Ω F g →
        (∀ ε ∈ Ioo (0 : ℝ) 1, ∃ u, ClassicalNeumann Ω (oscillating A ε) F g u ∧
          ∀ v, ClassicalNeumann Ω (oscillating A ε) F g v → EqOn v u (closure Ω.interior)) ∧
        ∃ u₀ gstar vbl, ClassicalNeumann Ω (fun _ => H) F g u₀ ∧
          (∀ v, ClassicalNeumann Ω (fun _ => H) F g v → EqOn v u₀ (closure Ω.interior)) ∧
          (∀ q ∈ Ioo (1 : ℝ) ((d : ℝ) - 1),
            LpBound q (surface Ω) gstar (K q * smoothWInfty Ω 2 u₀)) ∧
          Integrable gstar (surface Ω) ∧
          WeakNeumann Ω H (higherSource (thirdOrderCoefficient A χ Φ ψ) u₀)
            (fluxPairing Ω gstar) vbl ∧
          (∀ v, WeakNeumann Ω H (higherSource (thirdOrderCoefficient A χ Φ ψ) u₀)
            (fluxPairing Ω gstar) v → v =ᵐ[bulk Ω] vbl) ∧
          HigherRate Ω A χ C F g u₀ vbl

end

/-! ## The theorems. The proofs are in `Solution.lean`. -/

theorem SZ16.Theorem12.proof : SZ16.Theorem12.Stmt := sorry

theorem SZ16.Theorem11.proof : SZ16.Theorem11.Stmt := sorry

theorem SZ16.Theorem11Compatible.proof : SZ16.Theorem11Compatible.Stmt := sorry

theorem SZ16.Theorem91.proof : SZ16.Theorem91.Stmt := sorry

end BoundaryLayersComparator
