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
# Regularity of the homogenized boundary data: the theorems of Shen and Zhuge

Z. Shen and J. Zhuge, *Regularity of homogenized boundary data in periodic homogenization of elliptic systems*,
arXiv:1707.03160v1.

* `SZ17.Theorem11` and `SZ17.Theorem12`: Theorems 1.1 and 1.2, the homogenized Dirichlet and Neumann data are in `W^{1,p}` for
  every `1 < p < ∞`.
* `SZ17.HolderDirichlet` and `SZ17.HolderNeumann`: the consequence stated after them, a common surface-almost-everywhere equal Hölder representative for each datum, of every order `0 < α < 1`.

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

/-- One representative equal to the datum surface-almost everywhere, with a Hölder bound on the boundary at every
order 0 < α < 1. SZ17, after Theorem 1.2. -/
def HolderRepresentative [Fintype ι] (Ω : Domain d) (u : Point d → Vec ι) : Prop :=
  ∃ v : Point d → Vec ι, v =ᵐ[surface Ω] u ∧
    ∀ α : ℝ, 0 < α → α < 1 → ∃ C > 0, ∀ x ∈ boundary Ω, ∀ y ∈ boundary Ω,
      ‖v x - v y‖ ≤ C * dist x y ^ α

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

/-- The square root of the cell integral of the squared slow C¹ norm. SZ17, (1.8)–(1.9). -/
def rmsC1 [Fintype ι] (Ω : Domain d) (g : BoundaryInput d ι) : ℝ :=
  Real.sqrt (average fun y => (c1Size Ω g y) ^ 2)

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

/-- The tangential derivative of the oscillating array, plus a specified zero-order load h. SZ16, (1.1). -/
def oscillatingFlux (Ω : Domain d) (g : BoundaryInput d (NeumannIndex d m))
    (h : Field d m) (ε : ℝ) : Field d m :=
  fun x => TangentialDatum Ω (diagonalDatum g ε) x + h x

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

/-- The uniform W^{1,p} bound for data specified by IsData, using the root mean square of the slow C¹ norm in the
fast variable. For fixed d,m,p,k, domain, ellipticity parameter and coefficient bound, one constant works for all
admissible coefficients and data. SZ17, (1.8)–(1.9). -/
def SZ17SobolevEstimate (ι : Type*) [Fintype ι] (d m : ℕ)
    (IsData : Domain d → Coeff d m → Tensor d m → Corrector d m →
      BoundaryInput d ι → (Point d → Vec ι) → Prop) (p : ℝ) (k : ℕ) : Prop :=
  ∀ (Ω : Domain d) (ell M : ℝ), ∃ C > 0,
    ∀ (A : Coeff d m) (g : BoundaryInput d ι) χ χstar H gbar,
      Elliptic ell A → SmoothCoefficients A → CoefficientBound k M A → SmoothDatum g →
      HasCells A χ χstar H → IsData Ω A H χstar g gbar →
      HasBoundaryC1Sizes Ω g ∧ Integrable (fun y => (c1Size Ω g y) ^ 2) (torus d) ∧
        BoundaryWOneBound Ω p gbar (C * rmsC1 Ω g)

end

/-! ## From `BoundaryLayers/Statements/Main/SZ17.lean` -/

section

open MeasureTheory Set
open scoped BigOperators ENNReal ContDiff

/-- SZ17, Theorem 1.1: for d ≥ 2 and every real p > 1, a derivative order k > 1 depends only on d,p, and the
W^{1,p} bound (1.8) holds uniformly for admissible coefficients and data with the stated coefficient bound. The
constant may also depend on the domain. Cells, effective Dirichlet data using the primal normal inverse in (2.13),
and unique solutions exist, with the same datum in W^{1,p} for every p > 1. The domain is bounded with positive
boundary curvature. -/
def SZ17.Theorem11.Stmt : Prop :=
  (∀ (d : ℕ) (p : ℝ), 2 ≤ d → 1 < p → ∃ k : ℕ, 1 < k ∧
    ∀ m : ℕ, 0 < m → SZ17SobolevEstimate (Fin m) d m (DirichletData) p k) ∧
  ∀ (d m : ℕ), 2 ≤ d → 0 < m →
  ∀ (Ω : Domain d) (ell : ℝ) (A : Coeff d m) (f : BoundaryInput d (Fin m)),
    Elliptic ell A → SmoothCoefficients A → SmoothDatum f →
    ∃ χ χstar H fbar, HasCells A χ χstar H ∧ DirichletData Ω A H χstar f fbar ∧
      DirichletProblems Ω A H f fbar ∧
      ∀ p : ℝ, 1 < p → ∃ B, BoundaryWOneBound Ω p fbar B

/-- SZ17, Theorem 1.2: for d ≥ 2 and every real p > 1, a derivative order k > 1 depends only on d,p, and the
W^{1,p} bound (1.9) holds uniformly for admissible coefficients and data with the stated coefficient bound. The
constant may also depend on the domain. Cells, effective arrays with the corrected matrix order in (3.6), and
unique normalized solutions with zero zero-order load exist for 0 < ε ≤ 1. The same array belongs to W^{1,p} for
every p > 1. Combined.NeumannRate gives convergence also in the plane. The domain is bounded with positive boundary
curvature. -/
def SZ17.Theorem12.Stmt : Prop :=
  (∀ (d : ℕ) (p : ℝ), 2 ≤ d → 1 < p → ∃ k : ℕ, 1 < k ∧
    ∀ m : ℕ, 0 < m →
      SZ17SobolevEstimate (NeumannIndex d m) d m NeumannData p k) ∧
  ∀ (d m : ℕ), 2 ≤ d → 0 < m →
  ∀ (Ω : Domain d) (ell : ℝ) (A : Coeff d m) (g : BoundaryInput d (NeumannIndex d m)),
    Elliptic ell A → SmoothCoefficients A → SmoothDatum g →
    ∃ χ χstar H gbar, HasCells A χ χstar H ∧ NeumannData Ω A H χstar g gbar ∧
      NeumannProblems Ω A H g 0 0 gbar (Ioc 0 1) ∧
      ∀ p : ℝ, 1 < p → ∃ B, BoundaryWOneBound Ω p gbar B

/-- The Hölder consequence of SZ17, Theorem 1.1: in d ≥ 2 the cells and bounded effective Dirichlet datum with
corrected primal normal inverse exist, and a single surface-almost-everywhere representative satisfies a Hölder
bound at each order 0 < α < 1. The domain has positive curvature. -/
def SZ17.HolderDirichlet.Stmt : Prop :=
  ∀ (d m : ℕ), 2 ≤ d → 0 < m →
  ∀ (Ω : Domain d) (ell : ℝ) (A : Coeff d m) (f : BoundaryInput d (Fin m)),
    Elliptic ell A → SmoothCoefficients A → SmoothDatum f →
    ∃ χ χstar H fbar, HasCells A χ χstar H ∧ DirichletData Ω A H χstar f fbar ∧
      HolderRepresentative Ω fbar

/-- The Hölder consequence of SZ17, Theorem 1.2: in d ≥ 2 the cells and bounded effective Neumann array with
corrected matrix order exist, and a single surface-almost-everywhere representative satisfies a Hölder bound at
each order 0 < α < 1. The domain has positive curvature. -/
def SZ17.HolderNeumann.Stmt : Prop :=
  ∀ (d m : ℕ), 2 ≤ d → 0 < m →
  ∀ (Ω : Domain d) (ell : ℝ) (A : Coeff d m) (g : BoundaryInput d (NeumannIndex d m)),
    Elliptic ell A → SmoothCoefficients A → SmoothDatum g →
    ∃ χ χstar H gbar, HasCells A χ χstar H ∧ NeumannData Ω A H χstar g gbar ∧
      HolderRepresentative Ω gbar

end

/-! ## The theorems. The proofs are in `Solution.lean`. -/

theorem SZ17.Theorem11.proof : SZ17.Theorem11.Stmt := sorry

theorem SZ17.Theorem12.proof : SZ17.Theorem12.Stmt := sorry

theorem SZ17.HolderDirichlet.proof : SZ17.HolderDirichlet.Stmt := sorry

theorem SZ17.HolderNeumann.proof : SZ17.HolderNeumann.Stmt := sorry

end BoundaryLayersComparator
