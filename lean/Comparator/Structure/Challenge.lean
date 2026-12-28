/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.Module.Equiv

/-!
# The structure of the homogenized boundary data

The theorems of the paper *The structure of homogenized boundary data*. For elliptic systems with smooth periodic
coefficients in a smooth bounded domain with positive curvature, the homogenized Dirichlet and Neumann data are the sum
of a smooth function and of a rapidly convergent series of cones. The vertices of the cones are the boundary points with
rational normal. The dimension is `d = D + 1`, so `D` is the dimension of the boundary. A kink is a boundary point at
which the continuous representative of the data is not differentiable.

* `Structure.Dirichlet` and `Structure.Neumann`: the data are means of the oscillating datum against a kernel which
  depends only on the normal and on the coefficient, and this kernel is a smooth function plus a series of cones.
* `Regularity.Dirichlet` and `Regularity.Neumann`: the data belong to `B^{1 + D / p}_{p,∞}` for `1 ≤ p ≤ ∞`, and to
  `W^{s,p}` for `1 ≤ p < ∞` and `s < 1 + D / p`. The derivatives of order `2 ≤ j ≤ D` are in weak `L^{D / (j - 1)}`.
* `Regularity.Jumps`: for `d = 2` the derivative is a Lipschitz function plus a series of jumps.
* `Regularity.Differentiable`: there are no kinks at the points with irrational normal.
* `Regularity.Sharp`: one kink excludes the spaces `W^{1 + D / p, p}` for `1 ≤ p < ∞` and `B^{1 + D / p}_{p,q}` for
  `1 ≤ p ≤ ∞` and `q < ∞`. For `d ≥ 3` the derivatives of order `d` are then not all measures.
* `Regularity.NoKink`: data without kinks are of class `C^{1,1}`, and they have one more derivative in all these spaces.
* `Regularity.Principal`: for `d ≥ 3` the derivatives of order `d` are the sum of a function in weak `L^{D / (D - 1)}`,
  of a series of point masses and of a series of principal values.
* `ConeFormula.Dirichlet` and `ConeFormula.Neumann`: the cone formula. It is the first-order expansion, near a rational
  direction, of the mean of the flux or of the boundary values of a layer against a given function. There is a linear
  term, given by an integral over the layers at the rational direction, and a cone, given by the energy of a solution of
  the homogenized equation in a half-space.
* `ConeTrace.Neumann`: the limits of the boundary values of the layers in the Neumann problem, as the normal tends to a
  rational direction from a given side.
* `ConeData.Dirichlet` and `ConeData.Neumann`: the first-order expansion of the data at a point with rational normal.
  Its part which is not linear is a mean energy of solutions of the homogenized equation in a half-space. For a
  symmetric scalar equation there is a kink if and only if this energy does not vanish.
* `SymbolScalar`: the Dirichlet-to-Neumann map of the homogenized operator for a symmetric scalar equation.
* `PointExpansion.Rational`: expansions of every order in the distance from a rational normal.
* `PointExpansion.Diophantine`: Taylor expansions of every order at the points with Diophantine normal, uniformly on
  the sets `diophantineSet Ω κ σ`.
* `PointExpansion.Measure`: the complement of such a set has measure at most `C κ ^ D`, if `σ > d / D`.
* `PointExpansion.Kernels` and `PointExpansion.Layers`: expansions of every order at the rational directions for the
  kernels, and for the flux and the boundary values of the layers, with all derivatives in the phase.
* `KinksEverywhere`: examples with a kink at every rational normal.
* `Laminate.Dirichlet` and `Laminate.Neumann`: the cones, with their constants, for the coefficient
  `(1 + η cos (2π y₁)) I` in the unit ball.

The homogenized data are `DirichletData` and `NeumannData`. They are given by the formulas of the literature, and these
use layers, which are solutions of a problem in the half-space tangent to the boundary. The letters AKMP, SZ16 and SZ17
stand for arXiv:1607.06716v2, arXiv:1610.05273v2 and arXiv:1707.03160v1. The correctors, the homogenized tensor and the
data in the hypotheses of the theorems always exist, by the theorems in `Comparator/SZ17`, and by those in the other
folders the solutions of the oscillating problems converge to the solutions with the homogenized data.

The file imports only Mathlib. It defines every notion which the statements use and states the theorems; the only
`sorry`s are those in place of their proofs, which are in `Solution.lean`. The definitions and statements are copied
word for word from the library, from the files named above each part. Only the comments are sometimes different, and the
proofs that `0` and `1` are indices smaller than `d`: they are terms here, because the automatic proofs of the library
leave auxiliary lemmas with names which depend on the file.
-/

@[expose] public section

noncomputable section

namespace BoundaryLayersComparator

/-! ## Domains, measures and periodic functions. From `BoundaryLayers/Defs/Main/Geometry.lean`. -/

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

/-- The surface measure on the boundary: the Hausdorff measure of dimension `d - 1` with the Euclidean
normalization. -/
def surface (Ω : Domain d) : Measure (Point d) :=
  (Measure.euclideanHausdorffMeasure (d - 1)).restrict (boundary Ω)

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

/-- Integration over the torus: Lebesgue measure on the unit cube. -/
def torus (d : ℕ) : Measure (Point d) := volume.restrict (cell d)

/-- The mean over the torus. It is zero if the function is not integrable. -/
def average {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Point d → F) : F := ∫ y, f y ∂torus d

end

/-! ## Elliptic systems, correctors and the homogenized tensor. From `BoundaryLayers/Defs/Main/Cells.lean`. -/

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

/-- The quadratic form `ξ · A(y) ξ`. -/
def energyForm (A : Coeff d m) (y : Point d) (ξ : Fin d → Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ α, ∑ β, ξ i α * A y i j α β * ξ j β

/-- The square of the Euclidean norm of the gradient `ξ`. -/
def gradientNormSq (ξ : Fin d → Fin m → ℝ) : ℝ :=
  ∑ i, ∑ α, (ξ i α) ^ 2

/-- Uniform ellipticity: `ell |ξ|² ≤ ξ · A(y) ξ ≤ |ξ|² / ell` for all `y` and `ξ`. No symmetry is assumed.
SZ16, (1.4); SZ17, (1.1). -/
def Elliptic (ell : ℝ) (A : Coeff d m) : Prop :=
  0 < ell ∧ ∀ y ξ, ell * gradientNormSq ξ ≤ energyForm A y ξ ∧
    energyForm A y ξ ≤ ell⁻¹ * gradientNormSq ξ

/-- Smoothness of every coefficient entry and periodicity in all spatial coordinates. SZ17, (1.2)–(1.3). -/
def SmoothCoefficients (A : Coeff d m) : Prop :=
  Periodic A ∧ ∀ i j α β, ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun y => A y i j α β)

/-- The adjoint tensor, interchanging both spatial indices and both system indices. SZ17, Section 2. -/
def adjoint (A : Coeff d m) : Coeff d m := fun y i j => (A y j i).transpose

/-- The partial derivative in the direction `i`. -/
def derivCoord {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) (u : Point d → F) (x : Point d) : F := fderiv ℝ u x (basis i)

/-- Flux in direction i: sum over derivative index j and input component β. SZ16, (1.2). -/
def flux (A : Coeff d m) (u : Field d m) (i : Fin d) (x : Point d) : Value m :=
  vec fun α => ∑ j, ∑ β, A x i j α β * derivCoord j u x β

/-- The operator minus the divergence of the flux. SZ16, (1.2). -/
def ellipticOp (A : Coeff d m) (u : Field d m) (x : Point d) : Value m :=
  - ∑ i, derivCoord i (flux A u i) x

/-- The conormal derivative `n · A ∇u`, for the outward unit normal `n`. SZ16, (1.1). -/
def conormal (A : Coeff d m) (n : Point d) (u : Field d m) (x : Point d) : Value m :=
  ∑ i, n i • flux A u i x

/-- The function `y_k e_β`, for the direction `k` and the system component `β`. SZ17, Section 2. -/
def affine (k : Fin d) (β : Fin m) (y : Point d) : Value m := y k • basis β

/-- `χ` is the array of the correctors of `A`: the functions `χ k β` are smooth and periodic and have mean
zero, and `y_k e_β + χ k β` solves the equation with the coefficient `A`. SZ17, Section 2. -/
def IsCorrector (A : Coeff d m) (χ : Corrector d m) : Prop :=
  ∀ k β, ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (χ k β) ∧ Periodic (χ k β) ∧
    Integrable (χ k β) (torus d) ∧ average (χ k β) = 0 ∧
    ∀ y, ellipticOp A (fun z => affine k β z + χ k β z) y = 0

/-- The homogenized tensor: the mean of the flux of `y_k e_β + χ k β`. The first spatial index is the
direction of the flux. SZ17, Section 2. -/
def effective (A : Coeff d m) (χ : Corrector d m) : Tensor d m :=
  fun i k => Matrix.of fun α β =>
    average fun y => flux A (fun z => affine k β z + χ k β z) i y α

/-- The matrix `n · A n`, contracted in the two spatial indices. SZ17, (2.13). -/
def normalBlock (A : Tensor d m) (n : Point d) : Block m :=
  Matrix.of fun α β => ∑ i, ∑ j, n i * A i j α β * n j

/-- `χ` and `χstar` are the correctors of `A` and of the adjoint coefficient, and `H` is the homogenized
tensor. The other conditions are known consequences: uniqueness of the correctors, integrable fluxes, the homogenized
tensor of the adjoint coefficient, ellipticity of `H`, and invertible matrices `n · H n`. SZ17, Section 2. -/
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

/-! ## Functions on the torus and Fourier coefficients. From `BoundaryLayers/Defs/Cell/Torus.lean`. -/

section

open MeasureTheory
open scoped BigOperators ContDiff

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth function with period one in every coordinate. -/
def TorusSmooth (u : Point d → E) : Prop := ContDiff ℝ ∞ u ∧ Periodic u

/-- The iterated partial derivative in the directions of the list. -/
def cellDerivs : List (Fin d) → (Point d → E) → Point d → E
  | [], u => u
  | i :: is, u => derivCoord i (cellDerivs is u)

/-- A bound for all partial derivatives through order `k`. -/
def CellJetBound (k : ℕ) (B : ℝ) (u : Point d → E) : Prop :=
  ∀ w : List (Fin d), w.length ≤ k → ∀ x, ‖cellDerivs w u x‖ ≤ B

/-- The projection of `ℝ ^ d` onto the torus `(ℝ / ℤ) ^ d`. -/
def cellQuotient (x : Point d) : UnitAddTorus (Fin d) := fun i => (x i : UnitAddCircle)

/-- The function `exp (2π i z · x)`. -/
def cellCharacter (z : Fin d → ℤ) (x : Point d) : ℂ :=
  UnitAddTorus.mFourier z (cellQuotient x)

/-- The Fourier coefficient with frequency `z`: the mean of `exp (-2π i z · x) u(x)`. -/
def cellCoeff (u : Point d → ℂ) (z : Fin d → ℤ) : ℂ :=
  average fun x => cellCharacter (-z) x * u x

end

/-! ## Data and coefficients. From `BoundaryLayers/Defs/Main/BoundaryNorms.lean`. -/

section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal NNReal Topology

variable {d m : ℕ} {ι : Type*}

/-- The indices of a Neumann datum: two spatial indices `i` and `j`, and a system component.
SZ16, (1.1). -/
abbrev NeumannIndex (d m : ℕ) := Fin d × Fin d × Fin m

/-- An oscillating datum `g(x, y)`, with the position `x` and the phase `y`; the boundary data of the
problem at the scale `ε` are `g(x, x / ε)`. AKMP, (1.1). -/
abbrev BoundaryInput (d : ℕ) (ι : Type*) [Fintype ι] := Point d × Point d → Vec ι

/-- The datum is smooth in both variables, and periodic in the phase. AKMP, (1.4)–(1.5). -/
def SmoothDatum [Fintype ι] (g : BoundaryInput d ι) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) g ∧ ∀ x, Periodic (fun y => g (x, y))

/-- A bound for the derivatives of the coefficient through order `k`, on the unit cube. -/
def CoefficientBound (k : ℕ) (M : ℝ) (A : Coeff d m) : Prop :=
  ∀ r ≤ k, ∀ y ∈ cell d, ∀ i j α β,
    ‖iteratedFDeriv ℝ r (fun z => A z i j α β) y‖ ≤ M

end

/-! ## The weak form of the Neumann datum. From `BoundaryLayers/Defs/Main/Problems.lean`. -/

section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal NNReal Topology

variable {d m : ℕ} {ι : Type*}

/-- The boundary term in the weak form of the Neumann problem with the flux `g0 + ∑ T_ij · ∇ g_ij`,
`T_ij = n_i e_j - n_j e_i`, for the test function `φ`, after an integration by parts along the boundary. SZ16, (1.6). -/
def neumannBoundary (Ω : Domain d) (g0 : Field d m)
    (g : Point d → Vec (NeumannIndex d m)) (φ : Field d m) : ℝ :=
  (∫ x, inner ℝ (g0 x) (φ x) ∂surface Ω) -
    ∫ x, ∑ i, ∑ j, ∑ α, g x (i, j, α) *
      (fderiv ℝ φ x (tangent (Ω.normal x) i j)) α ∂surface Ω

end

/-! ## Layers and the formulas for the homogenized data. From `BoundaryLayers/Defs/Main/Layers.lean`. -/

section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal NNReal Topology

variable {d m : ℕ} {ι : Type*}

/-- A function of the phase `θ` and of the depth `t`. It stands for the function `x ↦ v(x + t n, t)`,
`t = -x · n`, in the half-space `x · n < 0`. SZ17, (2.7)–(2.8). -/
abbrev LiftFunction (d m : ℕ) := Point d × ℝ → Value m

/-- An array of such functions, for the directions `k` and the system components `β`. SZ17, (2.12). -/
abbrev CylinderCorrector (d m : ℕ) := Fin d → Fin m → LiftFunction d m

/-- The phases and depths `(θ, t)` with `t ≥ 0`. -/
def cylinder (d : ℕ) : Set (Point d × ℝ) := {z | 0 ≤ z.2}

/-- Integration over the torus and over the depths `t > 0`. SZ17, (2.9). -/
def cylinderMeasure (d : ℕ) : Measure (Point d × ℝ) :=
  (torus d).prod (volume.restrict (Ioi 0))

/-- The partial derivative in the direction `i` of the function in the half-space which `v` stands for: the
component `i` of `P_n ∇_θ v - n ∂_t v`, where `P_n` is the projection orthogonal to `n`. SZ17, (2.8). -/
def liftDeriv (n : Point d) (i : Fin d) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (v : Point d × ℝ → F)
    (z : Point d × ℝ) : F :=
  fderiv ℝ v z (project n (basis i), -n i)

/-- The component `i` of the flux `A ∇v`. The point `x` with the phase `θ` and the depth `t` is `θ - t n`.
SZ17, (2.7)–(2.8). -/
def liftFlux (A : Coeff d m) (n : Point d) (v : LiftFunction d m) (i : Fin d)
    (z : Point d × ℝ) : Value m :=
  vec fun α => ∑ j, ∑ β, A (z.1 - z.2 • n) i j α β * liftDeriv n j v z β

/-- Smooth functions on the closed cylinder, periodic in the phase, whose gradient is square integrable
with all its derivatives. SZ17, Lemma 2.3. -/
def LiftClass (n : Point d) (v : LiftFunction d m) : Prop :=
  SmoothNear (cylinder d) v ∧
  (∀ t ≥ 0, Periodic (fun θ => v (θ, t))) ∧
  ∀ i r, MemLp (iteratedFDeriv ℝ r (liftDeriv n i v)) 2 (cylinderMeasure d)

/-- The equation `div (A ∇v) = 0` in the half-space. SZ17, (2.7). -/
def LiftEquation (A : Coeff d m) (n : Point d) (v : LiftFunction d m) : Prop :=
  ∀ θ (t : ℝ), 0 < t → (∑ i, liftDeriv n i (liftFlux A n v i) (θ, t)) = 0

/-- `v` is the layer with normal `n` and boundary values `φ`. SZ17, (2.7). -/
def DirichletLift (A : Coeff d m) (n : Point d) (φ : Field d m)
    (v : LiftFunction d m) : Prop :=
  LiftClass n v ∧ LiftEquation A n v ∧ ∀ θ, v (θ, 0) = φ θ

/-- A unit vector `n` with `|P_n z| ≥ κ |z| ^ (-2)` for all integer vectors `z ≠ 0`, for some `κ > 0`, where
`P_n` is the projection orthogonal to `n`. SZ17, (1.11); SZ16, (3.3). -/
def Diophantine (n : Point d) : Prop :=
  ‖n‖ = 1 ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ z : Fin d → ℤ, z ≠ 0 →
    κ * ‖lattice z‖ ^ (-2 : ℝ) ≤ ‖project n (lattice z)‖

/-- `v` is the layer with normal `n` and with the flux `b` through the boundary. It is bounded, its
derivatives in the phase are square integrable, and its boundary values have mean zero. SZ17, (3.3) and Lemma 3.1. -/
def NeumannLift (A : Coeff d m) (n : Point d) (b : Field d m)
    (v : LiftFunction d m) : Prop :=
  LiftClass n v ∧ LiftEquation A n v ∧ MemLp v ⊤ (cylinderMeasure d) ∧
  (∀ i, MemLp (fun (z : Point d × ℝ) => fderiv ℝ v z (basis i, 0))
    2 (cylinderMeasure d)) ∧
  Integrable (fun θ => v (θ, 0)) (torus d) ∧ average (fun θ => v (θ, 0)) = 0 ∧
  ∀ θ, (∑ i, n i • liftFlux A n v i (θ, 0)) = b θ

/-- `V k β` is the layer for the adjoint coefficient with the boundary values `-χstar k β`, and the only
one. SZ17, (2.12); AKMP, Definition 6.2. -/
def DirichletLayers (A : Coeff d m) (χstar : Corrector d m) (n : Point d)
    (V : CylinderCorrector d m) : Prop :=
  ‖n‖ = 1 ∧
  ∀ k β, DirichletLift (adjoint A) n (fun θ => -χstar k β θ) (V k β) ∧
    ∀ W, DirichletLift (adjoint A) n (fun θ => -χstar k β θ) W →
      EqOn W (V k β) (cylinder d)

/-- The matrix, in the components `α` and `β`, of the outward normal derivative at the boundary of
`∑ n_k (y_k e_β + χstar k β + V k β)`. The derivative in the depth has a minus sign because the depth increases inward.
SZ17, (2.13); AKMP, (6.13). -/
def normalSlope (χstar : Corrector d m) (V : CylinderCorrector d m)
    (n : Point d) (θ : Point d) : Block m :=
  1 + Matrix.of fun α β => ∑ k, n k *
    (fderiv ℝ (χstar k β) θ n α - fderiv ℝ (V k β) (θ, 0) (0, 1) α)

/-- The matrix `(n · H n)⁻¹ Sᵀ (n · A(θ) n)`, where `S` is the matrix `normalSlope`.
SZ17, (2.13); AKMP, (6.13). -/
def dirichletMultiplier (A : Coeff d m) (H : Tensor d m)
    (χstar : Corrector d m) (V : CylinderCorrector d m) (n θ : Point d) : Block m :=
  (normalBlock H n)⁻¹ * (normalSlope χstar V n θ).transpose * normalBlock (A θ) n

/-- The matrix `dirichletMultiplier` applied to the datum `g(θ)`. -/
def dirichletIntegrand (A : Coeff d m) (H : Tensor d m)
    (χstar : Corrector d m) (V : CylinderCorrector d m)
    (n : Point d) (g : Field d m) (θ : Point d) : Value m :=
  vec fun α => (dirichletMultiplier A H χstar V n θ).mulVec (fun β => g θ β) α

/-- `gbar` is the homogenized Dirichlet datum for the oscillating datum `g`. At the boundary point `x` with
the normal `n` it is the mean of `dirichletIntegrand` over the phase. AKMP, (6.13); SZ17, (2.13). -/
def DirichletData (Ω : Domain d) (A : Coeff d m) (H : Tensor d m)
    (χstar : Corrector d m) (g : BoundaryInput d (Fin m)) (gbar : Field d m) : Prop :=
  MemLp gbar ⊤ (surface Ω) ∧
  ∀ x ∈ boundary Ω, IsUnit (normalBlock H (Ω.normal x)).det ∧ ∃ V,
    DirichletLayers A χstar (Ω.normal x) V ∧
    Integrable (dirichletIntegrand A H χstar V (Ω.normal x) (fun θ => g (x, θ))) (torus d) ∧
    gbar x = average (dirichletIntegrand A H χstar V (Ω.normal x) (fun θ => g (x, θ)))

/-- The component of `H* E - A* (E + ∇ χstar k β)` normal to the boundary, where `E` is the gradient of
`y_k e_β`, and `H*` and `A*` are the adjoint tensors. SZ16, (1.14); SZ17, (3.7). -/
def neumannLiftDatum (A : Coeff d m) (H : Tensor d m) (χstar : Corrector d m)
    (n : Point d) (k : Fin d) (β : Fin m) (θ : Point d) : Value m :=
  vec fun α => ∑ i, n i *
    (H k i β α - flux (adjoint A) (fun y => affine k β y + χstar k β y) i θ α)

/-- The normal `n` is Diophantine, and `V k β` is the layer for the adjoint coefficient with the flux
`neumannLiftDatum`, and the only one. SZ17, (3.7) and Lemma 3.1. -/
def NeumannLayers (A : Coeff d m) (H : Tensor d m) (χstar : Corrector d m)
    (n : Point d) (V : CylinderCorrector d m) : Prop :=
  Diophantine n ∧
  ∀ k β, NeumannLift (adjoint A) n (neumannLiftDatum A H χstar n k β) (V k β) ∧
    ∀ W, NeumannLift (adjoint A) n (neumannLiftDatum A H χstar n k β) W →
      EqOn W (V k β) (cylinder d)

/-- The sum of the products of `g_ij` with the derivatives of `y_k e_β + χstar k β + V k β` along the
boundary in the directions `n_i e_j - n_j e_i`. SZ16, (6.2). -/
def neumannMeanIntegrand (χstar : Corrector d m) (V : CylinderCorrector d m)
    (n : Point d) (g : Point d → Vec (NeumannIndex d m)) (k : Fin d) (θ : Point d) :
    Value m :=
  vec fun β => ∑ i, ∑ j, ∑ α, g θ (i, j, α) *
    (fderiv ℝ (fun y => affine k β y + χstar k β y + V k β (y, 0))
      θ (tangent n i j)) α

/-- The matrix `(∑ n_i H_ji) (n · H n)⁻¹`. SZ16, (6.9); SZ17, (3.6). -/
def neumannPrefactor (H : Tensor d m) (n : Point d) (j : Fin d) : Block m :=
  (∑ i, n i • H j i) * (normalBlock H n)⁻¹

/-- `gbar` is the array of the homogenized Neumann data for the oscillating array `g`. At the boundary points
with Diophantine normal, which are almost all, the entries with the spatial indices `j` and `k` are the matrix
`neumannPrefactor` for `j` applied to the mean of `neumannMeanIntegrand` for `k`. SZ16, (6.2) and (6.9); SZ17, (3.6). -/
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

/-! ## The normal component of a field. From `BoundaryLayers/Defs/Data/Comparison.lean`. -/

section

open MeasureTheory Set
open scoped BigOperators ContDiff

variable {d m : ℕ}

/-- The component `∑ n_i F_i` of the field `F` normal to the boundary, at the depth zero. -/
def dataFaceFlux (n : Point d) (F : Fin d → LiftFunction d m) (θ : Point d) : Value m :=
  ∑ i, n i • F i (θ, 0)

end

/-! ## Scalar coefficients. From `BoundaryLayers/Defs/Kink/Scalar.lean`. -/

section

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace Kink

variable {d : ℕ}

/-- The scalar coefficient `a(y) I`. -/
def isotropic (a : Point d → ℝ) : Coeff d 1 := fun y i j =>
  if i = j then a y • 1 else 0

end Kink

end

/-! ## The flux in the Neumann problem. From `BoundaryLayers/Defs/Lift/Boundary.lean`. -/

section

open scoped BigOperators

variable {d m : ℕ}

/-- The flux `∑ T_ij · ∇ f_ij` in the Neumann problem, with `T_ij = n_i e_j - n_j e_i`. -/
def liftTangentDatum (n : Point d) (f : Fin d → Fin d → Field d m) : Field d m :=
  fun θ => ∑ i, ∑ j, fderiv ℝ (f i j) θ (tangent n i j)

end

/-! ## The inputs of the laminate, and kinks. From `BoundaryLayers/Defs/Main/Lipschitz.lean`. -/

section

open MeasureTheory Set
open scoped BigOperators ENNReal ContDiff

/-- The Dirichlet input `sin(2π y₁)`. -/
def kinkDirichlet (d : ℕ) (hd : 2 ≤ d) : BoundaryInput d (Fin 1) := fun z =>
  vec fun _ => Real.sin (2 * Real.pi * z.2 ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩)

/-- The Neumann input with the single entry `g₁₂ = sin(2π y₁)`. -/
def kinkNeumann (d : ℕ) (hd : 2 ≤ d) : BoundaryInput d (NeumannIndex d 1) := fun z =>
  vec fun a => if a.1 = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩ ∧ a.2.1 = ⟨1, hd⟩ then
    Real.sin (2 * Real.pi * z.2 ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩) else 0

/-- No representative of `u` is differentiable along the boundary at `p`. -/
def NoDerivativeAt {d : ℕ} {ι : Type*} [Fintype ι] (Ω : Domain d)
    (u : Point d → Vec ι) (p : Point d) : Prop :=
  ∀ v : Point d → Vec ι, v =ᵐ[surface Ω] u → ¬ DifferentiableWithinAt ℝ v (boundary Ω) p

end

/-! ## Complex vectors and gradients. From `BoundaryLayers/Defs/Phase/Spectrum.lean`. -/

section

open MeasureTheory Set
open scoped BigOperators ENNReal

/-- The frequencies of functions on the torus. -/
abbrev PhaseMode (d : ℕ) := Fin d → ℤ

/-- Complex vectors with the Euclidean norm. -/
abbrev PhaseVec (ι : Type) [Fintype ι] := EuclideanSpace ℂ ι

/-- Complex gradients, with a spatial index and a system index. -/
abbrev PhaseGrad (d m : ℕ) := PhaseVec (Fin d × Fin m)

variable {d m : ℕ}

/-- The vector `2π k`, for the frequency `k`. -/
def phaseFreq (k : PhaseMode d) : Point d := (2 * Real.pi) • lattice k

/-- The tensor product `n ⊗ f`, with the entries `n_i f_β`. -/
def phaseNormal (n : Point d) (f : PhaseVec (Fin m)) : PhaseGrad d m :=
  WithLp.toLp 2 (fun a : Fin d × Fin m => (n a.1 : ℂ) * f a.2)

/-- The contraction `∑ n_i e_iα` in the spatial index. -/
def phaseContract (n : Point d) (e : PhaseGrad d m) : PhaseVec (Fin m) :=
  WithLp.toLp 2 (fun α => ∑ i : Fin d, (n i : ℂ) * e (i, α))

/-- The Fourier coefficients with the frequency `k` of the components of `u`. -/
def phaseSlice {ι : Type} [Fintype ι] (u : Point d → Vec ι) (k : PhaseMode d) :
    PhaseVec ι :=
  WithLp.toLp 2 (fun a => cellCoeff (fun y => (u y a : ℂ)) k)

end

/-! ## Invariant graphs and cones. From `BoundaryLayers/Defs/Regularity/Abstract.lean`. -/

section

open Set
open scoped ContDiff

section Graphs

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]

/-- The graph of `X` is invariant under `M`. -/
def GraphInvariant (M : U × U →L[ℂ] U × U) (X : U →L[ℂ] U) : Prop :=
  ∀ u, (M (u, X u)).2 = X (M (u, X u)).1

end Graphs

section Cones

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Radius and direction off the center; the direction ranges over a neighborhood of the unit sphere. -/
def polarDomain (E : Type*) [NormedAddCommGroup E] : Set (ℝ × E) :=
  Ioi 0 ×ˢ {θ | 1 / 2 < ‖θ‖ ∧ ‖θ‖ < 2}

/-- The function `r B(r, ω)` in polar coordinates with center `a`. It vanishes at `a`. -/
def cone (a : E) (B : ℝ × E → V) (x : E) : V :=
  ‖x - a‖ • B (‖x - a‖, ‖x - a‖⁻¹ • (x - a))

end Cones

end

/-! ## Rational directions and cones on the sphere. From `BoundaryLayers/Defs/Regularity/Sphere.lean`. -/

section

open Set
open scoped ContDiff

variable {D : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The integer vectors without a common factor. Each rational direction has exactly one such vector. -/
def PrimitiveVector {d : ℕ} (k : Fin d → ℤ) : Prop := k ≠ 0 ∧ Finset.univ.gcd k = 1

/-- The unit vector in the direction of an integer vector. Its height is `‖lattice k‖`. -/
def direction {d : ℕ} (k : Fin d → ℤ) : Point d := ‖lattice k‖⁻¹ • lattice k

/-- Orthonormal coordinates in the hyperplane orthogonal to each rational direction. -/
def IsFrame (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)) : Prop :=
  ∀ k y, inner ℝ (direction k) (e k y) = 0

/-- The cone with profile `B` on the cap around `ν`, and zero on the opposite half of the sphere. -/
def capCone (ν : Point (D + 1)) (e : Point D →ₗᵢ[ℝ] Point (D + 1)) (B : ℝ × Point D → V) (n : Point (D + 1)) : V :=
  open Classical in
  if 0 < inner ℝ ν n then cone 0 B (ContinuousLinearMap.adjoint e.toContinuousLinearMap n) else 0

/-- The open shell around the unit sphere. -/
def shell (d : ℕ) : Set (Point d) := {x | 1 / 2 < ‖x‖ ∧ ‖x‖ < 2}

end

/-! ## Function spaces. From `BoundaryLayers/Defs/Regularity/Spaces.lean`. -/

section

open MeasureTheory Set
open scoped ContDiff ENNReal

variable {D : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `F` belongs to the Besov space `B^s_{p,∞}` with norm at most `N`. The norm is defined with differences of
order `J`, and `J > s` is an integer. -/
def BesovBound (s : ℝ) (p : ℝ≥0∞) (J : ℕ) (N : ℝ) (F : Point D → V) : Prop :=
  AEStronglyMeasurable F volume ∧ eLpNorm F p volume ≤ ENNReal.ofReal N ∧
  ∀ h, ‖h‖ ≤ 1 → eLpNorm ((fwdDiff h)^[J] F) p volume ≤ ENNReal.ofReal (N * ‖h‖ ^ s)

/-- `G` is the weak derivative of order `k` of `F`. -/
def WeakDeriv (k : ℕ) (F : Point D → V) (G : Point D → Point D [×k]→L[ℝ] V) : Prop :=
  LocallyIntegrable F volume ∧ LocallyIntegrable G volume ∧
  ∀ φ : Point D → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ v : Fin k → Point D,
    ∫ x, iteratedFDeriv ℝ k φ x v • F x = (-1 : ℝ) ^ k • ∫ x, φ x • G x v

/-- `F` belongs to the Sobolev space `W^{k + θ, p}`, `0 ≤ θ < 1`, with norm at most `N`: the weak derivatives through
order `k` are in `L^p`, and for `θ > 0` the last one has a finite Gagliardo seminorm. -/
def SobolevBound (k : ℕ) (θ p N : ℝ) (F : Point D → V) : Prop :=
  ∃ G : (j : ℕ) → Point D → Point D [×j]→L[ℝ] V,
    (∀ j ≤ k, WeakDeriv j F (G j) ∧ eLpNorm (G j) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal N) ∧
    (0 < θ → ∫⁻ h : Point D, ENNReal.ofReal (‖h‖ ^ (-(D + θ * p))) *
      eLpNorm (fun x => G k (x + h) - G k x) (ENNReal.ofReal p) volume ^ p ≤ ENNReal.ofReal (N ^ p))

end

/-! ## Kernels, and coordinates of the boundary. From `BoundaryLayers/Defs/Regularity/Kernel.lean`. -/

section

open MeasureTheory Set
open scoped ContDiff

variable {D d : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The kernel `K n y`, for unit vectors `n` and phases `y`, is the sum of the smooth function `K₀` and of the cones
with profiles `B k` at the rational directions `k`. All functions are smooth in all variables and periodic in the phase,
and the profiles decrease faster than every power `N` of the height. The number `C j N` bounds the derivatives of order
`j`. -/
structure KernelSeries (C : ℕ → ℕ → ℝ) (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1))
    (K₀ : Point (D + 1) × Point (D + 1) → W) (B : (Fin (D + 1) → ℤ) → (ℝ × Point D) × Point (D + 1) → W)
    (K : Point (D + 1) → Point (D + 1) → W) : Prop where
  smooth : ContDiffOn ℝ ∞ K₀ (shell (D + 1) ×ˢ univ)
  bound : ∀ j, ∀ z ∈ shell (D + 1) ×ˢ univ, ‖iteratedFDeriv ℝ j K₀ z‖ ≤ C j 0
  periodic : ∀ x, Periodic fun y => K₀ (x, y)
  profile : ∀ k, PrimitiveVector k → ContDiffOn ℝ ∞ (B k) (polarDomain (Point D) ×ˢ univ)
  profile_bound : ∀ k, PrimitiveVector k → ∀ j N, ∀ z ∈ polarDomain (Point D) ×ˢ univ,
    ‖iteratedFDeriv ℝ j (B k) z‖ ≤ C j N * (‖lattice k‖ ^ N)⁻¹
  profile_periodic : ∀ k z, Periodic fun y => B k (z, y)
  support : ∀ k, PrimitiveVector k → ∀ z ∈ polarDomain (Point D), 1 / 2 ≤ z.1 → ∀ y, B k (z, y) = 0
  hasSum : ∀ x, ‖x‖ = 1 → ∀ y, HasSum (fun k : {k : Fin (D + 1) → ℤ // PrimitiveVector k} =>
    capCone (direction k.1) (e k.1) (fun z => B k.1 (z, y)) x) (K x y - K₀ (x, y))

/-- The matrix kernel `K` applied to the datum `g` at the boundary point `x` with normal `n`, averaged over the
phase. -/
def kernelMean {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (K : Point d → Point d → Vec (ι₁ × ι₂))
    (g : BoundaryInput d ι₂) (n x : Point d) : Vec ι₁ :=
  vec fun i => average fun y => ∑ j, K n y (i, j) * g (x, y) j

/-- Smooth local coordinates `ψ` on the open set `U` for the boundary of the domain. -/
structure BoundaryChart (Ω : Domain d) (U : Set (Point D)) (ψ : Point D → Point d) : Prop where
  isOpen : IsOpen U
  smooth : ContDiffOn ℝ ∞ ψ U
  mapsTo : ∀ y ∈ U, ψ y ∈ boundary Ω
  injOn : InjOn ψ U
  immersion : ∀ y ∈ U, Function.Injective (fderiv ℝ ψ y)

/-- The norm `C^j L^2` of the datum in local coordinates, over the set `S`: the slow derivatives through order `j`, in
`L^2` with respect to the phase. -/
def chartNorm {ι : Type} [Fintype ι] (ψ : Point D → Point d) (S : Set (Point D)) (g : BoundaryInput d ι) (j : ℕ) : ℝ :=
  ⨆ y : S, ∑ i ∈ Finset.range (j + 1), √(∫ θ, ‖iteratedFDeriv ℝ i (fun z => g (ψ z, θ)) y.1‖ ^ 2 ∂torus d)

end

/-! ## The structure and the regularity of the data. From `BoundaryLayers/Defs/Main/Structure.lean`. -/

section

open MeasureTheory Set
open scoped ContDiff ENNReal

/-- The homogenized data are averages of the datum against a kernel which depends only on the normal and on the
coefficient. This kernel is continuous jointly in the unit normal and the phase, and it is a smooth function plus a
rapidly convergent series of cones at the rational directions. Each constant depends on the coefficient only through its
ellipticity `ell` and through the bound for its derivatives up to the order `r j N`. -/
def StructureEstimate (ι : Type) [Fintype ι] (D m : ℕ)
    (IsData : Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
      BoundaryInput (D + 1) ι → (Point (D + 1) → Vec ι) → Prop) : Prop :=
  ∃ r : ℕ → ℕ → ℕ, ∀ ell : ℝ, ∃ C : ℕ → ℕ → ℝ → ℝ,
    ∀ (M : ℕ → ℝ) (A : Coeff (D + 1) m) χ χstar H (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)),
      Elliptic ell A → SmoothCoefficients A → (∀ i, CoefficientBound i (M i) A) → HasCells A χ χstar H → IsFrame e →
      ∃ K₀ B K,
        ContinuousOn (fun z : Point (D + 1) × Point (D + 1) => K z.1 z.2) (Metric.sphere 0 1 ×ˢ Set.univ) ∧
        KernelSeries (fun j N => C j N (M (r j N))) e K₀ B K ∧
        ∀ (Ω : Domain (D + 1)) (g : BoundaryInput (D + 1) ι) gbar, SmoothDatum g → IsData Ω A H χstar g gbar →
          gbar =ᵐ[surface Ω] fun x => kernelMean K g (Ω.normal x) x

/-- The normal at the boundary point `x` is a rational direction. -/
def RationalNormal {d : ℕ} (Ω : Domain d) (x : Point d) : Prop :=
  ∃ k : Fin d → ℤ, PrimitiveVector k ∧ Ω.normal x = direction k

/-- `v` is the continuous representative of the homogenized datum. -/
def ContinuousDatum {d : ℕ} {ι : Type*} [Fintype ι] (Ω : Domain d) (gbar v : Point d → Vec ι) : Prop :=
  ContinuousOn v (boundary Ω) ∧ v =ᵐ[surface Ω] gbar

/-- A property `P Ω U ψ N F` of the homogenized data in local coordinates. The function `F` is the continuous
representative `v` of the datum in the coordinates `ψ` on `U`, multiplied by the cutoff function `φ`. The number `N` is
a constant times the norm of the datum `g` in `C^j L^2` over the support of `φ`. The constant depends on the coefficient
only through its ellipticity and through a bound for its derivatives up to the order `k`, and `k` depends only on the
dimensions, on `j` and on the property. Every boundary point has such coordinates; the library proves this in
`RegCharts.proof`. -/
def LocalEstimate (ι : Type) [Fintype ι] (D m : ℕ)
    (IsData : Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
      BoundaryInput (D + 1) ι → (Point (D + 1) → Vec ι) → Prop)
    (j : ℕ) (P : Domain (D + 1) → Set (Point D) → (Point D → Point (D + 1)) → ℝ → (Point D → Vec ι) → Prop) :
    Prop :=
  ∃ k : ℕ, ∀ (Ω : Domain (D + 1)) (U : Set (Point D)) (ψ : Point D → Point (D + 1)) (φ : Point D → ℝ) (ell M : ℝ),
    BoundaryChart Ω U ψ → ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Coeff (D + 1) m) (g : BoundaryInput (D + 1) ι) χ χstar H gbar,
      Elliptic ell A → SmoothCoefficients A → CoefficientBound k M A → SmoothDatum g → HasCells A χ χstar H →
      IsData Ω A H χstar g gbar →
      ∃ v, ContinuousDatum Ω gbar v ∧ P Ω U ψ (C * chartNorm ψ (tsupport φ) g j) fun y => φ y • v (ψ y)

/-- The regularity of the homogenized data: the Besov spaces `B^{1 + D / p}_{p,∞}` for `1 ≤ p ≤ ∞`, the Sobolev spaces
`W^{k + θ, p}` for `k + θ < 1 + D / p` and `p < ∞`, and weak `L^{D / (j - 1)}` for the derivatives of order
`2 ≤ j ≤ D`. -/
def RegularityEstimate (ι : Type) [Fintype ι] (D m : ℕ)
    (IsData : Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
      BoundaryInput (D + 1) ι → (Point (D + 1) → Vec ι) → Prop) : Prop :=
  (∀ (J : ℕ) (p : ℝ≥0∞), 1 ≤ p → 1 + D / p.toReal < J →
    LocalEstimate ι D m IsData J fun _ _ _ => BesovBound (1 + D / p.toReal) p J) ∧
  (∀ (k : ℕ) (θ p : ℝ), 1 ≤ p → 0 ≤ θ → θ < 1 → k + θ < 1 + D / p →
    LocalEstimate ι D m IsData ⌈k + θ⌉₊ fun _ _ _ => SobolevBound k θ p) ∧
  ∀ j : ℕ, 2 ≤ j → j ≤ D → LocalEstimate ι D m IsData j fun _ _ _ N F =>
    ∃ G : Point D → Point D [×j]→L[ℝ] Vec ι, WeakDeriv j F G ∧
      ∀ t > 0, volume {x | t < ‖G x‖} ≤ ENNReal.ofReal ((N / t) ^ ((D : ℝ) / (j - 1)))

/-- In dimension two the derivative of the homogenized data along the boundary is a Lipschitz function plus an
absolutely convergent series of jumps at points with rational normal. -/
def JumpEstimate (ι : Type) [Fintype ι] (m : ℕ)
    (IsData : Domain 2 → Coeff 2 m → Tensor 2 m → Corrector 2 m →
      BoundaryInput 2 ι → (Point 2 → Vec ι) → Prop) : Prop :=
  LocalEstimate ι 1 m IsData 2 fun Ω U ψ N F =>
    ∃ (I : Type) (_ : Countable I) (a : I → ℝ) (w : I → Vec ι) (G : ℝ → Vec ι),
      (∀ i, a i • basis 0 ∈ U ∧ RationalNormal Ω (ψ (a i • basis 0))) ∧ (∀ s t, ‖G s - G t‖ ≤ N * |s - t|) ∧
      Summable (fun i => ‖w i‖) ∧ ∑' i, ‖w i‖ ≤ N ∧
      ∀ s t : ℝ, F (t • basis 0) - F (s • basis 0) = ∫ τ in s..t, (G τ + ∑' i, if a i < τ then w i else 0)

/-- The continuous representative is differentiable along the boundary at every point with irrational normal. -/
def DifferentiabilityEstimate (ι : Type) [Fintype ι] (D m : ℕ)
    (IsData : Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
      BoundaryInput (D + 1) ι → (Point (D + 1) → Vec ι) → Prop) : Prop :=
  ∀ (Ω : Domain (D + 1)) (ell : ℝ) (A : Coeff (D + 1) m) (g : BoundaryInput (D + 1) ι) χ χstar H gbar,
    Elliptic ell A → SmoothCoefficients A → SmoothDatum g → HasCells A χ χstar H → IsData Ω A H χstar g gbar →
    ∃ v, ContinuousDatum Ω gbar v ∧
      ∀ x ∈ boundary Ω, ¬ RationalNormal Ω x → DifferentiableWithinAt ℝ v (boundary Ω) x

/-- One kink excludes all other spaces on the critical line. If the continuous representative `v` is not differentiable
at a point where the cutoff function `φ` is not zero, then `φ v` is not in `B^{1 + D / p}_{p,q}` for `1 ≤ p ≤ ∞` and
`0 < q < ∞`, and not in `W^{1 + D / p, p}` for `1 ≤ p < ∞`. For `D ≥ 2` its derivatives of order `D + 1` are not all
measures: their pairing with test functions near the point is not bounded by the supremum norm. -/
def SharpnessEstimate (ι : Type) [Fintype ι] (D m : ℕ)
    (IsData : Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
      BoundaryInput (D + 1) ι → (Point (D + 1) → Vec ι) → Prop) : Prop :=
  ∀ (Ω : Domain (D + 1)) (U : Set (Point D)) (ψ : Point D → Point (D + 1)) (φ : Point D → ℝ) (y₀ : Point D) (ell : ℝ)
    (A : Coeff (D + 1) m) (g : BoundaryInput (D + 1) ι) χ χstar H gbar v,
    BoundaryChart Ω U ψ → ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U → φ y₀ ≠ 0 →
    Elliptic ell A → SmoothCoefficients A → SmoothDatum g → HasCells A χ χstar H → IsData Ω A H χstar g gbar →
    ContinuousDatum Ω gbar v → ¬ DifferentiableWithinAt ℝ v (boundary Ω) (ψ y₀) →
    (∀ (J : ℕ) (p : ℝ≥0∞) (q : ℝ), 1 ≤ p → 1 + D / p.toReal < J → 0 < q →
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal t⁻¹ * (⨆ h ∈ Metric.closedBall (0 : Point D) t,
        eLpNorm ((fwdDiff h)^[J] fun y => φ y • v (ψ y)) p volume /
          ENNReal.ofReal (t ^ (1 + D / p.toReal))) ^ q = ⊤) ∧
    (∀ (k : ℕ) (θ p N : ℝ), 1 ≤ p → 0 ≤ θ → θ < 1 → k + θ = 1 + D / p →
      ¬ SobolevBound k θ p N fun y => φ y • v (ψ y)) ∧
    (2 ≤ D → ∀ r > 0, ∀ N : ℝ, ∃ (η : Point D → ℝ) (w : Fin (D + 1) → Point D),
      ContDiff ℝ ∞ η ∧ tsupport η ⊆ Metric.ball y₀ r ∧ (∀ x, |η x| ≤ 1) ∧ (∀ i, ‖w i‖ ≤ 1) ∧
      N < ‖∫ y, iteratedFDeriv ℝ (D + 1) η y w • φ y • v (ψ y)‖)

/-- Without kinks in the support of the cutoff function the homogenized data are of class `C^{1,1}`, and they have one
more derivative in all these spaces. For `D ≥ 2` the last part with `k = D + 1`, `θ = 0`, `p = 1` says that the
derivatives of order `D + 1` are integrable functions. -/
def NoKinkEstimate (ι : Type) [Fintype ι] (D m : ℕ)
    (IsData : Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
      BoundaryInput (D + 1) ι → (Point (D + 1) → Vec ι) → Prop) : Prop :=
  (LocalEstimate ι D m IsData 3 fun _ _ _ N F => Differentiable ℝ F →
    ContDiff ℝ 1 F ∧ ∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ N * ‖x - y‖) ∧
  (∀ (J : ℕ) (p : ℝ≥0∞), 1 ≤ p → 2 + D / p.toReal < J →
    LocalEstimate ι D m IsData (J + 1) fun _ _ _ N F => Differentiable ℝ F → BesovBound (2 + D / p.toReal) p J N F) ∧
  ∀ (k : ℕ) (θ p : ℝ), 1 ≤ p → 0 ≤ θ → θ < 1 → k + θ < 2 + D / p →
    LocalEstimate ι D m IsData (⌈k + θ⌉₊ + 1) fun _ _ _ N F => Differentiable ℝ F → SobolevBound k θ p N F

end

/-! ## Layers with finitely many Fourier modes. From `BoundaryLayers/Defs/Regularity/Layer.lean`. -/

section

variable {U W G : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- The operators of a layer problem for finitely many Fourier modes. The potentials `u` are in `U`, their
derivatives in the depth in `W`, and the gradients and fluxes in `G`. They are used here for a single mode, see
`oneMode`. -/
structure LayerOps (U W G : Type*) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup G] [InnerProductSpace ℂ G] where
  normal : W →L[ℂ] G
  tangent : U →L[ℂ] G
  phase : U →L[ℂ] U
  embed : U →L[ℂ] W
  coeff : G →L[ℂ] G

namespace LayerOps

variable (o : LayerOps U W G)

/-- The block of the coefficient in the direction normal to the boundary. -/
def block : W →L[ℂ] W := (ContinuousLinearMap.adjoint o.normal).comp (o.coeff.comp o.normal)

/-- The derivative in the depth, as a function of the potential `u` and of the normal flux `h`. -/
def slope : U × U →L[ℂ] W := (ContinuousLinearMap.inverse o.block).comp
  (((ContinuousLinearMap.adjoint o.normal).comp (o.coeff.comp o.tangent)).comp (ContinuousLinearMap.fst ℂ U U) -
    o.embed.comp (ContinuousLinearMap.snd ℂ U U))

/-- The gradient. The derivative in the depth has a minus sign because the normal is the outward one. -/
def gradient : U × U →L[ℂ] G :=
  o.tangent.comp (ContinuousLinearMap.fst ℂ U U) - o.normal.comp o.slope

/-- The flux: the coefficient applied to the gradient. -/
def flux : U × U →L[ℂ] G := o.coeff.comp o.gradient

/-- The matrix of the equation for the potential and the normal flux, as a system of ordinary
differential equations in the depth. -/
def generator : U × U →L[ℂ] U × U :=
  ContinuousLinearMap.prod
    (o.phase.comp (ContinuousLinearMap.fst ℂ U U) + (ContinuousLinearMap.adjoint o.embed).comp o.slope)
    (o.phase.comp (ContinuousLinearMap.snd ℂ U U) - (ContinuousLinearMap.adjoint o.tangent).comp o.flux)

end LayerOps

end

/-! ## The solutions which decay in the depth. From `BoundaryLayers/Defs/Regularity/Ball.lean`. -/

section

/-- The map from potentials to fluxes for the solutions which decay in the depth: its graph is invariant,
and the energy is not negative on it. It is zero if there is no such map. -/
def forwardGraph {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] (M : U × U →L[ℂ] U × U) : U →L[ℂ] U :=
  open Classical in
  if h : ∃ X : U →L[ℂ] U, GraphInvariant M X ∧ ∀ u, 0 ≤ (inner ℂ u (X u)).re then h.choose else 0

variable {d m : ℕ} {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- The linear map `f ↦ n ⊗ f`. -/
def normalMap (n : Point d) : PhaseVec (Fin m) →L[ℂ] PhaseGrad d m :=
  LinearMap.toContinuousLinearMap
    { toFun := phaseNormal n
      map_add' := fun f g => by ext a; simp [phaseNormal, mul_add]
      map_smul' := fun c f => by ext a; simp [phaseNormal, mul_left_comm] }

end

/-! ## The Dirichlet-to-Neumann map for one frequency. From `BoundaryLayers/Defs/Regularity/Tail.lean`. -/

section

open MeasureTheory Set
open scoped BigOperators

variable {d m : ℕ}

/-- The operators for one Fourier mode, that is, for functions `exp (i ξ · x) u(t)` of the point `x` and of the
depth `t` in a half-space with outer normal `n`, and for the constant coefficient `T`. -/
def oneMode (T : PhaseGrad d m →L[ℂ] PhaseGrad d m) (n ξ : Point d) :
    LayerOps (PhaseVec (Fin m)) (PhaseVec (Fin m)) (PhaseGrad d m) where
  normal := normalMap n
  tangent := Complex.I • normalMap ξ
  phase := 0
  embed := ContinuousLinearMap.id ℂ _
  coeff := T

/-- The Dirichlet-to-Neumann matrix of the constant coefficient `T` in a half-space with outer normal `n`, for boundary
values with the frequency `ξ`. -/
def symbol (T : PhaseGrad d m →L[ℂ] PhaseGrad d m) (n ξ : Point d) : PhaseVec (Fin m) →L[ℂ] PhaseVec (Fin m) :=
  forwardGraph (oneMode T n ξ).generator

/-- The linear map on complex gradients which is given by a real tensor. -/
def tensorMap (H : Tensor d m) : PhaseGrad d m →L[ℂ] PhaseGrad d m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ζ => WithLp.toLp 2 fun a : Fin d × Fin m => ∑ i, ∑ β, (H a.1 i a.2 β : ℂ) * ζ (i, β)
      map_add' := fun f g => by ext a; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by ext a; simp [Finset.mul_sum, mul_left_comm] }

/-- The unit tangential frequency of the mode `c k` for the normal `√(1 - ρ²) ν + ρ ω`, in the limit `ρ → 0`. -/
def slowFreq (c : ℤ) (ω : Point d) : Point d := (-(Int.sign c : ℝ)) • ω

/-- The point of the unit sphere at the distance `r` from the axis `ν`, in the direction `ω`. -/
def nearPoint (ν ω : Point d) (r : ℝ) : Point d := √(1 - r ^ 2) • ν + r • ω

end

/-! ## The two problems behind a kink. From `BoundaryLayers/Defs/Main/Cones.lean`. -/

section

open MeasureTheory Set Filter Topology

variable {d m : ℕ}

/-- A smooth periodic function of the phase which depends only on the position `ν · θ` of the boundary. -/
def PlaneFunction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ν : Point d) (φ : Point d → F) : Prop :=
  TorusSmooth φ ∧ ∀ θ θ', inner ℝ ν θ = inner ℝ ν θ' → φ θ = φ θ'

/-- `φ` is the limit, far from the boundary, of the layer with normal `ν` and boundary values `f`. -/
def LayerLimit (A : Coeff d m) (ν : Point d) (f φ : Field d m) : Prop :=
  PlaneFunction ν φ ∧ ∃ v, DirichletLift A ν f v ∧ ∀ θ, Tendsto (fun t => v (θ, t)) atTop (𝓝 (φ θ))

/-- The field `∑ T_ij w_ij`, whose divergence is the prescribed flux `∑ T_ij · ∇ w_ij`. -/
def boundaryCurrent (ν : Point d) (w : Fin d → Fin d → Field d m) (θ : Point d) : Vec (Fin d × Fin m) :=
  vec fun a => ∑ i, ∑ j, tangent ν i j a.1 * w i j θ a.2

/-- `J` is the total current along the boundary in the layer with normal `ν` and prescribed flux `∑ T_ij · ∇ w_ij`:
the field `∑ T_ij w_ij` on the boundary plus the flux integrated over the depth, averaged over each plane. -/
def LayerCurrent (A : Coeff d m) (ν : Point d) (w : Fin d → Fin d → Field d m) (J : Point d → Vec (Fin d × Fin m)) :
    Prop :=
  PlaneFunction ν J ∧ ∃ v, NeumannLift A ν (liftTangentDatum ν w) v ∧
    (∀ θ i, IntegrableOn (fun t => liftFlux A ν v i (θ, t)) (Ioi 0)) ∧
    ∀ ψ : Point d → ℝ, PlaneFunction ν ψ →
      average (fun θ => ψ θ • J θ) = average fun θ => ψ θ • (boundaryCurrent ν w θ +
        vec fun a : Fin d × Fin m => ∫ t in Ioi (0 : ℝ), liftFlux A ν v a.1 (θ, t) a.2)

/-- A bounded solution of the homogenized equation in the half-space with outer normal `ν = direction k` which varies
only in the depth and in the direction `ω`, with the period of the position along `ω`. -/
structure SlowSolution (H : Tensor d m) (k : Fin d → ℤ) (ω : Point d) (w : Field d m) : Prop where
  smooth : SmoothNear {x | inner ℝ (direction k) x ≤ 0} w
  bounded : ∃ C, ∀ x, inner ℝ (direction k) x ≤ 0 → ‖w x‖ ≤ C
  equation : ∀ x, inner ℝ (direction k) x < 0 → ellipticOp (fun _ => H) w x = 0
  invariant : ∀ x z, inner ℝ (direction k) x ≤ 0 → inner ℝ (direction k) z = 0 → inner ℝ ω z = 0 → w (x + z) = w x
  periodic : ∀ x, inner ℝ (direction k) x ≤ 0 → w (x + ‖lattice k‖⁻¹ • ω) = w x

/-- The value of a function of the position at the boundary point `x`, when the position is `-x · ω`. -/
def slowValue {F : Type*} (ν ω : Point d) (φ : Point d → F) (x : Point d) : F := φ (-(inner ℝ ω x) • ν)

/-- The divergence along the boundary of the slowly varying current `J`. -/
def slowFlux (ν ω : Point d) (J : Point d → Vec (Fin d × Fin m)) (x : Point d) : Value m :=
  vec fun α => ∑ i, ω i * fderiv ℝ (fun y => slowValue ν ω J y (i, α)) x ω

/-- The mean over one period in the direction `ω`. -/
def slowMean (k : Fin d → ℤ) (ω : Point d) (F : Point d → ℝ) : ℝ :=
  ‖lattice k‖ * ∫ s in (0 : ℝ)..‖lattice k‖⁻¹, F (s • ω)

/-- `N` is the mean energy, per unit area of the boundary, of the solution of the homogenized equation with the boundary
values `φ`, tested with the boundary values `ψ`. -/
def ValueEnergy (H : Tensor d m) (k : Fin d → ℤ) (φ ψ : Field d m) (ω : Point d) (N : ℝ) : Prop :=
  ∃ w, SlowSolution H k ω w ∧ (∀ x, inner ℝ (direction k) x = 0 → w x = slowValue (direction k) ω φ x) ∧
    N = slowMean k ω fun x => inner ℝ (slowValue (direction k) ω ψ x) (conormal (fun _ => H) (direction k) w x)

/-- The same for the solution whose flux through the boundary is the divergence of the current `J`, tested with the
current `J'`. -/
def FluxEnergy (H : Tensor d m) (k : Fin d → ℤ) (J J' : Point d → Vec (Fin d × Fin m)) (ω : Point d) (N : ℝ) : Prop :=
  ∃ w, SlowSolution H k ω w ∧
    (∀ x, inner ℝ (direction k) x = 0 → conormal (fun _ => H) (direction k) w x = slowFlux (direction k) ω J x) ∧
    N = slowMean k ω fun x => inner ℝ (slowFlux (direction k) ω J' x) (w x)

/-- The function `v` on the boundary has at the point `x₀` with rational normal `direction k` the first-order expansion
`v x₀ + ρ (L ω + E ω)` with a linear function `L`, where `√(1 - ρ²) ν + ρ ω` is the normal at the point `x`. So `v` is
differentiable at `x₀` if and only if `E` is a linear function of `ω`. -/
def ConeExpansion {ι : Type*} [Fintype ι] (Ω : Domain d) (v : Point d → Vec ι) (k : Fin d → ℤ) (x₀ : Point d)
    (E : Point d → Vec ι) : Prop :=
  (∃ (L : Point d →L[ℝ] Vec ι) (C : ℝ), ∀ ω r, ∀ x ∈ boundary Ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → 0 < r →
    r ≤ 1 / 2 → Ω.normal x = nearPoint (direction k) ω r → ‖v x - v x₀ - r • (L ω + E ω)‖ ≤ C * r ^ 2) ∧
  (DifferentiableWithinAt ℝ v (boundary Ω) x₀ ↔
    ∃ L : Point d →L[ℝ] Vec ι, ∀ ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → E ω = L ω)

end

/-! ## The flux of a layer. From `BoundaryLayers/Defs/Trace/Faces.lean`. -/

section

open MeasureTheory
open scoped BigOperators

variable {d m : ℕ}

/-- The flux `n · A ∇v` through the boundary, for the layer `v` with normal `n`. -/
abbrev traceFlux (A : Coeff d m) (n : Point d) (v : LiftFunction d m) : Field d m :=
  dataFaceFlux n (liftFlux A n v)

/-- The derivatives of the boundary values of the layer `v` along the boundary, in all directions
`n_i e_j - n_j e_i`. -/
def traceTangents (n : Point d) (v : LiftFunction d m) :
    Point d → Vec (NeumannIndex d m) :=
  fun θ => vec fun (i, j, α) =>
    fderiv ℝ (fun y => v (y, 0)) θ (tangent n i j) α

end

/-! ## The terms of the cone formula. From `BoundaryLayers/Defs/Main/ConeTerms.lean`. -/

section

open MeasureTheory Set
open scoped BigOperators

variable {d m : ℕ}

/-- The form in Green's identity for two layers with different normals, in the direction `ω` of the difference of the
normals. The function `v` is a layer with normal `ν` for the coefficient `A`, and `v'` is one for the adjoint
coefficient. Here `(ν, 1)` is the direction of the depth at a fixed point of the coefficient. This is a linear function
of `ω`. -/
def layerGreen (A : Coeff d m) (ν ω : Point d) (v v' : LiftFunction d m) : ℝ :=
  -∫ t in Ioi (0 : ℝ), average fun θ =>
    inner ℝ (fderiv ℝ v' (θ, t) (ν, 1)) (∑ i, ω i • liftFlux A ν v i (θ, t)) +
    inner ℝ (∑ i, ω i • liftFlux (adjoint A) ν v' i (θ, t)) (fderiv ℝ v (θ, t) (ν, 1))

/-- The energy in the mode `c k` of the solution of the homogenized equation with the boundary values `φ`, tested with
the boundary values `ψ`: the length of the frequency times `ψ_c† Λ_c φ_c`, where `Λ_c` is the Dirichlet-to-Neumann
matrix for this mode. -/
def valueTerm (H : Tensor d m) (k : Fin d → ℤ) (φ ψ : Field d m) (ω : Point d) (c : ℤ) : ℂ :=
  ‖phaseFreq (c • k)‖ * inner ℂ (phaseSlice ψ (c • k))
    (symbol (tensorMap H) (direction k) (slowFreq c ω) (phaseSlice φ (c • k)))

/-- The flux `q_c = i ξ_c · J_c` in the mode `c k`, divided by the length of the frequency, for the current `J`. Here
`ξ_c` is the unit frequency `slowFreq c ω`, so this is a linear function of `ω` for each `c`. -/
def fluxMode (k : Fin d → ℤ) (J : Point d → Vec (Fin d × Fin m)) (ω : Point d) (c : ℤ) : PhaseVec (Fin m) :=
  Complex.I • phaseContract (slowFreq c ω) (phaseSlice J (c • k))

/-- The boundary value `Λ_c⁻¹ q_c` in the mode `c k` of the solution of the homogenized equation whose flux through the
boundary is the divergence of the current `J`. -/
def traceMode (H : Tensor d m) (k : Fin d → ℤ) (J : Point d → Vec (Fin d × Fin m)) (ω : Point d) (c : ℤ) :
    PhaseVec (Fin m) :=
  ContinuousLinearMap.inverse (symbol (tensorMap H) (direction k) (slowFreq c ω)) (fluxMode k J ω c)

/-- The energy in the mode `c k` of this solution, tested with the current `J'`. -/
def fluxTerm (H : Tensor d m) (k : Fin d → ℤ) (J J' : Point d → Vec (Fin d × Fin m)) (ω : Point d) (c : ℤ) : ℂ :=
  ‖phaseFreq (c • k)‖ * inner ℂ (fluxMode k J' ω c) (traceMode H k J ω c)

end

/-! ## Expansions at single points, and the examples with many kinks. From `BoundaryLayers/Defs/Main/Points.lean`. -/

section

open MeasureTheory Set
open scoped BigOperators

/-- The expansions at the points with rational normal in local coordinates `ψ`, with constants which are linear in the
norm of the datum `g` in `C^{l + 1} L^2` on a neighborhood `S'` of the compact set `S` of these points, and the
characterization of the kinks: the data are differentiable at the point if and only if the first coefficient `β 1` is a
linear function of the direction. The constant for the order `l` depends on the coefficient only through its ellipticity
and through a bound for its derivatives up to the order `o l`. -/
def RationalEstimate (ι : Type) [Fintype ι] (D m : ℕ)
    (IsData : Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
      BoundaryInput (D + 1) ι → (Point (D + 1) → Vec ι) → Prop) : Prop :=
  ∃ o : ℕ → ℕ, ∀ (Ω : Domain (D + 1)) (U S S' : Set (Point D)) (ψ : Point D → Point (D + 1)) (ell : ℝ),
    BoundaryChart Ω U ψ → IsCompact S → IsCompact S' → S' ⊆ U → S ⊆ interior S' →
    ∃ C : ℕ → ℝ → ℝ, ∀ (A : Coeff (D + 1) m) (g : BoundaryInput (D + 1) ι) χ χstar H gbar v,
      Elliptic ell A → SmoothCoefficients A → SmoothDatum g →
      HasCells A χ χstar H → IsData Ω A H χstar g gbar → ContinuousDatum Ω gbar v →
      ∀ (k : Fin (D + 1) → ℤ), ∀ y₀ ∈ S, PrimitiveVector k → Ω.normal (ψ y₀) = direction k →
        ∃ β : ℕ → Point (D + 1) → Vec ι, (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (β i) {ω | ω ≠ 0}) ∧ (∀ ω, β 0 ω = v (ψ y₀)) ∧
          (∀ (l : ℕ) (M : ℝ), CoefficientBound (o l) M A →
            ∀ ω r, ∀ y ∈ S, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → 0 < r → r ≤ 1 / 2 →
            Ω.normal (ψ y) = nearPoint (direction k) ω r →
            ‖v (ψ y) - ∑ i ∈ Finset.range (l + 1), r ^ i • β i ω‖ ≤
              C l M * chartNorm ψ S' g (l + 1) * ‖lattice k‖ ^ l * r ^ (l + 1)) ∧
          (DifferentiableWithinAt ℝ v (boundary Ω) (ψ y₀) ↔
            ∃ L : Point (D + 1) →L[ℝ] Vec ι, ∀ ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → β 1 ω = L ω)

/-- The boundary points whose normal has at least the distance `κ |k| ^ (-σ)` from the direction of every primitive
lattice vector `k`. -/
def diophantineSet {d : ℕ} (Ω : Domain d) (κ σ : ℝ) : Set (Point d) :=
  {x | x ∈ boundary Ω ∧ ∀ k, PrimitiveVector k → κ * ‖lattice k‖ ^ (-σ) ≤ ‖Ω.normal x - direction k‖}

/-- For all `0 < κ ≤ 1` and `σ > 0` there is one smooth function `G` on the boundary which agrees with the homogenized
data to every order at every point of `diophantineSet Ω κ σ`. The derivatives of `G` in local coordinates `ψ` through
order `l + 1` are at most `κ ^ (-l)` times the norm of the datum `g` in `C^{l + 1} L^2`. So at each of these points the
data have a Taylor expansion of every order `l`, whose error is uniform over the points. The constants depend on the
coefficient only through its ellipticity and through a bound for its derivatives up to the order `r l`. -/
def DiophantineEstimate (ι : Type) [Fintype ι] (D m : ℕ)
    (IsData : Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
      BoundaryInput (D + 1) ι → (Point (D + 1) → Vec ι) → Prop) : Prop :=
  ∀ σ : ℝ, 0 < σ → ∃ r : ℕ → ℕ, ∀ (Ω : Domain (D + 1)) (ell : ℝ),
    ∃ (C : ℕ → ℝ → ℝ) (C' : Set (Point D) → (Point D → Point (D + 1)) → ℕ → ℝ → ℝ),
    ∀ (κ : ℝ) (A : Coeff (D + 1) m) (g : BoundaryInput (D + 1) ι) χ χstar H gbar v, 0 < κ → κ ≤ 1 →
      Elliptic ell A → SmoothCoefficients A → SmoothDatum g → HasCells A χ χstar H → IsData Ω A H χstar g gbar →
      ContinuousDatum Ω gbar v →
      ∃ G : Point (D + 1) → Vec ι, (∀ U ψ, BoundaryChart (D := D) Ω U ψ → ContDiffOn ℝ (⊤ : ℕ∞) (G ∘ ψ) U) ∧
        ∀ (l : ℕ) (M : ℝ), CoefficientBound (r l) M A →
          (∀ x₀ ∈ diophantineSet Ω κ σ, ∀ x ∈ boundary Ω,
            ‖v x - G x‖ ≤ C l M * (κ ^ l)⁻¹ * ‖x - x₀‖ ^ (l + 1) * √(∫ θ, ‖g (x, θ)‖ ^ 2 ∂torus (D + 1))) ∧
          ∀ U S ψ, BoundaryChart (D := D) Ω U ψ → IsCompact S → S ⊆ U →
            (∀ j ≤ l + 1, ∀ y ∈ S,
              ‖iteratedFDeriv ℝ j (G ∘ ψ) y‖ ≤ C' S ψ l M * (κ ^ l)⁻¹ * chartNorm ψ S g (l + 1)) ∧
            (Convex ℝ S → ∀ y₀ ∈ S, ψ y₀ ∈ diophantineSet Ω κ σ → ∀ y ∈ S,
              ‖v (ψ y) - ∑ i ∈ Finset.range (l + 1),
                  ((Nat.factorial i : ℝ))⁻¹ • iteratedFDeriv ℝ i (G ∘ ψ) y₀ (fun _ => y - y₀)‖ ≤
                C' S ψ l M * (κ ^ l)⁻¹ * ‖y - y₀‖ ^ (l + 1) * chartNorm ψ S g (l + 1))

/-- The scalar coefficient `(1 + η a) I`. -/
def denseCoefficient {d : ℕ} (a : Point d → ℝ) (η : ℝ) : Coeff d 1 := Kink.isotropic fun y => 1 + η * a y

/-- The Dirichlet datum `-u · ∇a`. -/
def denseDirichlet {d : ℕ} (a : Point d → ℝ) (u : Point d) : BoundaryInput d (Fin 1) := fun z =>
  vec fun _ => -fderiv ℝ a z.2 u

/-- The Neumann data `g_il = -u_l ∂_i a`. -/
def denseNeumann {d : ℕ} (a : Point d → ℝ) (u : Point d) : BoundaryInput d (NeumannIndex d 1) := fun z =>
  vec fun b => -(u b.2.1 * fderiv ℝ a z.2 (basis b.1))

/-- `h` is the homogenized Neumann datum `∑ T_ij · ∇ gbar_ij`, in the weak sense. -/
def WeakTangentialDatum {d m : ℕ} (Ω : Domain d) (gbar : Point d → Vec (NeumannIndex d m)) (h : Field d m) : Prop :=
  MemLp h ⊤ (surface Ω) ∧ ∀ φ : Field d m, ContDiff ℝ (⊤ : ℕ∞) φ →
    ∫ x, inner ℝ (h x) (φ x) ∂surface Ω = neumannBoundary Ω 0 gbar φ

end

/-! ## Expansions with all derivatives in the phase, and a laminate. From `BoundaryLayers/Defs/Main/Phase.lean`. -/

section

open MeasureTheory Set
open scoped BigOperators

variable {d m : ℕ}

/-- The function `K` of the unit normal and of the phase is differentiable along the sphere at the normal `n₀`, together
with all its derivatives in the phase. The derivative in the direction `w` is the smooth periodic function `L w`. -/
def PhaseDifferentiableAt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (K : Point d → Point d → W)
    (n₀ : Point d) : Prop :=
  ∃ L : Point d →ₗ[ℝ] (Point d → W), (∀ w, TorusSmooth (L w)) ∧
    ∀ (s : ℕ) (ε : ℝ), 0 < ε → ∃ δ > 0, ∀ n, ‖n‖ = 1 → ‖n - n₀‖ ≤ δ → ∀ y,
      ‖iteratedFDeriv ℝ s (fun y => K n y - K n₀ y - L (n - n₀) y) y‖ ≤ ε * ‖n - n₀‖

/-- The function `K` of the unit normal and of the phase is smooth and periodic in the phase. At every rational
direction `k` it has expansions of every order `l` in powers of the distance `r` from this direction. The coefficients
`β i` are smooth functions of the direction `ω` of approach and of the phase, and `β 0` does not depend on `ω`. The
expansions hold for the derivatives of every order `s` in the phase, with the constant `C l s` times the power `l` of
the height of the direction. The function is differentiable at the direction `k` if and only if `β 1` is a linear
function of `ω`, and it is differentiable at every irrational normal. -/
def PhaseExpansion {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (C : ℕ → ℕ → ℝ)
    (K : Point d → Point d → W) : Prop :=
  (∀ n, ‖n‖ = 1 → TorusSmooth (K n)) ∧
  (∀ k, PrimitiveVector k → ∃ β : ℕ → Point d → Point d → W,
    (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Point d × Point d => β i z.1 z.2) ({ω | ω ≠ 0} ×ˢ univ)) ∧
    (∀ i ω, Periodic (β i ω)) ∧ (∀ ω, β 0 ω = K (direction k)) ∧
    (∀ l s ω r y, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → 0 < r → r ≤ 1 / 2 →
      ‖iteratedFDeriv ℝ s
          (fun y => K (nearPoint (direction k) ω r) y - ∑ i ∈ Finset.range (l + 1), r ^ i • β i ω y) y‖ ≤
        C l s * ‖lattice k‖ ^ l * r ^ (l + 1)) ∧
    (PhaseDifferentiableAt K (direction k) ↔
      ∃ L : Point d →ₗ[ℝ] (Point d → W), ∀ ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → β 1 ω = L ω)) ∧
  ∀ n, ‖n‖ = 1 → (∀ k, PrimitiveVector k → n ≠ direction k) → PhaseDifferentiableAt K n

/-- The kernel of the homogenized data, which represents the data for all domains and all inputs `g`, has these
expansions. The constant with the indices `l`, `s` depends on the coefficient only through its ellipticity `ell` and
through the bound for its derivatives up to the order `o l s`. -/
def KernelPhaseEstimate (ι : Type) [Fintype ι] (D m : ℕ)
    (IsData : Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
      BoundaryInput (D + 1) ι → (Point (D + 1) → Vec ι) → Prop) : Prop :=
  ∃ o : ℕ → ℕ → ℕ, ∀ ell : ℝ, ∃ C : ℕ → ℕ → ℝ → ℝ, ∀ (M : ℕ → ℝ) (A : Coeff (D + 1) m) χ χstar H,
    Elliptic ell A → SmoothCoefficients A → (∀ i, CoefficientBound i (M i) A) → HasCells A χ χstar H →
    ∃ K : Point (D + 1) → Point (D + 1) → Vec (ι × ι),
      ContinuousOn (fun z : Point (D + 1) × Point (D + 1) => K z.1 z.2) (Metric.sphere 0 1 ×ˢ univ) ∧
      PhaseExpansion (fun l s => C l s (M (o l s))) K ∧
      ∀ (Ω : Domain (D + 1)) (g : BoundaryInput (D + 1) ι) gbar, SmoothDatum g → IsData Ω A H χstar g gbar →
        gbar =ᵐ[surface Ω] fun x => kernelMean K g (Ω.normal x) x

/-- For fixed inputs the outputs of the layers and their pairings with a second input, as functions of the normal, have
continuous extensions from the Diophantine normals to the sphere with these expansions. The output is the boundary flux
in the Dirichlet problem, and in the Neumann problem it is the array of the tangential derivatives `T_ij · ∇` of the
boundary values. The number `M i` bounds the derivatives through order `i` of the coefficient and of the inputs. -/
def LayerPhaseEstimate (D m : ℕ) : Prop :=
  ∃ o : ℕ → ℕ → ℕ, ∀ ell : ℝ, ∃ C : ℕ → ℕ → ℝ → ℝ, ∀ (M : ℕ → ℝ) (A : Coeff (D + 1) m),
    Elliptic ell A → SmoothCoefficients A → (∀ i, CoefficientBound i (M i) A) →
    (∀ f f' : Field (D + 1) m, TorusSmooth f → TorusSmooth f' →
      (∀ i, CellJetBound i (M i) f ∧ CellJetBound i (M i) f') →
      ∃ (K : Point (D + 1) → Field (D + 1) m) (h : Point (D + 1) → ℝ),
        PhaseExpansion (fun l s => C l s (M (o l s))) K ∧
        PhaseExpansion (fun l s => C l s (M (o l s))) (fun n (_ : Point (D + 1)) => h n) ∧
        ∀ n v, Diophantine n → DirichletLift A n f v → K n = traceFlux A n v ∧
          h n = average fun θ => inner ℝ (f' θ) (traceFlux A n v θ)) ∧
    ∀ g g' : Fin (D + 1) → Fin (D + 1) → Field (D + 1) m,
      (∀ i j, TorusSmooth (g i j)) → (∀ i j, TorusSmooth (g' i j)) →
      (∀ a i j, CellJetBound a (M a) (g i j) ∧ CellJetBound a (M a) (g' i j)) →
      ∃ (K : Point (D + 1) → Point (D + 1) → Vec (NeumannIndex (D + 1) m)) (h : Point (D + 1) → ℝ),
        PhaseExpansion (fun l s => C l s (M (o l s))) K ∧
        PhaseExpansion (fun l s => C l s (M (o l s))) (fun n (_ : Point (D + 1)) => h n) ∧
        ∀ n v, Diophantine n → NeumannLift A n (liftTangentDatum n g) v → K n = traceTangents n v ∧
          h n = average fun θ => inner ℝ (liftTangentDatum n g' θ) (v (θ, 0))

/-- The scalar laminate `(1 + η cos(2π y₁)) I`. -/
def laminate (d : ℕ) (hd : 2 ≤ d) (η : ℝ) : Coeff d 1 :=
  denseCoefficient (fun y => Real.cos (2 * Real.pi * y ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩)) η

/-- The distance of the point `x` from the line through the first coordinate vector. -/
def axisDistance {d : ℕ} (hd : 2 ≤ d) (x : Point d) : ℝ :=
  ‖x - x ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩ • basis ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩‖

end

/-! ## Point masses and principal values. From `BoundaryLayers/Defs/Regularity/Principal.lean`. -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {D : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivatives of order `D + 1` of the function `F` on `ℝ ^ D` are the sum of the function `G` in weak
`L^{D / (D - 1)}`, of the point masses `w i` at the points `a i`, and of the principal values of the functions
`r ^ (-D) Θ i (σ)`, where `r` and `σ` are the polar coordinates at the center `a i` and `Θ i` has mean zero on the unit
sphere. The number `N` bounds the norm of `G`, the sum of the masses, and the sum of the suprema of the `Θ i`. -/
structure PrincipalSeries {ι : Type} (N : ℝ) (a : ι → Point D) (G : Point D → Point D [×(D + 1)]→L[ℝ] V)
    (w : ι → Point D [×(D + 1)]→L[ℝ] V) (Θ : ι → Point D → Point D [×(D + 1)]→L[ℝ] V) (F : Point D → V) : Prop where
  locallyIntegrable : LocallyIntegrable G volume
  weak : ∀ t > 0, volume {x | t < ‖G x‖} ≤ ENNReal.ofReal ((N / t) ^ ((D : ℝ) / (D - 1)))
  masses : Summable fun i => ‖w i‖
  masses_le : ∑' i, ‖w i‖ ≤ N
  continuous : ∀ i, ContinuousOn (Θ i) (Metric.sphere 0 1)
  bound : ∃ S : ι → ℝ, Summable S ∧ ∑' i, S i ≤ N ∧ ∀ i σ, ‖σ‖ = 1 → ‖Θ i σ‖ ≤ S i
  mean_zero : ∀ i, ∫ σ, Θ i (σ : Metric.sphere (0 : Point D) 1) ∂(volume : Measure (Point D)).toSphere = 0
  pairing : ∀ φ : Point D → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ v : Fin (D + 1) → Point D, ∃ p : ι → V,
    (Summable fun i => ‖p i‖) ∧
    (∀ i, Tendsto (fun ε : ℝ => ∫ x in {x | ε < ‖x - a i‖},
      φ x • (‖x - a i‖ ^ D)⁻¹ • Θ i (‖x - a i‖⁻¹ • (x - a i)) v) (𝓝[>] 0) (𝓝 (p i))) ∧
    (-1 : ℝ) ^ (D + 1) • ∫ x, iteratedFDeriv ℝ (D + 1) φ x v • F x =
      (∫ x, φ x • G x v) + (∑' i, φ (a i) • w i v) + ∑' i, p i

end

/-! ## The statements: structure and regularity. From `BoundaryLayers/Statements/Main/Structure.lean`. -/

section

/-- The kernel of the homogenized Dirichlet data is a smooth function plus a rapidly convergent series of cones at the
rational directions. -/
def Structure.Dirichlet.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → StructureEstimate (Fin m) D m DirichletData

/-- The kernel of the homogenized Neumann data has the same structure. -/
def Structure.Neumann.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → StructureEstimate (NeumannIndex (D + 1) m) D m NeumannData

/-- The homogenized Dirichlet data belong to `B^{1 + D / p}_{p,∞}`, `D = d - 1`, and to
`W^{s,p}` for `s < 1 + D / p`. -/
def Regularity.Dirichlet.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → RegularityEstimate (Fin m) D m DirichletData

/-- The homogenized Neumann data belong to the same spaces. -/
def Regularity.Neumann.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → RegularityEstimate (NeumannIndex (D + 1) m) D m NeumannData

/-- In dimension two the derivative of the homogenized data is a Lipschitz function plus a series of jumps. -/
def Regularity.Jumps.Stmt : Prop :=
  ∀ m : ℕ, 0 < m → JumpEstimate (Fin m) m DirichletData ∧ JumpEstimate (NeumannIndex 2 m) m NeumannData

/-- The homogenized data are differentiable at every point with irrational normal. -/
def Regularity.Differentiable.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → DifferentiabilityEstimate (Fin m) D m DirichletData ∧
    DifferentiabilityEstimate (NeumannIndex (D + 1) m) D m NeumannData

/-- One kink excludes all other spaces on the critical line. -/
def Regularity.Sharp.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → SharpnessEstimate (Fin m) D m DirichletData ∧
    SharpnessEstimate (NeumannIndex (D + 1) m) D m NeumannData

/-- Without kinks the homogenized data have one more derivative. -/
def Regularity.NoKink.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → NoKinkEstimate (Fin m) D m DirichletData ∧
    NoKinkEstimate (NeumannIndex (D + 1) m) D m NeumannData

end

/-! ## The statements: derivatives of order `d`. From `BoundaryLayers/Statements/Main/Principal.lean`. -/

section

/-- In dimension `d = D + 1 ≥ 3` the derivatives of order `d` of the homogenized data in local coordinates are the sum
of a function in weak `L^{D / (D - 1)}`, of a series of point masses and of a series of principal values, both at points
with rational normal. -/
def Regularity.Principal.Stmt : Prop :=
  ∀ D m : ℕ, 2 ≤ D → 0 < m →
    (LocalEstimate (Fin m) D m DirichletData (D + 2) fun Ω U ψ N F =>
      ∃ (I : Type) (_ : Countable I) (a : I → Point D) (G : _) (w : _) (Θ : _),
        (∀ i, a i ∈ U ∧ RationalNormal Ω (ψ (a i))) ∧ PrincipalSeries N a G w Θ F) ∧
    LocalEstimate (NeumannIndex (D + 1) m) D m NeumannData (D + 2) fun Ω U ψ N F =>
      ∃ (I : Type) (_ : Countable I) (a : I → Point D) (G : _) (w : _) (Θ : _),
        (∀ i, a i ∈ U ∧ RationalNormal Ω (ψ (a i))) ∧ PrincipalSeries N a G w Θ F

end

/-! ## The statements: the cone formula and the cones of the data. From `BoundaryLayers/Statements/Main/Cones.lean`. -/

section

open MeasureTheory Set

/-- The cone formula for the flux of the Dirichlet layers, with all terms of first order. The linear function `L` is the
form in Green's identity for the two layers at the rational direction. The energy `E` is the sum of the absolutely
convergent series of the energies in the modes parallel to this direction (`HasSum` in `ℂ` contains the absolute
convergence). -/
def ConeFormula.Dirichlet.Stmt : Prop :=
  ∀ (D m : ℕ) (ell : ℝ) (A : Coeff (D + 1) m) (χ χstar : Corrector (D + 1) m) (H : Tensor (D + 1) m)
    (f f' : Field (D + 1) m), 1 ≤ D → Elliptic ell A → SmoothCoefficients A →
    HasCells A χ χstar H → TorusSmooth f → TorusSmooth f' →
    ∃ h : Point (D + 1) → ℝ, ContinuousOn h (Metric.sphere 0 1) ∧
      (∀ n v, Diophantine n → DirichletLift A n f v → h n = average fun θ => inner ℝ (f' θ) (traceFlux A n v θ)) ∧
      ∀ k : Fin (D + 1) → ℤ, PrimitiveVector k →
      ∃ φ φ', LayerLimit A (direction k) f φ ∧ LayerLimit (adjoint A) (direction k) f' φ' ∧
      ∃ (E : Point (D + 1) → ℝ) (L : Point (D + 1) →L[ℝ] ℝ) (C : ℝ),
        (∀ v v', DirichletLift A (direction k) f v → DirichletLift (adjoint A) (direction k) f' v' →
          ∀ ω, L ω = layerGreen A (direction k) ω v v') ∧
        ∀ ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → ValueEnergy H k φ φ' ω (E ω) ∧
          HasSum (valueTerm H k φ φ' ω) (E ω : ℂ) ∧
          ∀ r, 0 < r → r ≤ 1 / 2 →
            |h (nearPoint (direction k) ω r) - (h (direction k) + r * (L ω + E ω))| ≤ C * r ^ 2

/-- The cone formula for the boundary values of the Neumann layers, with all terms of first order. The linear function
`L` consists of the means of the boundary value of each of the two layers at the rational direction against the
derivative of the flux prescribed for the other one, minus the form in Green's identity. -/
def ConeFormula.Neumann.Stmt : Prop :=
  ∀ (D m : ℕ) (ell : ℝ) (A : Coeff (D + 1) m) (χ χstar : Corrector (D + 1) m) (H : Tensor (D + 1) m)
    (g g' : Fin (D + 1) → Fin (D + 1) → Field (D + 1) m), 1 ≤ D → Elliptic ell A → SmoothCoefficients A →
    HasCells A χ χstar H → (∀ i j, TorusSmooth (g i j)) → (∀ i j, TorusSmooth (g' i j)) →
    ∃ h : Point (D + 1) → ℝ, ContinuousOn h (Metric.sphere 0 1) ∧
      (∀ n v, Diophantine n → NeumannLift A n (liftTangentDatum n g) v →
        h n = average fun θ => inner ℝ (liftTangentDatum n g' θ) (v (θ, 0))) ∧
      ∀ k : Fin (D + 1) → ℤ, PrimitiveVector k →
      ∃ J J', LayerCurrent A (direction k) g J ∧ LayerCurrent (adjoint A) (direction k) g' J' ∧
      ∃ (E : Point (D + 1) → ℝ) (L : Point (D + 1) →L[ℝ] ℝ) (C : ℝ),
        (∀ v v', NeumannLift A (direction k) (liftTangentDatum (direction k) g) v →
          NeumannLift (adjoint A) (direction k) (liftTangentDatum (direction k) g') v' →
          ∀ ω, L ω = average (fun θ => inner ℝ (liftTangentDatum ω g' θ) (v (θ, 0))) +
            average (fun θ => inner ℝ (v' (θ, 0)) (liftTangentDatum ω g θ)) - layerGreen A (direction k) ω v v') ∧
        ∀ ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → FluxEnergy H k J J' ω (E ω) ∧
          HasSum (fluxTerm H k J J' ω) (E ω : ℂ) ∧
          ∀ r, 0 < r → r ≤ 1 / 2 →
            |h (nearPoint (direction k) ω r) - (h (direction k) + r * (L ω + E ω))| ≤ C * r ^ 2

/-- The homogenized Dirichlet datum near a point `x₀` with rational normal. The function `E` is, up to the matrix
`(ν · H ν)⁻¹`, the mean energy for the limits of the layers with the boundary values `g (x₀, ·)` and `-∑ ν_l χ*_l`. For
a symmetric scalar equation there is a kink if and only if `E` does not vanish. -/
def ConeData.Dirichlet.Stmt : Prop :=
  ∀ (D m : ℕ) (Ω : Domain (D + 1)) (ell : ℝ) (A : Coeff (D + 1) m) (g : BoundaryInput (D + 1) (Fin m)) χ χstar H gbar v
    (k : Fin (D + 1) → ℤ) (x₀ : Point (D + 1)), 1 ≤ D → Elliptic ell A → SmoothCoefficients A → SmoothDatum g →
    HasCells A χ χstar H → DirichletData Ω A H χstar g gbar → ContinuousDatum Ω gbar v → PrimitiveVector k →
    x₀ ∈ boundary Ω → Ω.normal x₀ = direction k →
    ∃ (φ : Field (D + 1) m) (φ' : Fin m → Field (D + 1) m) (E₀ E : Point (D + 1) → Value m),
      LayerLimit A (direction k) (fun θ => g (x₀, θ)) φ ∧
      (∀ β, LayerLimit (adjoint A) (direction k) (fun θ => -∑ l, direction k l • χstar l β θ) (φ' β)) ∧
      (∀ ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → (∀ β, ValueEnergy H k φ (φ' β) ω (E₀ ω β)) ∧
        E ω = vec ((normalBlock H (direction k))⁻¹.mulVec (E₀ ω))) ∧
      ConeExpansion Ω v k x₀ E ∧
      (m = 1 → adjoint A = A → (DifferentiableWithinAt ℝ v (boundary Ω) x₀ ↔
        ∀ ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → E ω = 0))

/-- The homogenized Neumann data near a point `x₀` with rational normal. The potentials `b` describe the flux
prescribed in the definition of the data. -/
def ConeData.Neumann.Stmt : Prop :=
  ∀ (D m : ℕ) (Ω : Domain (D + 1)) (ell : ℝ) (A : Coeff (D + 1) m) (g : BoundaryInput (D + 1) (NeumannIndex (D + 1) m))
    χ χstar H gbar v (k : Fin (D + 1) → ℤ) (x₀ : Point (D + 1)), 1 ≤ D → Elliptic ell A → SmoothCoefficients A →
    SmoothDatum g → HasCells A χ χstar H → NeumannData Ω A H χstar g gbar → ContinuousDatum Ω gbar v →
    PrimitiveVector k → x₀ ∈ boundary Ω → Ω.normal x₀ = direction k →
    ∃ (b : Fin (D + 1) → Fin m → Fin (D + 1) → Fin (D + 1) → Field (D + 1) m)
      (J : Point (D + 1) → Vec (Fin (D + 1) × Fin m))
      (J' : Fin (D + 1) → Fin m → Point (D + 1) → Vec (Fin (D + 1) × Fin m))
      (E₀ : Point (D + 1) → Fin (D + 1) → Value m) (E : Point (D + 1) → Vec (NeumannIndex (D + 1) m)),
      (∀ l β i j, TorusSmooth (b l β i j)) ∧
      (∀ l β n θ, ‖n‖ = 1 → liftTangentDatum n (b l β) θ = neumannLiftDatum A H χstar n l β θ) ∧
      LayerCurrent A (direction k) (fun i j θ => vec fun α => g (x₀, θ) (i, j, α)) J ∧
      (∀ l β, LayerCurrent (adjoint A) (direction k) (b l β) (J' l β)) ∧
      (∀ ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → (∀ l β, FluxEnergy H k J (J' l β) ω (E₀ ω l β)) ∧
        E ω = vec fun a => -(neumannPrefactor H (direction k) a.1).mulVec (E₀ ω a.2.1) a.2.2) ∧
      ConeExpansion Ω v k x₀ E ∧
      (m = 1 → adjoint A = A → (DifferentiableWithinAt ℝ v (boundary Ω) x₀ ↔
        ∀ ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → E ω = 0))

/-- The Dirichlet-to-Neumann matrix of the homogenized operator for a scalar equation with symmetric coefficients. -/
def SymbolScalar.Stmt : Prop :=
  ∀ (d : ℕ) (ell : ℝ) (H : Tensor d 1) (n ξ : Point d), Elliptic ell (fun _ : Point d => H) → (∀ i j, H i j = H j i) →
    ‖n‖ = 1 → ‖ξ‖ = 1 → inner ℝ n ξ = 0 →
    symbol (tensorMap H) n ξ = ((√((∑ i, ∑ j, n i * H i j 0 0 * n j) * (∑ i, ∑ j, ξ i * H i j 0 0 * ξ j) -
      (∑ i, ∑ j, n i * H i j 0 0 * ξ j) ^ 2) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (PhaseVec (Fin 1))

/-- The boundary values of the Neumann layers for normals near the rational direction `k`. Up to an error `O(r)` in all
derivatives they are the boundary value of the layer `v₀` at this direction plus a function `Φ ω` of the position, which
depends on the direction `ω` of approach. It is the boundary value of the solution of the homogenized equation whose
flux is given by the total current `J` of the layer, and it is written as an absolutely convergent series. All layers
have mean value zero on the boundary, so there is no additive constant. -/
def ConeTrace.Neumann.Stmt : Prop :=
  ∀ (D m : ℕ) (ell : ℝ) (A : Coeff (D + 1) m) (χ χstar : Corrector (D + 1) m) (H : Tensor (D + 1) m)
    (g : Fin (D + 1) → Fin (D + 1) → Field (D + 1) m) (k : Fin (D + 1) → ℤ), 1 ≤ D → Elliptic ell A →
    SmoothCoefficients A → HasCells A χ χstar H → (∀ i j, TorusSmooth (g i j)) → PrimitiveVector k →
    ∃ J v₀, LayerCurrent A (direction k) g J ∧ NeumannLift A (direction k) (liftTangentDatum (direction k) g) v₀ ∧
    ∃ Φ : Point (D + 1) → Field (D + 1) m,
      (∀ ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → PlaneFunction (direction k) (Φ ω) ∧
        ∀ θ, HasSum (fun c : ℤ => Complex.exp ((inner ℝ (phaseFreq (c • k)) θ : ℝ) * Complex.I) • traceMode H k J ω c)
          (WithLp.toLp 2 fun α => (Φ ω θ α : ℂ))) ∧
      ∀ s : ℕ, ∃ C : ℝ, ∀ ω r v, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → 0 < r → r ≤ 1 / 2 →
        Diophantine (nearPoint (direction k) ω r) →
        NeumannLift A (nearPoint (direction k) ω r) (liftTangentDatum (nearPoint (direction k) ω r) g) v →
        ∀ j ≤ s, ∀ θ, ‖iteratedFDeriv ℝ j (fun y => v (y, 0) - (v₀ (y, 0) + Φ ω y)) θ‖ ≤ C * r

end

/-! ## The statements: expansions and examples. From `BoundaryLayers/Statements/Main/Points.lean`. -/

section

open MeasureTheory Set

/-- The expansions at the points with rational normal, with constants linear in the datum, and the characterization of
the kinks by the first coefficient. -/
def PointExpansion.Rational.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → RationalEstimate (Fin m) D m DirichletData ∧
    RationalEstimate (NeumannIndex (D + 1) m) D m NeumannData

/-- Taylor expansions of every order at the points with Diophantine normal, with uniform bounds: on each of the sets
`diophantineSet Ω κ σ` the homogenized data agree to every order with one smooth function. -/
def PointExpansion.Diophantine.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → DiophantineEstimate (Fin m) D m DirichletData ∧
    DiophantineEstimate (NeumannIndex (D + 1) m) D m NeumannData

/-- For `σ > d / D`, where `d = D + 1`, the complement of `diophantineSet Ω κ σ` in the boundary has measure at most
`C κ ^ D`. In particular almost every boundary point belongs to one of these sets. -/
def PointExpansion.Measure.Stmt : Prop :=
  ∀ (D : ℕ) (Ω : Domain (D + 1)) (σ : ℝ), 1 ≤ D → ((D : ℝ) + 1) / D < σ →
    (∃ C : ℝ, ∀ κ, 0 < κ → κ ≤ 1 →
      surface Ω (boundary Ω \ diophantineSet Ω κ σ) ≤ ENNReal.ofReal (C * κ ^ D)) ∧
    ∀ᵐ x ∂surface Ω, ∃ κ, 0 < κ ∧ κ ≤ 1 ∧ x ∈ diophantineSet Ω κ σ

/-- The kernels of the homogenized data have expansions at the rational directions with all derivatives in the
phase. -/
def PointExpansion.Kernels.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → KernelPhaseEstimate (Fin m) D m DirichletData ∧
    KernelPhaseEstimate (NeumannIndex (D + 1) m) D m NeumannData

/-- For fixed inputs the outputs of the two layer problems have such expansions, and so have the pairings. -/
def PointExpansion.Layers.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → LayerPhaseEstimate D m

/-- Kinks at every rational normal. Let `a` be a smooth periodic function all of whose Fourier coefficients of nonzero
frequency are different from zero, and let `u` be orthogonal to no nonzero lattice vector. For all but countably many
`η` with `|η| sup |a| < 1 / 2`, the homogenized data for the coefficient `(1 + η a) I` on the unit ball have a kink at
every rational normal, and the homogenized Neumann datum is discontinuous there, for every choice of its values on a set
of measure zero. -/
def KinksEverywhere.Stmt : Prop :=
  ∀ (D : ℕ) (a : Point (D + 1) → ℝ) (u : Point (D + 1)) (S : ℝ), 1 ≤ D → TorusSmooth a → (∀ y, |a y| ≤ S) →
    (∀ j : Fin (D + 1) → ℤ, j ≠ 0 → cellCoeff (fun y => (a y : ℂ)) j ≠ 0) →
    (∀ j : Fin (D + 1) → ℤ, j ≠ 0 → inner ℝ u (lattice j) ≠ 0) →
    (∃ Ω : Domain (D + 1), Ω.interior = Metric.ball 0 1) ∧ SmoothDatum (denseDirichlet a u) ∧
    SmoothDatum (denseNeumann a u) ∧ ∃ Z : Set ℝ, Z.Countable ∧ ∀ η ∉ Z, |η| * S < 1 / 2 →
      (∃ ell, Elliptic ell (denseCoefficient a η)) ∧ SmoothCoefficients (denseCoefficient a η) ∧
      ∃ χ χstar H, HasCells (denseCoefficient a η) χ χstar H ∧
        ∀ Ω : Domain (D + 1), Ω.interior = Metric.ball 0 1 → ∃ gD gN h,
          DirichletData Ω (denseCoefficient a η) H χstar (denseDirichlet a u) gD ∧
          NeumannData Ω (denseCoefficient a η) H χstar (denseNeumann a u) gN ∧ WeakTangentialDatum Ω gN h ∧
          ∀ k, PrimitiveVector k → NoDerivativeAt Ω gD (direction k) ∧ NoDerivativeAt Ω gN (direction k) ∧
            ∀ h', h' =ᵐ[surface Ω] h → ¬ ContinuousWithinAt h' (boundary Ω) (direction k)

/-- The homogenized Dirichlet datum for the laminate `(1 + η cos(2π y₁)) I` and the input `sin(2π y₁)` on the unit ball,
near the first coordinate vector. The number `√(1 - η²)` is the first entry of the homogenized matrix. The constant `C`
depends on `η` and on the dimension. -/
def Laminate.Dirichlet.Stmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (η : ℝ), 0 < |η| → |η| < 1 → (∃ Ω : Domain d, Ω.interior = Metric.ball 0 1) ∧
    (∃ ell, Elliptic ell (laminate d hd η)) ∧ SmoothCoefficients (laminate d hd η) ∧ SmoothDatum (kinkDirichlet d hd) ∧
    ∃ χ χstar H, HasCells (laminate d hd η) χ χstar H ∧ ∀ Ω : Domain d, Ω.interior = Metric.ball 0 1 →
      ∃ gbar v, DirichletData Ω (laminate d hd η) H χstar (kinkDirichlet d hd) gbar ∧ ContinuousDatum Ω gbar v ∧
        ∃ C, ∀ x ∈ boundary Ω, 0 < x ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩ →
          |v x 0 - (1 - √(1 - η ^ 2)) / (η * √√(1 - η ^ 2)) * axisDistance hd x| ≤ C * axisDistance hd x ^ 2

/-- The homogenized Neumann data for this laminate and the single entry `g₁₂ = sin(2π y₁)`. The entries `(1, k)` with
`k ≥ 2` have a cone, and the other entries vanish to second order. The function `h` is the homogenized Neumann datum
`∑ T_ij · ∇ gbar_ij`. It is defined up to sets of measure zero, and it has no limit at the first coordinate vector. -/
def Laminate.Neumann.Stmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (η : ℝ), 0 < |η| → |η| < 1 → (∃ Ω : Domain d, Ω.interior = Metric.ball 0 1) ∧
    (∃ ell, Elliptic ell (laminate d hd η)) ∧ SmoothCoefficients (laminate d hd η) ∧ SmoothDatum (kinkNeumann d hd) ∧
    ∃ χ χstar H, HasCells (laminate d hd η) χ χstar H ∧ ∀ Ω : Domain d, Ω.interior = Metric.ball 0 1 →
      ∃ gbar v h, NeumannData Ω (laminate d hd η) H χstar (kinkNeumann d hd) gbar ∧ ContinuousDatum Ω gbar v ∧
        WeakTangentialDatum Ω gbar h ∧
        ∃ C, (∀ x ∈ boundary Ω, 0 < x ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩ → ∀ l k,
          |v x (l, k, 0) +
            (if l = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩ ∧ k ≠ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩ then
            η / (2 * √√(1 - η ^ 2)) * (x ⟨1, hd⟩ * x k / axisDistance hd x) else 0)| ≤
              C * axisDistance hd x ^ 2) ∧
          ∀ᵐ x ∂surface Ω, 0 < x ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩ →
            |h x 0 + η * (d - 1) / (2 * √√(1 - η ^ 2)) * (x ⟨1, hd⟩ / axisDistance hd x)| ≤
              C * axisDistance hd x

end

/-! ## The theorems. The proofs are in `Solution.lean`. -/

theorem Structure.Dirichlet.proof : Structure.Dirichlet.Stmt := sorry

theorem Structure.Neumann.proof : Structure.Neumann.Stmt := sorry

theorem Regularity.Dirichlet.proof : Regularity.Dirichlet.Stmt := sorry

theorem Regularity.Neumann.proof : Regularity.Neumann.Stmt := sorry

theorem Regularity.Jumps.proof : Regularity.Jumps.Stmt := sorry

theorem Regularity.Differentiable.proof : Regularity.Differentiable.Stmt := sorry

theorem Regularity.Sharp.proof : Regularity.Sharp.Stmt := sorry

theorem Regularity.NoKink.proof : Regularity.NoKink.Stmt := sorry

theorem Regularity.Principal.proof : Regularity.Principal.Stmt := sorry

theorem ConeFormula.Dirichlet.proof : ConeFormula.Dirichlet.Stmt := sorry

theorem ConeFormula.Neumann.proof : ConeFormula.Neumann.Stmt := sorry

theorem ConeTrace.Neumann.proof : ConeTrace.Neumann.Stmt := sorry

theorem ConeData.Dirichlet.proof : ConeData.Dirichlet.Stmt := sorry

theorem ConeData.Neumann.proof : ConeData.Neumann.Stmt := sorry

theorem SymbolScalar.proof : SymbolScalar.Stmt := sorry

theorem PointExpansion.Rational.proof : PointExpansion.Rational.Stmt := sorry

theorem PointExpansion.Diophantine.proof : PointExpansion.Diophantine.Stmt := sorry

theorem PointExpansion.Measure.proof : PointExpansion.Measure.Stmt := sorry

theorem PointExpansion.Kernels.proof : PointExpansion.Kernels.Stmt := sorry

theorem PointExpansion.Layers.proof : PointExpansion.Layers.Stmt := sorry

theorem KinksEverywhere.proof : KinksEverywhere.Stmt := sorry

theorem Laminate.Dirichlet.proof : Laminate.Dirichlet.Stmt := sorry

theorem Laminate.Neumann.proof : Laminate.Neumann.Stmt := sorry

end BoundaryLayersComparator
