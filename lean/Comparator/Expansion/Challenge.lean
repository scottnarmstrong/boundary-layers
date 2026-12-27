/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

/-!
# The expansion of the solution to all orders, up to the boundary

The theorems of the expansion paper.

* `Expansion.AllOrders`: for smooth periodic elliptic coefficients and smooth data, the expansion of every order
  approximates the solution in the sup norm, with all derivatives, up to the boundary.
* `Expansion.CollarExists`: every smooth bounded domain in dimension `d ≥ 2` has normal coordinates and cutoffs near its
  boundary.
* `Expansion.CorrectorExists`: the cell correctors exist and are unique.
* `Expansion.SolutionExists`: the Dirichlet problem with oscillating coefficient and data has a smooth solution at every
  scale, and it is unique on the closed domain.
* `Expansion.AdmissibleExists`: for every order there are admissible partitions of the boundary, with nonnegative weights,
  rational reference normals and bounds which do not depend on `ε`.
* `Expansion.AdmissibleExtend`: every admissible choice can be extended to higher orders. The bounds for the weights are
  replaced by their maximum with a sequence which depends only on the domain and its normal coordinates, and the new
  constant does not depend on the earlier bounds for the weights, nor on `ε`.
* `Expansion.Solvable`: for every `ε` in `(0,1)` the recursion for the fields of the expansion has a solution, its layers
  are smooth and decay faster than every power of the depth, and the choice of the partition determines its terms.
* `Expansion.Bounds`: the expansion approximates the solution to every order in the sup norm, with all derivatives, up to
  the boundary; the terms are smooth up to the boundary and bounded in the same way.
* `Expansion.LrBounds`: the error and its derivatives are bounded in every `L^r`, `1 ≤ r ≤ ∞`, with constants which do
  not depend on `r`.
* `Expansion.GradientLower`: if the boundary datum oscillates along the boundary, then the gradient of the solution has
  size at least `ε^(1/r-1)` in `L^r`.
* `Expansion.RelativeError`: if `c₀` is the constant in a lower bound for the gradient, as in `Expansion.GradientLower`,
  then the error of the gradient is small relative to the gradient, with the constant `C N / c₀`, where `C` depends only
  on bounds for finitely many derivatives.
* `Expansion.FlatNoLimit`: in a domain with a flat piece of rational normal the solutions need not converge at an interior
  point.
* `Expansion.FlatNoRate`: with a suitable irrational normal of the flat piece the solutions converge to zero at an
  interior point, but more slowly than every power of `ε`.

The file imports only Mathlib. It defines every notion which the statements use and states the theorems; the only `sorry`s are
those in place of their proofs, which are in `Solution.lean`. The definitions and statements are copied word for word from the
library, from the files named above each part.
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

/-! ## From `BoundaryLayers/Defs/Expansion/Domain.lean` -/

section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

variable {d m : ℕ}

/-- A nonempty bounded open set with smooth boundary, outward unit normal `normal`. No convexity,
no connectedness, no condition on flat parts of the boundary. -/
structure SmoothDomain (d : ℕ) where
  interior : Set (Point d)
  nonempty : interior.Nonempty
  bounded : Bornology.IsBounded interior
  normal : Point d → Point d
  definingFunction : ∃ ρ : Point d → ℝ, ContDiff ℝ ∞ ρ ∧ interior = {x | ρ x < 0} ∧
    ∀ x ∈ frontier interior, ρ x = 0 ∧ ‖normal x‖ = 1 ∧
      ∃ c : ℝ, 0 < c ∧ ∀ v, fderiv ℝ ρ x v = c * inner ℝ (normal x) v

def SmoothDomain.boundary (Ω : SmoothDomain d) : Set (Point d) := frontier Ω.interior

/-- Distance to the boundary. -/
def SmoothDomain.dist (Ω : SmoothDomain d) (x : Point d) : ℝ := Metric.infDist x Ω.boundary

/-- Normal coordinates `x = foot x - depth x • n (foot x)` at distance less than `2 * radius` from the boundary, on both
sides, with fixed cutoffs. `radius` is `r₀` in the paper. -/
structure Collar (Ω : SmoothDomain d) where
  radius : ℝ
  radius_pos : 0 < radius
  foot : Point d → Point d
  depth : Point d → ℝ
  smooth : ContDiffOn ℝ ∞ foot (Metric.thickening (2 * radius) Ω.boundary) ∧
    ContDiffOn ℝ ∞ depth (Metric.thickening (2 * radius) Ω.boundary)
  coordinates : ∀ x ∈ Metric.thickening (2 * radius) Ω.boundary,
    foot x ∈ Ω.boundary ∧ |depth x| < 2 * radius ∧
      x = foot x - depth x • Ω.normal (foot x) ∧ (x ∈ Ω.interior ↔ 0 < depth x)
  inverse : ∀ p ∈ Ω.boundary, ∀ s : ℝ, |s| < 2 * radius →
    foot (p - s • Ω.normal p) = p ∧ depth (p - s • Ω.normal p) = s
  /-- cutoff in the physical depth `δ` -/
  ζ : ℝ → ℝ
  /-- wider cutoff in the physical depth, equal to one near the support of `ζ` -/
  κ : ℝ → ℝ
  /-- cutoff in the scaled depth `δ/ε` -/
  η : ℝ → ℝ
  smooth_cutoffs : ContDiff ℝ ∞ ζ ∧ ContDiff ℝ ∞ κ ∧ ContDiff ℝ ∞ η
  ζ_spec : (∀ s, |s| ≤ radius / 4 → ζ s = 1) ∧ ∀ s, radius / 2 ≤ |s| → ζ s = 0
  κ_spec : (∀ s, |s| ≤ 5 * radius / 8 → κ s = 1) ∧ ∀ s, 7 * radius / 8 ≤ |s| → κ s = 0
  η_spec : (∀ t, t ≤ 1 → η t = 1) ∧ ∀ t, 2 ≤ t → η t = 0

/-- The open set in which the slow variable `p` of the layers varies. -/
def Collar.region {Ω : SmoothDomain d} (col : Collar Ω) : Set (Point d) :=
  Metric.thickening col.radius Ω.boundary

end

/-! ## From `BoundaryLayers/Defs/Expansion/Patches.lean` -/

section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

variable {d m : ℕ}

/-- Finitely many patches, each with the order `birth` at which it enters, a weight on the boundary,
a frozen reference normal and a depth scale `T`. -/
structure Patches (d : ℕ) where
  card : ℕ
  birth : Fin card → ℕ
  weight : Fin card → Point d → ℝ
  ref : Fin card → Point d
  scale : Fin card → ℝ

/-- Closed support of a weight on the boundary. -/
def Patches.support (Ω : SmoothDomain d) (P : Patches d) (α : Fin P.card) : Set (Point d) :=
  closure {p ∈ Ω.boundary | P.weight α p ≠ 0}

/-- The conditions on the choice at `q = ε^(1/4)`, with bounds `H`, `Hs` and gap exponent `σ`. -/
structure Admissible {Ω : SmoothDomain d} (col : Collar Ω) (q : ℝ) (J : ℕ)
    (H : ℝ) (Hs : ℕ → ℝ) (σ : ℕ) (P : Patches d) : Prop where
  birth_le : ∀ α, P.birth α ≤ J
  partition : ∀ l ≤ J, ∀ p ∈ Ω.boundary, ∑ α with P.birth α = l, P.weight α p = 1
  overlap : ∀ l ≤ J, ∀ p,
    (Set.ncard {α | P.birth α = l ∧ p ∈ P.support Ω α} : ℝ) ≤ H
  ref_unit : ∀ α, ‖P.ref α‖ = 1
  scale_mem : ∀ α, 1 ≤ P.scale α ∧ P.scale α ≤ q⁻¹
  ref_close : ∀ α, ∀ p ∈ P.support Ω α, ‖Ω.normal p - P.ref α‖ ≤ H * q / P.scale α
  weight_smooth : ∀ α, ContDiffOn ℝ ∞ (P.weight α ∘ col.foot) col.region
  weight_bound : ∀ α (i : ℕ), ∀ p ∈ col.region,
    (q ^ 3 * P.scale α) ^ i * ‖iteratedFDeriv ℝ i (P.weight α ∘ col.foot) p‖ ≤ Hs i
  gap : ∀ α (k : Fin d → ℤ), project (P.ref α) (lattice k) ≠ 0 →
    (H * P.scale α * ‖lattice k‖ ^ σ)⁻¹ ≤ ‖project (P.ref α) (lattice k)‖
  later_shorter : ∀ α β, P.birth α < P.birth β →
    (∃ p ∈ P.support Ω α, ∃ p' ∈ P.support Ω β, Dist.dist p p' ≤ q ^ 2) →
    P.scale β ≤ H * P.scale α

/-- The patches of `P'` which are born at most at the order `J` are, up to renumbering, exactly the patches of `P`. -/
def Extends (J : ℕ) (P P' : Patches d) : Prop :=
  ∃ e : Fin P.card ↪ Fin P'.card, (∀ α, P'.birth (e α) = P.birth α ∧ P'.weight (e α) = P.weight α ∧
    P'.ref (e α) = P.ref α ∧ P'.scale (e α) = P.scale α) ∧ ∀ β, P'.birth β ≤ J → β ∈ Set.range e

/-- An admissible family for which only the bounds `Hs i`, `i ≤ k`, on the derivatives of the weights are used. -/
def AdmissibleTo {Ω : SmoothDomain d} (col : Collar Ω) (q : ℝ) (J k : ℕ) (H : ℝ) (Hs : ℕ → ℝ) (σ : ℕ)
    (P : Patches d) : Prop :=
  ∃ Hs' : ℕ → ℝ, (∀ i ≤ k, Hs' i ≤ Hs i) ∧ Admissible col q J H Hs' σ P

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

/-- The derivative in coordinate direction i, expressed through the Fréchet derivative. SZ17, Section 1. -/
def derivCoord {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) (u : Point d → F) (x : Point d) : F := fderiv ℝ u x (basis i)

/-- Flux in direction i: sum over derivative index j and input component β. SZ16, (1.2). -/
def flux (A : Coeff d m) (u : Field d m) (i : Fin d) (x : Point d) : Value m :=
  vec fun α => ∑ j, ∑ β, A x i j α β * derivCoord j u x β

/-- The operator minus the divergence of the flux. SZ16, (1.2). -/
def ellipticOp (A : Coeff d m) (u : Field d m) (x : Point d) : Value m :=
  - ∑ i, derivCoord i (flux A u i) x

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

end

/-! ## From `BoundaryLayers/Defs/Expansion/LayerStep.lean` -/

section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

variable {d m : ℕ}

/-- The coefficient applied to a gradient `G`, whose row `j` is the derivative in direction `j`. -/
def act (A : Tensor d m) (G : Fin d → Value m) (i : Fin d) : Value m :=
  vec fun α => ∑ j, ∑ β, A i j α β * G j β

/-- A field depending on the slow point `p`, the phase `y` and the scaled depth `t`. -/
abbrev LayerField (d m : ℕ) := Point d × Point d × ℝ → Value m

/-- `D = ∇_y - ν ∂_t`, component `i`. -/
def frozenD (ν : Point d) (i : Fin d) (W : LayerField d m) (z : Point d × Point d × ℝ) : Value m :=
  fderiv ℝ W z (0, basis i, -ν i)

/-- `R = -(n(p) - ν) ∂_t + ε κ(ε t) dπ(p - ε t n)ᵀ ∇_p`, component `i`, at the foot `p` of the slow point: the
difference between the physical gradient, multiplied by `ε`, and `D`. -/
def defect {Ω : SmoothDomain d} (col : Collar Ω) (ε : ℝ) (ν : Point d) (i : Fin d)
    (W : LayerField d m) (z : Point d × Point d × ℝ) : Value m :=
  let p := col.foot z.1
  let t := z.2.2
  (ν i - Ω.normal p i) • fderiv ℝ W (p, z.2) (0, 0, 1) +
    (ε * col.κ (ε * t)) •
      fderiv ℝ W (p, z.2) (fderiv ℝ col.foot (p - (ε * t) • Ω.normal p) (basis i), 0, 0)

/-- The set where the layers live: slow point in the collar, any phase, depth `t ≥ 0`. -/
def layerSet {Ω : SmoothDomain d} (col : Collar Ω) : Set (Point d × Point d × ℝ) :=
  {z | z.1 ∈ col.region ∧ 0 ≤ z.2.2}

/-- One half-space problem with frozen normal `ν` and trace `h`: `W` is its finite-energy solution, `Q` the
flux, `b` the whole tail, `Z` the solution minus its tail. `Z'`, `Q'` come from the previous order. The formulas for
`Q` and `Z` hold for all values of the variables, so that `Q` and `Z` are smooth near the depth `t = 0`. -/
structure LayerStep {Ω : SmoothDomain d} (col : Collar Ω) (A : Coeff d m) (ε : ℝ) (ν : Point d)
    (h : Point d × Point d → Value m) (Z' : LayerField d m) (Q' : Fin d → LayerField d m)
    (W Z : LayerField d m) (Q : Fin d → LayerField d m) (b : Point d × Point d → Value m) : Prop where
  smooth : SmoothNear (layerSet col) W
  periodic : ∀ p t, Periodic fun y => W (p, y, t)
  energy : ∀ p ∈ col.region, ∀ i,
    MemLp (fun z : Point d × ℝ => frozenD ν i W (p, z)) 2 ((torus d).prod (volume.restrict (Ioi 0)))
  flux : ∀ z i, Q i z = act (A z.2.1) (fun j => frozenD ν j W z + defect col ε ν j Z' z) i
  equation : ∀ z ∈ layerSet col, 0 < z.2.2 →
    ∑ i, frozenD ν i (Q i) z = -∑ i, defect col ε ν i (Q' i) z
  trace : ∀ p ∈ col.region, ∀ y, W (p, y, 0) = h (p, y)
  tail : ∀ p ∈ col.region, ∀ θ, Tendsto (fun t : ℝ => W (p, θ - t • ν, t)) atTop (𝓝 (b (p, θ)))
  remainder : ∀ p y t, Z (p, y, t) = W (p, y, t) - b (p, y + t • ν)

end

/-! ## From `BoundaryLayers/Defs/Expansion/Recursion.lean` -/

section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

variable {d m : ℕ}

/-- A field depending on the point `x` of the domain and the phase `y`. -/
abbrev TwoScale (d m : ℕ) := Point d × Point d → Value m

def slowD (i : Fin d) (K : TwoScale d m) (z : Point d × Point d) : Value m := fderiv ℝ K z (basis i, 0)

def fastD (i : Fin d) (K : TwoScale d m) (z : Point d × Point d) : Value m := fderiv ℝ K z (0, basis i)

/-- The field `χ(y) ∇v(x)`. -/
def firstCell (χ : Corrector d m) (v : Field d m) : TwoScale d m :=
  fun z => ∑ k, ∑ β, derivCoord k v z.1 β • χ k β z.2

/-- All fields of the expansion through order `J`. -/
structure Fields (d m : ℕ) (P : Patches d) where
  /-- half-space solutions, their remainders, fluxes and tails, for each patch and order -/
  W : Fin P.card → ℕ → LayerField d m
  Z : Fin P.card → ℕ → LayerField d m
  Q : Fin P.card → ℕ → Fin d → LayerField d m
  b : Fin P.card → ℕ → Point d × Point d → Value m
  /-- cells and fluxes in the domain -/
  K : ℕ → TwoScale d m
  c : ℕ → TwoScale d m
  Pc : ℕ → Fin d → TwoScale d m
  F : ℕ → Fin d → TwoScale d m
  /-- homogenized fields -/
  v : ℕ → Field d m

/-- The previous member of a sequence, zero before the start `l`. -/
def previous {E : Type*} [Zero E] (l : ℕ) (X : ℕ → E) (j : ℕ) : E := if j ≤ l then 0 else X (j - 1)

/-- The recursion. It has exactly one solution on the closed domain, see `Expansion.Solvable`. -/
structure IsExpansion {Ω : SmoothDomain d} (col : Collar Ω) (A : Coeff d m)
    (χ : Corrector d m) (f g : TwoScale d m) (ε : ℝ) (J : ℕ) (P : Patches d)
    (E : Fields d m P) : Prop where
  /-- step 1: one half-space problem on every patch which is already present -/
  layer : ∀ α, ∀ j ≤ J, P.birth α ≤ j →
    LayerStep col A ε (P.ref α)
      (fun z => if j = P.birth α then
        P.weight α (col.foot z.1) • ((if j = 0 then g (col.foot z.1, z.2) else 0) - E.K j (col.foot z.1, z.2))
        else 0)
      (previous (P.birth α) (E.Z α) j) (previous (P.birth α) (E.Q α) j)
      (E.W α j) (E.Z α j) (E.Q α j) (E.b α j)
  /-- step 2: one periodic cell problem -/
  cell_start : E.K 0 = 0
  cell_smooth : ∀ j ≤ J, SmoothNear (closure Ω.interior ×ˢ univ) (E.c j) ∧
    ∀ x ∈ closure Ω.interior, Periodic (fun y => E.c j (x, y)) ∧ average (fun y => E.c j (x, y)) = 0
  cell_flux : ∀ j ≤ J, ∀ z i,
    E.Pc j i z = act (A z.2) (fun k => slowD k (E.K j) z + fastD k (E.c j) z) i
  cell_equation : ∀ j ≤ J, ∀ x ∈ closure Ω.interior, ∀ y,
    ∑ i, fastD i (E.Pc j i) (x, y) =
      -ε • (∑ i, slowD i (previous 0 E.F j i) (x, y) + if j = 1 then f (x, y) else 0)
  /-- step 3: one homogenized problem in the domain, whose data carry the whole tails -/
  bulk_smooth : ∀ j ≤ J, SmoothNear (closure Ω.interior) (E.v j)
  bulk_equation : ∀ j ≤ J, ∀ x ∈ Ω.interior,
    -∑ i, derivCoord i (fun x => act (effective A χ) (fun k => derivCoord k (E.v j) x) i +
        average fun y => E.Pc j i (x, y)) x =
      if j = 0 then average (fun y => f (x, y)) else 0
  bulk_trace : ∀ j ≤ J, ∀ p ∈ Ω.boundary,
    E.v j p = ∑ α with P.birth α ≤ j, E.b α j (p, ε⁻¹ • p)
  next_cell : ∀ j ≤ J, ∀ z, E.K (j + 1) z = ε • (E.c j z + firstCell χ (E.v j) z)
  next_flux : ∀ j ≤ J, ∀ z i, E.F j i z = E.Pc j i z +
    act (A z.2) (fun k => derivCoord k (E.v j) z.1 + fastD k (firstCell χ (E.v j)) z) i

/-- The term `V_j`, evaluated at `y = x/ε`, `p` the foot of `x`, `t = δ/ε`. -/
def term {Ω : SmoothDomain d} (col : Collar Ω) (ε : ℝ) (P : Patches d) (E : Fields d m P) (j : ℕ) :
    Field d m := fun x =>
  let y := ε⁻¹ • x
  let t := Ω.dist x / ε
  E.v j x + col.η t • E.K j (x, y) + (1 - col.η t) • E.K (j + 1) (x, y) +
    col.ζ (Ω.dist x) • ∑ α with P.birth α ≤ j, E.Z α j (col.foot x, y, t)

/-- `w_J`. -/
def approximation {Ω : SmoothDomain d} (col : Collar Ω) (ε : ℝ) (J : ℕ) (P : Patches d)
    (E : Fields d m P) : Field d m := fun x => ∑ j ∈ Finset.range (J + 1), term col ε P E j x

end

/-! ## From `BoundaryLayers/Defs/Main/BoundaryNorms.lean` -/

section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal NNReal Topology

variable {d m : ℕ} {ι : Type*}

/-- Boundary input as a vector-valued function of slow position x and fast position y. AKMP, (1.1). -/
abbrev BoundaryInput (d : ℕ) (ι : Type*) [Fintype ι] := Point d × Point d → Vec ι

/-- Smoothness in both arguments and period one in the fast argument. AKMP, (1.4)–(1.5). -/
def SmoothDatum [Fintype ι] (g : BoundaryInput d ι) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) g ∧ ∀ x, Periodic (fun y => g (x, y))

/-- An entrywise uniform C^k bound on the fast cell, for Fréchet derivatives of orders zero through k. SZ17,
Theorems 1.1 and 1.2. -/
def CoefficientBound (k : ℕ) (M : ℝ) (A : Coeff d m) : Prop :=
  ∀ r ≤ k, ∀ y ∈ cell d, ∀ i j α β,
    ‖iteratedFDeriv ℝ r (fun z => A z i j α β) y‖ ≤ M

end

/-! ## From `BoundaryLayers/Defs/Expansion/Data.lean` -/

section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

variable {d m : ℕ}

/-- Size of the data in `C^k` on the closed domain times the torus. -/
def DataBound (Ω : SmoothDomain d) (k : ℕ) (N : ℝ) (f : TwoScale d m) : Prop :=
  ∀ i ≤ k, ∀ x ∈ closure Ω.interior, ∀ y, ‖iteratedFDeriv ℝ i f (x, y)‖ ≤ N

/-- Size of a boundary datum in `C^k` on the boundary times the torus: derivatives of its extension by the foot
map. -/
def BoundaryDataBound {Ω : SmoothDomain d} (col : Collar Ω) (k : ℕ) (N : ℝ) (g : TwoScale d m) : Prop :=
  ∀ i ≤ k, ∀ x ∈ col.region, ∀ y,
    ‖iteratedFDeriv ℝ i (fun z : Point d × Point d => g (col.foot z.1, z.2)) (x, y)‖ ≤ N

/-- `-div A(x/ε)∇u = f(x,x/ε)` in the domain, `u = g(x,x/ε)` on its boundary. -/
structure Solves (Ω : SmoothDomain d) (A : Coeff d m) (f g : TwoScale d m) (ε : ℝ) (u : Field d m) :
    Prop where
  smooth : SmoothNear (closure Ω.interior) u
  equation : ∀ x ∈ Ω.interior,
    -∑ i, derivCoord i (fun x => act (A (ε⁻¹ • x)) (fun k => derivCoord k u x) i) x = f (x, ε⁻¹ • x)
  trace : ∀ p ∈ Ω.boundary, u p = g (p, ε⁻¹ • p)

/-- The factor `ℓ_r` in the `L^r` estimates: one for `r = ∞`, logarithmic for `r = 1`. -/
def loss (ε : ℝ) (r : ℝ≥0∞) : ℝ :=
  if r = ⊤ then 1 else if r = 1 then 1 + Real.log ε⁻¹
    else min (1 + Real.log ε⁻¹) (r.toReal - 1)⁻¹ ^ r.toReal⁻¹

/-- The datum oscillates along the boundary near one point `p₀`. -/
def Oscillates (Ω : SmoothDomain d) (g : TwoScale d m) : Prop :=
  ∃ p₀ ∈ Ω.boundary, ∀ y, ∃ v, inner ℝ (Ω.normal p₀) v = 0 ∧ g (p₀, y + v) ≠ g (p₀, y)

/-- The coefficients of the Laplace operator. -/
def identityCoeff (d m : ℕ) : Coeff d m := fun _ i j => if i = j then 1 else 0

/-- The boundary has the constant normal `ν` near one of its points. -/
def FlatPiece (Ω : SmoothDomain d) (ν : Point d) : Prop :=
  ∃ p₀ ∈ Ω.boundary, ∃ s > 0, ∀ p ∈ Ω.boundary, Dist.dist p p₀ < s → Ω.normal p = ν

end

/-! ## From `BoundaryLayers/Statements/Main/Expansion.lean` -/

section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

/-- **Theorem 1.1 of the expansion paper** for given coefficients and data. The only ellipticity assumption is the lower
bound. The fields and the approximation do not depend on the number `a` of derivatives in the estimate. The theorems
`Solvable` and `Bounds` below say more on uniqueness, on all admissible choices and on the constants. -/
def Expansion.AllOrders.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (A : Coeff d m) (c : ℝ),
    2 ≤ d → SmoothCoefficients A → 0 < c → (∀ y ξ, c * gradientNormSq ξ ≤ energyForm A y ξ) →
    ∀ (f g : TwoScale d m), SmoothDatum f → SmoothDatum g →
    ∃ (col : Collar Ω) (χ : Corrector d m), IsCorrector A χ ∧
    ∀ (J : ℕ),
    ∃ (H : ℝ) (Hs : ℕ → ℝ) (P : ℝ → Patches d) (E : ∀ ε, Fields d m (P ε)) (u : ℝ → Field d m),
    ∃ ε₁ > 0,
      (∀ ε ∈ Ioo 0 ε₁, Admissible col (ε ^ (1 / 4 : ℝ)) J H Hs 1 (P ε) ∧
        (∀ α, ∃ (k : Fin d → ℤ) (r : ℝ), (P ε).ref α = r • lattice k) ∧
        IsExpansion col A χ f g ε J (P ε) (E ε) ∧ Solves Ω A f g ε (u ε)) ∧
      ∀ (a : ℕ), ∃ C > 0, ∃ ε₀ ∈ Ioc 0 ε₁, ∀ ε ∈ Ioo 0 ε₀,
        let w := approximation col ε J (P ε) (E ε)
        (∀ p ∈ Ω.boundary, w p = u ε p) ∧
        ∀ x ∈ Ω.interior,
          ‖u ε x - w x‖ ≤ C * ε ^ ((J + 1) / 4 : ℝ) * min 1 (Ω.dist x / ε) ∧
          ∀ i : ℕ, 1 ≤ i → i ≤ a → ‖iteratedFDeriv ℝ i (fun x => u ε x - w x) x‖ ≤
            C * ε ^ ((J + 1) / 4 : ℝ) * (ε ^ (1 - i : ℝ) / (ε + Ω.dist x))

/-- Normal coordinates and cutoffs exist for every smooth domain. Expansion paper, Section 2.1. -/
def Expansion.CollarExists.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : SmoothDomain d),
    2 ≤ d →
    Nonempty (Collar Ω)

/-- The cell correctors exist and are unique. Expansion paper, Section 2.1. -/
def Expansion.CorrectorExists.Stmt : Prop :=
  ∀ {d m : ℕ} (ell : ℝ) (A : Coeff d m),
    Elliptic ell A → SmoothCoefficients A →
    ∃! χ : Corrector d m, IsCorrector A χ

/-- The Dirichlet problem has exactly one smooth solution at each scale. Expansion paper, Section 4.3 (I). -/
def Expansion.SolutionExists.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (ell : ℝ) (A : Coeff d m),
    2 ≤ d → Elliptic ell A → SmoothCoefficients A →
    ∀ (f g : TwoScale d m),
    SmoothDatum f → SmoothDatum g →
    ∀ (ε : ℝ),
    0 < ε →
    ∃ u, Solves Ω A f g ε u ∧ ∀ u', Solves Ω A f g ε u' → EqOn u' u (closure Ω.interior)

/-- **Admissible choices exist**, with nonnegative weights, rational reference normals and bounds independent
of `ε`. Expansion paper, Proposition 2.2. -/
def Expansion.AdmissibleExists.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : SmoothDomain d) (col : Collar Ω),
    2 ≤ d →
    ∀ (J : ℕ),
    ∃ (H : ℝ) (Hs : ℕ → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∃ P : Patches d,
      Admissible col (ε ^ (1 / 4 : ℝ)) J H Hs 1 P ∧
      ∀ α, (∀ p ∈ Ω.boundary, 0 ≤ P.weight α p) ∧ ∃ (k : Fin d → ℤ) (r : ℝ), P.ref α = r • lattice k

/-- **Every admissible choice can be extended** to higher orders. The bounds `Hs` for the weights are replaced by
`max (Hs i) (Cs i)`, where `Cs` depends only on the domain and its normal coordinates, and the new constant `H'` does
not depend on `Hs`. Expansion paper, Proposition 2.2. -/
def Expansion.AdmissibleExtend.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : SmoothDomain d) (col : Collar Ω),
    2 ≤ d →
    ∃ Cs : ℕ → ℝ, ∀ (J B : ℕ), J ≤ B → ∀ H : ℝ, ∃ H' : ℝ,
    ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (Hs : ℕ → ℝ) (σ : ℕ) (P : Patches d),
      Admissible col (ε ^ (1 / 4 : ℝ)) J H Hs σ P →
      ∃ P', Admissible col (ε ^ (1 / 4 : ℝ)) B H' (fun i => max (Hs i) (Cs i)) σ P' ∧ Extends J P P'

/-- **The recursion is solvable for every `ε` in `(0,1)`, and all functions in it are determined by the choice.** The
layers `Z`, their fluxes and the tails are smooth, and `Z` decays faster than every power of the depth. The functions
which are not listed in the part on uniqueness are given by the listed ones. Expansion paper, Theorem 2.3. -/
def Expansion.Solvable.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (col : Collar Ω) (ell : ℝ) (A : Coeff d m) (χ : Corrector d m),
    2 ≤ d → Elliptic ell A → SmoothCoefficients A → IsCorrector A χ →
    ∀ (J : ℕ) (H : ℝ) (Hs : ℕ → ℝ) (σ : ℕ),
    ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ P, Admissible col (ε ^ (1 / 4 : ℝ)) J H Hs σ P →
    ∀ f g, SmoothDatum f → SmoothDatum g →
      ∃ E, IsExpansion col A χ f g ε J P E ∧
        (∀ j ≤ J, ∀ α, P.birth α ≤ j →
          SmoothNear (layerSet col) (E.Z α j) ∧ (∀ i, SmoothNear (layerSet col) (E.Q α j i)) ∧
          SmoothNear (col.region ×ˢ univ) (E.b α j) ∧
          ∀ i M : ℕ, ∃ B : ℝ, ∀ z ∈ layerSet col, ‖iteratedFDeriv ℝ i (E.Z α j) z‖ ≤ B * ((1 + z.2.2) ^ M)⁻¹) ∧
        ∀ E', IsExpansion col A χ f g ε J P E' → ∀ j ≤ J,
          EqOn (term col ε P E' j) (term col ε P E j) (closure Ω.interior) ∧
          EqOn (E'.v j) (E.v j) (closure Ω.interior) ∧
          EqOn (E'.K (j + 1)) (E.K (j + 1)) (closure Ω.interior ×ˢ univ) ∧
          ∀ α, P.birth α ≤ j →
            EqOn (E'.W α j) (E.W α j) (layerSet col) ∧ EqOn (E'.b α j) (E.b α j) (col.region ×ˢ univ)

/-- **The expansion to all orders, in the sup norm, with all derivatives, up to the boundary.** The constants depend
on the coefficients, the data and the weights only through bounds for finitely many derivatives. The terms are
smooth up to the boundary, and the estimates, stated in the open domain, hold there by continuity. Expansion paper,
Theorems 1.1 and 2.3. -/
def Expansion.Bounds.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (col : Collar Ω) (ell : ℝ),
    2 ≤ d →
    ∀ (J a σ : ℕ),
    ∃ k : ℕ, ∀ (M H : ℝ) (Hs : ℕ → ℝ),
    ∃ (C ε₀ : ℝ), 0 < C ∧ 0 < ε₀ ∧
    ∀ (A : Coeff d m) (χ : Corrector d m),
    Elliptic ell A → SmoothCoefficients A → CoefficientBound k M A → IsCorrector A χ →
    ∀ f g (N : ℝ), SmoothDatum f → SmoothDatum g → DataBound Ω k N f → BoundaryDataBound col k N g →
    ∀ ε ∈ Ioo 0 ε₀, ∀ P, AdmissibleTo col (ε ^ (1 / 4 : ℝ)) J k H Hs σ P →
    ∀ E, IsExpansion col A χ f g ε J P E → ∀ u, Solves Ω A f g ε u →
      let w := approximation col ε J P E
      let error := C * N * ε ^ ((J + 1) / 4 : ℝ)
      (∀ p ∈ Ω.boundary, w p = g (p, ε⁻¹ • p)) ∧
      (∀ j ≤ J, ∃ V : Field d m, SmoothNear (closure Ω.interior) V ∧
        EqOn V (term col ε P E j) (closure Ω.interior)) ∧
      ∀ x ∈ Ω.interior,
        ‖u x - w x‖ ≤ error * min 1 (Ω.dist x / ε) ∧
        (∀ i, 1 ≤ i → i ≤ a →
          (ε + Ω.dist x) * ε ^ (i - 1) * ‖iteratedFDeriv ℝ i (fun x => u x - w x) x‖ ≤ error) ∧
        ∀ j ≤ J, ‖term col ε P E j x‖ ≤ C * N * ε ^ (j / 4 : ℝ) ∧
          ∀ i, 1 ≤ i → i ≤ a →
            (ε + Ω.dist x) * ε ^ (i - 1) * ‖iteratedFDeriv ℝ i (term col ε P E j) x‖ ≤
              C * N * ε ^ (j / 4 : ℝ)

/-- **All `L^r` norms** of the error and of its derivatives, `1 ≤ r ≤ ∞`, with constants independent of `r`.
Expansion paper, Corollary 1.2. -/
def Expansion.LrBounds.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (col : Collar Ω) (ell : ℝ),
    2 ≤ d →
    ∀ (J a σ : ℕ),
    ∃ k : ℕ, ∀ (M H : ℝ) (Hs : ℕ → ℝ),
    ∃ (C ε₀ : ℝ), 0 < C ∧ 0 < ε₀ ∧
    ∀ (A : Coeff d m) (χ : Corrector d m),
    Elliptic ell A → SmoothCoefficients A → CoefficientBound k M A → IsCorrector A χ →
    ∀ f g (N : ℝ), SmoothDatum f → SmoothDatum g → DataBound Ω k N f → BoundaryDataBound col k N g →
    ∀ ε ∈ Ioo 0 ε₀, ∀ P, AdmissibleTo col (ε ^ (1 / 4 : ℝ)) J k H Hs σ P →
    ∀ E, IsExpansion col A χ f g ε J P E → ∀ u, Solves Ω A f g ε u → ∀ r : ℝ≥0∞, 1 ≤ r →
      let error := fun x => u x - approximation col ε J P E x
      let μ := volume.restrict Ω.interior
      eLpNorm error r μ ≤ ENNReal.ofReal (C * N * ε ^ ((J + 1) / 4 : ℝ)) ∧
      ∀ i, 1 ≤ i → i ≤ a → eLpNorm (iteratedFDeriv ℝ i error) r μ ≤
        ENNReal.ofReal (C * N * loss ε r * ε ^ ((J + 1) / 4 : ℝ) * ε ^ (r.toReal⁻¹ - i : ℝ))

/-- **The gradient of the solution has at least the size `ε^(1/r-1)` in `L^r`** if the datum oscillates along the
boundary. Expansion paper, Proposition 1.3. -/
def Expansion.GradientLower.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (ell : ℝ) (A : Coeff d m),
    2 ≤ d → Elliptic ell A → SmoothCoefficients A →
    ∀ (f g : TwoScale d m),
    SmoothDatum f → SmoothDatum g → Oscillates Ω g →
    ∃ c₀ > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ u, Solves Ω A f g ε u → ∀ r : ℝ≥0∞, 1 ≤ r →
      ENNReal.ofReal (c₀ * ε ^ (r.toReal⁻¹ - 1 : ℝ)) ≤
        eLpNorm (fderiv ℝ u) r (volume.restrict Ω.interior)

/-- **The relative error of the gradient** in every `L^r`, for every constant `c₀` in a lower bound for the gradient.
`GradientLower` gives such a constant if the datum oscillates along the boundary. The numbers `C` and `ε₀` depend on the
coefficients and the weights only through bounds for finitely many derivatives, and not on the data and on `c₀`.
Expansion paper, Proposition 1.3. -/
def Expansion.RelativeError.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (col : Collar Ω) (ell : ℝ),
    2 ≤ d →
    ∀ (J σ : ℕ),
    ∃ k : ℕ, ∀ (M H : ℝ) (Hs : ℕ → ℝ),
    ∃ (C ε₀ : ℝ), 0 < C ∧ 0 < ε₀ ∧
    ∀ (A : Coeff d m) (χ : Corrector d m),
    Elliptic ell A → SmoothCoefficients A → CoefficientBound k M A → IsCorrector A χ →
    ∀ f g (N : ℝ), SmoothDatum f → SmoothDatum g → DataBound Ω k N f → BoundaryDataBound col k N g →
    ∀ ε ∈ Ioo 0 ε₀, ∀ P, AdmissibleTo col (ε ^ (1 / 4 : ℝ)) J k H Hs σ P →
    ∀ E, IsExpansion col A χ f g ε J P E → ∀ u, Solves Ω A f g ε u → ∀ r : ℝ≥0∞, 1 ≤ r →
    ∀ c₀ > 0,
      ENNReal.ofReal (c₀ * ε ^ (r.toReal⁻¹ - 1 : ℝ)) ≤ eLpNorm (fderiv ℝ u) r (volume.restrict Ω.interior) →
      eLpNorm (fderiv ℝ fun x => u x - approximation col ε J P E x) r (volume.restrict Ω.interior) ≤
        ENNReal.ofReal (C * N / c₀ * loss ε r * ε ^ ((J + 1) / 4 : ℝ)) *
          eLpNorm (fderiv ℝ u) r (volume.restrict Ω.interior)

/-- **No limit** at a flat piece with the rational normal `e₁`. Expansion paper, Proposition 1.4 (i). -/
def Expansion.FlatNoLimit.Stmt : Prop :=
  ∃ (Ω : SmoothDomain 2) (g : TwoScale 2 1) (x₀ : Point 2),
    FlatPiece Ω (basis 0) ∧ SmoothDatum g ∧ x₀ ∈ Ω.interior ∧
    ∀ u : ℝ → Field 2 1, (∀ ε > 0, Solves Ω (identityCoeff 2 1) 0 g ε (u ε)) →
      ¬ ∃ L, Tendsto (fun ε => u ε x₀) (𝓝[>] 0) (𝓝 L)

/-- **No rate** at a flat piece with a suitable irrational normal: the limit is zero, and the convergence is slower
than every power of `ε`. Expansion paper, Proposition 1.4 (ii). -/
def Expansion.FlatNoRate.Stmt : Prop :=
  ∃ (Ω : SmoothDomain 2) (ν : Point 2) (g : TwoScale 2 1) (x₀ : Point 2),
    FlatPiece Ω ν ∧ (∀ k : Fin 2 → ℤ, k ≠ 0 → project ν (lattice k) ≠ 0) ∧
    SmoothDatum g ∧ x₀ ∈ Ω.interior ∧
    ∀ u : ℝ → Field 2 1, (∀ ε > 0, Solves Ω (identityCoeff 2 1) 0 g ε (u ε)) →
      Tendsto (fun ε => u ε x₀) (𝓝[>] 0) (𝓝 0) ∧
      ∀ γ > 0, ∀ M : ℝ, ∃ᶠ ε in 𝓝[>] 0, M ≤ ε ^ (-γ : ℝ) * ‖u ε x₀‖

end

theorem Expansion.AllOrders.proof : Expansion.AllOrders.Stmt := sorry

theorem Expansion.CollarExists.proof : Expansion.CollarExists.Stmt := sorry

theorem Expansion.CorrectorExists.proof : Expansion.CorrectorExists.Stmt := sorry

theorem Expansion.SolutionExists.proof : Expansion.SolutionExists.Stmt := sorry

theorem Expansion.AdmissibleExists.proof : Expansion.AdmissibleExists.Stmt := sorry

theorem Expansion.AdmissibleExtend.proof : Expansion.AdmissibleExtend.Stmt := sorry

theorem Expansion.Solvable.proof : Expansion.Solvable.Stmt := sorry

theorem Expansion.Bounds.proof : Expansion.Bounds.Stmt := sorry

theorem Expansion.LrBounds.proof : Expansion.LrBounds.Stmt := sorry

theorem Expansion.GradientLower.proof : Expansion.GradientLower.Stmt := sorry

theorem Expansion.RelativeError.proof : Expansion.RelativeError.Stmt := sorry

theorem Expansion.FlatNoLimit.proof : Expansion.FlatNoLimit.Stmt := sorry

theorem Expansion.FlatNoRate.proof : Expansion.FlatNoRate.Stmt := sorry

end BoundaryLayersComparator
