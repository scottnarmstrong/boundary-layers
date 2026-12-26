/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Cells
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

/-! Boundary Sobolev norms and slow-fast data. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal NNReal Topology

noncomputable section

namespace BoundaryLayers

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

/-- The supremum over the fast cell of the slow C¹ norm. SZ16, (1.9) and (1.17). -/
def supC1 [Fintype ι] (Ω : Domain d) (g : BoundaryInput d ι) : ℝ :=
  sSup (c1Size Ω g '' cell d)

/-- The square root of the cell integral of the squared slow C¹ norm. SZ17, (1.8)–(1.9). -/
def rmsC1 [Fintype ι] (Ω : Domain d) (g : BoundaryInput d ι) : ℝ :=
  Real.sqrt (average fun y => (c1Size Ω g y) ^ 2)

/-- An entrywise uniform C^k bound on the fast cell, for Fréchet derivatives of orders zero through k. SZ17,
Theorems 1.1 and 1.2. -/
def CoefficientBound (k : ℕ) (M : ℝ) (A : Coeff d m) : Prop :=
  ∀ r ≤ k, ∀ y ∈ cell d, ∀ i j α β,
    ‖iteratedFDeriv ℝ r (fun z => A z i j α β) y‖ ≤ M

end BoundaryLayers
