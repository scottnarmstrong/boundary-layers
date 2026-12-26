/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Layers
public import BoundaryLayers.Defs.Main.HigherOrder

/-! Families of solutions, mean subtraction and norm estimates. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal ContDiff

noncomputable section

namespace BoundaryLayers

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

/-- Improved base exponents of the powered L^q error: 1/2 for d = 2 and 1 otherwise. AKMP, Theorem 1 and (1.9). -/
def optimalBase (d : ℕ) : ℝ := if d = 2 then 1 / 2 else 1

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

end BoundaryLayers
