/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.Data

/-! The expansion of the solution to all orders, up to the boundary. The statements of the expansion paper. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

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

end BoundaryLayers
