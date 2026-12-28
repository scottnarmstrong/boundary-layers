/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Cones
public import BoundaryLayers.Defs.Main.Problems
public import BoundaryLayers.Defs.Kink.Scalar

/-! Expansions of the homogenized data at a point of the boundary, and an example with a kink at every rational
normal. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace BoundaryLayers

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

end BoundaryLayers
