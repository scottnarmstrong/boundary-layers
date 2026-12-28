/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Points
public import BoundaryLayers.Defs.Trace.Faces

/-! Expansions of functions of the normal and of the phase at the rational directions, with all derivatives in the phase, and a laminate. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace BoundaryLayers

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
  denseCoefficient (fun y => Real.cos (2 * Real.pi * y ⟨0, by omega⟩)) η

/-- The distance of the point `x` from the line through the first coordinate vector. -/
def axisDistance {d : ℕ} (hd : 2 ≤ d) (x : Point d) : ℝ := ‖x - x ⟨0, by omega⟩ • basis ⟨0, by omega⟩‖

end BoundaryLayers
