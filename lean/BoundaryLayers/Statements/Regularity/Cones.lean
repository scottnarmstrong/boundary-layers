/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Cones
public import BoundaryLayers.Defs.Trace.Faces

/-! The steps between the slopes with finitely many modes and the cone formula. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators

noncomputable section

namespace BoundaryLayers

/-- A kernel with the structure of `KernelSeries` has expansions of every order at every rational direction, in polar
coordinates, and Taylor expansions of every order at every direction which is badly approximated by rational ones. -/
def RegKernelExpansion.Stmt : Prop :=
  ∀ (D : ℕ) (C : ℕ → ℕ → ℝ), 1 ≤ D → ∃ C' : ℕ → ℝ, ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)) (K₀ : Point (D + 1) × Point (D + 1) → W)
    (B : (Fin (D + 1) → ℤ) → (ℝ × Point D) × Point (D + 1) → W) (K : Point (D + 1) → Point (D + 1) → W),
    IsFrame e → KernelSeries C e K₀ B K →
    (∀ k, PrimitiveVector k → ∃ β : ℕ → Point D × Point (D + 1) → W,
      (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (β i) ({θ | 1 / 2 < ‖θ‖ ∧ ‖θ‖ < 2} ×ˢ univ)) ∧ (∀ i θ, Periodic fun y => β i (θ, y)) ∧
      (∀ θ y, β 0 (θ, y) = K (direction k) y) ∧
      ∀ l r θ y, 0 < r → r ≤ 1 / 2 → ‖θ‖ = 1 →
        ‖K (capPoint (direction k) (e k) (r • θ)) y - ∑ i ∈ Finset.range (l + 1), r ^ i • β i (θ, y)‖ ≤
          C' l * ‖lattice k‖ ^ l * r ^ (l + 1)) ∧
    ∀ (n₀ : Point (D + 1)) (κ σ : ℝ), ‖n₀‖ = 1 → 0 < κ →
      (∀ k, PrimitiveVector k → κ * ‖lattice k‖ ^ (-σ) ≤ ‖n₀ - direction k‖) →
      ∃ (c : ℕ → ℝ) (T : (i : ℕ) → Point (D + 1) → Point (D + 1) [×i]→L[ℝ] W),
        (∀ i, ContDiff ℝ (⊤ : ℕ∞) (T i)) ∧ (∀ i, Periodic (T i)) ∧
        ∀ l n y, ‖n‖ = 1 → ‖K n y - ∑ i ∈ Finset.range (l + 1), T i y (fun _ => n - n₀)‖ ≤ c l * ‖n - n₀‖ ^ (l + 1)

/-- The homogenized equation in the half-space with slowly varying boundary values or fluxes. The solutions exist, and
their mean energies are the sums over the modes `c k` with the Dirichlet-to-Neumann matrices of the homogenized
coefficient. The solution with given boundary values is unique, and the one with given flux is unique up to a
constant. -/
def RegSlowSolution.Stmt : Prop :=
  ∀ (d m : ℕ) (ell : ℝ) (H : Tensor d m) (k : Fin d → ℤ) (ω : Point d), Elliptic ell (fun _ : Point d => H) →
    PrimitiveVector k → ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 →
    (∀ φ ψ : Field d m, PlaneFunction (direction k) φ → PlaneFunction (direction k) ψ →
      ValueEnergy H k φ ψ ω (∑' c : ℤ, ‖phaseFreq (c • k)‖ * (inner ℂ (phaseSlice ψ (c • k))
        (symbol (tensorMap H) (direction k) (slowFreq c ω) (phaseSlice φ (c • k)))).re)) ∧
    (∀ J J' : Point d → Vec (Fin d × Fin m), PlaneFunction (direction k) J → PlaneFunction (direction k) J' →
      FluxEnergy H k J J' ω (∑' c : ℤ, ‖phaseFreq (c • k)‖ *
        (inner ℂ (Complex.I • phaseContract (slowFreq c ω) (phaseSlice J' (c • k)))
          (ContinuousLinearMap.inverse (symbol (tensorMap H) (direction k) (slowFreq c ω))
            (Complex.I • phaseContract (slowFreq c ω) (phaseSlice J (c • k))))).re)) ∧
    ∀ w w' : Field d m, SlowSolution H k ω w → SlowSolution H k ω w' →
      ((∀ x, inner ℝ (direction k) x = 0 → w x = w' x) → ∀ x, inner ℝ (direction k) x ≤ 0 → w x = w' x) ∧
      ((∀ x, inner ℝ (direction k) x = 0 →
          conormal (fun _ => H) (direction k) w x = conormal (fun _ => H) (direction k) w' x) →
        ∃ a, ∀ x, inner ℝ (direction k) x ≤ 0 → w x = w' x + a)

/-- The boundary flux tested with `f'`, for normals near the rational direction `k`, with the energy written as a sum
over the modes `c k`. -/
def RegConeDirichlet.Stmt : Prop :=
  ∀ (D m : ℕ) (ell : ℝ) (A : Coeff (D + 1) m) (χ χstar : Corrector (D + 1) m) (H : Tensor (D + 1) m)
    (k : Fin (D + 1) → ℤ) (f f' φ φ' : Field (D + 1) m), 1 ≤ D → Elliptic ell A → SmoothCoefficients A →
    HasCells A χ χstar H → PrimitiveVector k → TorusSmooth f → TorusSmooth f' →
    LayerLimit A (direction k) f φ → LayerLimit (adjoint A) (direction k) f' φ' →
    ∃ (a : ℝ) (L : Point (D + 1) →L[ℝ] ℝ) (C : ℝ), ∀ ω r v, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → 0 < r →
      r ≤ 1 / 2 → Diophantine (nearPoint (direction k) ω r) → DirichletLift A (nearPoint (direction k) ω r) f v →
      |average (fun θ => inner ℝ (f' θ) (traceFlux A (nearPoint (direction k) ω r) v θ)) -
        (a + r * (L ω + ∑' c : ℤ, ‖phaseFreq (c • k)‖ * (inner ℂ (phaseSlice φ' (c • k))
          (symbol (tensorMap H) (direction k) (slowFreq c ω) (phaseSlice φ (c • k)))).re))| ≤ C * r ^ 2

/-- The same for the boundary values of the layers with prescribed flux. -/
def RegConeNeumann.Stmt : Prop :=
  ∀ (D m : ℕ) (ell : ℝ) (A : Coeff (D + 1) m) (χ χstar : Corrector (D + 1) m) (H : Tensor (D + 1) m)
    (k : Fin (D + 1) → ℤ) (g g' : Fin (D + 1) → Fin (D + 1) → Field (D + 1) m)
    (J J' : Point (D + 1) → Vec (Fin (D + 1) × Fin m)), 1 ≤ D → Elliptic ell A → SmoothCoefficients A →
    HasCells A χ χstar H → PrimitiveVector k → (∀ i j, TorusSmooth (g i j)) → (∀ i j, TorusSmooth (g' i j)) →
    LayerCurrent A (direction k) g J → LayerCurrent (adjoint A) (direction k) g' J' →
    ∃ (a : ℝ) (L : Point (D + 1) →L[ℝ] ℝ) (C : ℝ), ∀ ω r v, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → 0 < r →
      r ≤ 1 / 2 → Diophantine (nearPoint (direction k) ω r) →
      NeumannLift A (nearPoint (direction k) ω r) (liftTangentDatum (nearPoint (direction k) ω r) g) v →
      |average (fun θ => inner ℝ (liftTangentDatum (nearPoint (direction k) ω r) g' θ) (v (θ, 0))) -
        (a + r * (L ω + ∑' c : ℤ, ‖phaseFreq (c • k)‖ *
          (inner ℂ (Complex.I • phaseContract (slowFreq c ω) (phaseSlice J' (c • k)))
            (ContinuousLinearMap.inverse (symbol (tensorMap H) (direction k) (slowFreq c ω))
              (Complex.I • phaseContract (slowFreq c ω) (phaseSlice J (c • k))))).re))| ≤ C * r ^ 2

/-- The layers at a rational direction exist: every smooth boundary value has a limit, and every prescribed flux has a
total current. Both are unique. -/
def RegRationalLayer.Stmt : Prop :=
  ∀ (D m : ℕ) (ell : ℝ) (A : Coeff (D + 1) m) (k : Fin (D + 1) → ℤ), 1 ≤ D → Elliptic ell A → SmoothCoefficients A →
    PrimitiveVector k →
    (∀ f : Field (D + 1) m, TorusSmooth f → ∃ φ, LayerLimit A (direction k) f φ ∧
      ∀ φ', LayerLimit A (direction k) f φ' → φ' = φ) ∧
    ∀ g : Fin (D + 1) → Fin (D + 1) → Field (D + 1) m, (∀ i j, TorusSmooth (g i j)) →
      ∃ J, LayerCurrent A (direction k) g J ∧ ∀ J', LayerCurrent A (direction k) g J' → J' = J

end BoundaryLayers
