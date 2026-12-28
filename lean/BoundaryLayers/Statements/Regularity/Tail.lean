/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Tail
public import BoundaryLayers.Statements.Regularity.Limit
public import BoundaryLayers.Statements.Regularity.Pole
public import BoundaryLayers.Statements.Regularity.Ball

/-! The slopes of the outputs at a rational direction. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators

noncomputable section

namespace BoundaryLayers

/-- The Dirichlet-to-Neumann matrix of a constant coefficient: it is coercive, and it is bounded together with its
inverse by a constant which depends on the ellipticity only. It is a continuous function of the coefficient. The matrix
of the adjoint coefficient is the adjoint matrix. -/
def RegSymbol.Stmt : Prop :=
  ∀ (d m : ℕ) (ell M : ℝ), 0 < ell → ∃ c > 0, ∀ (T : PhaseGrad d m →L[ℂ] PhaseGrad d m) (n ξ : Point d),
    PhaseAccretive ell M T → ‖n‖ = 1 → ‖ξ‖ = 1 → inner ℝ n ξ = 0 →
    GraphInvariant (oneMode T n ξ).generator (symbol T n ξ) ∧
    (∀ v, c * ‖v‖ ^ 2 ≤ (inner ℂ v (symbol T n ξ v)).re) ∧ ‖symbol T n ξ‖ ≤ c⁻¹ ∧
    ‖ContinuousLinearMap.inverse (symbol T n ξ)‖ ≤ c⁻¹ ∧
    symbol (ContinuousLinearMap.adjoint T) n ξ = ContinuousLinearMap.adjoint (symbol T n ξ) ∧
    ∀ T' : ℕ → PhaseGrad d m →L[ℂ] PhaseGrad d m, (∀ i, PhaseAccretive ell M (T' i)) → Tendsto T' atTop (𝓝 T) →
      Tendsto (fun i => symbol (T' i) n ξ) atTop (𝓝 (symbol T n ξ)) ∧
      Tendsto (fun i => ContinuousLinearMap.inverse (symbol (T' i) n ξ)) atTop
        (𝓝 (ContinuousLinearMap.inverse (symbol T n ξ)))

/-- The homogenized matrices with the shifted frequencies exist, are elliptic, and converge to the
homogenized matrix. -/
def RegShiftedTensor.Stmt : Prop :=
  ∀ (d m : ℕ) (ell M : ℝ), 0 < ell → ∃ M' : ℝ,
    ∀ (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)), PhaseAccretive ell M L →
      (∀ (R : ℕ) (j : PhaseMode d), j ∈ modeBall d R → ∃ T, ShiftedTensor L R j T ∧ PhaseAccretive ell M' T ∧
        ∀ T', ShiftedTensor L R j T' → T' = T) ∧
      ∀ (A : Coeff d m) (χ χstar : Corrector d m) (H : Tensor d m) (j : PhaseMode d)
        (T : ℕ → PhaseGrad d m →L[ℂ] PhaseGrad d m),
        SmoothCoefficients A → PhaseKernelRep A 1 0 L → HasCells A χ χstar H →
        (∀ R, j ∈ modeBall d R → ShiftedTensor L R j (T R)) →
        PhaseAccretive ell M' (tensorMap H) ∧ Tendsto T atTop (𝓝 (tensorMap H))

/-- The slow block. Near the rational direction `k` the outputs act on the modes `c k` as `ρ` times the
Dirichlet-to-Neumann matrices of the shifted homogenized coefficients, up to `O(ρ²)`, and these modes are not coupled at
this order. -/
def RegSlowBlock.Stmt : Prop :=
  ∀ (D m R : ℕ) (ell M : ℝ) (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
    (k : PhaseMode (D + 1)) (T : ℤ → PhaseGrad (D + 1) m →L[ℂ] PhaseGrad (D + 1) m),
    1 ≤ D → 0 < ell → PhaseAccretive ell M L → PrimitiveVector k → ‖lattice k‖ ≤ R →
    (∀ c ∈ slowIndices R k, ShiftedTensor L R (c • k) (T c)) →
    ∃ C > 0, ∀ ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → ∀ r, 0 < r → r ≤ C⁻¹ →
      let X := forwardGraph
        (ballOps L R (activeModes R (nearPoint (direction k) ω r)) (nearPoint (direction k) ω r)).generator
      ∀ c ∈ slowIndices R k, ∀ c' ∈ slowIndices R k, ∀ v w : PhaseVec (Fin m),
        ‖inner ℂ (arrayRestrict _ _ (lp.single 2 (c • k) v)) (X (arrayRestrict _ _ (lp.single 2 (c' • k) w))) -
            (if c = c' then (r * ‖phaseFreq (c • k)‖ : ℂ) * inner ℂ v (symbol (T c) (direction k) (slowFreq c ω) w)
              else 0)‖ ≤ C * r ^ 2 * ‖v‖ * ‖w‖ ∧
        ‖(r : ℂ) * inner ℂ (arrayRestrict _ _ (lp.single 2 (c • k) v))
              (ContinuousLinearMap.inverse X (arrayRestrict _ _ (lp.single 2 (c' • k) w))) -
            (if c = c' then (‖phaseFreq (c • k)‖ : ℂ)⁻¹ *
              inner ℂ v (ContinuousLinearMap.inverse (symbol (T c) (direction k) (slowFreq c ω)) w) else 0)‖ ≤
          C * r * ‖v‖ * ‖w‖

/-- The slope of the conormal derivative at a rational direction, with finitely many modes. It is the sum of a linear
function of the direction `ω` and of the boundary energies of the tails. The function `y` is the test, and its tail is
the one for the adjoint coefficient. -/
def RegBallSlopeDirichlet.Stmt : Prop :=
  ∀ (D m R : ℕ) (ell M : ℝ) (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
    (k : PhaseMode (D + 1)) (T : ℤ → PhaseGrad (D + 1) m →L[ℂ] PhaseGrad (D + 1) m)
    (x y : PhaseSeq (D + 1) (PhaseVec (Fin m))),
    1 ≤ D → 0 < ell → PhaseAccretive ell M L → PrimitiveVector k → ‖lattice k‖ ≤ R →
    (∀ c ∈ slowIndices R k, ShiftedTensor L R (c • k) (T c)) →
    ∃ a : Point (D + 1) →L[ℝ] ℂ, ∀ ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 →
      Tendsto (fun r : ℝ => (r⁻¹ : ℂ) *
          (inner ℂ y (ballFlux L R (nearPoint (direction k) ω r) x) - inner ℂ y (ballFlux L R (direction k) x)))
        (𝓝[>] 0) (𝓝 (a ω + ∑ c ∈ slowIndices R k, (‖phaseFreq (c • k)‖ : ℂ) *
          inner ℂ (ballTail (ContinuousLinearMap.adjoint L) R (direction k) y (c • k))
            (symbol (T c) (direction k) (slowFreq c ω) (ballTail L R (direction k) x (c • k)))))

/-- The slope of the other output at a rational direction. Here the energies are those of the solutions whose flux is
given by the currents in the layers. -/
def RegBallSlopeNeumann.Stmt : Prop :=
  ∀ (D m R : ℕ) (ell M : ℝ) (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
    (k : PhaseMode (D + 1)) (T : ℤ → PhaseGrad (D + 1) m →L[ℂ] PhaseGrad (D + 1) m)
    (x y : PhaseSeq (D + 1) (PhaseGrad (D + 1) m)),
    1 ≤ D → 0 < ell → PhaseAccretive ell M L → PrimitiveVector k → ‖lattice k‖ ≤ R →
    (∀ c ∈ slowIndices R k, ShiftedTensor L R (c • k) (T c)) →
    ∃ a : Point (D + 1) →L[ℝ] ℂ, ∀ ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 →
      Tendsto (fun r : ℝ => (r⁻¹ : ℂ) *
          (inner ℂ y (ballGradient L R (nearPoint (direction k) ω r) x) - inner ℂ y (ballGradient L R (direction k) x)))
        (𝓝[>] 0) (𝓝 (a ω + ∑ c ∈ slowIndices R k, (‖phaseFreq (c • k)‖ : ℂ) *
          inner ℂ (Complex.I • phaseContract (slowFreq c ω)
              (ballCurrent (ContinuousLinearMap.adjoint L) R (direction k) y (c • k)))
            (ContinuousLinearMap.inverse (symbol (T c) (direction k) (slowFreq c ω))
              (Complex.I • phaseContract (slowFreq c ω) (ballCurrent L R (direction k) x (c • k))))))

/-- At a rational direction the tails and the currents with finitely many modes converge to those of the exact layers,
and they decrease rapidly, uniformly in the number of modes. -/
def RegRationalLimit.Stmt : Prop :=
  ∀ (D m : ℕ) (ell : ℝ) (A : Coeff (D + 1) m)
    (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m)) (k : PhaseMode (D + 1)),
    1 ≤ D → 0 < ell → SmoothCoefficients A → Elliptic ell A → PhaseKernelRep A 1 0 L → PrimitiveVector k →
    (∀ (f : Field (D + 1) m) (x : PhaseSeq (D + 1) (PhaseVec (Fin m))), TorusSmooth f → (∀ j, x j = phaseSlice f j) →
      ∃ (v : LiftFunction (D + 1) m) (φ : Field (D + 1) m), DirichletLift A (direction k) f v ∧ TorusSmooth φ ∧
        (∀ θ, Tendsto (fun t => v (θ, t)) atTop (𝓝 (φ θ))) ∧
        (∀ θ θ', inner ℝ (direction k) θ = inner ℝ (direction k) θ' → φ θ = φ θ') ∧
        (∀ j, Tendsto (fun R : ℕ => ballTail L R (direction k) x j) atTop (𝓝 (phaseSlice φ j))) ∧
        ∀ N : ℕ, ∃ C, ∀ (R : ℕ) (j : PhaseMode (D + 1)),
          ‖ballTail L R (direction k) x j‖ ≤ C * ((1 + ‖lattice j‖) ^ N)⁻¹) ∧
    ∀ (w : Fin (D + 1) → Fin (D + 1) → Field (D + 1) m) (x : PhaseSeq (D + 1) (PhaseGrad (D + 1) m)),
      (∀ i j, TorusSmooth (w i j)) → (∀ j, x j = tangentArray (direction k) w j) →
      ∃ v : LiftFunction (D + 1) m, NeumannLift A (direction k) (liftTangentDatum (direction k) w) v ∧
        (∀ i, ∀ᵐ θ ∂torus (D + 1), IntegrableOn (fun t => liftFlux A (direction k) v i (θ, t)) (Ioi 0)) ∧
        (∀ c : ℤ, Tendsto (fun R : ℕ => ballCurrent L R (direction k) x (c • k)) atTop
          (𝓝 (x (c • k) + phaseSlice (fun θ => vec fun a : Fin (D + 1) × Fin m =>
            ∫ t in Ioi (0 : ℝ), liftFlux A (direction k) v a.1 (θ, t) a.2) (c • k)))) ∧
        ∀ N : ℕ, ∃ C, ∀ (R : ℕ) (c : ℤ), ‖ballCurrent L R (direction k) x (c • k)‖ ≤ C * ((1 + |(c : ℝ)|) ^ N)⁻¹

end BoundaryLayers
