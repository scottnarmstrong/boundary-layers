/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.ConeTerms

/-! The cone formula: the shape of the homogenized data near a point with rational normal. -/

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace BoundaryLayers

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

end BoundaryLayers
