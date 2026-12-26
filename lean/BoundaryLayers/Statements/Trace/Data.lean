/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Trace.Faces

/-! Pairing the Lipschitz layer traces against the microscopic boundary data. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal Matrix

noncomputable section

namespace BoundaryLayers

/-- NOTE §2. The unnormalized adjoint Dirichlet factor is the sum of the cell
and layer conormals, weighted by the outer normal. Used by TraceDirichletKernel. -/
def TraceDirichletFluxIdentity.Stmt : Prop :=
  ∀ {d m : ℕ} (A : Coeff d m) (χstar : Corrector d m) (V : CylinderCorrector d m)
    (n θ : Point d),
    IsCorrector (adjoint A) χstar → DirichletLayers A χstar n V →
    ∀ β, vec (fun α =>
      (normalBlock (adjoint A θ) n * normalSlope χstar V n θ) α β) =
      ∑ j, n j • (conormal (adjoint A) n (fun y => affine j β y + χstar j β y) θ +
        traceFlux (adjoint A) n (V j β) θ)

/-- NOTE §2. The Dirichlet phase kernel has bounded L² entries and Lipschitz L²
differences. The order depends only on d, the constant on d,m,ell,M.
Used by TraceDirichletDataPairs. -/
def TraceDirichletKernel.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ k : ℕ, ∀ (m : ℕ) (ell M : ℝ), 0 < m → 0 < ell → 0 ≤ M →
    ∃ C > 0, ∀ (A : Coeff d m) (χ χstar : Corrector d m) (H : Tensor d m),
      Elliptic ell A → SmoothCoefficients A → CoefficientBound k M A → HasCells A χ χstar H →
      ∀ n n' V V', Diophantine n → Diophantine n' →
        DirichletLayers A χstar n V → DirichletLayers A χstar n' V' →
        ∀ α β, LpBound 2 (torus d) (fun θ => dirichletMultiplier A H χstar V n θ α β) C ∧
          LpBound 2 (torus d)
            (fun θ => dirichletMultiplier A H χstar V n θ α β -
              dirichletMultiplier A H χstar V' n' θ α β) (C * ‖n - n'‖)

/-- NOTE §2. The Neumann phase kernel has bounded L² entries and Lipschitz L²
differences. The order depends only on d, the constant on d,m,ell,M.
Used by TraceNeumannDataPairs. -/
def TraceNeumannKernel.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ k : ℕ, ∀ (m : ℕ) (ell M : ℝ), 0 < m → 0 < ell → 0 ≤ M →
    ∃ C > 0, ∀ (A : Coeff d m) (χ χstar : Corrector d m) (H : Tensor d m),
      Elliptic ell A → SmoothCoefficients A → CoefficientBound k M A → HasCells A χ χstar H →
      ∀ n n' V V', NeumannLayers A H χstar n V → NeumannLayers A H χstar n' V' →
        ∀ o a, LpBound 2 (torus d) (fun θ => traceNeumannKernel χstar H V n θ o a) C ∧
          LpBound 2 (torus d)
            (fun θ => traceNeumannKernel χstar H V n θ o a -
              traceNeumannKernel χstar H V' n' θ o a) (C * ‖n - n'‖)

/-- NOTE §2. Reassociate the literal Neumann formula as the phase kernel pairing.
Used by TraceNeumannDataPairs. -/
def TraceNeumannKernelFormula.Stmt : Prop :=
  ∀ {d m : ℕ} (χstar : Corrector d m) (H : Tensor d m)
    (V : CylinderCorrector d m) (n : Point d) (g : Point d → Vec (NeumannIndex d m)),
    (∀ k, Integrable (neumannMeanIntegrand χstar V n g k) (torus d)) →
    let p := fun θ => vec fun o => ∑ a, traceNeumannKernel χstar H V n θ o a * g θ a
    Integrable p (torus d) ∧ average p =
      vec fun (j, k, α) => (neumannPrefactor H n j).mulVec
        (fun β => average (neumannMeanIntegrand χstar V n g k) β) α

/-- NOTE §2. A bounded Lipschitz family of phase kernels gives bounded Lipschitz
averages at good points. The constant depends on Ω and the two component counts.
Used by TraceDirichletDataPairs and TraceNeumannDataPairs. -/
def TracePhasePair.Stmt : Prop :=
  ∀ (d : ℕ) (Ω : Domain d), 2 ≤ d → ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'],
    ∃ C > 0, ∀ (g : BoundaryInput d ι) (K : Point d → Point d → ι' → ι → ℝ)
      (u : Point d → Vec ι') (B : ℝ),
      SmoothDatum g → 0 ≤ B →
      (∀ x ∈ boundary Ω, Diophantine (Ω.normal x) →
        u x = average (fun θ => vec fun i => ∑ j, K x θ i j * g (x, θ) j)) →
      (∀ x ∈ boundary Ω, Diophantine (Ω.normal x) →
        ∀ i j, LpBound 2 (torus d) (fun θ => K x θ i j) B) →
      (∀ x ∈ boundary Ω, Diophantine (Ω.normal x) →
        ∀ y ∈ boundary Ω, Diophantine (Ω.normal y) →
          ∀ i j, LpBound 2 (torus d) (fun θ => K x θ i j - K y θ i j) (B * dist x y)) →
      (∀ x ∈ boundary Ω, Diophantine (Ω.normal x) →
        ‖u x‖ ≤ C * B * rmsC1 Ω g) ∧
      ∀ x ∈ boundary Ω, Diophantine (Ω.normal x) →
      ∀ y ∈ boundary Ω, Diophantine (Ω.normal y) →
        ‖u x - u y‖ ≤ (C * B * rmsC1 Ω g) * dist x y

/-- NOTE §2. Lipschitz Dirichlet data on the good locus. The coefficient order depends
only on d, the constant also on Ω,m,ell,M. Used by Lipschitz.Dirichlet. -/
def TraceDirichletDataPairs.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ k : ℕ, ∀ (m : ℕ) (Ω : Domain d) (ell M : ℝ), 0 < m → ∃ C > 0,
    ∀ (A : Coeff d m) (χ χstar : Corrector d m) (H : Tensor d m)
      (g : BoundaryInput d (Fin m)) (u : Field d m),
      Elliptic ell A → SmoothCoefficients A → CoefficientBound k M A → HasCells A χ χstar H →
      SmoothDatum g → DirichletData Ω A H χstar g u →
      (∀ x ∈ boundary Ω, Diophantine (Ω.normal x) → ‖u x‖ ≤ C * rmsC1 Ω g) ∧
      ∀ x ∈ boundary Ω, Diophantine (Ω.normal x) →
      ∀ y ∈ boundary Ω, Diophantine (Ω.normal y) →
        ‖u x - u y‖ ≤ (C * rmsC1 Ω g) * dist x y

/-- NOTE §2. Lipschitz first-order Neumann data on the good locus. The coefficient
order depends only on d, the constant also on Ω,m,ell,M. Used by Lipschitz.Neumann. -/
def TraceNeumannDataPairs.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ k : ℕ, ∀ (m : ℕ) (Ω : Domain d) (ell M : ℝ), 0 < m → ∃ C > 0,
    ∀ (A : Coeff d m) (χ χstar : Corrector d m) (H : Tensor d m)
      (g : BoundaryInput d (NeumannIndex d m)) (u : Point d → Vec (NeumannIndex d m)),
      Elliptic ell A → SmoothCoefficients A → CoefficientBound k M A → HasCells A χ χstar H →
      SmoothDatum g → NeumannData Ω A H χstar g u →
      (∀ x ∈ boundary Ω, Diophantine (Ω.normal x) → ‖u x‖ ≤ C * rmsC1 Ω g) ∧
      ∀ x ∈ boundary Ω, Diophantine (Ω.normal x) →
      ∀ y ∈ boundary Ω, Diophantine (Ω.normal y) →
        ‖u x - u y‖ ≤ (C * rmsC1 Ω g) * dist x y

/-- NOTE §2. Extend from the full-measure good boundary locus by density. The
constant depends only on the target dimension. Used by both Lipschitz main statements. -/
def TraceGoodRepresentative.Stmt : Prop :=
  ∀ (d : ℕ) (Ω : Domain d), 2 ≤ d → ∀ (ι : Type) [Fintype ι], ∃ C ≥ 1,
    ∀ (u : Point d → Vec ι) (B : ℝ), 0 ≤ B →
      (∀ x ∈ boundary Ω, Diophantine (Ω.normal x) → ‖u x‖ ≤ B) →
      (∀ x ∈ boundary Ω, Diophantine (Ω.normal x) →
        ∀ y ∈ boundary Ω, Diophantine (Ω.normal y) → ‖u x - u y‖ ≤ B * dist x y) →
      ∃ v : Point d → Vec ι, v =ᵐ[surface Ω] u ∧
        (∀ x ∈ boundary Ω, ‖v x‖ ≤ C * B) ∧
        ∀ x ∈ boundary Ω, ∀ y ∈ boundary Ω, ‖v x - v y‖ ≤ C * B * dist x y

end BoundaryLayers
