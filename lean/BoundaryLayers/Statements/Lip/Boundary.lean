/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Lip.Energy
public import BoundaryLayers.Defs.Lip.Local

/-! Boundary data estimates and the microscopic adjoint of PROOF §3. -/

@[expose] public section

open MeasureTheory Set
open scoped Topology

noncomputable section

namespace BoundaryLayers

/-- PROOF §3.2, used by §§4.1, 6.3 and 6.4. The Dirichlet weighted value and
gradient estimates and the supremum bound. Constants depend on Ω, dimensions,
ellipticity and A. -/
def LipDirichletBoundary.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (ell : ℝ) (A : Coeff d m),
    2 ≤ d → Elliptic ell A → SmoothCoefficients A → ∃ C > 0,
    ∀ (ε : ℝ) (g u : Field d m), 0 < ε →
      ClassicalDirichlet Ω (oscillating A ε) g u →
      MemLp g ⊤ (surface Ω) ∧ MemLp u ⊤ (bulk Ω) ∧
      ∀ x ∈ Ω.interior,
        let δ := Metric.infDist x (boundary Ω)
        let w := fun y : Point d => (dist x y) ^ (-(d : ℝ))
        Integrable (fun y => δ * w y) (surface Ω) ∧
        (∫ y, δ * w y ∂surface Ω) ≤ C ∧
        Integrable (fun y => δ * w y * ‖g y‖) (surface Ω) ∧
        ‖u x‖ ≤ C * (∫ y, δ * w y * ‖g y‖ ∂surface Ω) ∧
        ‖u x‖ ≤ C * lpNorm g ⊤ (surface Ω) ∧
        ∀ c : Value m, Integrable (fun y => w y * ‖g y - c‖) (surface Ω) ∧
          ‖gradVec u x‖ ≤ C * (∫ y, w y * ‖g y - c‖ ∂surface Ω)

/-- PROOF §3.3, used by §§4.2 and 6.4. Classical conormal data with tangential
primitives and a compatible order-zero part. The constants depend on Ω, dimensions,
ellipticity and A. -/
def LipNeumannBoundary.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (ell : ℝ) (A : Coeff d m),
    2 ≤ d → Elliptic ell A → SmoothCoefficients A → ∃ C > 0,
    ∀ (ε : ℝ) (g : Point d → Vec (NeumannIndex d m)) (q u : Field d m), 0 < ε →
      SmoothNear (boundary Ω) g → SmoothNear (boundary Ω) q →
      ClassicalNeumann Ω (oscillating A ε) 0 (TangentialDatum Ω g + q) u →
      MemLp g ⊤ (surface Ω) ∧ MemLp q ⊤ (surface Ω) ∧ (∫ y, q y ∂surface Ω) = 0 ∧
      ∀ x ∈ Ω.interior, let δ := Metric.infDist x (boundary Ω)
        (∀ c : Vec (NeumannIndex d m),
          let f := fun y : Point d => (dist x y) ^ (-(d : ℝ)) * ‖g y - c‖
          let h := fun y : Point d => (dist x y) ^ (1 - (d : ℝ)) * ‖q y‖
          Integrable f (surface Ω) ∧ Integrable h (surface Ω) ∧
          ‖gradVec u x‖ ≤ C * ((∫ y, f y ∂surface Ω) + ∫ y, h y ∂surface Ω)) ∧
        ‖u x‖ ≤ C * (lpNorm g ⊤ (surface Ω) + lpNorm q ⊤ (surface Ω)) *
          (1 + Real.log (2 + δ⁻¹))

/-- PROOF §3.3, used in §6.4. Logarithmic value bound for the weak homogenized Neumann
solution with bounded tangential primitives and bounded zeroth-order data. Constants
depend on Ω, dimensions and the elliptic constant tensor. -/
def LipWeakNeumannLog.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (ell : ℝ) (H : Tensor d m),
    2 ≤ d → Elliptic ell (fun _ => H) → ∃ C > 0,
    ∀ (g : Point d → Vec (NeumannIndex d m)) (q u : Field d m),
      MemLp g ⊤ (surface Ω) → MemLp q ⊤ (surface Ω) →
      WeakNeumann Ω H 0 (neumannBoundary Ω q g) u →
      ∃ v : Field d m, SmoothNear Ω.interior v ∧ v =ᵐ[bulk Ω] u ∧
        ∀ x ∈ Ω.interior, let δ := Metric.infDist x (boundary Ω)
          ‖v x‖ ≤ C * (lpNorm g ⊤ (surface Ω) + lpNorm q ⊤ (surface Ω)) *
            (1 + Real.log (2 + δ⁻¹))

/-- PROOF §3.3, used to pass the microscopic estimates to L² sources.
The smooth cap trace estimate uses Ω, dimensions, ellipticity, A and the fixed
radius factor R. The normalization is supplied on the outer reference annulus. -/
def LipMicroscopicTraces.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (ell : ℝ) (A : Coeff d m) (R : ℝ),
    2 ≤ d → Elliptic ell A → SmoothCoefficients A → 1 ≤ R → ∃ ε₀ C : ℝ,
      0 < ε₀ ∧ 0 < C ∧ ∀ q ∈ boundary Ω, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∀ (u F : Field d m) (B : ℝ), 0 ≤ B →
          SmoothNear (closure Ω.interior) u → SmoothNear (closure Ω.interior) F →
          EqOn (ellipticOp (adjoint (oscillating A ε)) u) F Ω.interior →
          HasBoundaryCondition .conormal (boundary Ω) Ω.normal
            (adjoint (oscillating A ε)) u 0 →
          LpBound 2 (bulk Ω) F B → LpBound 2 (bulk Ω) (gradVec u) (ε * B) →
          (∀ y ∈ Ω.interior, R * ε ≤ dist q y → dist q y ≤ 2 * R * ε →
            ‖u y‖ ≤ ε ^ (2 - (d : ℝ) / 2) * B) →
          let σ := (surface Ω).restrict (Metric.ball q (R * ε))
          LpBound 2 σ u (C * ε ^ (3 / 2 : ℝ) * B) ∧
          LpBound 2 σ (gradVec u) (C * Real.sqrt ε * B)

/-- PROOF §3.3, used by §§4.2 and 6.3. Microscopic compatible scalar
source up to the physical boundary. One normalization gives the near-face trace
bounds and both far estimates. Constants depend on Ω, dimensions, ellipticity, A
and the fixed source-cap factor K. -/
def LipMicroscopicAdjoint.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (ell : ℝ) (A : Coeff d m) (K : ℝ),
    2 ≤ d → Elliptic ell A → SmoothCoefficients A → 1 ≤ K →
    ∃ ε₀ R C : ℝ, 0 < ε₀ ∧ 2 * K ≤ R ∧ 0 < C ∧
      ∀ q ∈ boundary Ω, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∀ F : Field d m, MemLp F 2 (bulk Ω) →
          EqOn F 0 (Ω.interior \ Metric.ball q (K * ε)) →
          (∫ x, F x ∂bulk Ω) = 0 →
          ∃ (u t : Field d m) (W V : FluxField d m),
            LipOffEnergy .conormal Ω.interior q (K * ε) (adjoint (oscillating A ε))
              (volumeLoad Ω.interior F 0) u W ∧
            let B := normLp 2 (bulk Ω) F
            let σ := (surface Ω).restrict (Metric.ball q (R * ε))
            LpBound 2 (bulk Ω) W (C * ε * B) ∧
            LipTrace (closure Ω.interior) Ω.interior (surface Ω) u t ∧
            LipTrace (closure Ω.interior) Ω.interior (surface Ω) W V ∧
            (t =ᵐ[(surface Ω).restrict (boundary Ω \ Metric.closedBall q (K * ε))] u) ∧
            (V =ᵐ[(surface Ω).restrict (boundary Ω \ Metric.closedBall q (K * ε))]
              gradVec u) ∧
            (∀ (X : Point d → Point d) (φ : Field d m),
              SmoothNear (boundary Ω) X → SmoothNear (boundary Ω) φ →
              (∀ y ∈ boundary Ω, inner ℝ (Ω.normal y) (X y) = 0) →
              let f := fun y => inner ℝ (∑ i, X y i • fluxRow V i y) (φ y)
              let g := fun y => inner ℝ (t y)
                (surfaceDiv Ω X y • φ y + fderiv ℝ φ y (X y))
              Integrable f (surface Ω) ∧ Integrable g (surface Ω) ∧
              (∫ y, f y ∂surface Ω) = -(∫ y, g y ∂surface Ω)) ∧
            LpBound 2 σ t (C * ε ^ (3 / 2 : ℝ) * B) ∧
            LpBound 2 σ V (C * Real.sqrt ε * B) ∧
            (∀ y ∈ closure Ω.interior, let r := dist q y
              R * ε ≤ r →
              ‖u y‖ ≤ C * ε ^ (1 + (d : ℝ) / 2) * r ^ (1 - (d : ℝ)) * B ∧
              ‖gradVec u y‖ ≤ C * ε ^ (1 + (d : ℝ) / 2) * r ^ (-(d : ℝ)) * B) ∧
            ∀ v : Field d m, SmoothNear (closure Ω.interior) v →
              EqOn (ellipticOp (oscillating A ε) v) 0 Ω.interior →
              Integrable (fun x => inner ℝ (v x) (F x)) (bulk Ω) ∧
              Integrable (fun y => inner ℝ (t y)
                (conormal (oscillating A ε) (Ω.normal y) v y)) (surface Ω) ∧
              (∫ x, inner ℝ (v x) (F x) ∂bulk Ω) =
                ∫ y, inner ℝ (t y) (conormal (oscillating A ε) (Ω.normal y) v y) ∂surface Ω

end BoundaryLayers
