/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Lip.Energy
public import BoundaryLayers.Defs.Lip.Local
public import BoundaryLayers.Defs.Main.Convergence

/-! Cutoff two-scale expansion for a common energy load. -/

@[expose] public section

open MeasureTheory Set
open scoped Topology

noncomputable section

namespace BoundaryLayers

/-- PROOF §2.1, used by §§2.2, 6.2 and 8.1(2). The same cutoff works for every common
load. The constants depend on Ω, d, m, ell and the order-(2d+6) coefficient bound.
The output includes the flux remainder after removing the leading flux defect. -/
def LipCutoffRate.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d → ∀ (m : ℕ) (ell M : ℝ),
    0 < ell → 0 ≤ M → ∃ κ C : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 0 < C ∧
    ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A →
      CoefficientBound (2 * d + 6) M A →
    ∀ (χ : Corrector d m) (H : Tensor d m),
      IsCorrector A χ → H = effective A χ →
      ∀ (D : Set (Point d)) (n : Point d → Point d), InDomainClass Ω D n →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ ζ : Point d → ℝ, SmoothNear (closure D) ζ ∧
          EqOn ζ 0 (frontier D ∪ boundaryStrip D (κ * ε)) ∧
          EqOn ζ 1 (D \ boundaryStrip D (2 * κ * ε)) ∧
          (∀ x ∈ closure D, 0 ≤ ζ x ∧ ζ x ≤ 1 ∧ ε * ‖fderiv ℝ ζ x‖ ≤ C) ∧
          ∀ (bc : BoundaryCondition) (ℓ : Field d m → ℝ) (u v : Field d m),
            SmoothNear (closure D) u → SmoothNear (closure D) v →
            EnergyEquation bc D (oscillating A ε) ℓ (gradVec u) →
            EnergyEquation bc D (fun _ => H) ℓ (gradVec v) →
            let μ := volume.restrict D
            MemLp (hessian v) 2 μ →
            let z := lipCellTerm χ ε ζ (gradVec v)
            let B := normLp 2 μ (gradVec v) + normLp 2 μ (hessian v)
            let W := fun x => actOnGradient (oscillating A ε) (gradVec u) x -
              actOnGradient (fun _ => H) (gradVec v) x -
              lipCellFlux A H χ ε ζ (gradVec v) x
            LpBound 2 μ z (C * ε * B) ∧
            LpBound 2 μ (gradVec (u - v - z)) (C * Real.sqrt ε * B) ∧
            LpBound 2 μ W (C * Real.sqrt ε * B)

/-- PROOF §2.1, used by §2.2. Smooth cap loads may touch the physical face.
The constants depend on Ω, d, m, ell and the order-(2d+6) coefficient bound.
The Dirichlet cap is centered on the boundary. -/
def LipLocalizedRate.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d → ∀ (m : ℕ) (ell M : ℝ),
    0 < ell → 0 ≤ M → ∃ κ C : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 0 < C ∧
    ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A →
      CoefficientBound (2 * d + 6) M A →
    ∀ (χ : Corrector d m) (H : Tensor d m),
      IsCorrector A χ → H = effective A χ →
      ∀ (D : Set (Point d)) (n : Point d → Point d), InDomainClass Ω D n →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ ζ : Point d → ℝ, SmoothNear (closure D) ζ ∧
          EqOn ζ 0 (frontier D ∪ boundaryStrip D (κ * ε)) ∧
          (∀ x ∈ closure D, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
          ∀ (bc : BoundaryCondition) (p : Point d) (F : Field d m),
            p ∈ closure D → (bc = .dirichlet → p ∈ frontier D) →
            SmoothNear (closure D) F → EqOn F 0 (D \ Metric.ball p 1) →
            (bc = .conormal → (∫ x in D, F x) = 0) →
            ∃ u v : Field d m,
              LipEnergy bc D (oscillating A ε) F 0 u ∧ LipEnergy bc D (fun _ => H) F 0 v ∧
              let μ := volume.restrict D
              let B := normLp 2 μ F
              let W := fun x => actOnGradient (oscillating A ε) (gradVec u) x -
                actOnGradient (fun _ => H) (gradVec v) x -
                lipCellFlux A H χ ε ζ (gradVec v) x
              MemLp F 2 μ ∧ LpBound 2 μ (gradVec u) (C * B) ∧
              LpBound 2 μ (gradVec v) (C * B) ∧ LpBound 2 μ (hessian v) (C * B) ∧
              LpBound 2 μ W (C * Real.sqrt ε * B) ∧
              LpBound 2 μ (fun x => ε • fderiv ℝ (fun y => ζ y • gradVec v y) x)
                (C * Real.sqrt ε * B) ∧
              ∃ c : Value m, (bc = .dirichlet → c = 0) ∧
                LpBound 2 (volume.restrict (lipCap D p 1)) (fun x => u x - v x - c)
                  (C * Real.sqrt ε * B)

/-- PROOF §2.1, used by §8.1(2). Fixed-domain cutoff expansion and value estimate
for the same smooth natural flux G and volume load F. Constants depend on Ω, dimensions,
both ellipticity constants and bounds for A, χ and Φ. -/
def LipFixedSmoothRate.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (ell ell₀ : ℝ) (A : Coeff d m) (H : Tensor d m)
    (χ : Corrector d m) (Φ : FluxPotential d m),
    2 ≤ d → Elliptic ell A → Elliptic ell₀ (fun _ => H) → SmoothCoefficients A →
    IsCorrector A χ → HasFluxPotential A H χ Φ →
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ ζ : Point d → ℝ, SmoothNear (closure Ω.interior) ζ ∧ EqOn ζ 0 (boundary Ω) ∧
        ∀ (bc : BoundaryCondition) (F : Field d m) (G : FluxField d m),
          SmoothNear (closure Ω.interior) F → SmoothNear (closure Ω.interior) G →
          (bc = .conormal → (∫ x, F x ∂bulk Ω) = 0) →
          ∃ u v : Field d m,
            LipEnergy bc Ω.interior (oscillating A ε) F G u ∧
            LipEnergy bc Ω.interior (fun _ => H) F G v ∧
            (bc = .conormal → (∫ x, u x ∂bulk Ω) = 0 ∧ (∫ x, v x ∂bulk Ω) = 0) ∧
            let B := normLp 2 (bulk Ω) F + normLp 2 (bulk Ω) G +
              normLp 2 (bulk Ω) (fderiv ℝ G)
            LpBound 2 (bulk Ω) (u - v) (C * Real.sqrt ε * B) ∧
            LpBound 2 (bulk Ω) (gradVec (u - v - lipCellTerm χ ε ζ (gradVec v)))
              (C * Real.sqrt ε * B) ∧
            LpBound 2 (surface Ω) (u - v) (C * Real.sqrt ε * B)

/-- PROOF §2.1, used by §6.2. Fixed-domain rate and traces for every L² volume load.
The weak gradient of the cutoff correction is included. The constants have the
dependencies of the smooth fixed-domain rate. -/
def LipFixedL2Rate.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (ell ell₀ : ℝ) (A : Coeff d m) (H : Tensor d m)
    (χ : Corrector d m) (Φ : FluxPotential d m),
    2 ≤ d → Elliptic ell A → Elliptic ell₀ (fun _ => H) → SmoothCoefficients A →
    IsCorrector A χ → HasFluxPotential A H χ Φ →
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ ζ : Point d → ℝ, SmoothNear (closure Ω.interior) ζ ∧ EqOn ζ 0 (boundary Ω) ∧
        ∀ (bc : BoundaryCondition) (F : Field d m), MemLp F 2 (bulk Ω) →
          (bc = .conormal → (∫ x, F x ∂bulk Ω) = 0) →
          ∃ (u v t s : Field d m) (W V Z : FluxField d m),
            LocalEnergyRepresentative bc Ω.interior u W ∧
            LocalEnergyRepresentative bc Ω.interior v V ∧
            EnergyEquation bc Ω.interior (oscillating A ε) (volumeLoad Ω.interior F 0) W ∧
            EnergyEquation bc Ω.interior (fun _ => H) (volumeLoad Ω.interior F 0) V ∧
            (bc = .conormal → (∫ x, u x ∂bulk Ω) = 0 ∧ (∫ x, v x ∂bulk Ω) = 0) ∧
            LipTrace (closure Ω.interior) Ω.interior (surface Ω) u t ∧
            LipTrace (closure Ω.interior) Ω.interior (surface Ω) v s ∧
            HasWeakGradientOn Ω.interior (lipCellTerm χ ε ζ V) Z ∧
            let B := C * Real.sqrt ε * normLp 2 (bulk Ω) F
            LpBound 2 (bulk Ω) (u - v) B ∧ LpBound 2 (bulk Ω) (W - V - Z) B ∧
            LpBound 2 (surface Ω) (t - s) B ∧
            LpBound 2 (surface Ω) (centerSurface Ω (t - s)) B ∧
            BoundaryWOneBound Ω 2 s (C * normLp 2 (bulk Ω) F)

end BoundaryLayers
