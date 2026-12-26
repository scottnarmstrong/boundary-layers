/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Found.Problems

/-! Classical solutions with finite-energy gradients. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

/-- PROOF §1.2, used in §§2.1–2.2 and 3.1–3.3. Smooth a gradient solution for
cap-supported volume data and a smooth flux load. Solutions are unique on the closure
up to one Neumann constant. -/
def SmoothEnergySolution.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (D : Set (Point d)) (n : Point d → Point d),
    2 ≤ d → InDomainClass Ω D n →
    ∀ (bc : BoundaryCondition) (p : Point d) (r ell : ℝ) (A : Coeff d m)
      (f : Field d m) (G W : FluxField d m),
      p ∈ closure D → (bc = .dirichlet → p ∈ frontier D) → 0 < r →
      Elliptic ell A → SmoothCoeffNear (closure D) A →
      SmoothNear (closure D) f → EqOn f 0 (D \ Metric.ball p r) →
      SmoothNear (closure D) G → (bc = .conormal → (∫ x in D, f x) = 0) →
      EnergyEquation bc D A (volumeLoad D f G) W →
      ∃ u : Field d m, SmoothNear (closure D) u ∧
        LocalEnergyRepresentative bc D u W ∧
        gradVec u =ᵐ[volume.restrict D] W ∧
        EqOn (ellipticOp A u) (fun x => f x - fluxDiv G x) D ∧
        HasBoundaryCondition bc (frontier D) n A u
          (match bc with | .dirichlet => 0 | .conormal => normalFlux n G) ∧
        ∀ v : Field d m, SmoothNear (closure D) v →
          gradVec v =ᵐ[volume.restrict D] W →
          (bc = .dirichlet → EqOn v 0 (frontier D)) →
          ∃ c : Value m, (bc = .dirichlet → c = 0) ∧
            EqOn v (fun x => u x + c) (closure D)

/-- PROOF §1.2, used in §§4.1–4.2, 5, 6.1–6.3 and 8.1. Smooth bounded-domain
solvability with compatibility and volume-mean normalization in the Neumann case.
The constant depends on Ω, d, m, ellipticity and the full coefficient bound. -/
def BoundedSmoothSolve.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (ell M : ℝ), 2 ≤ d → 0 < ell → 0 ≤ M →
    ∃ C > 0, ∀ (A : Coeff d m) (bc : BoundaryCondition) (f g : Field d m),
      Elliptic ell A → SmoothCoeffNear (closure Ω.interior) A →
      ScaledCoeffBound 0 1 Ω.interior M A →
      SmoothNear (closure Ω.interior) f →
      (match bc with
        | .dirichlet => SmoothNear (closure Ω.interior) g
        | .conormal => SmoothNear (boundary Ω) g) →
      (bc = .conormal → (∫ x, f x ∂bulk Ω) + (∫ x, g x ∂surface Ω) = 0) →
      ∃ u : Field d m, SmoothNear (closure Ω.interior) u ∧
        EqOn (ellipticOp A u) f Ω.interior ∧
        HasBoundaryCondition bc (boundary Ω) Ω.normal A u g ∧
        (bc = .conormal → Integrable u (bulk Ω) ∧ (∫ x, u x ∂bulk Ω) = 0) ∧
        MemLp f 2 (bulk Ω) ∧ MemLp g 2 (surface Ω) ∧
        (bc = .dirichlet → MemLp (gradVec g) 2 (bulk Ω)) ∧
        LpBound 2 (bulk Ω) (gradVec u) (C * (normLp 2 (bulk Ω) f +
          match bc with
          | .dirichlet => normLp 2 (bulk Ω) (gradVec g)
          | .conormal => normLp 2 (surface Ω) g)) ∧
        ∀ v : Field d m, SmoothNear (closure Ω.interior) v →
          EqOn (ellipticOp A v) f Ω.interior →
          HasBoundaryCondition bc (boundary Ω) Ω.normal A v g →
          (bc = .conormal → (∫ x, v x ∂bulk Ω) = 0) →
          EqOn v u (closure Ω.interior)

end BoundaryLayers
