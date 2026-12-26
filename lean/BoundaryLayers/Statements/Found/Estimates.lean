/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Found.Problems

/-! Fixed-scale estimates used in the homogenization proof. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

/-- PROOF §§1.3 and 2.2. Local Caccioppoli with homogeneous Dirichlet or matched
natural conormal data. The constant uses d, m, ellipticity and the coefficient bound. -/
def PatchCaccioppoli.Stmt : Prop :=
  ∀ {d m : ℕ} (ell M : ℝ), 2 ≤ d → 0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ (Ω : Domain d) (D : Set (Point d)) (n : Point d → Point d),
      InDomainClass Ω D n →
    ∀ (bc : BoundaryCondition) (p : Point d) (r : ℝ) (A : Coeff d m)
      (f u : Field d m) (G : FluxField d m),
      0 < r → Elliptic ell A → SmoothCoeffNear (closure D ∩ Metric.ball p r) A →
      ScaledCoeffBound 0 r (D ∩ Metric.ball p r) M A →
      SmoothNear (closure (D ∩ Metric.ball p r)) u →
      SmoothNear (closure (D ∩ Metric.ball p r)) f →
      SmoothNear (closure (D ∩ Metric.ball p r)) G →
      EqOn (ellipticOp A u) (fun x => f x - fluxDiv G x) (D ∩ Metric.ball p r) →
      HasBoundaryCondition bc (frontier D ∩ Metric.ball p r) n A u
        (match bc with | .dirichlet => 0 | .conormal => normalFlux n G) →
      ∀ c : Value m, (bc = .dirichlet → c = 0) →
        let μ := volume.restrict (D ∩ Metric.ball p r)
        MemLp (fun x => u x - c) 2 μ ∧ MemLp f 2 μ ∧ MemLp G 2 μ ∧
        LpBound 2 (volume.restrict (D ∩ Metric.ball p (r / 2))) (gradVec u)
          (C * (r⁻¹ * normLp 2 μ (fun x => u x - c) + r * normLp 2 μ f + normLp 2 μ G))

/-- PROOF §1.3, used in §§2.2–2.3, 3.2–3.3, 4.1–4.2 and 6.3–6.4. The
fixed-scale `C^j` estimate uses Ω, d, m, j, ellipticity and the stated coefficient bound.
The data norms and all patch parameters follow the constants. -/
def LocalSmoothEstimate.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (j : ℕ), 2 ≤ d →
    ∀ ell M : ℝ, 0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ (D : Set (Point d)) (n : Point d → Point d), InDomainClass Ω D n →
    ∀ (bc : BoundaryCondition) (p : Point d) (r : ℝ) (A : Coeff d m) (f g u : Field d m)
      (F₀ G₀ : ℝ), p ∈ closure D → 0 < r →
      (r ≤ 2 ∨ D = univ ∨ ∃ ν a, ‖ν‖ = 1 ∧ D = halfSpace ν a) →
      Elliptic ell A → 0 ≤ F₀ → 0 ≤ G₀ →
      SmoothCoeffNear (closure D ∩ Metric.ball p r) A →
      ScaledCoeffBound (j + d + 5) r (closure D ∩ Metric.ball p r) M A →
      SmoothNear (closure (D ∩ Metric.ball p r)) u →
      SmoothPatch D p r f → SmoothPatch D p r g →
      ScaledDerivBound (j + d + 5) r (closure D ∩ Metric.ball p r) F₀ f →
      ScaledDerivBound (j + d + 5) r (closure D ∩ Metric.ball p r) G₀ g →
      EqOn (ellipticOp A u) f (D ∩ Metric.ball p r) →
      HasBoundaryCondition bc (frontier D ∩ Metric.ball p r) n A u g →
      let μ := volume.restrict (D ∩ Metric.ball p r)
      MemLp u 2 μ ∧
      ScaledDerivBound j r (closure D ∩ Metric.ball p (r / 2))
        (C * (r ^ (-(d : ℝ) / 2) * normLp 2 μ u + r ^ 2 * F₀ +
          match bc with | .dirichlet => G₀ | .conormal => r * G₀)) u

/-- PROOF §1.3, used in §§2.1, 4.2, 5.3 and 6.3. Local scaled H² with strong
volume source `f` and conormal `n·G`. The constant depends on Ω, d, m, ellipticity
and the rescaled coefficient bound. -/
def LocalSmoothH2.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (ell M : ℝ), 2 ≤ d → 0 < ell → 0 ≤ M →
    ∃ C > 0, ∀ (D : Set (Point d)) (n : Point d → Point d), InDomainClass Ω D n →
    ∀ (bc : BoundaryCondition) (p : Point d) (r : ℝ) (A : Coeff d m)
      (f u : Field d m) (G : FluxField d m), p ∈ closure D → 0 < r → r ≤ 2 →
      Elliptic ell A → SmoothCoeffNear (closure D ∩ Metric.ball p r) A →
      ScaledCoeffBound 1 r (closure D ∩ Metric.ball p r) M A →
      SmoothNear (closure (D ∩ Metric.ball p r)) u →
      SmoothNear (closure (D ∩ Metric.ball p r)) f →
      SmoothNear (closure (D ∩ Metric.ball p r)) G →
      EqOn (ellipticOp A u) f (D ∩ Metric.ball p r) →
      HasBoundaryCondition bc (frontier D ∩ Metric.ball p r) n A u
        (match bc with | .dirichlet => 0 | .conormal => normalFlux n G) →
      let μ := volume.restrict (D ∩ Metric.ball p r)
      MemLp f 2 μ ∧ MemLp G 2 μ ∧ MemLp (fun x => fderiv ℝ G x) 2 μ ∧
      MemLp (gradVec u) 2 μ ∧
      LpBound 2 (volume.restrict (D ∩ Metric.ball p (r / 2))) (hessian u)
        (C * (normLp 2 μ f + normLp 2 μ (fun x => fderiv ℝ G x) +
          r⁻¹ * (normLp 2 μ G + normLp 2 μ (gradVec u))))

/-- PROOF §1.3, used in §§2.1, 5 and 5.3. Global scaled H² with a finite gradient.
The constant depends on Ω, d, m, ellipticity and the rescaled coefficient bound. -/
def GlobalSmoothH2.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (ell M : ℝ), 2 ≤ d → 0 < ell → 0 ≤ M →
    ∃ C > 0, ∀ (D : Set (Point d)) (n : Point d → Point d), InDomainClass Ω D n →
    ∀ (bc : BoundaryCondition) (r : ℝ) (A : Coeff d m) (f u : Field d m)
      (G : FluxField d m), 0 < r → r ≤ 1 → Elliptic ell A →
      SmoothCoeffNear (closure D) A → ScaledCoeffBound 1 r (closure D) M A →
      SmoothNear (closure D) u → SmoothNear (closure D) f → SmoothNear (closure D) G →
      EqOn (ellipticOp A u) f D →
      HasBoundaryCondition bc (frontier D) n A u
        (match bc with | .dirichlet => 0 | .conormal => normalFlux n G) →
      let μ := volume.restrict D
      MemLp f 2 μ → MemLp G 2 μ → MemLp (fun x => fderiv ℝ G x) 2 μ →
      MemLp (gradVec u) 2 μ →
      LpBound 2 μ (hessian u) (C * (normLp 2 μ f +
        normLp 2 μ (fun x => fderiv ℝ G x) +
        r⁻¹ * (normLp 2 μ G + normLp 2 μ (gradVec u))))

end BoundaryLayers
