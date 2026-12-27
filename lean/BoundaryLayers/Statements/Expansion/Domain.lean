/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.Estimates
public import BoundaryLayers.Defs.Found.Regularity

/-! Elliptic problems in a smooth bounded domain without convexity, and the bound for the homogenized problem.
Expansion paper, (I) and Section 5. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

/-- Classical solvability of the Dirichlet problem. Expansion paper, (I). -/
def Expansion.DomainSolve.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (ell : ℝ) (B : Coeff d m), 2 ≤ d → Elliptic ell B →
    SmoothCoeffNear (closure Ω.interior) B →
  ∀ F h : Field d m, SmoothNear (closure Ω.interior) F → SmoothNear (closure Ω.interior) h →
    ∃ u : Field d m, SmoothNear (closure Ω.interior) u ∧ EqOn (ellipticOp B u) F Ω.interior ∧
      EqOn u h Ω.boundary ∧ ∀ v : Field d m, SmoothNear (closure Ω.interior) v →
        EqOn (ellipticOp B v) F Ω.interior → EqOn v h Ω.boundary → EqOn v u (closure Ω.interior)

/-- Poincaré's inequality in balls around boundary points, for functions which vanish on the boundary. Large radii
give the inequality in the whole domain. Expansion paper, (4.4). -/
def Expansion.DomainPoincare.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : SmoothDomain d), 2 ≤ d → ∃ C > 0, ∀ {m : ℕ}, ∀ p ∈ Ω.boundary, ∀ s : ℝ, 0 < s →
    ∀ v : Field d m, SmoothNear (closure (Ω.interior ∩ Metric.ball p s)) v →
      EqOn v 0 (Ω.boundary ∩ Metric.ball p s) →
      LpBound 2 (volume.restrict (Ω.interior ∩ Metric.ball p s)) v
        (C * s * normLp 2 (volume.restrict (Ω.interior ∩ Metric.ball p s)) (gradVec v))

/-- Local estimates for all derivatives up to the boundary, in balls of radius at most one. Expansion paper,
(4.3). -/
def Expansion.DomainLocal.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (r : ℕ), 2 ≤ d → ∃ k : ℕ, ∀ ell M : ℝ, 0 < ell → 0 ≤ M → ∃ C > 0,
  ∀ (B : Coeff d m) (p : Point d) (s : ℝ) (F h u : Field d m) (F₀ h₀ : ℝ),
    p ∈ closure Ω.interior → 0 < s → s ≤ 1 → Elliptic ell B →
    SmoothCoeffNear (closure Ω.interior ∩ Metric.ball p s) B →
    ScaledCoeffBound k s (closure Ω.interior ∩ Metric.ball p s) M B →
    SmoothNear (closure (Ω.interior ∩ Metric.ball p s)) u →
    SmoothNear (closure Ω.interior ∩ Metric.ball p s) F → SmoothNear (closure Ω.interior ∩ Metric.ball p s) h →
    ScaledDerivBound k s (closure Ω.interior ∩ Metric.ball p s) F₀ F →
    ScaledDerivBound k s (closure Ω.interior ∩ Metric.ball p s) h₀ h →
    0 ≤ F₀ → 0 ≤ h₀ →
    EqOn (ellipticOp B u) F (Ω.interior ∩ Metric.ball p s) → EqOn u h (Ω.boundary ∩ Metric.ball p s) →
    ScaledDerivBound r s (closure Ω.interior ∩ Metric.ball p (s / 2))
      (C * (s ^ (-(d : ℝ) / 2) * normLp 2 (volume.restrict (Ω.interior ∩ Metric.ball p s)) u +
        s ^ 2 * F₀ + h₀)) u

/-- Volume of thin boundary strips in balls. It replaces the bound for the surface measure of the boundary in balls:
integrals over the boundary are obtained as limits of integrals over strips. Expansion paper, Section 5. -/
def Expansion.StripVolume.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : SmoothDomain d), 2 ≤ d → ∃ C > 0, ∀ (x : Point d) (r s : ℝ), 0 < r → 0 < s →
    volume {y ∈ Ω.interior ∩ Metric.ball x r | Ω.dist y < s} ≤ ENNReal.ofReal (C * s * r ^ (d - 1))

/-- The solution for a load near one point, away from this point. Expansion paper, Lemma 5.1. The estimate holds for
the tensor and for its adjoint, since both satisfy the hypotheses. -/
def Expansion.AdjointBound.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d), 2 ≤ d → ∀ ell M : ℝ, 0 < ell → 0 ≤ M → ∃ C > 0,
  ∀ B : Tensor d m, Elliptic ell (fun _ => B) → (∀ i j α β, |B i j α β| ≤ M) →
  ∀ x ∈ Ω.interior, ∀ h₀ φ : Field d m, ContDiff ℝ ∞ h₀ →
    tsupport h₀ ⊆ Metric.ball x (Ω.dist x / 4) → normLp 2 volume h₀ ≤ 1 →
    SmoothNear (closure Ω.interior) φ → EqOn (ellipticOp (fun _ => B) φ) h₀ Ω.interior →
    EqOn φ 0 Ω.boundary →
    LpBound 2 (volume.restrict Ω.interior) (gradVec φ) (C * Ω.dist x) ∧
    ∀ y ∈ closure Ω.interior, Ω.dist x / 2 ≤ Dist.dist x y →
      ‖gradVec φ y‖ ≤ C * Ω.dist x ^ (1 + (d : ℝ) / 2) * Dist.dist x y ^ (-(d : ℝ)) ∧
      ‖φ y‖ ≤ C * Ω.dist x ^ (1 + (d : ℝ) / 2) * Dist.dist x y ^ (-(d : ℝ)) * Ω.dist y

/-- The supremum of the solution for a source which is large near the boundary, uniformly in the length `τ`.
Expansion paper, Proposition 5.2. -/
def Expansion.BulkSup.Stmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∃ k : ℕ, ∀ {m : ℕ} (Ω : SmoothDomain d) (ell M : ℝ), 0 < ell → 0 ≤ M → ∃ C > 0,
  ∀ B : Tensor d m, Elliptic ell (fun _ => B) → (∀ i j α β, |B i j α β| ≤ M) →
  ∀ (τ Θ : ℝ) (F v : Field d m), τ ∈ Ioc (0 : ℝ) 1 → 0 ≤ Θ →
    SmoothNear (closure Ω.interior) F → SmoothNear (closure Ω.interior) v →
    EqOn (ellipticOp (fun _ => B) v) F Ω.interior → (∀ p ∈ Ω.boundary, ‖v p‖ ≤ Θ) →
    (∀ i ≤ k, ∀ x ∈ Ω.interior, ‖iteratedFDeriv ℝ i F x‖ ≤ Θ * (τ / (τ + Ω.dist x) ^ (3 + i))) →
    ∀ x ∈ closure Ω.interior, ‖v x‖ ≤ C * Θ

/-- The energy inequality for zero boundary values, and the estimates which follow from it, with constants which depend
on the coefficients only through the ellipticity. Expansion paper, (I) and Section 8.3. -/
def Expansion.DomainEnergy.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : SmoothDomain d), 2 ≤ d → ∃ C > 0, ∀ {m : ℕ} (ell : ℝ) (B : Coeff d m) (e : Field d m),
    Elliptic ell B → SmoothCoeffNear (closure Ω.interior) B → SmoothNear (closure Ω.interior) e →
    EqOn e 0 Ω.boundary →
    let μ := volume.restrict Ω.interior
    MemLp (ellipticOp B e) 2 μ ∧
    LpBound 2 μ e (C * ell⁻¹ * normLp 2 μ (ellipticOp B e)) ∧
    LpBound 2 μ (gradVec e) (C * ell⁻¹ * normLp 2 μ (ellipticOp B e)) ∧
    ell * ∫ x, ‖gradVec e x‖ ^ 2 ∂μ ≤ |∫ x, inner ℝ (ellipticOp B e x) (e x) ∂μ|

end BoundaryLayers
