/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Found.Shared

/-! Coordinates and weak estimates shared by the fixed-scale proofs. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

/-- PROOF §1.3, used by normal-and-higher. Caccioppoli for weak solutions on nested
flat caps. The Dirichlet zero extension is included in the weak equation.
The constant uses the dimensions, ellipticity and the full entry bound. -/
def FlatWeakCaccioppoli.Stmt : Prop :=
  ∀ {q m : ℕ} (ell M : ℝ), 0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ (flat : Bool) (bc : BoundaryCondition) (R s : ℝ) (A : Coeff (q + 1) m)
      (f u : Field (q + 1) m) (G W : FluxField (q + 1) m),
      let D := flatRegion q flat
      let μ := volume.restrict (D ∩ Metric.ball 0 R)
      0 < s → s < R → Elliptic ell A → SmoothCoeffNear (closure D ∩ Metric.ball 0 R) A →
      ScaledCoeffBound 0 1 (D ∩ Metric.ball 0 R) M A →
      MemLp f 2 μ → MemLp G 2 μ → PatchWeakEquation bc D 0 R A f G u W →
      PatchWeakEquation bc D 0 s A f G u W ∧
        normLp 2 (volume.restrict (D ∩ Metric.ball 0 s)) W ≤
          C * ((R - s)⁻¹ * normLp 2 μ u + (R - s) * normLp 2 μ f + normLp 2 μ G)

/-- PROOF §1.1. Signed depth and footpoint for strip-extension, surface-green,
rate-limit-duality and lip-scalar-dual. Width and reflection bounds depend on Ω and d.
Positive depth points into D. The reflection bound applies to its inverse by involution. -/
def SignedCollarCoordinates.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d →
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
    ∀ (D : Set (Point d)) (n : Point d → Point d), InDomainClass Ω D n →
      let S := signedCollar D ρ
      ∃ (t : Point d → ℝ) (π : Point d → Point d),
        IsOpen S ∧ ContDiffOn ℝ ∞ t S ∧ ContDiffOn ℝ ∞ π S ∧
        (∀ y ∈ frontier D, ∀ s ∈ Ioo (-ρ) ρ,
          collarPoint n y s ∈ S ∧ π (collarPoint n y s) = y ∧ t (collarPoint n y s) = s) ∧
        (∀ x ∈ S, π x ∈ frontier D ∧ |t x| < ρ ∧ x = collarPoint n (π x) (t x) ∧
          (x ∈ D ↔ 0 < t x) ∧ (x ∈ D → t x = Metric.infDist x (frontier D)) ∧
          ‖fderiv ℝ t x‖ = 1 ∧ ∀ v, fderiv ℝ t x v = -inner ℝ (n (π x)) v) ∧
        let F := fun x => (2 : ℝ) • π x - x
        MapsTo F S S ∧ (∀ x ∈ S, F (F x) = x) ∧
          ∀ x ∈ S, ‖fderiv ℝ F x‖ ≤ C ∧
            C⁻¹ ≤ |(fderiv ℝ F x).det| ∧ |(fderiv ℝ F x).det| ≤ C

/-- PROOF §1.3. Put the weak equation on a flat cap for smooth-representatives,
local-pointwise and scaled-hessian. Chart size and derivative bounds use Ω and d.
The order-dependent bounds are fixed before the patch, coefficient and data. -/
def GraphPatchTransport.Stmt : Prop :=
  ∀ {q : ℕ} (Ω : Domain (q + 1)), 2 ≤ q + 1 →
    ∃ (c : ℝ) (K : ℕ → ℝ), 0 < c ∧ c ≤ 1 ∧ (∀ k, 1 ≤ K k) ∧
    ∀ (D : Set (Point (q + 1))) (n : Point (q + 1) → Point (q + 1)),
      InDomainClass Ω D n → ∀ (flat : Bool) (b : Point (q + 1)) (r : ℝ),
      0 < r → (r ≤ 2 ∨ D = univ ∨ ∃ ν a, ‖ν‖ = 1 ∧ D = halfSpace ν a) →
      (if flat then Metric.ball b r ⊆ D else b ∈ frontier D) →
      let H := flatRegion q flat
      let B := Metric.ball (0 : Point (q + 1)) 2
      let a := c * r
      ∃ Φ Ψ : Point (q + 1) → Point (q + 1),
        ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Ψ ∧ Function.LeftInverse Ψ Φ ∧
        Function.RightInverse Ψ Φ ∧ Φ 0 = b ∧
        Φ '' B ⊆ Metric.ball b r ∧ Metric.ball b (c * a) ⊆ Φ '' Metric.ball 0 (1 / 4) ∧
        (∀ z ∈ B, (Φ z ∈ D ↔ z ∈ H) ∧ (Φ z ∈ closure D ↔ z ∈ closure H)) ∧
        (∀ S : Set (Point (q + 1)), MeasurableSet S →
          Measure.map Φ (volume.restrict S) =
            ENNReal.ofReal (a⁻¹ ^ (q + 1)) • volume.restrict (Φ '' S)) ∧
        (∀ j : ℕ, 0 < j → ∀ z ∈ B,
          ‖iteratedFDeriv ℝ j Φ z‖ ≤ K j * a ∧
            a ^ j * ‖iteratedFDeriv ℝ j Ψ (Φ z)‖ ≤ K j) ∧
        ∀ {m : ℕ} (k : ℕ) (ell M : ℝ) (A : Coeff (q + 1) m),
          let S := closure D ∩ Metric.ball b r
          let S' := closure H ∩ B
          let A' := patchPullCoeff a Φ Ψ A
          Elliptic ell A → SmoothCoeffNear S A → ScaledCoeffBound k r S M A →
          Elliptic (ell / K 1) A' ∧ SmoothCoeffNear S' A' ∧
          ScaledCoeffBound k 1 S' (K (k + 1) * M) A' ∧
          ∀ (bc : BoundaryCondition) (f u : Field (q + 1) m) (G W : FluxField (q + 1) m),
            PatchWeakEquation bc D b r A f G u W →
            PatchWeakEquation bc H 0 2 A' (fun z => a ^ 2 • f (Φ z))
              (patchPullFlux a Φ Ψ G) (u ∘ Φ) (patchPullGradient Φ W)

end BoundaryLayers
