/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Found.Regularity

/-! Tangential difference quotients and recovery of normal derivatives. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

/-- PROOF §1.3, used to admit weak energy tests in the flat difference-quotient
argument. The functions are already supported away from the spherical boundary. -/
def FlatWeakTestDensity.Stmt : Prop :=
  ∀ {q m : ℕ} (flat : Bool) (bc : BoundaryCondition) (R r : ℝ),
    0 < r → r < R → ∀ (u : Field (q + 1) m) (W : FluxField (q + 1) m),
      let D := flatRegion q flat
      let K := D ∩ Metric.ball 0 R
      let μ := volume.restrict K
      HasWeakGradientOn K u W →
      (bc = .dirichlet → HasWeakGradientOn (Metric.ball 0 R)
        (D.indicator u) (D.indicator W)) →
      u =ᵐ[volume.restrict (K \ Metric.closedBall 0 r)] 0 →
      W =ᵐ[volume.restrict (K \ Metric.closedBall 0 r)] 0 →
      ∃ v : ℕ → Field (q + 1) m,
        (∀ j, EnergyTest bc D (v j) ∧ tsupport (v j) ⊆ Metric.ball 0 R ∧
          MemLp (v j) 2 μ ∧ MemLp (gradVec (v j)) 2 μ) ∧
        Tendsto (fun j => normLp 2 μ (v j - u) + normLp 2 μ (gradVec (v j) - W)) atTop (𝓝 0)

/-- PROOF §1.3, used by the fixed-scale H² and weak smoothing steps. Tangential
difference quotients control the weak gradient of a tangential first derivative.
Constants use the dimensions, coefficient bounds, ellipticity and patch separation. -/
def FlatTangentialDerivative.Stmt : Prop :=
  ∀ {q m : ℕ} (flat : Bool) (R r ell M : ℝ),
    0 < r → r < R → 0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ (bc : BoundaryCondition) (A : Coeff (q + 1) m) (f u : Field (q + 1) m)
      (G W : FluxField (q + 1) m) (DG : Fin (q + 1) → FluxField (q + 1) m),
      let D := flatRegion q flat
      let K := D ∩ Metric.ball 0 R
      let K' := D ∩ Metric.ball 0 r
      let μ := volume.restrict K
      Elliptic ell A → SmoothCoeffNear (closure D ∩ Metric.ball 0 R) A →
      ScaledCoeffBound 1 1 K M A →
      MemLp f 2 μ → MemLp G 2 μ →
      (∀ i, HasWeakGradientOn K (fluxRow G i) (DG i)) →
      PatchWeakEquation bc D 0 R A f G u W →
      ∀ a, FlatShift q flat a → ∃ V : FluxField (q + 1) m,
        HasWeakGradientOn K' (fluxRow W a) V ∧
        (bc = .dirichlet → HasWeakGradientOn (Metric.ball 0 r)
          (D.indicator (fluxRow W a)) (D.indicator V)) ∧
        normLp 2 (volume.restrict K') V ≤ C *
          (normLp 2 μ f + normLp 2 μ G + normLp 2 μ W + ∑ i, normLp 2 μ (DG i))

/-- PROOF §1.3, used by the fixed-scale H² estimate. Recover the remaining second
normal derivative by inverting the coercive normal block in the weak equation. The
constant uses the dimensions, ellipticity and the full first-order coefficient bound. -/
def FlatNormalRecovery.Stmt : Prop :=
  ∀ {q m : ℕ} (R ell M : ℝ), 0 < R → 0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ (bc : BoundaryCondition) (A : Coeff (q + 1) m) (f u : Field (q + 1) m)
      (G W : FluxField (q + 1) m) (DG V : Fin (q + 1) → FluxField (q + 1) m),
      let D := flatRegion q false
      let K := D ∩ Metric.ball 0 R
      let μ := volume.restrict K
      Elliptic ell A → SmoothCoeffNear (closure D ∩ Metric.ball 0 R) A →
      ScaledCoeffBound 1 1 K M A →
      MemLp f 2 μ → (∀ i, HasWeakGradientOn K (fluxRow G i) (DG i)) →
      PatchWeakEquation bc D 0 R A f G u W →
      (∀ i, i ≠ Fin.last q → HasWeakGradientOn K (fluxRow W i) (V i)) →
      ∃ Z : FluxField (q + 1) m,
        HasWeakGradientOn K (fluxRow W (Fin.last q)) Z ∧
        normLp 2 μ Z ≤ C * (normLp 2 μ f + normLp 2 μ W +
          ∑ i, normLp 2 μ (DG i) + ∑ i ∈ Finset.univ.erase (Fin.last q), normLp 2 μ (V i))

/-- PROOF §1.3, used in the higher-order induction. The tangentially differentiated
equation has the same boundary convention and the coefficient commutator in its flux. -/
def FlatTangentialEquation.Stmt : Prop :=
  ∀ {q m : ℕ} (flat : Bool) (R : ℝ) (bc : BoundaryCondition) (A : Coeff (q + 1) m)
    (f u : Field (q + 1) m) (G W Df V : FluxField (q + 1) m)
    (DG : Fin (q + 1) → FluxField (q + 1) m) (a : Fin (q + 1)),
    let D := flatRegion q flat
    let K := D ∩ Metric.ball 0 R
    0 < R → FlatShift q flat a → SmoothCoeffNear (closure D ∩ Metric.ball 0 R) A →
    ∀ M : ℝ, ScaledCoeffBound 1 1 K M A →
    PatchWeakEquation bc D 0 R A f G u W →
    HasWeakGradientOn K f Df → (∀ i, HasWeakGradientOn K (fluxRow G i) (DG i)) →
    HasWeakGradientOn K (fluxRow W a) V →
    (bc = .dirichlet → HasWeakGradientOn (Metric.ball 0 R)
      (D.indicator (fluxRow W a)) (D.indicator V)) →
    PatchWeakEquation bc D 0 R A (fluxRow Df a)
      (fluxPartial DG a - actOnGradient (coeffPartial A a) W) (fluxRow W a) V

/-- PROOF §1.3, used in the smooth representative and local C^j estimates.
Higher weak jets on nested flat patches. Constants use the dimensions, derivative order,
ellipticity and the indicated coefficient bound. -/
def FlatHigherJet.Stmt : Prop :=
  ∀ {q m : ℕ} (flat : Bool) (k : ℕ) (ell M : ℝ),
    0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ (bc : BoundaryCondition) (A : Coeff (q + 1) m)
      (f u : Field (q + 1) m) (G W : FluxField (q + 1) m)
      (Jf : List (Fin (q + 1)) → Field (q + 1) m)
      (JG : Fin (q + 1) → List (Fin (q + 1)) → Field (q + 1) m) (N : ℝ),
      let D := flatRegion q flat
      let K := D ∩ Metric.ball 0 2
      let U := D ∩ Metric.ball 0 1
      let μ := volume.restrict K
      0 ≤ N → Elliptic ell A → SmoothCoeffNear (closure D ∩ Metric.ball 0 2) A →
      ScaledCoeffBound (k + 1) 1 K M A →
      HasWeakJet k K f Jf → (∀ i, HasWeakJet k K (fluxRow G i) (JG i)) →
      (∀ w : List (Fin (q + 1)), w.length ≤ k →
        normLp 2 μ (Jf w) + ∑ i, normLp 2 μ (JG i w) ≤ N) →
      PatchWeakEquation bc D 0 2 A f G u W →
      ∃ J : List (Fin (q + 1)) → Field (q + 1) m, HasWeakJet k U u J ∧
        ∀ w : List (Fin (q + 1)), w.length ≤ k →
          normLp 2 (volume.restrict U) (J w) ≤ C * (normLp 2 μ u + N)

end BoundaryLayers
