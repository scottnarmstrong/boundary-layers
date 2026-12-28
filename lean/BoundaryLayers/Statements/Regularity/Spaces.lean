/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Spaces
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! A smooth function plus a summable series of cones on `ℝ ^ D`: the function spaces to which it belongs, what one
kink excludes, and what is gained without kinks. In all bounds the constant depends only on the dimension, on the
radius `L` and on the exponents, and the bound is linear in the numbers `c j`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

noncomputable section

namespace BoundaryLayers

/-- A function which vanishes at `a` and for `|x - a| ≥ 1`, and whose derivatives of order `j` are bounded by
`N |x - a| ^ (i - j)`, belongs to `B^{i + D / p}_{p,∞}`. -/
def RegPowerBesov.Stmt : Prop :=
  ∀ (D i J : ℕ) (p : ℝ≥0∞), 1 ≤ D → 1 ≤ i → 1 ≤ p → i + D / p.toReal < J → ∃ C > 0, ∀ (V : Type)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (N : ℝ) (a : Point D) (F : Point D → V),
    F a = 0 → (∀ x, 1 ≤ ‖x - a‖ → F x = 0) → ContDiffOn ℝ ∞ F {a}ᶜ →
    (∀ j ≤ J, ∀ x, x ≠ a → ‖iteratedFDeriv ℝ j F x‖ ≤ N * ‖x - a‖ ^ ((i : ℤ) - j)) →
    BesovBound (i + D / p.toReal) p J (C * N) F

/-- Such a function belongs to `W^{k + θ, p}` for `k + θ < i + D / p`. -/
def RegPowerSobolev.Stmt : Prop :=
  ∀ (D i k : ℕ) (θ p : ℝ), 1 ≤ D → 1 ≤ i → 1 ≤ p → 0 ≤ θ → θ < 1 → k + θ < i + D / p → ∃ C > 0, ∀ (V : Type)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (N : ℝ) (a : Point D) (F : Point D → V),
    F a = 0 → (∀ x, 1 ≤ ‖x - a‖ → F x = 0) → ContDiffOn ℝ ∞ F {a}ᶜ →
    (∀ j ≤ ⌈k + θ⌉₊, ∀ x, x ≠ a → ‖iteratedFDeriv ℝ j F x‖ ≤ N * ‖x - a‖ ^ ((i : ℤ) - j)) →
    SobolevBound k θ p (C * N) F

/-- Series in `W^{k + θ, p}`. -/
def RegSobolevSum.Stmt : Prop :=
  ∀ (D k : ℕ) (θ p : ℝ) (ι V : Type) [Countable ι] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (N : ι → ℝ) (F : ι → Point D → V) (S : Point D → V), 1 ≤ p → 0 ≤ θ → θ < 1 →
    (∀ i, 0 ≤ N i ∧ SobolevBound k θ p (N i) (F i)) → Summable N → (∀ x, HasSum (fun i => F i x) (S x)) →
    SobolevBound k θ p (∑' i, N i) S

/-- The function is bounded and Lipschitz. It is differentiable at every point which is not a center, and at a center
if and only if the cone there is differentiable. -/
def RegSpaceLipschitz.Stmt : Prop :=
  ∀ (D : ℕ) (L : ℝ), 1 ≤ D → ∃ C > 0, ∀ (ι V : Type) [Countable ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V]
    (c : ℕ → ℝ) (a : ι → Point D) (b : ι → ℕ → ℝ) (F₀ : Point D → V) (B : ι → ℝ × Point D → V) (F : Point D → V),
    ConeSeries L c a b F₀ B F →
    (∀ x, ‖F x‖ ≤ C * c 0) ∧ (∀ x y, ‖F x - F y‖ ≤ C * (c 0 + c 1) * ‖x - y‖) ∧
    (∀ x, x ∉ range a → DifferentiableAt ℝ F x) ∧
    ∀ i, DifferentiableAt ℝ F (a i) ↔ DifferentiableAt ℝ (cone (a i) (B i)) (a i)

/-- The function belongs to `B^{1 + D / p}_{p,∞}` for `1 ≤ p ≤ ∞`. For `p = ∞` the number `D / p.toReal` is zero. -/
def RegSpaceBesov.Stmt : Prop :=
  ∀ (D J : ℕ) (L : ℝ) (p : ℝ≥0∞), 1 ≤ D → 1 ≤ p → 1 + D / p.toReal < J → ∃ C > 0, ∀ (ι V : Type) [Countable ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (c : ℕ → ℝ) (a : ι → Point D) (b : ι → ℕ → ℝ) (F₀ : Point D → V) (B : ι → ℝ × Point D → V) (F : Point D → V),
    ConeSeries L c a b F₀ B F →
    BesovBound (1 + D / p.toReal) p J (C * ∑ i ∈ Finset.range (J + 1), c i) F

/-- The function belongs to `W^{k + θ, p}` for `k + θ < 1 + D / p`. -/
def RegSpaceSobolev.Stmt : Prop :=
  ∀ (D k : ℕ) (L θ p : ℝ), 1 ≤ D → 1 ≤ p → 0 ≤ θ → θ < 1 → k + θ < 1 + D / p → ∃ C > 0, ∀ (ι V : Type)
    [Countable ι] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (c : ℕ → ℝ) (a : ι → Point D) (b : ι → ℕ → ℝ) (F₀ : Point D → V) (B : ι → ℝ × Point D → V) (F : Point D → V),
    ConeSeries L c a b F₀ B F →
    SobolevBound k θ p (C * ∑ i ∈ Finset.range (⌈k + θ⌉₊ + 1), c i) F

/-- For `2 ≤ j ≤ D` the weak derivative of order `j` belongs to weak `L^{D / (j - 1)}`. -/
def RegSpaceWeak.Stmt : Prop :=
  ∀ (D j : ℕ) (L : ℝ), 2 ≤ j → j ≤ D → ∃ C > 0, ∀ (ι V : Type) [Countable ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V]
    (c : ℕ → ℝ) (a : ι → Point D) (b : ι → ℕ → ℝ) (F₀ : Point D → V) (B : ι → ℝ × Point D → V) (F : Point D → V),
    ConeSeries L c a b F₀ B F →
    ∃ G : Point D → Point D [×j]→L[ℝ] V, WeakDeriv j F G ∧ ∀ t > 0, volume {x | t < ‖G x‖} ≤
      ENNReal.ofReal ((C * (∑ i ∈ Finset.range (j + 1), c i) / t) ^ ((D : ℝ) / (j - 1)))

/-- In dimension `D = 1` the derivative is the sum of a Lipschitz function and of an absolutely convergent series of
jumps at the centers. So it has bounded variation, and the second derivative is the sum of a bounded function and of
point masses. -/
def RegSpaceJumps.Stmt : Prop :=
  ∀ L : ℝ, ∃ C > 0, ∀ (ι V : Type) [Countable ι] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (c : ℕ → ℝ) (a : ι → Point 1) (b : ι → ℕ → ℝ) (F₀ : Point 1 → V) (B : ι → ℝ × Point 1 → V) (F : Point 1 → V),
    ConeSeries L c a b F₀ B F →
    ∃ (G : ℝ → V) (w : ι → V), (∀ s t, ‖G s - G t‖ ≤ C * (c 0 + c 1 + c 2) * |s - t|) ∧
      Summable (fun i => ‖w i‖) ∧ ∑' i, ‖w i‖ ≤ C * c 0 ∧
      ∀ s t : ℝ, F (t • basis 0) - F (s • basis 0) =
        ∫ τ in s..t, (G τ + ∑' i, if a i 0 < τ then w i else 0)

/-- One kink excludes every other space on the critical line: the differences of order `J` are not `o(|h| ^ β)` in
`L^p` for `β = 1 + D / p` and `1 ≤ p ≤ ∞`. Hence the function is not in `B^β_{p,q}` for `0 < q < ∞`, and not in
`W^{β,p}` for `p < ∞`. -/
def RegSpaceSharp.Stmt : Prop :=
  ∀ (D : ℕ) (ι V : Type) [Countable ι] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (L : ℝ)
    (c : ℕ → ℝ) (a : ι → Point D) (b : ι → ℕ → ℝ) (F₀ : Point D → V) (B : ι → ℝ × Point D → V) (F : Point D → V)
    (x₀ : Point D), 1 ≤ D → ConeSeries L c a b F₀ B F → ¬ DifferentiableAt ℝ F x₀ →
    (∀ (J : ℕ) (p : ℝ≥0∞), 1 ≤ p → 1 + D / p.toReal < J →
      ¬ Tendsto (fun h : Point D => eLpNorm ((fwdDiff h)^[J] F) p volume /
        ENNReal.ofReal (‖h‖ ^ (1 + D / p.toReal))) (𝓝[≠] 0) (𝓝 0) ∧
      ∀ q : ℝ, 0 < q → ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal t⁻¹ * (⨆ h ∈ Metric.closedBall (0 : Point D) t,
        eLpNorm ((fwdDiff h)^[J] F) p volume / ENNReal.ofReal (t ^ (1 + D / p.toReal))) ^ q = ⊤) ∧
    ∀ (k : ℕ) (θ p N : ℝ), 1 ≤ p → 0 ≤ θ → θ < 1 → k + θ = 1 + D / p → ¬ SobolevBound k θ p N F

/-- Without kinks the gradient is Lipschitz, and the function has one more derivative in all these spaces. -/
def RegSpaceNoKink.Stmt : Prop :=
  ∀ (D : ℕ) (L : ℝ), 1 ≤ D →
    (∃ C > 0, ∀ (ι V : Type) [Countable ι] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (c : ℕ → ℝ) (a : ι → Point D) (b : ι → ℕ → ℝ) (F₀ : Point D → V) (B : ι → ℝ × Point D → V) (F : Point D → V),
      ConeSeries L c a b F₀ B F → Differentiable ℝ F →
      ContDiff ℝ 1 F ∧ ∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ C * (c 0 + c 1 + c 2 + c 3) * ‖x - y‖) ∧

    (∀ (J : ℕ) (p : ℝ≥0∞), 1 ≤ p → 2 + D / p.toReal < J → ∃ C > 0, ∀
      (ι V : Type) [Countable ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
      [CompleteSpace V]
      (c : ℕ → ℝ) (a : ι → Point D) (b : ι → ℕ → ℝ) (F₀ : Point D → V) (B : ι → ℝ × Point D → V) (F : Point D → V),
      ConeSeries L c a b F₀ B F → Differentiable ℝ F →
      BesovBound (2 + D / p.toReal) p J (C * ∑ i ∈ Finset.range (J + 2), c i) F) ∧
    ∀ (k : ℕ) (θ p : ℝ), 1 ≤ p → 0 ≤ θ → θ < 1 → k + θ < 2 + D / p → ∃ C > 0, ∀ (ι V : Type) [Countable ι]
    [NormedAddCommGroup V]
      [NormedSpace ℝ V] [CompleteSpace V]
      (c : ℕ → ℝ) (a : ι → Point D) (b : ι → ℕ → ℝ) (F₀ : Point D → V) (B : ι → ℝ × Point D → V) (F : Point D → V),
      ConeSeries L c a b F₀ B F → Differentiable ℝ F →
      SobolevBound k θ p (C * ∑ i ∈ Finset.range (⌈k + θ⌉₊ + 2), c i) F

/-- For `D ≥ 2` the derivatives of order `D + 1` are integrable functions if there is no kink. If there is a kink then
they are not all measures: the pairing with test functions near the kink is not bounded by the sup norm. -/
def RegSpaceMeasure.Stmt : Prop :=
  ∀ (D : ℕ) (ι V : Type) [Countable ι] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (L : ℝ)
    (c : ℕ → ℝ) (a : ι → Point D) (b : ι → ℕ → ℝ) (F₀ : Point D → V) (B : ι → ℝ × Point D → V) (F : Point D → V),
    2 ≤ D → ConeSeries L c a b F₀ B F →
    (Differentiable ℝ F → ∃ G, WeakDeriv (D + 1) F G ∧ Integrable G volume) ∧
    ∀ x₀, ¬ DifferentiableAt ℝ F x₀ → ∀ r > 0, ∀ N : ℝ, ∃ (φ : Point D → ℝ) (v : Fin (D + 1) → Point D),
      ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ Metric.ball x₀ r ∧ (∀ x, |φ x| ≤ 1) ∧ (∀ i, ‖v i‖ ≤ 1) ∧
      N < ‖∫ x, iteratedFDeriv ℝ (D + 1) φ x v • F x‖

end BoundaryLayers
