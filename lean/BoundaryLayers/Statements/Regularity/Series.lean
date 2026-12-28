/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Sphere

/-! A rapidly convergent sequence of functions on the sphere, where the function number `i` has conical points at the
rational directions of height at most `2 ^ (i + 1)`, converges to a smooth function plus a rapidly convergent sum of
cones. -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

/-- The sum over the rational directions. The functions take values in a family of spaces `V s` inside one space `W`,
and one decomposition serves for all `s`. The bounds `C` for the index `s` depend only on the bounds of the hypotheses
for this `s`. -/
def RegSeries.Stmt : Prop :=
  ∀ D b : ℕ, 1 ≤ D → 1 ≤ b → ∃ C : (ℕ → ℕ) → (ℕ → ℕ → ℕ) → (ℕ → ℝ) → ℕ → ℕ → ℝ,
    ∀ (S W : Type) (V : S → Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      [∀ s, NormedAddCommGroup (V s)] [∀ s, NormedSpace ℝ (V s)] [∀ s, CompleteSpace (V s)]
      (ι : ∀ s, V s →L[ℝ] W) (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1))
      (p : S → ℕ → ℕ) (q : S → ℕ → ℕ → ℕ) (δ : S → ℕ → ℝ) (F : ℕ → ∀ s, Point (D + 1) → V s)
      (G : ℕ → Point (D + 1) → W),
      IsFrame e → (∀ s, Function.Injective (ι s)) → (∀ i s x, ι s (F i s x) = G i x) →
      (∀ i s, PoleBound ((2 : ℝ) ^ (i + 1)) b (p s) (q s) e (F i s)) →
      (∀ s x, ‖x‖ = 1 → ‖F 0 s x‖ ≤ δ s 0) →
      (∀ s N i x, ‖x‖ = 1 → ‖F (i + 1) s x - F i s x‖ ≤ δ s N * (((2 : ℝ) ^ (i + 1)) ^ N)⁻¹) →
      ∃ (K₀ : Point (D + 1) → W) (B : (Fin (D + 1) → ℤ) → ℝ × Point D → W)
        (K₀' : ∀ s, Point (D + 1) → V s) (B' : ∀ s, (Fin (D + 1) → ℤ) → ℝ × Point D → V s),
        (∀ s x, ι s (K₀' s x) = K₀ x) ∧ (∀ s k z, ι s (B' s k z) = B k z) ∧
        ∀ s,
          ContDiffOn ℝ ∞ (K₀' s) (shell (D + 1)) ∧
          (∀ j, ∀ x ∈ shell (D + 1), ‖iteratedFDeriv ℝ j (K₀' s) x‖ ≤ C (p s) (q s) (δ s) j 0) ∧
          (∀ k, PrimitiveVector k → ∀ N, ConeProfile (fun j =>
              C (p s) (q s) (δ s) j N * (‖lattice k‖ ^ N)⁻¹) (B' s k)) ∧
          (∀ k, PrimitiveVector k → ∀ z ∈ polarDomain (Point D), 1 / 2 ≤ z.1 → B' s k z = 0) ∧
          ∀ x, ‖x‖ = 1 → ∃ L : V s, Tendsto (fun i => F i s x) atTop (𝓝 L) ∧
            HasSum (fun k : {k : Fin (D + 1) → ℤ // PrimitiveVector k} =>
              capCone (direction k.1) (e k.1) (B' s k.1) x) (L - K₀' s x)

/-- The first-order behavior of the limit at a rational direction is the limit of the first-order behaviors. -/
def RegSeriesSlope.Stmt : Prop :=
  ∀ (D b : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)) (p : ℕ → ℕ) (q : ℕ → ℕ → ℕ) (δ : ℕ → ℝ)
    (F : ℕ → Point (D + 1) → V) (L : Point (D + 1) → V), 1 ≤ D → 1 ≤ b → IsFrame e →
    (∀ i, PoleBound ((2 : ℝ) ^ (i + 1)) b p q e (F i)) →
    (∀ N i x, ‖x‖ = 1 → ‖F (i + 1) x - F i x‖ ≤ δ N * (((2 : ℝ) ^ (i + 1)) ^ N)⁻¹) →
    (∀ x, ‖x‖ = 1 → Tendsto (fun i => F i x) atTop (𝓝 (L x))) →
    ∀ k, PrimitiveVector k → ∀ θ : Point D, ‖θ‖ = 1 → ∃ (ℓ : ℕ → V) (ℓ' : V),
      (∀ i, ‖lattice k‖ ≤ 2 ^ (i + 1) →
        Tendsto (fun r : ℝ => r⁻¹ • (F i (capPoint (direction k) (e k) (r • θ)) - F i (direction k)))
          (𝓝[>] 0) (𝓝 (ℓ i))) ∧
      Tendsto ℓ atTop (𝓝 ℓ') ∧
      Tendsto (fun r : ℝ => r⁻¹ • (L (capPoint (direction k) (e k) (r • θ)) - L (direction k))) (𝓝[>] 0) (𝓝 ℓ')

end BoundaryLayers
