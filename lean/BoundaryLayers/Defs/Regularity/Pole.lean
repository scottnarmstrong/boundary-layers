/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Layer

/-! Families of finite layers near a rational direction. The parameter is `x = (ρ, θ)`: the distance `ρ` from the
rational direction, continued to small negative values, and the direction `θ` of approach. The tangential frequencies of
the slow modes vanish to first order at `ρ = 0`. -/

@[expose] public section

open Set

noncomputable section

namespace BoundaryLayers

variable {σ E V F U W G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- The space of potentials is the orthogonal sum of the slow modes, one copy of `V` for each index, and of the fast
modes. -/
structure PoleSplit [Fintype σ] (slow : σ → V →L[ℂ] U) (fast : F →L[ℂ] U) : Prop where
  slow_norm : ∀ j v, ‖slow j v‖ = ‖v‖
  fast_norm : ∀ f, ‖fast f‖ = ‖f‖
  slow_slow : ∀ j k v w, j ≠ k → inner ℂ (slow j v) (slow k w) = 0
  slow_fast : ∀ j v f, inner ℂ (slow j v) (fast f) = 0
  total : ∀ u, (∑ j, slow j (ContinuousLinearMap.adjoint (slow j) u)) +
    fast (ContinuousLinearMap.adjoint fast u) = u

/-- A family of layers for `|ρ| < K ^ (-e 0)` and `θ` in the open set `Θ`. The slow mode `j` has the frequency `a j` in
the depth and the tangential part `ρ τ_j`. The frequencies `a j` are separated at `ρ = 0`, and the layer at `ρ = 0` does
not depend on `θ`. -/
structure PoleFamily [Fintype σ] (K : ℝ) (e : ℕ → ℕ) (Θ : Set E) (slow : σ → V →L[ℂ] U) (fast : F →L[ℂ] U)
    (o : ℝ × E → LayerOps U W G) (a : σ → ℝ × E → ℝ) (τ : σ → ℝ × E → V →L[ℂ] G) : Prop where
  split : PoleSplit slow fast
  card_le : (Fintype.card σ : ℝ) ≤ K
  isOpen : IsOpen Θ
  layer : ∀ x ∈ Ioo (-(K ^ e 0)⁻¹) (K ^ e 0)⁻¹ ×ˢ Θ, (o x).IsLayer K
  normal_bound : PowerBound (Ioo (-(K ^ e 0)⁻¹) (K ^ e 0)⁻¹ ×ˢ Θ) K e (fun x => (o x).normal)
  tangent_bound : PowerBound (Ioo (-(K ^ e 0)⁻¹) (K ^ e 0)⁻¹ ×ˢ Θ) K e (fun x => (o x).tangent)
  phase_bound : PowerBound (Ioo (-(K ^ e 0)⁻¹) (K ^ e 0)⁻¹ ×ˢ Θ) K e (fun x => (o x).phase)
  embed_bound : PowerBound (Ioo (-(K ^ e 0)⁻¹) (K ^ e 0)⁻¹ ×ˢ Θ) K e (fun x => (o x).embed)
  coeff_bound : PowerBound (Ioo (-(K ^ e 0)⁻¹) (K ^ e 0)⁻¹ ×ˢ Θ) K e (fun x => (o x).coeff)
  a_bound : ∀ j, PowerBound (Ioo (-(K ^ e 0)⁻¹) (K ^ e 0)⁻¹ ×ˢ Θ) K e (a j)
  τ_bound : ∀ j, PowerBound (Ioo (-(K ^ e 0)⁻¹) (K ^ e 0)⁻¹ ×ˢ Θ) K e (τ j)
  phase_slow : ∀ x ∈ Ioo (-(K ^ e 0)⁻¹) (K ^ e 0)⁻¹ ×ˢ Θ, ∀ j v,
    (o x).phase (slow j v) = (Complex.I * (a j x : ℂ)) • slow j v
  phase_fast : ∀ x ∈ Ioo (-(K ^ e 0)⁻¹) (K ^ e 0)⁻¹ ×ˢ Θ, ∀ j v f, inner ℂ (slow j v) ((o x).phase (fast f)) = 0
  tangent_slow : ∀ x ∈ Ioo (-(K ^ e 0)⁻¹) (K ^ e 0)⁻¹ ×ˢ Θ, ∀ j v, (o x).tangent (slow j v) = (x.1 : ℂ) • τ j x v
  τ_lower : ∀ x ∈ Ioo (-(K ^ e 0)⁻¹) (K ^ e 0)⁻¹ ×ˢ Θ, ∀ j v, K⁻¹ * ‖v‖ ≤ ‖τ j x v‖
  fast_lower : ∀ x ∈ Ioo (-(K ^ e 0)⁻¹) (K ^ e 0)⁻¹ ×ˢ Θ, ∀ f, K⁻¹ * ‖f‖ ≤ ‖(o x).tangent (fast f)‖
  τ_τ : ∀ x ∈ Ioo (-(K ^ e 0)⁻¹) (K ^ e 0)⁻¹ ×ˢ Θ, ∀ j k v w, j ≠ k → inner ℂ (τ j x v) (τ k x w) = 0
  τ_fast : ∀ x ∈ Ioo (-(K ^ e 0)⁻¹) (K ^ e 0)⁻¹ ×ˢ Θ, ∀ j v f, inner ℂ (τ j x v) ((o x).tangent (fast f)) = 0
  separated : ∀ θ ∈ Θ, ∀ j k, j ≠ k → K⁻¹ ≤ |a j (0, θ) - a k (0, θ)|
  rigid : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, o (0, θ) = o (0, θ')

/-- Every solution of `u' = g u` tends to zero. -/
def Decays (g : V →L[ℂ] V) : Prop :=
  ∀ v, Filter.Tendsto (fun t : ℝ => NormedSpace.exp ((t : ℂ) • g) v) Filter.atTop (nhds 0)

end BoundaryLayers
