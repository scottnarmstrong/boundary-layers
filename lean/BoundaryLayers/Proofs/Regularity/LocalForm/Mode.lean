/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.LocalForm.Term

/-! Uniform localization of the individual terms of the local form. -/

open Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.LocalForm

variable {D d : ℕ} {I J : Type} [Fintype I] [Fintype J]
variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Geometric data for a supported, smooth kernel evaluation. -/
public structure ModeGeometry (V₀ : Set E) (U S : Set (Point D)) (T : Set Z)
    (A B C : ℕ → ℝ) where
  valid : Set E
  closedSupport : Set E
  x : E → Point D
  w : E → ℝ
  q : E → Z
  openValid : IsOpen valid
  closedSupp : IsClosed closedSupport
  suppValid : V₀ ∩ closedSupport ⊆ valid
  xSmooth : ContDiffOn ℝ ∞ x valid
  wSmooth : ContDiffOn ℝ ∞ w valid
  qSmooth : ContDiffOn ℝ ∞ q valid
  xValid : MapsTo x valid U
  xSupp : MapsTo x (V₀ ∩ closedSupport) S
  qValid : MapsTo q valid T
  wZero : ∀ p ∈ V₀ ∩ valid, p ∉ closedSupport → w p = 0
  wBound : ∀ j i, i ≤ j → ∀ p ∈ V₀ ∩ closedSupport, ‖iteratedFDeriv ℝ i w p‖ ≤ A j
  qBound : ∀ j i, 1 ≤ i → i ≤ j → ∀ p ∈ V₀ ∩ closedSupport, ‖iteratedFDeriv ℝ i q p‖ ≤ B j ^ i
  xBound : ∀ j i, 1 ≤ i → i ≤ j → ∀ p ∈ V₀ ∩ closedSupport, ‖iteratedFDeriv ℝ i x p‖ ≤ C j ^ i

/-- The geometric factor in the derivative bounds for a localized mode. -/
@[expose] public def modeCost (A B C : ℕ → ℝ) (j : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * j) * A j * (j.factorial : ℝ) ^ 2 * B j ^ j * C j ^ j

/-- A supported weighted kernel evaluation has a smooth zero extension on its output domain. -/
public theorem ModeGeometry.localize {V₀ : Set E} {U S : Set (Point D)} {T : Set Z}
    (hV₀ : IsOpen V₀) (hU : IsOpen U) (hT : IsOpen T) (hS : IsCompact S) (hSU : S ⊆ U)
    {A B C : ℕ → ℝ} (hA : ∀ j, 0 ≤ A j) (hB : ∀ j, 1 ≤ B j) (hC : ∀ j, 1 ≤ C j)
    (G : ModeGeometry V₀ U S T A B C)
    {ψ : Point D → Point d} {g : BoundaryInput d J} (hψ : ContDiffOn ℝ ∞ ψ U) (hg : SmoothDatum g)
    {f : Z × Point d → Vec (I × J)} (hf : ContDiffOn ℝ ∞ f (T ×ˢ univ))
    {m : ℕ → ℝ} (hm : ∀ j, 0 ≤ m j)
    (hfB : ∀ j i, i ≤ j → ∀ p ∈ T ×ˢ univ, ‖iteratedFDeriv ℝ i f p‖ ≤ m j)
    (hnorm : ∀ j, 0 ≤ chartNorm ψ S g j) :
    ∃ F : E → Vec I, ContDiffOn ℝ ∞ F V₀ ∧
      (∀ j p, p ∈ V₀ → ‖iteratedFDeriv ℝ j F p‖ ≤ modeCost A B C j * m j * chartNorm ψ S g j) ∧
      (∀ p ∈ G.valid, F p =
        ∫ t, matrixContract (G.w p • f (G.q p, t)) (g (ψ (G.x p), t)) ∂torus d) ∧
      ∀ p ∈ V₀, p ∉ G.closedSupport → F p = 0 := by
  classical
  let f' : E → Vec I := fun p =>
    ∫ t, matrixContract (G.w p • f (G.q p, t)) (g (ψ (G.x p), t)) ∂torus d
  have hf' := weighted_term hU G.openValid hT hS hSU hψ hg G.xSmooth G.wSmooth G.qSmooth hf G.xValid G.qValid
  have hzero (p : E) (hp : p ∈ V₀ ∩ G.valid) (hn : p ∉ G.closedSupport) : f' p = 0 := by
    simp [f', G.wZero p hp hn]
  have hb j p (hp : p ∈ V₀ ∩ G.closedSupport) :
      ‖iteratedFDeriv ℝ j f' p‖ ≤ modeCost A B C j * m j * chartNorm ψ S g j := by
    have he := hf'.2 j p (G.suppValid hp) (G.xSupp hp)
      (A j) (B j) (C j) (m j) (hA j) (hB j) (hC j) (hm j)
      (fun i hi => G.wBound j i hi p hp) (fun i hi hij => G.qBound j i hi hij p hp)
      (fun i hi hij => G.xBound j i hi hij p hp) (hfB j)
    refine he.trans ?_
    dsimp [modeCost]
    rw [two_mul, pow_add]
    ring_nf
    exact le_rfl
  obtain ⟨hF, hFb, hFzero⟩ := localized_extension hV₀ G.openValid G.closedSupp G.suppValid
    (hf'.1.mono inter_subset_right) hzero
    (c := fun j => modeCost A B C j * m j * chartNorm ψ S g j) (fun j => by
      have := hA j
      have := hB j
      have := hC j
      have := hm j
      have := hnorm j
      unfold modeCost
      positivity) hb
  refine ⟨G.valid.piecewise f' (fun _ => 0), hF, hFb, ?_, hFzero⟩
  exact fun p hp => piecewise_eq_of_mem _ _ _ hp

end BoundaryLayers.LocalForm
