/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Series.PolarChart
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Polynomial composition bounds for the coordinate changes for the series of cones. -/

open Set Metric
open scoped ContDiff

namespace BoundaryLayers.Series

variable {E H V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Composing functions on open sets retains the pointwise chain rule bound. -/
public theorem norm_iteratedFDeriv_comp_on {U : Set E} {T : Set H} (hU : IsOpen U) (hT : IsOpen T)
    {g : H → V} {f : E → H} (hg : ContDiffOn ℝ ∞ g T) (hf : ContDiffOn ℝ ∞ f U)
    (hmap : MapsTo f U T) {x : E} (hx : x ∈ U) {j : ℕ} {A B : ℝ}
    (hA : ∀ i, i ≤ j → ‖iteratedFDeriv ℝ i g (f x)‖ ≤ A)
    (hB : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i f x‖ ≤ B ^ i) :
    ‖iteratedFDeriv ℝ j (g ∘ f) x‖ ≤ (j.factorial : ℝ) * A * B ^ j := by
  have hj : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  have h := norm_iteratedFDerivWithin_comp_le hg hf hj hT.uniqueDiffOn hU.uniqueDiffOn hmap hx
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i hT (hmap hx)]; exact hA i hi)
    (fun i hi₁ hi₂ => by rw [iteratedFDerivWithin_of_isOpen i hU hx]; exact hB i hi₁ hi₂)
  rwa [iteratedFDerivWithin_of_isOpen j hU hx] at h

/-- A fixed real constant is bounded by a power of every parameter at least two. -/
public theorem exists_uniform_power (C : ℝ) : ∃ n : ℕ, ∀ K : ℝ, 2 ≤ K → C ≤ K ^ n := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  obtain ⟨n, hn⟩ := (h.eventually_ge_atTop C).exists
  exact ⟨n, fun K hK => hn.trans (pow_le_pow_left₀ (by norm_num) hK _)⟩

end BoundaryLayers.Series
