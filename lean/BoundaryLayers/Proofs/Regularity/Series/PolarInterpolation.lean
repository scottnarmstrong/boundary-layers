/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Series.Interpolation
public import BoundaryLayers.Proofs.Regularity.Series.PolarNeighborhood

/-! Interpolation in polar coordinates for the series of cones. -/

open Set Metric
open scoped ContDiff

namespace BoundaryLayers.Series

/-- Small values control the polar derivatives uniformly through the inner edge of the annulus. -/
public theorem interpolate_polar (D : ℕ) (e : ℕ → ℕ) (a j N : ℕ) :
    ∃ m : ℕ, ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (K R A : ℝ) (f : ℝ × Point D → V), 2 ≤ K → 4 * (K ^ a)⁻¹ ≤ R → R ≤ 1 →
      16 * (K ^ a)⁻¹ ≤ 1 →
      let U := Ioo 0 R ×ˢ {θ : Point D | 1 / 2 < ‖θ‖ ∧ ‖θ‖ < 2}
      PowerBound U K e f → (∀ z ∈ U, ‖f z‖ ≤ A * (K ^ m)⁻¹) →
      ∀ z ∈ U, ‖iteratedFDeriv ℝ j f z‖ ≤ max 1 A * (K ^ N)⁻¹ := by
  obtain ⟨m, hm⟩ := interpolate e a (D + 1) j N
  refine ⟨m, ?_⟩
  intro V _ _ K R A f hK hR hR' ha U hf hs z hz
  have hKpos : 0 < K := by linarith
  obtain ⟨O, y, hzO, hO, hc, hball, hbdd, hdiam, hsub⟩ :=
    polar_convex_neighborhood (by positivity : 0 < (K ^ a)⁻¹) hR hR' ha hz
  have hdim : Module.finrank ℝ (ℝ × Point D) ≤ D + 1 := by
    simp [Module.finrank_prod, Point, add_comm]
  exact hm (ℝ × Point D) V hdim K A O y f hK hO hc hball hbdd (hdiam.trans hK)
    ⟨hf.1.mono hsub, fun i w hw => hf.2 i w (hsub hw)⟩ (fun w hw => hs w (hsub hw)) z hzO

end BoundaryLayers.Series
