/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.SquarePair

/-! Limit of one mixed mode with a bounded part and a square-integrable part. -/

open Filter MeasureTheory Set
open scoped Topology

namespace BoundaryLayers.ConeGreen

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]

local notation "depth" => (volume.restrict (Ioi (0 : ℝ)))

public theorem tendsto_split_mode_pairing {u p q : ℝ → U} {uR pR qR : ℕ → ℝ → U}
    (hu : AEStronglyMeasurable u depth) (huR : ∀ R, AEStronglyMeasurable (uR R) depth)
    (hq : IntegrableOn q (Ioi 0)) (hqR : ∀ R, IntegrableOn (qR R) (Ioi 0))
    (hp₂ : MemLp p 2 depth) (hpR₂ : ∀ R, MemLp (pR R) 2 depth)
    (hq₂ : MemLp q 2 depth) (hqR₂ : ∀ R, MemLp (qR R) 2 depth)
    {M : ℝ} (hM : ∀ᵐ t ∂depth, ‖u t‖ ≤ M) (hMR : ∀ R, ∀ᵐ t ∂depth, ‖uR R t‖ ≤ M)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hE : ∀ᶠ R in atTop, ∀ᵐ t ∂depth, ‖uR R t - u t‖ ≤ e R)
    (hL : Tendsto (fun R => ∫ t in Ioi (0 : ℝ), ‖qR R t - q t‖) atTop (𝓝 0))
    {B : ℝ} (hB : ∀ R, Real.sqrt (∫ t in Ioi (0 : ℝ), ‖qR R t‖ ^ 2) ≤ B)
    (hP : Tendsto (fun R => ∫ t in Ioi (0 : ℝ), ‖pR R t - p t‖ ^ 2) atTop (𝓝 0))
    (hQ : Tendsto (fun R => ∫ t in Ioi (0 : ℝ), ‖qR R t - q t‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun R => ∫ t in Ioi (0 : ℝ), inner ℂ (uR R t + pR R t) (qR R t)) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), inner ℂ (u t + p t) (q t))) := by
  have ha := tendsto_mixed_depth_pairing hu huR hq hqR hM hMR he hE hL
  have hb := tendsto_square_depth_pairing hp₂ hq₂ hpR₂ hqR₂ hB hP hQ
  have hi := integrable_inner_of_bounded_left hu hM hq
  have hj := (square_inner_integral_bound hp₂ hq₂).1
  simp only [inner_add_left, integral_add hi hj]
  refine (ha.add hb).congr fun R => ?_
  rw [integral_add (integrable_inner_of_bounded_left (huR R) (hMR R) (hqR R))
    (square_inner_integral_bound (hpR₂ R) (hqR₂ R)).1]

end BoundaryLayers.ConeGreen
