/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.Mixed
import BoundaryLayers.Proofs.Regularity.BallSlope.Geometry

/-! The right derivative contributed by varying the input arrays. -/

open Filter Set
open scoped Topology

namespace BoundaryLayers.ConeGreenNeumann

public theorem variation_slope {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (Y : Point d →L[ℝ] V) (U : Point d → Point d →L[ℝ] V)
    {ν w : Point d}
    (hU : Tendsto (fun r => U (nearPoint ν w r)) (𝓝[>] 0) (𝓝 (U ν))) :
    Tendsto (fun r : ℝ =>
      let n := nearPoint ν w r
      r⁻¹ • ((inner ℂ (Y n) (U n n)).re - (inner ℂ (Y ν) (U n ν)).re))
      (𝓝[>] 0) (𝓝 ((inner ℂ (Y ν) (U ν w)).re + (inner ℂ (Y w) (U ν ν)).re)) := by
  let n := nearPoint ν w
  let s := fun r : ℝ => r⁻¹ • (n r - ν)
  have hs : Tendsto s (𝓝[>] 0) (𝓝 w) := ConeGreen.nearPoint_secant ν w
  have hn : Tendsto n (𝓝[>] 0) (𝓝 ν) := by
    have hc := (BallSlope.nearPoint_deriv ν w).continuousAt
    rw [ContinuousAt, BallSlope.nearPoint_zero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hY := (Y.continuous.tendsto ν).comp hn
  have hYs := (Y.continuous.tendsto w).comp hs
  have hUs := ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Point d) (F := V)).continuous.tendsto
    (U ν, w)).comp (hU.prodMk_nhds hs)
  have hUν := ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Point d) (F := V)).continuous.tendsto
    (U ν, ν)).comp (hU.prodMk_nhds (tendsto_const_nhds (x := ν)))
  have h₁ := (Complex.continuous_re.tendsto _).comp (hY.inner (𝕜 := ℂ) hUs)
  have h₂ := (Complex.continuous_re.tendsto _).comp (hYs.inner (𝕜 := ℂ) hUν)
  refine (h₁.add h₂).congr fun r => ?_
  change (inner ℂ (Y (n r)) (U (n r) (s r))).re + (inner ℂ (Y (s r)) (U (n r) ν)).re =
    r⁻¹ • ((inner ℂ (Y (n r)) (U (n r) (n r))).re - (inner ℂ (Y ν) (U (n r) ν)).re)
  have hleft (c : ℝ) (a b : V) : (inner ℂ (c • a) b).re = c * (inner ℂ a b).re := by
    change (inner ℂ ((c : ℂ) • a) b).re = _
    rw [inner_smul_left, starRingEnd_apply, show star (c : ℂ) = c from Complex.conj_ofReal c]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hright (c : ℝ) (a b : V) : (inner ℂ a (c • b)).re = c * (inner ℂ a b).re := by
    change (inner ℂ a ((c : ℂ) • b)).re = _
    rw [inner_smul_right]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp only [s, map_smul, map_sub, hleft, hright, inner_sub_left, inner_sub_right, Complex.sub_re, smul_eq_mul]
  ring

end BoundaryLayers.ConeGreenNeumann
