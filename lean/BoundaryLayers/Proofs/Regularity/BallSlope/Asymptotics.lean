/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.BallSlope.Geometry
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Taking the limit of the slow blocks and the smooth remainder. -/

open Set Filter
open scoped Topology

namespace BoundaryLayers.BallSlope

variable {d : ℕ} {ν ω : Point d}

public theorem combine_slopes {b f : Point d → ℂ} {A : Point d →L[ℝ] ℂ}
    (hf : HasFDerivAt f A ν) (h0 : b ν = f ν)
    {E : ℝ → ℂ} {s : ℂ}
    (heq : ∀ᶠ r in 𝓝[>] (0 : ℝ), b (nearPoint ν ω r) = f (nearPoint ν ω r) + E r)
    (hE : Tendsto (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ) * E r) (𝓝[>] 0) (𝓝 s)) :
    Tendsto (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ) * (b (nearPoint ν ω r) - b ν))
      (𝓝[>] 0) (𝓝 (A ω + s)) := by
  apply ((smooth_slope ω hf).add hE).congr'
  filter_upwards [heq] with r hr
  rw [hr, h0]
  ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

public theorem slow_entry_limit {a : ℝ → ℂ} {K : ℝ} {T : V →L[ℂ] V} {z : ℂ}
    {u v : ℝ → V} {u₀ v₀ : V}
    (hu : Tendsto u (𝓝[>] 0) (𝓝 u₀)) (hv : Tendsto v (𝓝[>] 0) (𝓝 v₀))
    (ha : ∀ᶠ r in 𝓝[>] 0,
      ‖a r - z * inner ℂ (v r) (T (u r))‖ ≤ K * r * ‖v r‖ * ‖u r‖) :
    Tendsto a (𝓝[>] 0) (𝓝 (z * inner ℂ v₀ (T u₀))) := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hbound := ((hr.const_mul K).mul hv.norm).mul hu.norm
  simp only [mul_zero, zero_mul] at hbound
  have hsub : Tendsto (fun r => a r - z * inner ℂ (v r) (T (u r))) (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ha hbound)
  have hpair := (hv.inner (𝕜 := ℂ) ((T.continuous.tendsto u₀).comp hu)).const_mul z
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hsub.add hpair

omit [InnerProductSpace ℂ V] in
public theorem dirichlet_entry_scale {r C : ℝ} (hr : 0 < r)
    {v w : V} {a b : ℂ} (h : ‖a - (r : ℂ) * b‖ ≤ C * r ^ 2 * ‖v‖ * ‖w‖) :
    ‖((r⁻¹ : ℝ) : ℂ) * a - b‖ ≤ C * r * ‖v‖ * ‖w‖ := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  calc
    _ = ‖(r : ℂ)⁻¹ * (a - (r : ℂ) * b)‖ := by
      rw [Complex.ofReal_inv, mul_sub, ← mul_assoc, inv_mul_cancel₀ hr', one_mul]
    _ ≤ r⁻¹ * (C * r ^ 2 * ‖v‖ * ‖w‖) := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hr.le)
    _ = C * r * ‖v‖ * ‖w‖ := by field_simp

end BoundaryLayers.BallSlope
