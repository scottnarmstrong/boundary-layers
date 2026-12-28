/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Basic

/-! Differentiation of the fast trace pairings. -/

open Filter Set
open scoped Topology

namespace BoundaryLayers.ConeGreen

private theorem secant_center_zero {a : ℝ → ℂ} (ha : ContinuousAt a 0) {G : ℂ}
    (hG : Tendsto (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ) * a r) (𝓝[>] 0) (𝓝 G)) : a 0 = 0 := by
  have hr : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using
      ((Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
  have h : Tendsto a (𝓝[>] 0) (𝓝 0) := by
    refine (by simpa only [zero_mul] using hr.mul hG :
      Tendsto (fun r : ℝ => (r : ℂ) * (((r⁻¹ : ℝ) : ℂ) * a r)) (𝓝[>] 0) (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr'
    change 0 < r at hr'
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr'.ne', Complex.ofReal_one, one_mul]
  exact tendsto_nhds_unique (ha.tendsto.mono_left nhdsWithin_le_nhds) h

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]

/-- The derivative of the fast Dirichlet pairing consists of its mixed derivative
against the full adjoint layer and the contribution from the free Dirichlet wave. -/
public theorem dirichlet_fast_deriv {p h h' : ℝ → U} {p₁ h₁ h₁' f f' : U} {G G' : ℂ}
    (hp : HasDerivAt p p₁ 0) (hh : HasDerivAt h h₁ 0) (hh' : HasDerivAt h' h₁' 0)
    (hG : Tendsto (fun r => ((r⁻¹ : ℝ) : ℂ) *
      ((inner ℂ f' (h r) - inner ℂ (h' 0) (p r)) -
        (inner ℂ f' (h 0) - inner ℂ (h' 0) (p 0)))) (𝓝[>] 0) (𝓝 G))
    (hG' : Tendsto (fun r => ((r⁻¹ : ℝ) : ℂ) *
      (inner ℂ (h' r) (f - p 0) - inner ℂ (h' 0) (f - p 0))) (𝓝[>] 0) (𝓝 G')) :
    HasDerivAt (fun r => inner ℂ f' (h r) + inner ℂ (h' r) (f - p r)) (G + G') 0 := by
  have hd := ((hasDerivAt_const (0 : ℝ) f').inner ℂ hh).sub
    ((hasDerivAt_const (0 : ℝ) (h' 0)).inner ℂ hp)
  have hd' := hh'.inner ℂ (hasDerivAt_const (0 : ℝ) (f - p 0))
  have he := tendsto_nhds_unique hG (by
    simpa only [zero_add, Pi.sub_apply, inner_zero_left, Complex.real_smul] using hd.tendsto_slope_zero_right)
  have he' := tendsto_nhds_unique hG' (by
    simpa only [zero_add, inner_zero_right, add_zero, Complex.real_smul] using hd'.tendsto_slope_zero_right)
  rw [he, he']
  have hs := ((hasDerivAt_const (0 : ℝ) f').inner ℂ hh).add
    (hh'.inner ℂ ((hasDerivAt_const (0 : ℝ) f).sub hp))
  convert hs using 1
  simp only [inner_zero_left, add_zero, zero_sub, inner_neg_right]
  abel

/-- The derivative of the fast Neumann pairing has two prescribed-datum terms
and the negative of the mixed derivative against the adjoint pole layer. -/
public theorem neumann_fast_deriv {p p' h b b' : ℝ → U} {p₁ p₁' h₁ b₁ b₁' : U} {G : ℂ}
    (hp : HasDerivAt p p₁ 0) (hp' : HasDerivAt p' p₁' 0) (hh : HasDerivAt h h₁ 0)
    (hb : HasDerivAt b b₁ 0) (hb' : HasDerivAt b' b₁' 0) (h₀ : b 0 = h 0)
    (hG : Tendsto (fun r => ((r⁻¹ : ℝ) : ℂ) *
      ((inner ℂ (p' 0) (h r) - inner ℂ (b' 0) (p r)) -
        (inner ℂ (p' 0) (h 0) - inner ℂ (b' 0) (p 0)))) (𝓝[>] 0) (𝓝 G)) :
    HasDerivAt (fun r => inner ℂ (b' r) (p r) + inner ℂ (p' r) (b r - h r))
      (inner ℂ b₁' (p 0) + inner ℂ (p' 0) b₁ - G) 0 := by
  have hd := ((hasDerivAt_const (0 : ℝ) (p' 0)).inner ℂ hh).sub
    ((hasDerivAt_const (0 : ℝ) (b' 0)).inner ℂ hp)
  have he := tendsto_nhds_unique hG (by
    simpa only [zero_add, Pi.sub_apply, inner_zero_left, Complex.real_smul] using hd.tendsto_slope_zero_right)
  rw [he]
  have hs := (hb'.inner ℂ hp).add (hp'.inner ℂ (hb.sub hh))
  convert hs using 1
  simp only [Pi.sub_apply, h₀, sub_self, inner_zero_right, inner_sub_right, add_zero]
  abel

end BoundaryLayers.ConeGreen
