/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Cones
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Identifying a cone coefficient on a dense set of normals. -/

open Set Filter
open scoped Topology

noncomputable section

namespace BoundaryLayers.ConeHead

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem radial_direction_unit {x : F} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  simp [norm_smul, hx]

private theorem radial_inverse {x : F} (hx : x ≠ 0) : ‖x‖ • (‖x‖⁻¹ • x) = x := by
  simp [smul_smul, hx]

/-- Two angular coefficients agree when they give quadratic expansions on a dense set. -/
public theorem slopes_eq_on_sphere {P Q : F → G} {good : Set F}
    {a b : G} {C δ : ℝ} (hδ : 0 < δ)
    (hdense : Metric.ball 0 δ ⊆ closure good)
    (hP : ContinuousOn P {θ | ‖θ‖ = 1}) (hQ : ContinuousOn Q {θ | ‖θ‖ = 1})
    (h : ∀ θ r, ‖θ‖ = 1 → 0 < r → r < δ → r • θ ∈ good →
      ‖(a + r • P θ) - (b + r • Q θ)‖ ≤ C * r ^ 2) :
    ∀ θ, ‖θ‖ = 1 → a = b ∧ P θ = Q θ := by
  have hfull (x : F) (hx : x ∈ Metric.ball 0 δ) (hx0 : x ≠ 0) :
      ‖(a + ‖x‖ • P (‖x‖⁻¹ • x)) - (b + ‖x‖ • Q (‖x‖⁻¹ • x))‖ ≤ C * ‖x‖ ^ 2 := by
    let p (z : F) := ‖z‖⁻¹ • z
    let R := Metric.ball (0 : F) δ ∩ ({0} : Set F)ᶜ
    have hR : IsOpen R := Metric.isOpen_ball.inter isClosed_singleton.isOpen_compl
    have hxR : x ∈ R := ⟨hx, hx0⟩
    have hp : ContinuousOn p R := by
      exact (continuous_norm.continuousOn.inv₀ (fun z hz => norm_ne_zero_iff.mpr hz.2)).smul
        continuousOn_id
    have hpU : MapsTo p R {θ | ‖θ‖ = 1} := fun z hz => radial_direction_unit hz.2
    have hcont : ContinuousOn
        (fun z => ‖(a + ‖z‖ • P (p z)) - (b + ‖z‖ • Q (p z))‖) R :=
      ((continuousOn_const.add (continuous_norm.continuousOn.smul (hP.comp hp hpU))).sub
        (continuousOn_const.add (continuous_norm.continuousOn.smul (hQ.comp hp hpU)))).norm
    have hfreq : ∃ᶠ z in 𝓝 x, z ∈ good := mem_closure_iff_frequently.mp (hdense hx)
    apply le_of_tendsto_of_tendsto_of_frequently
    · exact ((hcont x hxR).continuousAt (hR.mem_nhds hxR)).tendsto
    · exact ((continuous_const.mul (continuous_norm.pow 2)).continuousAt (x := x)).tendsto
    · exact (hfreq.and_eventually (hR.mem_nhds hxR)).mono fun z ⟨hzg, hz⟩ => by
        have hz0 : z ≠ 0 := hz.2
        have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hr' : ‖z‖ < δ := by simpa only [Metric.mem_ball, dist_zero_right] using hz.1
        exact h (p z) ‖z‖ (hpU hz) hr hr' (by simpa only [p, radial_inverse hz0] using hzg)
  intro θ hθ
  have hbound : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖(a + r • P θ) - (b + r • Q θ)‖ ≤ C * r ^ 2 := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with r (hr : 0 < r) (hr' : r < δ)
    have hnorm : ‖r • θ‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.le, hθ, mul_one]
    have hx : r • θ ∈ Metric.ball 0 δ := by simpa only [Metric.mem_ball, dist_zero_right, hnorm]
    have hx0 : r • θ ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact hr.ne')
    have hh := hfull (r • θ) hx hx0
    simpa only [hnorm, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using hh
  have hlim : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hab : a = b := by
    have hh := le_of_tendsto_of_tendsto
      ((tendsto_const_nhds.add (hlim.smul_const (P θ))).sub
        (tendsto_const_nhds.add (hlim.smul_const (Q θ)))).norm
      ((hlim.pow 2).const_mul C) hbound
    simp only [zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
  refine ⟨hab, sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _)))⟩
  have hh : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖P θ - Q θ‖ ≤ C * r := by
    filter_upwards [hbound, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr (hr' : 0 < r)
    rw [hab, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hr'.le] at hr
    exact le_of_mul_le_mul_left (by nlinarith only [hr]) hr'
  simpa using ge_of_tendsto (hlim.const_mul C) hh

/-- An even angular coefficient is linear on the unit tangent sphere precisely when it vanishes. -/
public theorem linear_iff_zero_of_even {d : ℕ} {ν : Point d} {E : Point d → G}
    (he : ∀ w, ‖w‖ = 1 → inner ℝ ν w = 0 → E (-w) = E w) :
    (∃ L : Point d →L[ℝ] G, ∀ w, ‖w‖ = 1 → inner ℝ ν w = 0 → E w = L w) ↔
      ∀ w, ‖w‖ = 1 → inner ℝ ν w = 0 → E w = 0 := by
  constructor
  · rintro ⟨L, hL⟩ w hw hp
    have hneg := hL (-w) (by simpa using hw) (by simp [hp])
    rw [he w hw hp, map_neg, ← hL w hw hp] at hneg
    have hz : (2 : ℝ) • E w = 0 := by rw [two_smul, ← neg_eq_iff_add_eq_zero]; exact hneg.symm
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  · intro h
    exact ⟨0, by simpa using h⟩

end BoundaryLayers.ConeHead
