/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Sphere
public import BoundaryLayers.Proofs.Regularity.Interpolation.Derivatives

/-! Interpolation and cap coordinates for the series of cones. -/

open Set Metric
open scoped ContDiff RealInnerProductSpace

namespace BoundaryLayers.Series

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The interpolation estimate with arbitrary constants in the value bounds. -/
public theorem interpolate (e : ℕ → ℕ) (a d j N : ℕ) :
    ∃ m : ℕ, ∀ (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V],
      Module.finrank ℝ E ≤ d →
      ∀ (K A : ℝ) (U : Set E) (y : E) (f : E → V), 2 ≤ K → IsOpen U → Convex ℝ U →
      ball y (K ^ a)⁻¹ ⊆ U → Bornology.IsBounded U → diam U ≤ K →
      PowerBound U K e f → (∀ x ∈ U, ‖f x‖ ≤ A * (K ^ m)⁻¹) →
      ∀ x ∈ U, ‖iteratedFDeriv ℝ j f x‖ ≤ max 1 A * (K ^ N)⁻¹ := by
  obtain ⟨m, hm⟩ := RegInterpolation.proof e a d j N
  refine ⟨m, ?_⟩
  intro E V _ _ _ _ _ hd K A U y f hK hU hc hb hbd hdiam hf hsmall x hx
  let M := max 1 A
  have hM : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hMA : A ≤ M := le_max_right _ _
  let g : E → V := fun u => M⁻¹ • f u
  have hnorm (i : ℕ) {u : E} (hu : u ∈ U) :
      ‖iteratedFDeriv ℝ i g u‖ = M⁻¹ * ‖iteratedFDeriv ℝ i f u‖ := by
    have hall : ContDiffAt ℝ ∞ f u := hf.1.contDiffAt (hU.mem_nhds hu)
    have hfu : ContDiffAt ℝ (↑i) f u := hall.of_le (by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤))
    change ‖iteratedFDeriv ℝ i (fun w => M⁻¹ • f w) u‖ = _
    rw [iteratedFDeriv_const_smul_apply' hfu, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hMpos.le)]
  have hg : PowerBound U K e g := by
    refine ⟨contDiffOn_const.smul hf.1, fun i u hu => ?_⟩
    rw [hnorm i hu]
    calc
      M⁻¹ * ‖iteratedFDeriv ℝ i f u‖ ≤ 1 * ‖iteratedFDeriv ℝ i f u‖ :=
        mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hM) (norm_nonneg _)
      _ ≤ K ^ e i := by simpa only [one_mul] using hf.2 i u hu
  have hgs (u : E) (hu : u ∈ U) : ‖g u‖ ≤ (K ^ m)⁻¹ := by
    change ‖M⁻¹ • f u‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hMpos.le),
      inv_mul_le_iff₀ hMpos]
    exact (hsmall u hu).trans (mul_le_mul_of_nonneg_right hMA (by positivity))
  have h := hm E V hd K U y g hK hU hc hb hbd hdiam hg hgs x hx
  rw [hnorm j hx, inv_mul_le_iff₀ hMpos] at h
  exact h

end BoundaryLayers.Series
