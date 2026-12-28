/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Cones
import BoundaryLayers.Proofs.Kink.NoDifferentiableRepresentative.Sphere

/-! The tangent-plane limit of the rational expansion. -/

open Set Filter
open scoped Topology

noncomputable section

namespace BoundaryLayers.DenseKinks

/-- In normal coordinates the dilation of the increment converges to the sum
of the linear term and the degree-one extension of the angular cone. -/
public theorem sphere_cone_blowup {D : ℕ} (hD : 1 ≤ D)
    {Ω : Domain (D + 1)} (hball : Ω.interior = Metric.ball 0 1)
    {k : PhaseMode (D + 1)} (hn : ‖direction k‖ = 1)
    {ι : Type} [Fintype ι] {v : Point (D + 1) → Vec ι} {E : Point (D + 1) → Vec ι}
    (hcone : ConeExpansion Ω v k (direction k) E) :
    ∃ L : Point (D + 1) →L[ℝ] Vec ι,
      ∀ z : Point (D + 1), inner ℝ (direction k) z = 0 → z ≠ 0 →
        Tendsto (fun t : ℝ => t⁻¹ •
          (v (nearPoint (direction k) (‖z‖⁻¹ • z) (t * ‖z‖)) - v (direction k)))
          (𝓝[>] 0) (𝓝 (L z + ‖z‖ • E (‖z‖⁻¹ • z))) := by
  obtain ⟨hb, hnor⟩ := KinkBallNormal.proof Ω (by omega) hball
  obtain ⟨L, C, hC⟩ := hcone.1
  refine ⟨L, fun z hz hz₀ => ?_⟩
  let n := direction k
  let ω := ‖z‖⁻¹ • z
  let V := L ω + E ω
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz₀
  have hω : ‖ω‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hzn.le), inv_mul_cancel₀ hzn.ne']
  have hno : inner ℝ n ω = 0 := by rw [real_inner_smul_right, hz, mul_zero]
  have hzω : ‖z‖ • ω = z := smul_inv_smul₀ hzn.ne' z
  have hv : L z + ‖z‖ • E ω = ‖z‖ • V := by
    change L z + ‖z‖ • E ω = ‖z‖ • (L ω + E ω)
    rw [smul_add, ← map_smul, hzω]
  rw [show L z + ‖z‖ • E (‖z‖⁻¹ • z) = ‖z‖ • V from hv]
  let X (t : ℝ) := nearPoint n ω (t * ‖z‖)
  have hr : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t * ‖z‖ ≤ 1 / 2 := by
    have h : Tendsto (fun t : ℝ => t * ‖z‖) (𝓝[>] 0) (𝓝 0) := by
      have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [zero_mul] using ht.mul (tendsto_const_nhds (x := ‖z‖))
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), h.eventually (gt_mem_nhds (by
        norm_num : (0 : ℝ) < 1 / 2))] with t ht htr
    exact ⟨ht, le_of_lt htr⟩
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ‖t⁻¹ • (v (X t) - v n) - ‖z‖ • V‖ ≤ |C| * ‖z‖ ^ 2 * t := by
    filter_upwards [hr] with t ht
    obtain ⟨ht, htr⟩ := ht
    have hrr : 0 < t * ‖z‖ := mul_pos ht hzn
    have hs : ‖X t‖ = 1 := by
      unfold X nearPoint
      have horth : inner ℝ (√(1 - (t * ‖z‖) ^ 2) • n) ((t * ‖z‖) • ω) = 0 := by
        rw [real_inner_smul_left, real_inner_smul_right, hno, mul_zero, mul_zero]
      have hq := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
      rw [norm_smul, norm_smul, hn, hω, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hrr, Real.mul_self_sqrt (by nlinarith)] at hq
      change ‖X t‖ * ‖X t‖ = _ at hq
      change ‖X t‖ = 1
      nlinarith [norm_nonneg (X t)]
    have hx : X t ∈ boundary Ω := by rwa [hb, Metric.mem_sphere, dist_zero_right]
    have hen : Ω.normal (X t) = nearPoint n ω (t * ‖z‖) := hnor _ hx
    have hE := hC ω (t * ‖z‖) (X t) hx hω hno hrr htr hen
    change ‖v (X t) - v n - (t * ‖z‖) • V‖ ≤ C * (t * ‖z‖) ^ 2 at hE
    rw [show ‖z‖ • V = t⁻¹ • ((t * ‖z‖) • V) by rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul],
      ← smul_sub, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ht]
    calc
      t⁻¹ * ‖v (X t) - v n - (t * ‖z‖) • V‖ ≤ t⁻¹ * (C * (t * ‖z‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      _ ≤ t⁻¹ * (|C| * (t * ‖z‖) ^ 2) := by gcongr; exact le_abs_self C
      _ = |C| * ‖z‖ ^ 2 * t := by field_simp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [mul_zero] using (tendsto_const_nhds (x := |C| * ‖z‖ ^ 2)).mul ht

end BoundaryLayers.DenseKinks
