/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.PatchErrors
import BoundaryLayers.Proofs.Dio.TangentGraphQuadrature.Main

open MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d : ℕ}

/-- The coordinate volume bound used in the changes of variables of AKMP L1487–1516
and L1664–1675. The graph displacement has an orthogonal normal component. -/
public theorem RatePatchGeometry.pulled_weight_bound
    (Ω : Domain d) {p : Point d} {ρ R a M : ℝ}
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    {w : Point d → ℝ}
    (hR : 0 < R) (ha : 0 < a) (hrρ : R * a ≤ ρ)
    (hg : BoundaryGraph Ω.interior p (Ω.normal p) ρ E h)
    (hfront : dioGraphPoint p (Ω.normal p) E h '' Metric.ball 0 ρ ⊆ boundary Ω)
    (hws : tsupport w ⊆ Metric.ball p (R * a))
    (hwM : ∀ x ∈ boundary Ω, |w x| ≤ M) :
    (∫ z, |w (dioGraphPoint p (Ω.normal p) E h z)|) ≤
      (volume : Measure (Point (d - 1))).real (Metric.ball 0 1) *
        R ^ (d - 1) * a ^ (d - 1) * M := by
  let G := dioGraphPoint p (Ω.normal p) E h
  have hcoord (z : Point (d - 1)) : ‖z‖ ≤ dist (G z) p := by
    have hz : E z ∈ (LinearMap.range E.toLinearMap : Set (Point d)) := ⟨z, rfl⟩
    rw [hg.2.1] at hz
    have hort : inner ℝ (E z) (-(h z • Ω.normal p)) = 0 := by
      have hz' : inner ℝ (E z) (Ω.normal p) = 0 := hz
      simp [inner_smul_right, hz']
    have hdiff : G z - p = E z + -(h z • Ω.normal p) := by
      simp [G, dioGraphPoint, sub_eq_add_neg, add_left_comm, add_comm]
    rw [dist_eq_norm, hdiff]
    have hs := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hort
    rw [E.norm_map] at hs
    nlinarith [norm_nonneg z, norm_nonneg (E z + -(h z • Ω.normal p)),
      sq_nonneg ‖-(h z • Ω.normal p)‖]
  have hzero (z : Point (d - 1)) (hz : z ∉ Metric.ball 0 (R * a)) : |w (G z)| = 0 := by
    have hwzero := image_eq_zero_of_notMem_tsupport (f := w) (x := G z) (fun hs => hz (by
      rw [Metric.mem_ball, dist_zero_right]
      exact (hcoord z).trans_lt (Metric.mem_ball.mp (hws hs))))
    rw [hwzero, abs_zero]
  have hm (z : Point (d - 1)) (hz : z ∈ Metric.ball 0 (R * a)) : ‖|w (G z)|‖ ≤ M := by
    rw [Real.norm_eq_abs, abs_abs]
    exact hwM _ (hfront (mem_image_of_mem G (Metric.ball_subset_ball hrρ hz)))
  have hvol : (volume : Measure (Point (d - 1))).real (Metric.ball 0 (R * a)) =
      (volume : Measure (Point (d - 1))).real (Metric.ball 0 1) * (R * a) ^ (d - 1) := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ (mul_pos hR ha),
      finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ← measureReal_def, mul_comm]
  change (∫ z, |w (G z)|) ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  calc
    _ ≤ ‖∫ z in Metric.ball (0 : Point (d - 1)) (R * a), |w (G z)|‖ := le_abs_self _
    _ ≤ M * volume.real (Metric.ball (0 : Point (d - 1)) (R * a)) :=
      norm_setIntegral_le_of_norm_le_const measure_ball_lt_top hm
    _ = _ := by rw [hvol, mul_pow]; ring

/-- Return the constant mean using the quadratic area error. AKMP L1664–1675,
SZ16 L3362–3396. -/
public theorem RatePatchReturn.proof : RatePatchReturn.Stmt := by
  intro d Ω R L hd hR hL
  let S : ℝ := volume.real (Metric.ball (0 : Point (d - 1)) 1) * R ^ (d - 1)
  let J : ℝ := L ^ 2 * R ^ 2 / 2
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  refine ⟨1 + S * J, by positivity, ?_⟩
  intro p ρ a M c E h w hp ha hrρ hM hg hhess hw hws hwM
  dsimp only
  have hr := mul_pos hRpos ha
  obtain ⟨_, hfront, _⟩ :=
    DioGraphGeometry.proof Ω p ρ L E h hp (hr.trans_le hrρ) hL hg hhess
  have hmass := RatePatchGeometry.pulled_weight_bound Ω hRpos ha hrρ hg hfront hws hwM
  obtain ⟨hwS, hwP, herr⟩ := DioGraphIntegralError.proof hd Ω p ρ (R * a) L 1 0 E h
    w (fun _ => 1) (fun _ => 1) hp hr hrρ hL zero_le_one le_rfl hg hhess hw hws
    continuousOn_const continuous_const (by intro z hz; simp)
  simp only [mul_one] at hwS hwP herr
  refine ⟨hwS, hwP, ?_⟩
  rw [← mul_sub, abs_mul, abs_sub_comm]
  have hcoef : 0 + 1 * L ^ 2 * (R * a) ^ 2 / 2 = J * a ^ 2 := by
    dsimp [J]
    ring
  rw [hcoef] at herr
  calc
    _ ≤ |c| * (J * a ^ 2 * ∫ z, |w (dioGraphPoint p (Ω.normal p) E h z)|) :=
      mul_le_mul_of_nonneg_left herr (abs_nonneg c)
    _ ≤ |c| * (J * a ^ 2 * (S * a ^ (d - 1) * M)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmass (by positivity)) (abs_nonneg c)
    _ = (S * J) * a ^ (d - 1) * M * |c| * a ^ 2 := by ring
    _ ≤ (1 + S * J) * a ^ (d - 1) * M * |c| * a ^ 2 := by gcongr; linarith

end BoundaryLayers
