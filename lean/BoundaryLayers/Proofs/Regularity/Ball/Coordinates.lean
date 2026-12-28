/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Ball.Cap
public import BoundaryLayers.Proofs.Regularity.Ball.Bounds
import all BoundaryLayers.Proofs.Regularity.Layer.Family

/-! Derivative bounds in radial and cap coordinates. -/

open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace BoundaryLayers.Ball

open RegLayer

variable {D d : ℕ}

@[expose] public noncomputable def unitNormal (x : Point d) : Point d := ‖x‖⁻¹ • x

public theorem unitNormal_norm {x : Point d} (hx : x ≠ 0) : ‖unitNormal x‖ = 1 := by
  rw [unitNormal, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

public theorem unitNormal_unit {x : Point d} (hx : ‖x‖ = 1) : unitNormal x = x := by
  rw [unitNormal, hx, inv_one, one_smul]

public theorem unitNormal_idem (x : Point d) : unitNormal (unitNormal x) = unitNormal x := by
  by_cases hx : x = 0
  · simp [hx, unitNormal]
  · exact unitNormal_unit (unitNormal_norm hx)

public theorem unitNormal_contDiff : ContDiffOn ℝ ∞ (unitNormal (d := d)) {0}ᶜ := by
  have hn : ContDiffOn ℝ ∞ (fun x : Point d => ‖x‖) {0}ᶜ :=
    contDiffOn_id.norm ℝ fun _ hx => hx
  exact (hn.inv fun _ hx => norm_ne_zero_iff.mpr hx).smul contDiffOn_id

public theorem unitNormal_pb :
    ∃ a : ℕ → ℕ, ∀ (U : Set (Point d)), (∀ x ∈ U, 1 / 4 ≤ ‖x‖ ∧ ‖x‖ ≤ 4) →
      ∀ K : ℝ, 2 ≤ K → PowerBound U K a unitNormal := by
  let T := Metric.closedBall (0 : Point d) 4 \ Metric.ball 0 (1 / 4)
  have hT : IsCompact T := (isCompact_closedBall _ _).diff Metric.isOpen_ball
  have hTS : T ⊆ ({0} : Set (Point d))ᶜ := by
    intro x hx
    simp only [mem_compl_iff, mem_singleton_iff]
    intro h
    exact hx.2 (by rw [h, Metric.mem_ball, dist_self]; norm_num)
  obtain ⟨a, ha⟩ := compact_pb isClosed_singleton.isOpen_compl unitNormal_contDiff hT hTS
  refine ⟨a, fun U hU K hK => ha U (fun x hx => ⟨?_, ?_⟩) K hK⟩
  · simpa only [Metric.mem_closedBall, dist_zero_right] using (hU x hx).2
  · simpa only [Metric.mem_ball, dist_zero_right, not_lt] using (hU x hx).1

public theorem unitNormal_dist {x y : Point d} (hx : 0 < ‖x‖) (hy : y ≠ 0) :
    ‖unitNormal x - unitNormal y‖ ≤ 2 * ‖x‖⁻¹ * ‖x - y‖ := by
  have hye : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have he : unitNormal x - unitNormal y =
      ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ * (‖y‖ - ‖x‖)) • unitNormal y := by
    simp only [unitNormal, smul_sub, smul_smul]
    have h : ‖x‖⁻¹ * (‖y‖ - ‖x‖) * ‖y‖⁻¹ = ‖x‖⁻¹ - ‖y‖⁻¹ := by
      field_simp
    rw [h, sub_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, unitNormal_norm hy, mul_one, norm_mul, norm_inv, norm_norm,
    Real.norm_eq_abs]
  have h := abs_norm_sub_norm_le y x
  rw [norm_sub_rev] at h
  calc
    _ ≤ ‖x‖⁻¹ * ‖x - y‖ + ‖x‖⁻¹ * ‖x - y‖ :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (norm_nonneg _)))
    _ = _ := by ring

@[expose] public noncomputable def wideAngles (D : ℕ) : Set (Point D) :=
  {θ | 1 / 4 < ‖θ‖ ∧ ‖θ‖ < 4}

@[expose] public noncomputable def narrowAngles (D : ℕ) : Set (Point D) :=
  {θ | 1 / 2 < ‖θ‖ ∧ ‖θ‖ < 2}

public theorem wideAngles_open : IsOpen (wideAngles D) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

public theorem narrowAngles_open : IsOpen (narrowAngles D) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

public theorem narrow_subset_wide : narrowAngles D ⊆ wideAngles D := by
  intro x hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

public theorem angles_buffer {r : ℝ} (hr : r ≤ 1 / 4) {θ : Point D} (hθ : θ ∈ narrowAngles D) :
    Metric.ball θ r ⊆ wideAngles D := by
  intro y hy
  have hd := Metric.mem_ball.1 hy
  rw [dist_eq_norm] at hd
  have h := abs_norm_sub_norm_le y θ
  rw [abs_le] at h
  exact ⟨by linarith [h.1, hθ.1], by linarith [h.2, hθ.2]⟩

private noncomputable def capRectangle (D : ℕ) : Set (ℝ × Point D) :=
  Icc (-(1 / 8)) (1 / 8) ×ˢ Metric.closedBall 0 4

private theorem capRectangle_compact : IsCompact (capRectangle D) :=
  isCompact_Icc.prod (isCompact_closedBall _ _)

private theorem capRectangle_norm {x : ℝ × Point D} (hx : x ∈ capRectangle D) :
    ‖x.1 • x.2‖ ≤ 1 / 2 := by
  have h1 : |x.1| ≤ 1 / 8 := abs_le.mpr hx.1
  have h2 : ‖x.2‖ ≤ 4 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ (1 / 8 : ℝ) * 4 := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
    _ = _ := by norm_num

public theorem cap_coordinates_pb :
    ∃ a b : ℕ → ℕ, ∀ (ν : Point (D + 1)) (e : Point D →ₗᵢ[ℝ] Point (D + 1))
      (U : Set (ℝ × Point D)) (K : ℝ) (r : ℝ), ‖ν‖ = 1 → IsOpen U → 2 ≤ K → r ≤ 1 / 8 →
      U ⊆ Ioo (-r) r ×ˢ wideAngles D →
      PowerBound U K a (fun x => capPoint ν e (x.1 • x.2)) ∧
      PowerBound U K b (slowVector ν e) := by
  let y := fun x : ℝ × Point D => x.1 • x.2
  let s := fun x : ℝ × Point D => √(1 - ‖y x‖ ^ 2)
  let g := fun x : ℝ × Point D => x.1 * ‖x.2‖ ^ 2
  have hy : ContDiff ℝ ∞ y := by unfold y; fun_prop
  have hθ : ContDiff ℝ ∞ (Prod.snd : ℝ × Point D → Point D) := by fun_prop
  have hg : ContDiff ℝ ∞ g := by
    exact contDiff_fst.mul (hθ.norm_sq ℝ)
  have hs0 : ContDiff ℝ ∞ (fun x => 1 - ‖y x‖ ^ 2) := contDiff_const.sub (hy.norm_sq ℝ)
  let V := {x | 0 < 1 - ‖y x‖ ^ 2}
  have hV : IsOpen V := isOpen_lt continuous_const hs0.continuous
  have hs : ContDiffOn ℝ ∞ s V := hs0.contDiffOn.sqrt fun _ hx => ne_of_gt hx
  have hTV : capRectangle D ⊆ V := by
    intro x hx
    exact show 0 < 1 - ‖y x‖ ^ 2 by
      have h := capRectangle_norm hx
      change ‖y x‖ ≤ 1 / 2 at h
      nlinarith [norm_nonneg (y x)]
  obtain ⟨as, has⟩ := compact_pb hV hs capRectangle_compact hTV
  obtain ⟨ay, hay⟩ := compact_pb isOpen_univ hy.contDiffOn capRectangle_compact (subset_univ _)
  obtain ⟨ag, hag⟩ := compact_pb isOpen_univ hg.contDiffOn capRectangle_compact (subset_univ _)
  obtain ⟨aθ, haθ⟩ := compact_pb isOpen_univ hθ.contDiffOn capRectangle_compact (subset_univ _)
  refine ⟨eA (eC as (fun _ => 0)) ay, eA (eC ag (fun _ => 0)) (eC as aθ), ?_⟩
  intro ν e U K r hν hU hK hr hsub
  have hUT : U ⊆ capRectangle D := by
    intro x hx
    rcases hsub hx with ⟨hx1, hx2⟩
    exact ⟨⟨by linarith [hx1.1], hx1.2.le.trans hr⟩,
      by simpa only [Metric.mem_closedBall, dist_zero_right] using hx2.2.le⟩
  have hbn := pb_const (S := U) (K := K) ν hν.le
  have hE : ‖e.toContinuousLinearMap‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun x => by simp
  have hps := has U hUT K hK
  exact ⟨pb_add (pb_smul hps hbn hU hK) (pb_clm _ hE hU (hay U hUT K hK)) hU hK,
    pb_sub (pb_smul (hag U hUT K hK) hbn hU hK)
      (pb_smul hps (pb_clm _ hE hU (haθ U hUT K hK)) hU hK) hU hK⟩

end BoundaryLayers.Ball
