/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Ball.Output
import all BoundaryLayers.Proofs.Regularity.GraphFamily.Main
import BoundaryLayers.Proofs.Regularity.Graphs.Energy
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! Holomorphic continuation of the decaying graph. -/

open ContinuousLinearMap Filter
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.TailAnalytic

open RegGraphFamily

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [CompleteSpace U] [FiniteDimensional ℂ U]

local notation "End" => U →L[ℂ] U
local notation "PairEnd" => (U × U) →L[ℂ] (U × U)

private def graphEquation (p : PairEnd × End) : End :=
  blockD p.1 + blockT p.1 * p.2 - p.2 * (blockB p.1 + blockC p.1 * p.2)

private def graphJacobian (M : PairEnd) (X : End) : End →L[ℂ] End :=
  let mul := ContinuousLinearMap.mul ℂ End
  mul (blockT M) - mul.flip (blockB M + blockC M * X) -
    (mul X).comp (mul (blockC M))

omit [CompleteSpace U] [FiniteDimensional ℂ U] in
private theorem graphJacobian_apply (M : PairEnd) (X Z : End) :
    graphJacobian M X Z =
      blockT M * Z - Z * blockB M - Z * blockC M * X - X * blockC M * Z := by
  change blockT M * Z - Z * (blockB M + blockC M * X) - X * (blockC M * Z) = _
  noncomm_ring

omit [CompleteSpace U] [FiniteDimensional ℂ U] in
private theorem graphEquation_partial (M : PairEnd) (X : End) :
    HasFDerivAt (fun Z : End => graphEquation (M, Z)) (graphJacobian M X) X := by
  have hid := hasFDerivAt_id (𝕜 := ℂ) X
  have h := (hid.const_mul (blockT M)).const_add (blockD M)
  have h' := (hid.const_mul (blockC M)).const_add (blockB M)
  refine (h.sub (hid.mul' h')).congr_fderiv ?_
  ext Z : 1
  rw [graphJacobian_apply]
  change blockT M * Z - (X * (blockC M * Z) + Z * (blockB M + blockC M * X)) = _
  noncomm_ring

omit [CompleteSpace U] [FiniteDimensional ℂ U] in
private theorem eventually_graphDissipative {K : ℝ} {M : PairEnd} (hK : 2 ≤ K)
    (hM : GraphDissipative K⁻¹ K M) :
    ∀ᶠ N in 𝓝 M, GraphDissipative (2 * K)⁻¹ (2 * K) N := by
  have hp : 0 < K := by linarith
  have hr : 0 < (4 * K)⁻¹ := by positivity
  filter_upwards [Metric.ball_mem_nhds M hr] with N hN
  have hdiff : ‖N - M‖ ≤ (4 * K)⁻¹ := by
    rw [← dist_eq_norm N M]
    exact (Metric.mem_ball.mp hN).le
  have hsmall : (4 * K)⁻¹ ≤ K := by
    calc
      _ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      _ ≤ K := by linarith
  refine ⟨?_, fun z => ?_⟩
  · calc
      ‖N‖ = ‖M + (N - M)‖ := by rw [add_sub_cancel]
      _ ≤ ‖M‖ + ‖N - M‖ := norm_add_le M (N - M)
      _ ≤ 2 * K := by linarith only [hM.1, hdiff, hsmall]
  · let w := (N - M) z
    have hw : ‖w‖ ≤ (4 * K)⁻¹ * ‖z‖ := (N - M).le_of_opNorm_le hdiff z
    have h₁ := (re_inner_le_norm (𝕜 := ℂ) w.1 z.2).trans
      (mul_le_mul_of_nonneg_right (norm_fst_le w) (norm_nonneg z.2))
    have h₂ := (re_inner_le_norm (𝕜 := ℂ) z.1 w.2).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le w) (norm_nonneg z.1))
    change (inner ℂ w.1 z.2).re ≤ _ at h₁
    change (inner ℂ z.1 w.2).re ≤ _ at h₂
    have hz : ‖z‖ ≤ ‖z.1‖ + ‖z.2‖ := max_le_iff.mpr
      ⟨le_add_of_nonneg_right (norm_nonneg _), le_add_of_nonneg_left (norm_nonneg _)⟩
    have hbound : ‖w‖ * ‖z.2‖ + ‖z.1‖ * ‖w‖ ≤
        (2 * K)⁻¹ * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
      rw [mul_comm ‖z.1‖, ← mul_add]
      calc
        _ ≤ ((4 * K)⁻¹ * (‖z.1‖ + ‖z.2‖)) * (‖z.2‖ + ‖z.1‖) := by
          gcongr
          exact hw.trans (mul_le_mul_of_nonneg_left hz hr.le)
        _ ≤ (4 * K)⁻¹ * (2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) := by
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ hr.le
          nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖)]
        _ = _ := by field_simp; ring
    have hNw : N z = M z + w := by simp [w]
    rw [hNw]
    simp only [Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right, Complex.add_re]
    have hk : K⁻¹ = (2 * K)⁻¹ + (2 * K)⁻¹ := by field_simp; ring
    have hm := hM.2 z
    rw [hk] at hm
    linarith only [hm, h₁, h₂, hbound,
      add_mul ((2 * K)⁻¹) ((2 * K)⁻¹) (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)]

/-- The forward graph is holomorphic on the open set of strictly dissipative generators. -/
public theorem analyticAt_forwardGraph {K : ℝ} {M : PairEnd} (hK : 2 ≤ K)
    (hM : GraphDissipative K⁻¹ K M) :
    AnalyticAt ℂ forwardGraph M := by
  obtain ⟨c, hc⟩ := RegGraphSplit.proof
  obtain ⟨X, _, Y, _, Z, hX, hY, hInv, hNX, _, hNY, _, hNZ, hsign, hexp⟩ :=
    hc U K M hK hM
  let R := K ^ c
  have hR : 0 < R := pow_pos (by linarith) _
  have hleft : (-Z) * (Y - X) = 1 := by
    ext u
    change -(Z (Y u - X u)) = u
    rw [← neg_sub, map_neg, neg_neg]
    exact (hInv u).2.2.2.2.1
  have hright : (Y - X) * (-Z) = 1 := by
    ext u
    change Y (-Z u) - X (-Z u) = u
    rw [map_neg, map_neg, neg_sub_neg]
    exact (hInv u).2.2.2.2.2
  have hinj : Function.Injective (graphJacobian M X) := by
    apply (injective_iff_map_eq_zero (graphJacobian M X).toLinearMap).2
    intro W hW
    have hb := linearization_bound M X Y (-Z) hX hY hleft hright hR hNX hNY
      (by simpa only [norm_neg] using hNZ)
      (fun t ht => (hexp t ht).2) (fun t ht => (hexp t ht).1) W
    rw [← graphJacobian_apply] at hb
    change graphJacobian M X W = 0 at hW
    simpa [hW] using hb
  let e := (LinearEquiv.ofInjectiveEndo (graphJacobian M X).toLinearMap hinj).toContinuousLinearEquiv
  have hCd : ContDiffAt ℂ ω (graphEquation (U := U)) (M, X) := by
    unfold graphEquation
    fun_prop
  have hpartial : (fderiv ℂ graphEquation (M, X)).comp (inr ℂ PairEnd End) =
      graphJacobian M X := by
    have hi : HasFDerivAt (fun W : End => (M, W)) (inr ℂ PairEnd End) X := by
      exact hasFDerivAt_prodMk_right (𝕜 := ℂ) M X
    exact ((hCd.differentiableAt (by simp)).hasFDerivAt.comp X hi).unique
      (graphEquation_partial M X)
  have hI : ((fderiv ℂ graphEquation (M, X)).comp (inr ℂ PairEnd End)).IsInvertible := by
    rw [hpartial]
    exact ⟨e, rfl⟩
  let ψ := hCd.implicitFunction (by simp) hI
  have hψ : ContDiffAt ℂ ω ψ M := hCd.contDiffAt_implicitFunction (by simp) hI
  have hψ₀ : ψ M = X := hCd.implicitFunction_apply_self (by simp) hI
  have hψeq : ∀ᶠ N in 𝓝 M, graphEquation (N, ψ N) = 0 :=
    (hCd.eventually_apply_implicitFunction (by simp) hI).mono fun N hN =>
      hN.trans ((invariant_iff M X).mp hX)
  have hclose : ∀ᶠ N in 𝓝 M, ‖ψ N - X‖ < R⁻¹ := by
    have ht := hψ.continuousAt
    rw [ContinuousAt, hψ₀] at ht
    filter_upwards [ht.eventually (Metric.ball_mem_nhds X (inv_pos.mpr hR))] with N hN
    simpa only [Metric.mem_ball, dist_eq_norm] using hN
  apply hψ.analyticAt.congr
  filter_upwards [eventually_graphDissipative hK hM, hψeq, hclose] with N hN heq hclose
  exact (Ball.forwardGraph_eq (by linarith : 2 ≤ 2 * K) hN ((invariant_iff N (ψ N)).mpr heq)
    (nearby_positive (fun u => (hsign u).1) hclose.le)).symm

end BoundaryLayers.TailAnalytic
