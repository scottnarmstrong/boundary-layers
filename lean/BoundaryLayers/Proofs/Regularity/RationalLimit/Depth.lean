/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.BallLimit.Modal
import all BoundaryLayers.Proofs.Regularity.BallLimit.Modal

/-! Exponential depth estimates. -/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace BoundaryLayers.RationalLimit

open BallLimit

variable {d m : ℕ} {n : Point d} {T : Finset (PhaseMode d)}
  {v h w : PhaseMode d → ℝ → PhaseVec (Fin m)}
  {e q : PhaseMode d → ℝ → PhaseGrad d m}

private theorem energy_deriv (hm : Modal n T v h w e q) (t : ℝ) :
    HasDerivAt (fun s => ∑ k ∈ T, (inner ℂ (v k s) (h k s)).re)
      (-(∑ k ∈ T, (inner ℂ (e k t) (q k t)).re)) t := by
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro k hk
  by_cases hb : freq n k = 0
  · have hv : (fun s => (inner ℂ (v k s) (h k s)).re) = fun _ => (0 : ℝ) := by
      funext s
      rw [(hm.zero k hk hb s).1, inner_zero_left, Complex.zero_re]
    rw [hv, hm.grad k hk t, hb, phaseNormal_zero_left, smul_zero, zero_sub, inner_neg_left,
      inner_phaseNormal, hm.contr k hk t, (hm.zero k hk hb t).2, inner_zero_right,
      neg_zero, Complex.zero_re, neg_zero]
    exact hasDerivAt_const t 0
  · refine (hasDerivAt_re_inner (hm.dv k hk hb t) (hm.deta k hk hb t)).congr_deriv ?_
    have he : inner ℂ (e k t) (q k t) =
        -(inner ℂ (v k t) (Complex.I • phaseContract (freq n k) (q k t))) -
          inner ℂ (w k t) (h k t) := by
      rw [hm.grad k hk t, inner_sub_left, inner_phaseNormal n, hm.contr k hk t,
        inner_smul_left, inner_phaseNormal, inner_smul_right, Complex.conj_I, neg_mul]
    rw [he, inner_add_left, inner_add_right, Complex.add_re, Complex.add_re, Complex.sub_re,
      Complex.neg_re]
    linear_combination phase_cancel (phaseA n k) (v k t) (h k t)

private theorem energy_le_gradient (hn : ‖n‖ = 1) (hm : Modal n T v h w e q)
    {γ M : ℝ} (hγ : 0 < γ)
    (hgap : ∀ k ∈ T, freq n k ≠ 0 → γ ≤ ‖freq n k‖) (t : ℝ)
    (hQ : (∑ k ∈ T, ‖q k t‖ ^ 2) ≤ M ^ 2 * ∑ k ∈ T, ‖e k t‖ ^ 2) :
    ∑ k ∈ T, (inner ℂ (v k t) (h k t)).re ≤
      ((1 + M ^ 2) / (2 * γ)) * ∑ k ∈ T, ‖e k t‖ ^ 2 := by
  have hpoint (k : PhaseMode d) (hk : k ∈ T) :
      2 * γ * (inner ℂ (v k t) (h k t)).re ≤ ‖e k t‖ ^ 2 + ‖q k t‖ ^ 2 := by
    by_cases hb : freq n k = 0
    · rw [(hm.zero k hk hb t).1, inner_zero_left, Complex.zero_re, mul_zero]
      positivity
    · have hev : γ * ‖v k t‖ ≤ ‖e k t‖ := by
        have h := norm_grad_sq hn hm hk t
        refine (mul_le_mul_of_nonneg_right (hgap k hk hb) (norm_nonneg _)).trans ?_
        apply le_of_sq_le_sq _ (norm_nonneg _)
        rw [h]
        exact le_add_of_nonneg_right (sq_nonneg _)
      have hh : ‖h k t‖ ≤ ‖q k t‖ := by
        rw [← hm.contr k hk t]
        simpa only [hn, one_mul] using norm_phaseContract_le n (q k t)
      have hi : (inner ℂ (v k t) (h k t)).re ≤ ‖v k t‖ * ‖h k t‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      calc
        _ ≤ 2 * (‖e k t‖ * ‖q k t‖) := by
          have ha := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2 * γ by positivity)
          have hb' := mul_le_mul hev hh (norm_nonneg _) (norm_nonneg _)
          nlinarith only [ha, hb']
        _ ≤ _ := by simpa only [mul_assoc] using two_mul_le_add_sq ‖e k t‖ ‖q k t‖
  have hs := Finset.sum_le_sum hpoint
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (show 0 < 2 * γ by positivity)).mpr
  calc
    _ = _ := by ring
    _ ≤ _ := hs.trans (add_le_add_right hQ _)
    _ = _ := by ring

/-- The decay rate depends on the tangential gap and the bounds for the coefficient. -/
public theorem energy_depth (hn : ‖n‖ = 1) (hm : Modal n T v h w e q)
    {γ ell M : ℝ} (hγ : 0 < γ) (hell : 0 < ell)
    (hgap : ∀ k ∈ T, freq n k ≠ 0 → γ ≤ ‖freq n k‖)
    (hQ : ∀ t ≥ 0, (∑ k ∈ T, ‖q k t‖ ^ 2) ≤ M ^ 2 * ∑ k ∈ T, ‖e k t‖ ^ 2)
    (hE : ∀ t ≥ 0, ell * (∑ k ∈ T, ‖e k t‖ ^ 2) ≤
      ∑ k ∈ T, (inner ℂ (e k t) (q k t)).re) (s : ℝ) (hs : 0 ≤ s) :
    let κ := 2 * γ * ell / (1 + M ^ 2)
    ell * (∫ t in Ioi s, ∑ k ∈ T, ‖e k t‖ ^ 2) ≤
      Real.exp (-(κ * s)) * ∑ k ∈ T, (inner ℂ (v k 0) (h k 0)).re := by
  intro κ
  let J := fun t => ∑ k ∈ T, (inner ℂ (v k t) (h k t)).re
  let B := fun t => ∑ k ∈ T, (inner ℂ (e k t) (q k t)).re
  have hJ (t : ℝ) : HasDerivAt J (-B t) t := energy_deriv hm t
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hA (t : ℝ) (ht : 0 ≤ t) : κ * J t ≤ B t := by
    calc
      _ ≤ κ * (((1 + M ^ 2) / (2 * γ)) * ∑ k ∈ T, ‖e k t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (energy_le_gradient hn hm hγ hgap t (hQ t ht)) hκ.le
      _ = ell * ∑ k ∈ T, ‖e k t‖ ^ 2 := by
        dsimp [κ]
        field_simp
      _ ≤ _ := hE t ht
  let P := fun t => Real.exp (κ * t) * J t
  have hP (t : ℝ) : HasDerivAt P
      (Real.exp (κ * t) * (κ * J t - B t)) t := by
    have hd := (((hasDerivAt_id t).const_mul κ).exp).mul (hJ t)
    refine hd.congr_deriv ?_
    simp only [id_eq, mul_one]
    ring
  have hmon : AntitoneOn P (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt).continuousOn
    · exact fun t _ => (hP t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hP t).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hA t (interior_subset ht)))
  have hJs : J s ≤ Real.exp (-(κ * s)) * J 0 := by
    have hh := hmon (show (0 : ℝ) ∈ Ici 0 from le_rfl) hs hs
    change Real.exp (κ * s) * J s ≤ Real.exp (κ * 0) * J 0 at hh
    rw [mul_zero, Real.exp_zero, one_mul] at hh
    rw [Real.exp_neg]
    exact (le_inv_mul_iff₀ (Real.exp_pos _)).2 hh
  obtain ⟨C, a, ha, hdec⟩ := hm.decay
  have hlim : Tendsto J atTop (𝓝 0) := by
    have hk (k : PhaseMode d) (hk : k ∈ T) :
        Tendsto (fun t => (inner ℂ (v k t) (h k t)).re) atTop (𝓝 0) := by
      have hh := (tendsto_of_exp ha fun t ht => (hdec k hk t ht).1).inner (𝕜 := ℂ)
        (tendsto_of_exp ha fun t ht => (hdec k hk t ht).2.1)
      rw [inner_zero_left] at hh
      exact (Complex.continuous_re.tendsto 0).comp hh
    simpa [J] using tendsto_finsetSum T hk
  have hiE (k : PhaseMode d) (hk : k ∈ T) := sq_integrable (hm.cont_e k hk) ha
    (fun t ht => (hdec k hk t ht).2.2.1)
  have hiQ (k : PhaseMode d) (hk : k ∈ T) := sq_integrable (hm.cont_q k hk) ha
    (fun t ht => (hdec k hk t ht).2.2.2)
  have hiB : IntegrableOn B (Ioi 0) := by
    apply integrable_finsetSum
    intro k hk
    refine (Integrable.mono' ((hiE k hk).add (hiQ k hk))
      (Complex.continuous_re.comp ((hm.cont_e k hk).inner (hm.cont_q k hk))).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_))
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_)
    change _ ≤ ‖e k t‖ ^ 2 + ‖q k t‖ ^ 2
    nlinarith [two_mul_le_add_sq ‖e k t‖ ‖q k t‖, norm_nonneg (e k t), norm_nonneg (q k t)]
  have hBs := hiB.mono_set (Ioi_subset_Ioi hs)
  have hInt := integral_Ioi_of_hasDerivAt_of_tendsto' (a := s) (fun t _ => hJ t) hBs.neg hlim
  rw [integral_neg, zero_sub, neg_inj] at hInt
  have hi : IntegrableOn (fun t => ell * ∑ k ∈ T, ‖e k t‖ ^ 2) (Ioi 0) :=
    (integrable_finsetSum T hiE).const_mul ell
  rw [← integral_const_mul]
  refine (setIntegral_mono_on (hi.mono_set (Ioi_subset_Ioi hs)) hBs measurableSet_Ioi ?_).trans ?_
  · intro t ht
    exact hE t (hs.trans ht.le)
  · exact hInt.trans_le hJs

end BoundaryLayers.RationalLimit
