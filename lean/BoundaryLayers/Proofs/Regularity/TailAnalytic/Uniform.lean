/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.RationalLimit.Finite
public import BoundaryLayers.Proofs.Regularity.RationalLimit.Weighted
public import BoundaryLayers.Proofs.Regularity.RationalLimit.Integrability
import BoundaryLayers.Proofs.Regularity.RationalLimit.Depth
import all BoundaryLayers.Proofs.Regularity.BallLimit.Modal
import all BoundaryLayers.Proofs.Regularity.BallLimit.Layer
import all BoundaryLayers.Proofs.Regularity.BallExact.Modal
import all BoundaryLayers.Proofs.Regularity.Graphs.Energy

/-! Cutoff-independent estimates for complex finite layers. -/

open MeasureTheory Set Filter NormedSpace
open scoped Topology

noncomputable section

namespace BoundaryLayers.TailAnalytic

open BallLimit RationalLimit

variable {d m : ℕ}

local notation "Op" => PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)

private theorem modal_boundary_energy {n : Point d} {T : Finset (PhaseMode d)}
    {v h w : PhaseMode d → ℝ → PhaseVec (Fin m)} {e q : PhaseMode d → ℝ → PhaseGrad d m}
    (hm : Modal n T v h w e q) :
    ∑ j ∈ T, (inner ℂ (v j 0) (h j 0)).re ≤
      ∑ j ∈ T, (‖freq n j‖ * ‖v j 0‖ ^ 2 + ‖h j 0‖ ^ 2 / ‖freq n j‖) := by
  refine Finset.sum_le_sum
    (s := T) (f := fun j => (inner ℂ (v j 0) (h j 0)).re)
    (g := fun j => ‖freq n j‖ * ‖v j 0‖ ^ 2 + ‖h j 0‖ ^ 2 / ‖freq n j‖) fun j hj => ?_
  by_cases hz : freq n j = 0
  · rw [(hm.zero j hj hz 0).1, (hm.zero j hj hz 0).2, inner_zero_left, Complex.zero_re]
    positivity
  let p := ‖freq n j‖
  have hp : 0 < p := norm_pos_iff.mpr hz
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  change ‖v j 0‖ * ‖h j 0‖ ≤ p * ‖v j 0‖ ^ 2 + ‖h j 0‖ ^ 2 / p
  have hx : 0 ≤ p * ‖v j 0‖ * ‖h j 0‖ := by positivity
  calc
    _ = (p * ‖v j 0‖ * ‖h j 0‖) / p := by field_simp
    _ ≤ (p ^ 2 * ‖v j 0‖ ^ 2 + ‖h j 0‖ ^ 2) / p := by
      apply div_le_div_of_nonneg_right _ hp.le
      nlinarith only [sq_nonneg (p * ‖v j 0‖ - ‖h j 0‖), hx]
    _ = _ := by field_simp

private theorem bound_modal_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : ℝ → V} (hf : Continuous f) {C κ C' κ' : ℝ}
    (hκ' : 0 < κ') (hpoint : ∀ t ≥ 0, ‖f t‖ ≤ C' * Real.exp (-(κ' * t)))
    (hC : 0 ≤ C) (hκ : 0 < κ)
    (htail : ∀ s ≥ 0, (∫ t in Ioi s, ‖f t‖ ^ 2) ≤ C * Real.exp (-(κ * s)))
    (a : ℝ) :
    ‖∫ t in Ioi (0 : ℝ), Complex.exp (-(Complex.I * ((a * t : ℝ) : ℂ))) • f t‖ ≤
      Real.sqrt C / (1 - Real.exp (-(κ / 2))) := by
  have hLp : MemLp f 2 (volume.restrict (Ioi 0)) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
      (BallLimit.sq_integrable hf hκ' hpoint)
  obtain ⟨_, hb⟩ := integrable_depth_tail hLp hC hκ htail 0 le_rfl
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_smul, Complex.norm_exp, Complex.neg_re, Complex.mul_re,
    Complex.I_re, Complex.ofReal_im, Complex.I_im, zero_mul, mul_zero, sub_zero, neg_zero,
    Real.exp_zero, one_mul, mul_zero, zero_div] at hb ⊢
  simpa only [mul_one] using hb

private theorem local_modal_integrals {n : Point d} {T : Finset (PhaseMode d)}
    {v h w : PhaseMode d → ℝ → PhaseVec (Fin m)} {e q : PhaseMode d → ℝ → PhaseGrad d m}
    (hn : ‖n‖ = 1) (hm : Modal n T v h w e q) {j : PhaseMode d} (hj : j ∈ T)
    (hc : Continuous (w j)) {A κ M : ℝ} (hA : 0 ≤ A) (hκ : 0 < κ)
    (hQ : ∀ t, (∑ k ∈ T, ‖q k t‖ ^ 2) ≤ M ^ 2 * ∑ k ∈ T, ‖e k t‖ ^ 2)
    (hD : ∀ s ≥ 0, (∫ t in Ioi s, ∑ k ∈ T, ‖e k t‖ ^ 2) ≤ A * Real.exp (-(κ * s))) :
    ‖∫ t in Ioi (0 : ℝ), Complex.exp (-(Complex.I * ((phaseA n j * t : ℝ) : ℂ))) • w j t‖ ≤
      Real.sqrt A / (1 - Real.exp (-(κ / 2))) ∧
    ‖∫ t in Ioi (0 : ℝ), Complex.exp (-(Complex.I * ((phaseA n j * t : ℝ) : ℂ))) • q j t‖ ≤
      Real.sqrt (M ^ 2 * A) / (1 - Real.exp (-(κ / 2))) := by
  have hw (t : ℝ) : ‖w j t‖ ≤ ‖e j t‖ := by
    have he := norm_grad_sq hn hm hj t
    nlinarith only [he, sq_nonneg (‖freq n j‖ * ‖v j t‖), norm_nonneg (w j t), norm_nonneg (e j t)]
  obtain ⟨D, σ, hσ, hdec⟩ := hm.decay
  have hcw : Continuous (w j) := hc
  have heI (k) (hk : k ∈ T) := sq_integrable (hm.cont_e k hk) hσ
    (fun t ht => (hdec k hk t ht).2.2.1)
  have hI (s : ℝ) (hs : 0 ≤ s) :
      IntegrableOn (fun t => ∑ k ∈ T, ‖e k t‖ ^ 2) (Ioi s) :=
    IntegrableOn.mono_set (integrable_finsetSum T heI) (Ioi_subset_Ioi hs)
  have hwt (s : ℝ) (hs : 0 ≤ s) :
      (∫ t in Ioi s, ‖w j t‖ ^ 2) ≤ (A) * Real.exp (-(κ * s)) := by
    refine (setIntegral_mono_on ((sq_integrable hcw hσ
      (fun t ht => (hw t).trans (hdec j hj t ht).2.2.1)).mono_set (Ioi_subset_Ioi hs))
      (hI s hs) measurableSet_Ioi (fun t _ => ?_)).trans (hD s hs)
    exact (pow_le_pow_left₀ (norm_nonneg _) (hw t) 2).trans
      (Finset.single_le_sum (fun k _ => sq_nonneg ‖e k t‖) hj)
  have hqt (s : ℝ) (hs : 0 ≤ s) :
      (∫ t in Ioi s, ‖q j t‖ ^ 2) ≤ (M ^ 2 * (A)) * Real.exp (-(κ * s)) := by
    have hh := setIntegral_mono_on ((sq_integrable (hm.cont_q j hj) hσ
      (fun t ht => (hdec j hj t ht).2.2.2)).mono_set (Ioi_subset_Ioi hs))
      ((hI s hs).const_mul (M ^ 2)) measurableSet_Ioi (fun t _ =>
        (Finset.single_le_sum (fun k _ => sq_nonneg ‖q k t‖) hj).trans (hQ t))
    rw [integral_const_mul] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left (hD s hs) (sq_nonneg M)).trans_eq (by ring))
  have hW := bound_modal_integral hcw hσ (fun t ht => (hw t).trans (hdec j hj t ht).2.2.1)
    hA hκ hwt (phaseA n j)
  have hQ := bound_modal_integral (hm.cont_q j hj) hσ (fun t ht => (hdec j hj t ht).2.2.2)
    (mul_nonneg (sq_nonneg M) hA) hκ hqt (phaseA n j)
  exact ⟨hW, hQ⟩

/-- The rotated integrals of each component are bounded by the boundary energy,
with constants independent of the number of modes. -/
public theorem uniform_rotated_integrals {n : Point d} (hn : ‖n‖ = 1) {γ ell M : ℝ}
    (hγ : 0 < γ) (hell : 0 < ell) (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ (L : Op) (T : Finset (PhaseMode d)), PhaseAccretive ell M L →
      (∀ j ∈ T, freq n j ≠ 0 → γ ≤ ‖freq n j‖) →
      ∀ (v h w : PhaseMode d → ℝ → PhaseVec (Fin m)) (e q : PhaseMode d → ℝ → PhaseGrad d m),
        Modal n T v h w e q →
        (∀ t, ∀ k ∈ T, q k t = L (arrayExtend T _ (WithLp.toLp 2 fun j : T => e j.1 t)) k) →
        (∀ k ∈ T, Continuous (w k)) →
        let B := ∑ j ∈ T, (‖freq n j‖ * ‖v j 0‖ ^ 2 + ‖h j 0‖ ^ 2 / ‖freq n j‖)
        ∀ j ∈ T, ‖∫ t in Ioi (0 : ℝ), Complex.exp (-(Complex.I * ((phaseA n j * t : ℝ) : ℂ))) •
            w j t‖ ≤ C * Real.sqrt B ∧
          ‖∫ t in Ioi (0 : ℝ), Complex.exp (-(Complex.I * ((phaseA n j * t : ℝ) : ℂ))) •
            q j t‖ ≤ C * Real.sqrt B := by
  let κ := 2 * γ * ell / (1 + M ^ 2)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hd : 0 ≤ 1 - Real.exp (-(κ / 2)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  let C := max 1 M * Real.sqrt ell⁻¹ / (1 - Real.exp (-(κ / 2)))
  have hmax : 0 ≤ max 1 M := zero_le_one.trans (le_max_left _ _)
  refine ⟨C, div_nonneg (mul_nonneg hmax (Real.sqrt_nonneg _)) hd, ?_⟩
  intro L T hL hgap v h w e q hm hrep hc B j hj
  have hQ (t : ℝ) := (modal_coercivity L T hL hrep t).1
  have hE (t : ℝ) := (modal_coercivity L T hL hrep t).2
  have hb₀ : 0 ≤ B := by
    dsimp only [B]
    apply Finset.sum_nonneg
    intro k _
    positivity
  have hJ : ∑ k ∈ T, (inner ℂ (v k 0) (h k 0)).re ≤ B := modal_boundary_energy hm
  have hD (s : ℝ) (hs : 0 ≤ s) :
      (∫ t in Ioi s, ∑ k ∈ T, ‖e k t‖ ^ 2) ≤ (ell⁻¹ * B) * Real.exp (-(κ * s)) := by
    have heD := energy_depth hn hm hγ hell hgap (fun t _ => hQ t) (fun t _ => hE t) s hs
    have heD' := heD.trans (mul_le_mul_of_nonneg_left hJ (Real.exp_pos _).le)
    have hb := (le_div_iff₀ hell).mpr (by simpa only [mul_comm ell] using heD' :
      (∫ t in Ioi s, ∑ k ∈ T, ‖e k t‖ ^ 2) * ell ≤ Real.exp (-(κ * s)) * B)
    simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hb
  obtain ⟨hW, hF⟩ := local_modal_integrals hn hm hj (hc j hj)
    (mul_nonneg (inv_nonneg.mpr hell.le) hb₀) hκ hQ hD
  refine ⟨hW.trans ?_, hF.trans ?_⟩
  · rw [Real.sqrt_mul (inv_nonneg.mpr hell.le)]
    dsimp only [C]
    rw [div_mul_eq_mul_div, mul_assoc (max 1 M)]
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (le_max_left 1 M)) hd
  · rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM, Real.sqrt_mul (inv_nonneg.mpr hell.le)]
    dsimp only [C]
    rw [div_mul_eq_mul_div, mul_assoc (max 1 M)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 M)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) hd

end BoundaryLayers.TailAnalytic
