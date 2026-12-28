/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Analytic
public import BoundaryLayers.Defs.Phase.Layer
import all BoundaryLayers.Proofs.Regularity.CellAnalytic.Main
import BoundaryLayers.Proofs.Expansion.Decay.Interior
import BoundaryLayers.Proofs.Expansion.Decay.Forced

/-! Affine Fourier multipliers on a complex disk. -/

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology

noncomputable section

namespace BoundaryLayers.TailAnalytic

variable {d m : ℕ}

local notation "Op" => PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)

public theorem affineSmooth {A B : Coeff d m} (hA : SmoothCoefficients A)
    (hB : SmoothCoefficients B) (eta : ℝ) : SmoothCoefficients (affineFamily A B eta) :=
  CellAnalytic.family_smooth A B hA hB eta

private theorem accretive_perturb {A H : Op} {ell M : ℝ}
    (hA : PhaseAccretive ell M A) (hh : ‖H‖ ≤ ell / 2) :
    PhaseAccretive (ell / 2) (M + ell / 2) (A + H) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add hA.1 hh), fun x => ?_⟩
  have h := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm x (H x)).trans
      (mul_le_mul_of_nonneg_left (H.le_of_opNorm_le hh x) (norm_nonneg x))))
  simp only [add_apply, inner_add_right, Complex.add_re]
  nlinarith only [h, hA.2 x]

private theorem accretive_disk (A B : Op) {ell a : ℝ} (he : 0 < ell)
    (hA : ∀ x, ell * ‖x‖ ^ 2 ≤ (inner ℂ x (A x)).re) :
    ∃ r > 0, ∃ M ≥ 0, ∀ z ∈ Metric.ball (a : ℂ) r,
      PhaseAccretive (ell / 2) M (A + (z - (a : ℂ)) • B) := by
  let r := ell / (2 * (1 + ‖B‖))
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r, hr, ‖A‖ + ell / 2, by positivity, fun z hz => ?_⟩
  have hzn := (Metric.mem_ball.mp hz).le
  rw [dist_eq_norm] at hzn
  apply accretive_perturb (M := ‖A‖) ⟨le_rfl, hA⟩
  rw [norm_smul]
  calc
    _ ≤ r * ‖B‖ := mul_le_mul_of_nonneg_right hzn (norm_nonneg _)
    _ ≤ r * (1 + ‖B‖) := by gcongr; linarith
    _ = _ := by dsimp [r]; field_simp

/-- The two Fourier multipliers are analytic, uniformly accretive, and related by the same
diagonal phase weights for complex parameters. -/
public theorem affine_operators (A B : Coeff d m) (hA : SmoothCoefficients A)
    (hB : SmoothCoefficients B) {ell a : ℝ} (he : Elliptic ell (affineFamily A B a)) (s : ℤ) :
    ∃ eps : ℝ, 0 < eps ∧ eps ≤ 1 ∧ ∃ L Ls : ℂ → Op, ∃ r > 0, ∃ M M' : ℝ,
      0 ≤ M ∧ 0 ≤ M' ∧
      AnalyticOnNhd ℂ L univ ∧
      (∀ z ∈ Metric.ball (a : ℂ) r, PhaseAccretive (ell / 4) M (L z) ∧
        PhaseAccretive (ell / 4) M' (Ls z)) ∧
      (∀ eta : ℝ, PhaseKernelRep (affineFamily A B eta) 1 0 (L eta)) ∧
      ∀ z (j k : PhaseMode d) x,
        Ls z (lp.single 2 j x) k =
          (phaseWeight eps s k / phaseWeight eps s j) • L z (lp.single 2 j x) k := by
  obtain ⟨eps₀, _, _, C, D, hC, hu⟩ := CellAnalytic.analytic_kernel A B hA hB he 0
  obtain ⟨eps, heps, heps₁, Cs, Ds, hCs, hs⟩ := CellAnalytic.analytic_kernel A B hA hB he s
  let L (z : ℂ) := C + (z - (a : ℂ)) • D
  let Ls (z : ℂ) := Cs + (z - (a : ℂ)) • Ds
  obtain ⟨r₀, hr₀, M, hM, h₀⟩ := accretive_disk C D (a := a)
    (by have := he.1; positivity : 0 < ell / 2) hC
  obtain ⟨r₁, hr₁, M', hM', h₁⟩ := accretive_disk Cs Ds (a := a)
    (by have := he.1; positivity : 0 < ell / 2) hCs
  have hsmul (t : ℝ) (E : Op) : (t : ℂ) • E = t • E := by
    ext x : 1
    change (t : ℂ) • E x = t • E x
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) t (E x)).symm
  have hLR (eta : ℝ) : L eta = C + (eta - a) • D := by
    dsimp only [L]
    rw [← Complex.ofReal_sub, hsmul]
  have hLsR (eta : ℝ) : Ls eta = Cs + (eta - a) • Ds := by
    dsimp only [Ls]
    rw [← Complex.ofReal_sub, hsmul]
  have hreal (eta : ℝ) : PhaseKernelRep (affineFamily A B eta) 1 0 (L eta) := by
    simpa only [hLR, PhaseKernelRep, phaseWeight, zpow_zero] using hu eta
  have hrealS (eta : ℝ) : PhaseKernelRep (affineFamily A B eta) eps s (Ls eta) := by
    simpa only [hLsR] using hs eta
  refine ⟨eps, heps, heps₁, L, Ls, min r₀ r₁, lt_min hr₀ hr₁, M, M', hM, hM', ?_, ?_, hreal, ?_⟩
  · intro z _
    exact analyticAt_const.add ((analyticAt_id.sub analyticAt_const).smul analyticAt_const)
  · intro z hz
    rw [Metric.mem_ball, lt_min_iff] at hz
    rw [show ell / 4 = ell / 2 / 2 by ring]
    exact ⟨h₀ z (Metric.mem_ball.mpr hz.1), h₁ z (Metric.mem_ball.mpr hz.2)⟩
  · intro z j k x
    let c := phaseWeight eps s k / phaseWeight eps s j
    have H (eta : ℝ) : Ls eta (lp.single 2 j x) k = c • L eta (lp.single 2 j x) k := by
      rw [hrealS, hreal]
      simp [c, phaseWeight]
    have hbase : Cs (lp.single 2 j x) k = c • C (lp.single 2 j x) k := by
      have hzero (E D : Op) : E + (0 : ℂ) • D = E := by
        ext u : 1
        rw [add_apply, smul_apply, zero_smul, add_zero]
      have h := H a
      dsimp only [L, Ls] at h
      rwa [sub_self, hzero, hzero] at h
    have hpert : Ds (lp.single 2 j x) k = c • D (lp.single 2 j x) k := by
      have h := H (a + 1)
      have hcen : a + 1 - a = 1 := by ring
      simp only [hLsR, hLR, hcen, one_smul ℝ, add_apply, lp.coeFn_add, Pi.add_apply, smul_add, hbase] at h
      exact add_left_cancel h
    simp only [Ls, L, add_apply, smul_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
      Pi.smul_apply, smul_add, hbase, hpert]
    rw [smul_comm c]

private theorem bound_energyForm (B : Coeff d m) (hB : SmoothCoefficients B) :
    ∃ C ≥ 0, ∀ y ξ, |energyForm B y ξ| ≤ C * gradientNormSq ξ := by
  obtain ⟨M, hM, hMb⟩ := Decay.exists_coefficientBound hB 0
  let C := (d : ℝ) ^ 2 * (m : ℝ) ^ 2 * M
  refine ⟨C, by dsimp [C]; positivity, fun y ξ => ?_⟩
  have hA (i j : Fin d) (α β : Fin m) : |B y i j α β| ≤ M := by
    simpa [Real.norm_eq_abs] using Decay.coefficientBound_global hB hMb 0 le_rfl y i j α β
  have hξ (i : Fin d) (α : Fin m) : (ξ i α) ^ 2 ≤ gradientNormSq ξ := by
    exact (Finset.single_le_sum (fun β _ => sq_nonneg (ξ i β)) (Finset.mem_univ α)).trans
      (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun β _ => sq_nonneg (ξ j β))
        (Finset.mem_univ i))
  have hij (i j : Fin d) (α β : Fin m) : |ξ i α * ξ j β| ≤ gradientNormSq ξ := by
    rw [abs_mul]
    nlinarith only [hξ i α, hξ j β, sq_nonneg (|ξ i α| - |ξ j β|),
      sq_abs (ξ i α), sq_abs (ξ j β)]
  unfold energyForm
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hle (i : Fin d) : |∑ j, ∑ α, ∑ β, ξ i α * B y i j α β * ξ j β| ≤
      ∑ j : Fin d, ∑ α : Fin m, ∑ β : Fin m, M * gradientNormSq ξ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_)
    rw [mul_right_comm, abs_mul, mul_comm]
    exact mul_le_mul (hA i j α β) (hij i j α β) (abs_nonneg _) hM
  refine (Finset.sum_le_sum fun i _ => hle i).trans_eq ?_
  simp [C, pow_two]
  ring

/-- The real affine family remains elliptic on a neighborhood. -/
public theorem eventually_elliptic (A B : Coeff d m) (hB : SmoothCoefficients B)
    {ell a : ℝ} (he : Elliptic ell (affineFamily A B a)) :
    ∃ ell' > 0, ∀ᶠ eta : ℝ in 𝓝 a, Elliptic ell' (affineFamily A B eta) := by
  obtain ⟨C, hC, hb⟩ := bound_energyForm B hB
  let ell' := min (ell / 2) (ell⁻¹ + ell / 2)⁻¹
  have he' : 0 < ell' := by have := he.1; dsimp [ell']; positivity
  let r := ell / (2 * (1 + C))
  have hr : 0 < r := by have := he.1; dsimp [r]; positivity
  refine ⟨ell', he', ?_⟩
  filter_upwards [Metric.ball_mem_nhds a hr] with eta heta
  have hdist : |eta - a| ≤ r := by
    simpa only [dist_eq_norm, Real.norm_eq_abs] using (Metric.mem_ball.mp heta).le
  have hsmall : |eta - a| * C ≤ ell / 2 := calc
    _ ≤ r * C := mul_le_mul_of_nonneg_right hdist hC
    _ ≤ r * (1 + C) := by gcongr; linarith
    _ = _ := by dsimp [r]; field_simp
  refine ⟨he', fun y ξ => ?_⟩
  have hξ : 0 ≤ gradientNormSq ξ := by unfold gradientNormSq; positivity
  have heq : energyForm (affineFamily A B eta) y ξ =
      energyForm (affineFamily A B a) y ξ + (eta - a) * energyForm B y ξ := by
    unfold energyForm
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro α _
    apply Finset.sum_congr rfl; intro β _
    change ξ i α * (A y i j α β + eta * B y i j α β) * ξ j β =
      ξ i α * (A y i j α β + a * B y i j α β) * ξ j β +
        (eta - a) * (ξ i α * B y i j α β * ξ j β)
    ring
  have hpert : |(eta - a) * energyForm B y ξ| ≤ (ell / 2) * gradientNormSq ξ := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (hb y ξ) (abs_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsmall hξ
  have hup : ell⁻¹ + ell / 2 ≤ ell'⁻¹ := by
    have h := inv_anti₀ he' (min_le_right (ell / 2) (ell⁻¹ + ell / 2)⁻¹)
    simpa only [inv_inv] using h
  rw [heq]
  constructor
  · have hlow := mul_le_mul_of_nonneg_right (min_le_left (ell / 2) (ell⁻¹ + ell / 2)⁻¹) hξ
    linarith only [hlow, (he.2 y ξ).1, neg_le_of_abs_le hpert]
  · have hhi := mul_le_mul_of_nonneg_right hup hξ
    linarith only [hhi, (he.2 y ξ).2, le_of_abs_le hpert,
      add_mul ell⁻¹ (ell / 2) (gradientNormSq ξ)]

end BoundaryLayers.TailAnalytic
