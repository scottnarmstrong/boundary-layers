/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Ball.Arrays

/-! Layer identities for the finite ball. -/

namespace BoundaryLayers.Ball

variable {d m : ℕ}

public theorem normal_inner (n b : Point d) (u v : PhaseVec (Fin m)) :
    inner ℂ (normalMap n u) (normalMap b v) =
      (inner ℝ n b : ℂ) * inner ℂ u v := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change inner ℂ ((n i : ℂ) * u j) ((b i : ℂ) * v j) =
    (inner ℝ (n i) (b i) : ℂ) * inner ℂ (u j) (v j)
  simp [RCLike.inner_apply, Complex.ofReal_mul]
  ring

public theorem normal_norm (n : Point d) (u : PhaseVec (Fin m)) :
    ‖normalMap n u‖ = ‖n‖ * ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  change ‖phaseNormal n u‖ ^ 2 = _
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_mul]
  simp only [phaseNormal, PiLp.toLp_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, Finset.mul_sum]

public theorem normalMap_norm_le (n : Point d) :
    ‖normalMap (m := m) n‖ ≤ ‖n‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => (normal_norm n u).le

public theorem mem_modeBall_norm {R : ℕ} {k : PhaseMode d} (hk : k ∈ modeBall d R) :
    ‖lattice k‖ ≤ R := (Finset.mem_filter.mp hk).2

private theorem inner_project (n v : Point d) (hn : ‖n‖ = 1) :
    inner ℝ n (project n v) = 0 := by
  rw [project, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
  ring

private theorem norm_project_le (n v : Point d) (hn : ‖n‖ = 1) :
    ‖project n v‖ ≤ 2 * ‖v‖ := by
  calc
    _ ≤ ‖v‖ + ‖inner ℝ n v • n‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_smul, hn, mul_one, Real.norm_eq_abs, two_mul]
      exact add_le_add_right (by simpa only [hn, one_mul] using abs_real_inner_le_norm n v) _

public theorem phaseFreq_norm (k : PhaseMode d) : ‖phaseFreq k‖ = 2 * Real.pi * ‖lattice k‖ := by
  rw [phaseFreq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

variable (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
  (R : ℕ) (S : Finset (PhaseMode d)) (n : Point d)

private theorem imaginary_skew {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a : ℝ) (u v : H) :
    inner ℂ ((Complex.I * (a : ℂ)) • u) v =
      -inner ℂ u ((Complex.I * (a : ℂ)) • v) := by
  rw [inner_smul_left, inner_smul_right]
  simp [Complex.conj_I]

private theorem ball_skew (u v : ModeArray S (PhaseVec (Fin m))) :
    inner ℂ ((ballOps L R S n).phase u) v = -inner ℂ u ((ballOps L R S n).phase v) := by
  let T : PhaseMode d → PhaseVec (Fin m) →L[ℂ] PhaseVec (Fin m) :=
    fun k => (Complex.I * (phaseA n k : ℂ)) • ContinuousLinearMap.id ℂ _
  change inner ℂ (arrayDiag S T u) v = -inner ℂ u (arrayDiag S T v)
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [diag_apply, diag_apply]
  exact imaginary_skew (phaseA n k) (u k) (v k)

private theorem ball_phase_le {K : ℝ} (hK0 : 0 ≤ K) (hn : ‖n‖ = 1)
    (hP : ∀ k ∈ S, ‖phaseFreq k‖ ≤ K) : ‖(ballOps L R S n).phase‖ ≤ K := by
  let T : PhaseMode d → PhaseVec (Fin m) →L[ℂ] PhaseVec (Fin m) :=
    fun k => (Complex.I * (phaseA n k : ℂ)) • ContinuousLinearMap.id ℂ _
  change ‖arrayDiag S T‖ ≤ K
  apply diag_norm_le _ _ hK0
  intro k hk
  have h := abs_real_inner_le_norm n (phaseFreq k)
  have h' : |phaseA n k| ≤ ‖phaseFreq k‖ := by simpa only [phaseA, hn, one_mul] using h
  change ‖(Complex.I * (phaseA n k : ℂ)) • ContinuousLinearMap.id ℂ (PhaseVec (Fin m))‖ ≤ K
  rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_id_le (𝕜 := ℂ))).trans
    (h'.trans (hP k hk))

public theorem ball_layer {K ell M : ℝ} (hn : ‖n‖ = 1) (hS : S ⊆ modeBall d R)
    (hK : 4 * Real.pi * R ≤ K) (hM : M ≤ K) (hell : K⁻¹ ≤ ell)
    (hL : PhaseAccretive ell M L) : (ballOps L R S n).IsLayer K := by
  have hP : ∀ k ∈ S, ‖phaseFreq k‖ ≤ 2 * Real.pi * R := by
    intro k hk
    rw [phaseFreq_norm]
    gcongr
    exact mem_modeBall_norm (hS hk)
  have hK0 : 0 ≤ K := (by positivity : 0 ≤ 4 * Real.pi * (R : ℝ)).trans hK
  constructor
  · intro w
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp [ballOps, diag_apply, normal_norm, hn]
  · intro u
    exact restrict_extend_norm hS u
  · intro w u
    rw [PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro k _
    simp only [ballOps, diag_apply, ContinuousLinearMap.comp_apply, restrict_apply]
    rw [extend_apply]
    split_ifs with hk
    · simp [diag_apply, inner_smul_right, normal_inner, inner_project n _ hn]
    · simp
  · exact ball_skew L R S n
  · apply ball_phase_le L R S n hK0 hn
    intro k hk
    linarith [hP k hk, Real.pi_pos, show 0 ≤ (R : ℝ) by positivity]
  · have hdiag : ‖arrayDiag S fun k => Complex.I • normalMap (m := m) (project n (phaseFreq k))‖ ≤ K := by
      apply diag_norm_le _ _ hK0
      intro k hk
      rw [norm_smul, Complex.norm_I, one_mul]
      refine (normalMap_norm_le _).trans ((norm_project_le _ _ hn).trans ?_)
      linarith [hP k hk]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (restrict_norm_le _)).trans
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_of_le_one_left (norm_nonneg _) (extend_norm_le _)).trans hdiag)))
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (restrict_norm_le _)).trans
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_of_le_one_right (norm_nonneg _) (extend_norm_le _)).trans (hL.1.trans hM))))
  · intro g
    change _ ≤ (inner ℂ g (arrayRestrict _ _ (L (arrayExtend _ _ g)))).re
    rw [arrayRestrict, ContinuousLinearMap.adjoint_inner_right]
    exact (mul_le_mul_of_nonneg_right hell (sq_nonneg _)).trans
      (by simpa only [extend_norm] using hL.2 (arrayExtend _ _ g))

public theorem ball_active {K : ℝ} (hS : S ⊆ modeBall d R)
    (h : ∀ k ∈ S, K⁻¹ ≤ ‖project n (phaseFreq k)‖) :
    (ballOps L R S n).Active K := by
  intro u
  change _ ≤ ‖arrayRestrict _ _ (arrayExtend S _
    (arrayDiag S (fun k => Complex.I • normalMap (project n (phaseFreq k))) u))‖
  rw [restrict_extend_norm hS]
  apply diag_lower
  intro k hk v
  rw [smul_apply, norm_smul, Complex.norm_I, one_mul, normal_norm]
  exact mul_le_mul_of_nonneg_right (h k hk) (norm_nonneg _)

end BoundaryLayers.Ball
