/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Axis

/-! NOTE §5; lifted spatial projection in SZ17 L354–366, L565–585. -/

public section

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem normal_contract (v : Point d) (f : PhaseVec (Fin m)) :
    phaseContract v (phaseNormal v f) = (‖v‖ ^ 2 : ℝ) • f := by
  ext a
  change ∑ i : Fin d, (v i : ℂ) * ((v i : ℂ) * f a) =
    ((‖v‖ ^ 2 : ℝ) : ℂ) * f a
  rw [EuclideanSpace.real_norm_sq_eq]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem normal_adjoint (v : Point d) (f : PhaseVec (Fin m))
    (e : PhaseGrad d m) :
    inner ℂ (phaseNormal v f) e = inner ℂ f (phaseContract v e) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, phaseNormal, phaseContract,
    Fintype.sum_prod_type, map_mul, Complex.conj_ofReal]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private def blockProj (v : Point d) (e : PhaseGrad d m) : PhaseGrad d m :=
  (‖v‖ ^ 2)⁻¹ • phaseNormal v (phaseContract v e)

private theorem block_apply (v : Point d) (e : PhaseGrad d m) (a : Fin d × Fin m) :
    blockProj v e a =
      (↑((‖v‖ ^ 2)⁻¹) : ℂ) * ((v a.1 : ℂ) * ∑ i : Fin d, (v i : ℂ) * e (i, a.2)) :=
  rfl

private theorem block_idem (v : Point d) (e : PhaseGrad d m) :
    blockProj v (blockProj v e) = blockProj v e := by
  by_cases hv : ‖v‖ ^ 2 = 0
  · simp [blockProj, hv]
  have hc : phaseContract v (blockProj v e) = phaseContract v e := by
    have hs (r : ℝ) (g : PhaseGrad d m) :
        phaseContract v (r • g) = r • phaseContract v g := by
      ext a
      change (∑ i : Fin d, (v i : ℂ) * ((r : ℂ) * g (i, a))) =
        (r : ℂ) * ∑ i : Fin d, (v i : ℂ) * g (i, a)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [blockProj, hs, normal_contract, smul_smul, inv_mul_cancel₀ hv, one_smul]
  change (‖v‖ ^ 2)⁻¹ • phaseNormal v (phaseContract v (blockProj v e)) = blockProj v e
  rw [hc]
  rfl

private theorem block_self (v : Point d) (x y : PhaseGrad d m) :
    inner ℂ (blockProj v x) y = inner ℂ x (blockProj v y) := by
  simp only [blockProj, inner_smul_left_eq_smul, inner_smul_right_eq_smul]
  rw [normal_adjoint, ← inner_conj_symm x (phaseNormal v (phaseContract v y)),
    normal_adjoint, inner_conj_symm]

private theorem block_norm (v : Point d) (x : PhaseGrad d m) :
    ‖blockProj v x‖ ≤ ‖x‖ := by
  have hh : ‖blockProj v x‖ ^ 2 =
      (inner ℂ (blockProj v x) x).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← block_self v (blockProj v x) x, block_idem]
    rfl
  have hb := re_inner_le_norm (𝕜 := ℂ) (blockProj v x) x
  change (inner ℂ (blockProj v x) x).re ≤ _ at hb
  by_contra! h
  nlinarith [norm_nonneg x, mul_pos (lt_of_le_of_lt (norm_nonneg x) h) (sub_pos.mpr h)]

theorem PhaseAxisProjection.proof : PhaseAxisProjection.Stmt := by
  intro d m n _ _ τ
  let L : PhaseSeq d (PhaseGrad d m) →ₗ[ℂ] PhaseSeq d (PhaseGrad d m) :=
    { toFun := fun x => ⟨fun k => blockProj (phaseXi n k τ) (x k),
        (lp.memℓp x).mono' (fun k => block_norm _ _)⟩
      map_add' := by
        intro x y
        apply lp.ext
        funext k
        change blockProj (phaseXi n k τ) (x k + y k) =
          blockProj (phaseXi n k τ) (x k) + blockProj (phaseXi n k τ) (y k)
        ext a
        simp [block_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        apply lp.ext
        funext k
        change blockProj (phaseXi n k τ) (c • x k) =
          c • blockProj (phaseXi n k τ) (x k)
        ext a
        simp only [block_apply, PiLp.smul_apply, smul_eq_mul]
        have hs :
            (∑ i : Fin d, (phaseXi n k τ i : ℂ) * (c * x k (i, a.2))) =
              c * ∑ i : Fin d, (phaseXi n k τ i : ℂ) * x k (i, a.2) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [hs]
        ring }
  have hL (x) : ‖L x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    exact lp.norm_mono (by norm_num) (fun k => block_norm _ _)
  let P := L.mkContinuous 1 hL
  have hP (x : PhaseSeq d (PhaseGrad d m)) (k : PhaseMode d) :
      P x k = blockProj (phaseXi n k τ) (x k) := rfl
  refine ⟨P, fun x k => hP x k, L.mkContinuous_norm_le (by norm_num) hL, ?_, ?_⟩
  · intro x
    apply lp.ext
    funext k
    rw [hP, hP, block_idem]
  · intro x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro k
    rw [hP, hP, block_self]

end BoundaryLayers
