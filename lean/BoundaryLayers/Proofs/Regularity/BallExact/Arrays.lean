/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.BallExact.Modal
import BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus

/-! Finite mode arrays. -/

open Filter
open scoped ENNReal Topology

noncomputable section

namespace BoundaryLayers.BallExact

variable {d m : ℕ}
variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

omit [CompleteSpace H] in
public theorem extend_sum (S : Finset (PhaseMode d)) (x : ModeArray S H) :
    arrayExtend S H x = ∑ k : S, lp.single 2 k.1 (x k) := by
  simp [arrayExtend]

omit [CompleteSpace H] in
public theorem extend_at {S : Finset (PhaseMode d)} (x : ModeArray S H) (k : S) :
    arrayExtend S H x k.1 = x k := by
  classical
  rw [extend_sum, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    exact lp.single_apply_ne 2 _ _ (fun h => hj (Subtype.ext h.symm))
  · simp

omit [CompleteSpace H] in
public theorem extend_off {S : Finset (PhaseMode d)} (x : ModeArray S H)
    {k : PhaseMode d} (hk : k ∉ S) : arrayExtend S H x k = 0 := by
  classical
  rw [extend_sum, lp.coeFn_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ => lp.single_apply_ne 2 _ _ (fun h => hk (h.symm ▸ j.2))

omit [CompleteSpace H] in
public theorem extend_inner {S : Finset (PhaseMode d)} (x : ModeArray S H) (y : PhaseSeq d H) :
    inner ℂ (arrayExtend S H x) y = ∑ k : S, inner ℂ (x k) (y k.1) := by
  classical
  simp only [extend_sum, sum_inner, lp.inner_single_left]

public theorem restrict_at {S : Finset (PhaseMode d)} (x : PhaseSeq d H) (k : S) :
    arrayRestrict S H x k = x k.1 := by
  classical
  let y : ModeArray S H := WithLp.toLp 2 (Pi.single k (arrayRestrict S H x k - x k.1))
  have hh : inner ℂ y (arrayRestrict S H x) = inner ℂ (arrayExtend S H y) x :=
    ContinuousLinearMap.adjoint_inner_right _ _ _
  rw [extend_inner, PiLp.inner_apply] at hh
  have hi (z : ModeArray S H) :
      (∑ j : S, inner ℂ (y j) (z j)) =
        inner ℂ (arrayRestrict S H x k - x k.1) (z k) := by
    rw [Finset.sum_eq_single k]
    · simp [y]
    · intro j _ hj
      simp [y, Pi.single_eq_of_ne hj]
    · simp
  rw [hi, show (∑ j : S, inner ℂ (y j) (x j.1)) =
      inner ℂ (arrayRestrict S H x k - x k.1) (x k.1) from
    hi (WithLp.toLp 2 fun j => x j.1)] at hh
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_right, hh, sub_self]

omit [CompleteSpace H] in
public theorem extend_norm {S : Finset (PhaseMode d)} (x : ModeArray S H) :
    ‖arrayExtend S H x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h : inner ℂ (arrayExtend S H x) (arrayExtend S H x) = inner ℂ x x := by
    rw [extend_inner, PiLp.inner_apply]
    simp only [extend_at]
  simpa only [inner_self_eq_norm_sq] using congrArg (fun z : ℂ => RCLike.re z) h

public theorem restrict_norm_le {S : Finset (PhaseMode d)} (x : PhaseSeq d H) :
    ‖arrayRestrict S H x‖ ≤ ‖x‖ := by
  let y := arrayRestrict S H x
  have he : inner ℂ y y = inner ℂ (arrayExtend S H y) x :=
    ContinuousLinearMap.adjoint_inner_right _ _ _
  have h := re_inner_le_norm (𝕜 := ℂ) (arrayExtend S H y) x
  rw [← he, inner_self_eq_norm_sq, extend_norm] at h
  nlinarith [norm_nonneg y, norm_nonneg x]

omit [CompleteSpace H] [CompleteSpace J] in
public theorem diag_at {S : Finset (PhaseMode d)} (T : PhaseMode d → H →L[ℂ] J)
    (x : ModeArray S H) (k : S) : arrayDiag S T x k = T k.1 (x k) := rfl

public theorem diag_adjoint {S : Finset (PhaseMode d)} (T : PhaseMode d → H →L[ℂ] J) :
    (arrayDiag S T).adjoint = arrayDiag S (fun k => (T k).adjoint) := by
  ext y : 1
  apply ext_inner_right (𝕜 := ℂ)
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  simp only [diag_at, ContinuousLinearMap.adjoint_inner_left]

public abbrev VB (B : Finset (PhaseMode d)) (m : ℕ) := ModeArray B (PhaseVec (Fin m))
public abbrev GB (B : Finset (PhaseMode d)) (m : ℕ) := ModeArray B (PhaseGrad d m)

public theorem active_subset (R : ℕ) (n : Point d) : activeModes R n ⊆ modeBall d R := by
  classical
  intro k hk
  exact (Finset.mem_filter.mp hk).1

public theorem active_iff {n : Point d} (hn : Diophantine n) (R : ℕ) (k : PhaseMode d) :
    k ∈ activeModes R n ↔ k ∈ modeBall d R ∧ k ≠ 0 := by
  classical
  rw [activeModes, Finset.mem_filter]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro h rfl
    exact h (by simp [phaseFreq_zero, project])
  · exact fun hk => norm_pos_iff.mp (positive_phaseP hn hk)

public theorem eventually_ball (k : PhaseMode d) : ∀ᶠ R in atTop, k ∈ modeBall d R := by
  classical
  obtain ⟨r, hr⟩ := exists_nat_ge ‖lattice k‖
  filter_upwards [eventually_ge_atTop r] with R hR
  have h := hr.trans (Nat.cast_le.mpr hR)
  apply Finset.mem_filter.mpr
  refine ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_, h⟩
  have hi : |(k i : ℝ)| ≤ (R : ℝ) := (PiLp.norm_apply_le (lattice k) i).trans h
  have hh := abs_le.mp hi
  exact ⟨by exact_mod_cast hh.1, by exact_mod_cast hh.2⟩

public abbrev tangentialMap (n : Point d) (k : PhaseMode d) :
    PhaseVec (Fin m) →L[ℂ] PhaseGrad d m := Complex.I • normalMap (project n (phaseFreq k))

public theorem tangentialMap_adjoint (n : Point d) (k : PhaseMode d) (q : PhaseGrad d m) :
    (tangentialMap n k).adjoint q = -Complex.I • phaseContract (project n (phaseFreq k)) q := by
  apply ext_inner_right (𝕜 := ℂ)
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left, tangentialMap, smul_apply,
    inner_smul_right, inner_smul_left, ← normal_adjoint,
    ContinuousLinearMap.adjoint_inner_left]
  simp

public theorem tangent_adjoint_at {R : ℕ} {n : Point d}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    {S : Finset (PhaseMode d)} (hS : S ⊆ modeBall d R)
    (q : GB (modeBall d R) m) (k : S) :
    (ballOps L R S n).tangent.adjoint q k =
      -Complex.I • phaseContract (project n (phaseFreq k)) (q ⟨k.1, hS k.2⟩) := by
  simp only [ballOps, ContinuousLinearMap.adjoint_comp, arrayRestrict,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_apply, diag_adjoint, diag_at]
  rw [← arrayRestrict, restrict_at, extend_at q (⟨k.1, hS k.2⟩ : modeBall d R)]
  exact tangentialMap_adjoint n k.1 _

public theorem tangent_at {R : ℕ} {n : Point d}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    {S : Finset (PhaseMode d)} (hS : S ⊆ modeBall d R)
    (u : VB S m) (k : S) :
    (ballOps L R S n).tangent u ⟨k.1, hS k.2⟩ = tangentialMap n k.1 (u k) := by
  simp only [ballOps, ContinuousLinearMap.comp_apply, restrict_at, extend_at, diag_at]

public theorem tangent_off {R : ℕ} {n : Point d}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    {S : Finset (PhaseMode d)} (u : VB S m) (k : modeBall d R) (hk : k.1 ∉ S) :
    (ballOps L R S n).tangent u k = 0 := by
  simp only [ballOps, ContinuousLinearMap.comp_apply, restrict_at, extend_off _ hk]

public theorem embed_adjoint_at {R : ℕ} {n : Point d}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    {S : Finset (PhaseMode d)} (hS : S ⊆ modeBall d R)
    (w : VB (modeBall d R) m) (k : S) :
    (ballOps L R S n).embed.adjoint w k = w ⟨k.1, hS k.2⟩ := by
  simp only [ballOps, ContinuousLinearMap.adjoint_comp, arrayRestrict,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_apply]
  rw [← arrayRestrict, restrict_at, extend_at w (⟨k.1, hS k.2⟩ : modeBall d R)]

end BoundaryLayers.BallExact
