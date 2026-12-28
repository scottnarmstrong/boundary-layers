/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Ball.Layer
public import BoundaryLayers.Proofs.Regularity.Ball.Bounds
import all BoundaryLayers.Proofs.Regularity.Layer.Family
import Mathlib.Analysis.Normed.Group.Constructions

/-! Derivative bounds with a fixed set of potentials. -/

open Set ContinuousLinearMap
open scoped ContDiff

namespace BoundaryLayers.Ball

open RegLayer

variable {d m : ℕ}

private noncomputable def normalCLM : Point d →L[ℝ] (PhaseVec (Fin m) →L[ℂ] PhaseGrad d m) :=
  let N : Point d →ₗ[ℝ] (PhaseVec (Fin m) →L[ℂ] PhaseGrad d m) :=
    { toFun := normalMap
      map_add' := fun a b => by
        ext u i
        change ((a i.1 + b i.1 : ℝ) : ℂ) * u i.2 =
          (a i.1 : ℂ) * u i.2 + (b i.1 : ℂ) * u i.2
        rw [Complex.ofReal_add, add_mul]
      map_smul' := fun r a => by
        ext u i
        change ((r * a i.1 : ℝ) : ℂ) * u i.2 =
          (r : ℂ) * ((a i.1 : ℂ) * u i.2)
        rw [Complex.ofReal_mul, mul_assoc] }
  N.mkContinuous 1 fun n => by
    change ‖normalMap (m := m) n‖ ≤ 1 * ‖n‖
    simpa only [one_mul] using normalMap_norm_le (m := m) n

private theorem normalCLM_le : ‖normalCLM (d := d) (m := m)‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro n
  change ‖normalMap (m := m) n‖ ≤ 1 * ‖n‖
  simpa only [one_mul] using normalMap_norm_le (m := m) n

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Set E} {K : ℝ} {a : ℕ → ℕ}

public theorem normal_pb {n : E → Point d} (hn : PowerBound S K a n) (hS : IsOpen S) :
    PowerBound S K a (fun x => normalMap (m := m) (n x)) :=
  pb_clm normalCLM normalCLM_le hS hn

public theorem phaseA_pb {n : E → Point d} {c : ℕ} (hn : PowerBound S K a n)
    (hS : IsOpen S) (hK : 0 ≤ K) (k : PhaseMode d) (hk : ‖phaseFreq k‖ ≤ K ^ c) :
    PowerBound S K (fun j => c + a j) (fun x => phaseA (n x) k) := by
  have h := pb_clm_pow (innerSL ℝ (phaseFreq k)) hK
    ((innerSL_apply_norm _ _).le.trans hk) hS hn
  simpa only [innerSL_apply_apply, phaseA, real_inner_comm] using h

public theorem diag_pb {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] (I : Finset (PhaseMode d))
    {f : E → PhaseMode d → H →L[ℂ] H'} (hS : IsOpen S) (hK : 0 ≤ K)
    (hf : ∀ j ∈ I, PowerBound S K a (fun x => f x j)) :
    PowerBound S K a (fun x => arrayDiag I (f x)) := by
  let V := ↑I → (H →L[ℂ] H')
  let W := ModeArray I H →L[ℂ] ModeArray I H'
  let _ : NormedAddCommGroup V := Pi.normedAddCommGroup
  let _ : NormedSpace ℝ V := Pi.normedSpace
  let _ : NormedAddCommGroup W := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ W := ContinuousLinearMap.toNormedSpace
  let A : V →ₗ[ℝ] W :=
    { toFun := fun f => arrayDiag I (fun k => if h : k ∈ I then f ⟨k, h⟩ else 0)
      map_add' := fun f g => by
        ext u k
        simp only [add_apply, PiLp.add_apply, diag_apply, dite_eq_left k.2]
        rfl
      map_smul' := fun r f => by
        ext u k
        simp only [RingHom.id_apply, smul_apply, PiLp.smul_apply, diag_apply, dite_eq_left k.2]
        rfl }
  have hA (f : V) : ‖A f‖ ≤ 1 * ‖f‖ := by
    change ‖arrayDiag I (fun k => if h : k ∈ I then f ⟨k, h⟩ else 0)‖ ≤ 1 * ‖f‖
    rw [one_mul]
    apply diag_norm_le _ _ (norm_nonneg _)
    intro k hk
    rw [dite_eq_left hk]
    exact norm_le_pi_norm f ⟨k, hk⟩
  apply pb_on_congr (pb_clm (A.mkContinuous 1 hA) (A.mkContinuous_norm_le zero_le_one hA) hS
    (pb_pi hS hK fun j : I => hf j j.2)) hS
  intro x _
  ext u k
  change arrayDiag I (fun j => if hj : j ∈ I then f x (⟨j, hj⟩ : I) else 0) u k =
    arrayDiag I (f x) u k
  rw [diag_apply, diag_apply, dite_eq_left k.2]

public theorem complex_I_pb {H H' : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup H'] [NormedSpace ℂ H'] {f : E → H →L[ℂ] H'}
    (hf : PowerBound S K a f) (hS : IsOpen S) :
    PowerBound S K a (fun x => Complex.I • f x) := by
  let Q : (H →L[ℂ] H') →L[ℝ] (H →L[ℂ] H') :=
    (Complex.I • ContinuousLinearMap.id ℂ _).restrictScalars ℝ
  apply pb_clm Q _ hS hf
  rw [norm_restrictScalars, norm_smul, Complex.norm_I, one_mul]
  exact norm_id_le

private theorem phase_pb {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {f : E → ℝ} (hf : PowerBound S K a f) (hS : IsOpen S) :
    PowerBound S K a
      (fun x => (Complex.I * (f x : ℂ)) • ContinuousLinearMap.id ℂ H) := by
  let Q : ℝ →L[ℝ] (H →L[ℂ] H) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (Complex.I • ContinuousLinearMap.id ℂ H)
  apply pb_on_congr (pb_clm Q ?_ hS hf) hS
  · intro x _
    change f x • (Complex.I • ContinuousLinearMap.id ℂ H) = _
    rw [← Complex.coe_smul, smul_smul, mul_comm]
  · rw [norm_smulRight_apply, norm_id, one_mul, norm_smul, Complex.norm_I, one_mul]
    exact norm_id_le

open scoped RealInnerProductSpace in
private theorem project_pb {n : E → Point d} {c : ℕ} (hn : PowerBound S K a n)
    (hS : IsOpen S) (hK : 2 ≤ K) (k : PhaseMode d) (hk : ‖phaseFreq k‖ ≤ K ^ c) :
    PowerBound S K (eA (fun _ => c) (eC (fun j => c + a j) a))
      (fun x => project (n x) (phaseFreq k)) := by
  have hK0 : 0 ≤ K := by linarith
  exact pb_sub (pb_const_pow _ hK0 hk) (pb_smul (phaseA_pb hn hS hK0 k hk) hn hS hK) hS hK

private theorem ball_tangent_pb {n : E → Point d} (hn : PowerBound S K a n)
    (hS : IsOpen S) (hK : 2 ≤ K) (R : ℕ) (J : Finset (PhaseMode d))
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (hfreq : ∀ k ∈ J, ‖phaseFreq k‖ ≤ K) :
    PowerBound S K (eA (fun _ => 1) (eC (fun j => 1 + a j) a))
      (fun x => (ballOps L R J (n x)).tangent) := by
  have hK0 : 0 ≤ K := by linarith
  have hD : PowerBound S K (eA (fun _ => 1) (eC (fun j => 1 + a j) a)) (fun x => arrayDiag J
      fun k => Complex.I • normalMap (m := m) (project (n x) (phaseFreq k))) :=
    diag_pb _ hS hK0 fun k hk => complex_I_pb
      (normal_pb (project_pb hn hS hK k (by simpa only [pow_one] using hfreq k hk)) hS) hS
  have h1 := pb_comp_contractions (arrayExtend J (PhaseGrad d m)) (ContinuousLinearMap.id ℂ _)
    (extend_norm_le _) norm_id_le hD hS
  have h2 := pb_comp_contractions (arrayRestrict (modeBall d R) (PhaseGrad d m)) (ContinuousLinearMap.id ℂ _)
    (restrict_norm_le _) norm_id_le h1 hS
  simpa only [ContinuousLinearMap.comp_id, ballOps] using h2

private theorem ball_coeff_pb (R : ℕ) (J : Finset (PhaseMode d)) (n : E → Point d)
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)) (hK0 : 0 ≤ K) (hL : ‖L‖ ≤ K) :
    PowerBound S K (fun _ => 1) (fun x => (ballOps L R J (n x)).coeff) := by
  apply pb_const_pow _ hK0
  rw [pow_one]
  exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (restrict_norm_le _)).trans
    ((opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (extend_norm_le _)).trans hL)))

private theorem ball_normal_pb (R : ℕ) (J : Finset (PhaseMode d)) (n : E → Point d)
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (hS : IsOpen S) (hK0 : 0 ≤ K) (hn : PowerBound S K a n) :
    PowerBound S K a (fun x => (ballOps L R J (n x)).normal) := by
  change PowerBound S K a (fun x => arrayDiag (modeBall d R) (fun _ => normalMap (m := m) (n x)))
  exact diag_pb (modeBall d R) hS hK0 fun _ _ => normal_pb hn hS

private theorem ball_phase_pb (R : ℕ) (J : Finset (PhaseMode d)) (n : E → Point d)
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (hS : IsOpen S) (hK0 : 0 ≤ K) (hn : PowerBound S K a n) (hfreq : ∀ k ∈ J, ‖phaseFreq k‖ ≤ K) :
    PowerBound S K (fun j => 1 + a j) (fun x => (ballOps L R J (n x)).phase) := by
  change PowerBound S K (fun j => 1 + a j) (fun x => arrayDiag J
    (fun k => (Complex.I * (phaseA (n x) k : ℂ)) • ContinuousLinearMap.id ℂ (PhaseVec (Fin m))))
  exact diag_pb J hS hK0 fun k hk =>
    phase_pb (phaseA_pb hn hS hK0 k (by simpa only [pow_one] using hfreq k hk)) hS

private theorem ball_embed_pb (R : ℕ) (J : Finset (PhaseMode d)) (n : E → Point d)
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)) :
    PowerBound S K (fun _ => 0) (fun x => (ballOps L R J (n x)).embed) :=
  pb_const _ ((opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (restrict_norm_le _)).trans (extend_norm_le _)))

/-- The five fields use the same derivative exponents for every retained set. -/
public theorem ballFields_pb (a : ℕ → ℕ) :
    ∃ a' : ℕ → ℕ, ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (S : Set E) (K : ℝ) (n : E → Point d) (R : ℕ) (J : Finset (PhaseMode d))
      (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)),
      IsOpen S → 2 ≤ K → PowerBound S K a n → (∀ k ∈ J, ‖phaseFreq k‖ ≤ K) → ‖L‖ ≤ K →
      PowerBound S K a' (fun x => (ballOps L R J (n x)).normal) ∧
      PowerBound S K a' (fun x => (ballOps L R J (n x)).tangent) ∧
      PowerBound S K a' (fun x => (ballOps L R J (n x)).phase) ∧
      PowerBound S K a' (fun x => (ballOps L R J (n x)).embed) ∧
      PowerBound S K a' (fun x => (ballOps L R J (n x)).coeff) := by
  let b := eA (fun _ => 1) (eC (fun j => 1 + a j) a)
  refine ⟨fun j => a j + b j + (1 + a j) + 1 + 1, ?_⟩
  intro E _ _ S K n R J L hS hK hn hfreq hL
  have hK0 : 0 ≤ K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hN := ball_normal_pb R J n L hS hK0 hn
  have hT : PowerBound S K b (fun x => (ballOps L R J (n x)).tangent) :=
    ball_tangent_pb hn hS hK R J L hfreq
  have hP := ball_phase_pb R J n L hS hK0 hn hfreq
  have hE := ball_embed_pb (S := S) (K := K) R J n L
  have hC := ball_coeff_pb (S := S) R J n L hK0 hL
  exact ⟨pb_mono hN hK1 fun j => by omega, pb_mono hT hK1 fun j => by omega,
    pb_mono hP hK1 fun j => by omega, pb_mono hE hK1 fun j => by omega,
    pb_mono hC hK1 fun j => by omega⟩

end BoundaryLayers.Ball
