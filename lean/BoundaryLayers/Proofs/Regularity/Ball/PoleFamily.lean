/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Ball.PoleData
import all BoundaryLayers.Proofs.Regularity.Layer.Family

/-! The family of layers in cap coordinates. -/

open Set ContinuousLinearMap
open scoped RealInnerProductSpace

namespace BoundaryLayers.Ball

open RegLayer

variable {D m : ℕ}

public theorem pole_base_size {K : ℝ} {R : ℕ} (hR : 2 ≤ R) (hK : 128 * (R : ℝ) ^ 2 ≤ K) :
    8 ≤ K ∧ 4 * Real.pi * R ≤ K := by
  have hR' : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hπ := Real.pi_lt_four
  constructor
  · nlinarith
  · nlinarith [mul_nonneg (show 0 ≤ (R : ℝ) by linarith) (sub_nonneg.mpr hπ.le)]

private theorem pole_tau_pb {R : ℕ} {ν : Point (D + 1)} {e : Point D →ₗᵢ[ℝ] Point (D + 1)}
    {U : Set (ℝ × Point D)} {K : ℝ} {a : ℕ → ℕ}
    (hU : IsOpen U) (hK : 0 ≤ K) (hν : ‖ν‖ = 1) (hV : PowerBound U K a (slowVector ν e))
    {j : PhaseMode (D + 1)} (hj : j ∈ modeBall (D + 1) R) (hfreq : ‖phaseFreq j‖ ≤ K) :
    PowerBound U K (fun i => 1 + a i) (poleTau (m := m) R ν e j) := by
  let C := phaseA ν j • ContinuousLinearMap.id ℝ (Point (D + 1))
  have hC : ‖C‖ ≤ K ^ 1 := by
    rw [pow_one, norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) norm_id_le).trans ?_
    have h := abs_real_inner_le_norm ν (phaseFreq j)
    rw [hν, one_mul] at h
    exact h.trans hfreq
  have hV' := pb_clm_pow C hK hC hU hV
  have hN := complex_I_pb (normal_pb (m := m) hV' hU) hU
  let T : PhaseGrad (D + 1) m →L[ℂ] ModeArray (modeBall (D + 1) R) (PhaseGrad (D + 1) m) :=
    oneMode _ j
  have hL : ‖T‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro v
    change ‖oneMode (modeBall (D + 1) R) j v‖ ≤ 1 * ‖v‖
    rw [oneMode_norm hj, one_mul]
  have hU' := pb_comp_contractions T (ContinuousLinearMap.id ℂ _) hL norm_id_le hN hU
  change PowerBound U K (fun i => 1 + a i) (fun x => T.comp (Complex.I • normalMap (C (slowVector ν e x))))
  simpa only [ContinuousLinearMap.comp_id] using hU'

public theorem cap_poleFamily :
    ∃ a : ℕ → ℕ, 1 ≤ a 0 ∧
    ∀ (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
      (R : ℕ) (k : PhaseMode (D + 1)) (e : Point D →ₗᵢ[ℝ] Point (D + 1)) (K ell M : ℝ),
      2 ≤ R → k ≠ 0 → ‖lattice k‖ ≤ R → (∀ θ, ⟪direction k, e θ⟫ = 0) →
      128 * (R : ℝ) ^ 2 ≤ K → ((modeBall (D + 1) R).card : ℝ) ≤ K → M ≤ K → K⁻¹ ≤ ell →
      PhaseAccretive ell M L →
      let ν := direction k
      PoleFamily K a (wideAngles D)
        (fun j : slowModes R ν => (oneMode (nonzeroModes (D + 1) R) j :
          PhaseVec (Fin m) →L[ℂ] ModeArray (nonzeroModes (D + 1) R) (PhaseVec (Fin m))))
        (includeArray (activeModes R ν) (nonzeroModes (D + 1) R))
        (poleLayer L R ν e)
        (fun j x => phaseA (capPoint ν e (x.1 • x.2)) j)
        (fun j => poleTau R ν e j) := by
  obtain ⟨an, av, hcoord⟩ := cap_coordinates_pb (D := D)
  obtain ⟨ao, ho⟩ := ballFields_pb (d := D + 1) (m := m) an
  let a := fun j => ao j + (1 + an j) + (1 + av j) + 1
  refine ⟨a, by dsimp [a]; omega, ?_⟩
  intro L R k e K ell M hR hk hkR he hK hcard hM hell hL
  let ν := direction k
  let A := slowModes R ν
  let F := activeModes R ν
  let J := nonzeroModes (D + 1) R
  let B := modeBall (D + 1) R
  let r := (K ^ a 0)⁻¹
  let U := Ioo (-r) r ×ˢ wideAngles D
  let n := fun x : ℝ × Point D => capPoint ν e (x.1 • x.2)
  let o := poleLayer L R ν e
  have hK8 := (pole_base_size hR hK).1
  have hK2 : 2 ≤ K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  have hν := direction_unit hk
  have hr : r ≤ K⁻¹ := inv_anti₀ hK0 (le_self_pow₀ hK1 (by dsimp [a]; omega))
  have hr8 : r ≤ 1 / 8 := hr.trans (by simpa using inv_anti₀ (show (0 : ℝ) < 8 by norm_num) hK8)
  have hU : IsOpen U := isOpen_Ioo.prod wideAngles_open
  have hsmall (x : ℝ × Point D) (hx : x ∈ U) := cap_input_small hr8 hx
  have hn (x : ℝ × Point D) (hx : x ∈ U) := cap_norm hν he (hsmall x hx)
  have hb (j : PhaseMode (D + 1)) (hj : j ∈ B) : ‖phaseFreq j‖ ≤ K := by
    have hf : ‖phaseFreq j‖ ≤ 2 * Real.pi * R := by
      rw [phaseFreq_norm]
      gcongr
      exact mem_modeBall_norm hj
    have hp : 0 ≤ Real.pi * (R : ℝ) := by positivity
    have hbase := (pole_base_size hR hK).2
    exact hf.trans (by linarith)
  have hAB : A ⊆ B := (slowModes_subset R ν).trans (nonzeroModes_subset _ _)
  have hFJ : F ⊆ J := activeModes_subset _ _
  have hJB : J ⊆ B := nonzeroModes_subset _ _
  obtain ⟨hpn, hpv⟩ := hcoord ν e U K r hν hU hK2 hr8 subset_rfl
  obtain ⟨hN, hT, hP, hE, hC⟩ := ho U K n R J L hU hK2 hpn
    (fun j hj => hb j (hJB hj)) (hL.1.trans hM)
  have hba (j : A) : PowerBound U K (fun i => 1 + an i) (fun x => phaseA (n x) j) :=
    phaseA_pb hpn hU hK0.le j (by simpa only [pow_one] using hb j (hAB j.2))
  have hbt (j : A) : PowerBound U K (fun i => 1 + av i) (poleTau (m := m) R ν e j) :=
    pole_tau_pb hU hK0.le hν hpv (hAB j.2) (hb j (hAB j.2))
  refine
    { split := poleSplit_arrays (slowModes_subset R ν) hFJ (slow_fast_disjoint R ν)
        (fun _ hj => slow_or_fast ν hj)
      card_le := ?_
      isOpen := wideAngles_open
      layer := ?_
      normal_bound := pb_mono hN hK1 (fun j => by dsimp [a]; omega)
      tangent_bound := pb_mono hT hK1 (fun j => by dsimp [a]; omega)
      phase_bound := pb_mono hP hK1 (fun j => by dsimp [a]; omega)
      embed_bound := pb_mono hE hK1 (fun j => by dsimp [a]; omega)
      coeff_bound := pb_mono hC hK1 (fun j => by dsimp [a]; omega)
      a_bound := fun j => pb_mono (hba j) hK1 (fun i => by dsimp [a]; omega)
      τ_bound := fun j => pb_mono (hbt j) hK1 (fun i => by dsimp [a]; omega)
      phase_slow := ?_
      phase_fast := ?_
      tangent_slow := ?_
      τ_lower := ?_
      fast_lower := ?_
      τ_τ := ?_
      τ_fast := ?_
      separated := ?_
      rigid := ?_ }
  · have hc := Finset.card_le_card hAB
    rw [Fintype.card_coe]
    exact (by exact_mod_cast hc : (A.card : ℝ) ≤ B.card).trans hcard
  · intro x hx
    exact ball_layer L R J (n x) (hn x hx) hJB (pole_base_size hR hK).2 hM hell hL
  · intro x _ j v
    exact phase_oneMode L R (n x) j v
  · intro x _ j v f
    exact phase_fast_orthogonal L R (n x) (Finset.disjoint_left.mp (slow_fast_disjoint R ν) j.2) v f
  · intro x hx j v
    exact pole_tangent_slow L hν he (hsmall x hx) j.2 v
  · intro x hx j v
    exact pole_tau_lower hK2 hν he (hsmall x hx) hx.2 j.2 v
  · intro x hx f
    change K⁻¹ * ‖f‖ ≤ ‖(ballOps L R J (n x)).tangent (includeArray F J f)‖
    rw [← comp_apply, tangent_include L R (n x) hFJ]
    exact ball_active L R F (n x) (hFJ.trans hJB)
      (fun j hj => pole_fast_frequency hk hkR he hR hK hr hx hj) f
  · intro x _ j l v w hjl
    exact oneMode_orthogonal (fun h => hjl (Subtype.ext h)) _ _
  · intro x _ j v f
    exact tangent_fast_orthogonal L R (n x)
      (Finset.disjoint_left.mp (slow_fast_disjoint R ν) j.2) _ f
  · intro θ _ j l hjl
    have ht : n (0, θ) = ν := by simp [n, cap_zero]
    change K⁻¹ ≤ |phaseA (n (0, θ)) j - phaseA (n (0, θ)) l|
    rw [ht]
    exact (show K⁻¹ ≤ 2 * Real.pi by
      have h := inv_le_one_of_one_le₀ hK1
      linarith [Real.pi_gt_three]).trans
      (slow_separated (fun h => hjl (Subtype.ext h)) hν
        (mem_slowModes.mp j.2).2 (mem_slowModes.mp l.2).2)
  · intro θ _ θ' _
    simp [poleLayer, cap_zero]

end BoundaryLayers.Ball
