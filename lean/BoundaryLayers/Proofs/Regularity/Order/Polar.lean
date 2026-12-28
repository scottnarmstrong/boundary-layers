/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Order.Interfaces
import all BoundaryLayers.Proofs.Regularity.Ball.Polar
import all BoundaryLayers.Proofs.Regularity.Ball.PoleFamily
import all BoundaryLayers.Proofs.Regularity.Ball.PoleData
import all BoundaryLayers.Proofs.Regularity.Layer.Family

/-! The polar estimates near a rational direction. -/

open Set ContinuousLinearMap
open scoped RealInnerProductSpace

namespace BoundaryLayers.Order

open Ball RegLayer

variable {D m : ℕ}

private theorem pole_fast_frequency_scale {R : ℕ} {k : PhaseMode (D + 1)} (hk : k ≠ 0) {Q : ℝ} (hkQ : ‖lattice k‖ ≤ Q)
    {e : Point D →ₗᵢ[ℝ] Point (D + 1)} (he : ∀ θ, ⟪direction k, e θ⟫ = 0)
    {K r : ℝ} (hQ : 2 ≤ Q) (hRQ : (R : ℝ) ≤ Q) (hK : 128 * Q ^ 2 ≤ K) (hr : r ≤ K⁻¹)
    {x : ℝ × Point D} (hx : x ∈ Ioo (-r) r ×ˢ wideAngles D)
    {j : PhaseMode (D + 1)} (hj : j ∈ activeModes R (direction k)) :
    K⁻¹ ≤ ‖project (capPoint (direction k) e (x.1 • x.2)) (phaseFreq j)‖ := by
  have hK0 : 0 < K := by nlinarith
  have hK8 : K⁻¹ ≤ 1 / 8 := by
    rw [inv_eq_one_div, div_le_iff₀ hK0]
    nlinarith
  have hν := direction_unit hk
  have hy := cap_input_small (hr.trans hK8) hx
  have hn := cap_norm hν he hy
  have hd := cap_dist (e := e) hν hy
  have hx1 : |x.1| ≤ K⁻¹ := (abs_le.mpr ⟨hx.1.1.le, hx.1.2.le⟩).trans hr
  have hdist : ‖capPoint (direction k) e (x.1 • x.2) - direction k‖ ≤ 8 * K⁻¹ := by
    refine hd.trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h := mul_le_mul hx1 hx.2.2.le (norm_nonneg _) (inv_nonneg.mpr hK0.le)
    linarith
  obtain ⟨hj0, hjR⟩ := mem_nonzeroModes.mp (activeModes_subset _ _ hj)
  have hbase := fast_lower_at_center hk hj0 (Finset.mem_filter.mp hj).2
  have hfreq : ‖phaseFreq j‖ ≤ 2 * Real.pi * Q := by rw [phaseFreq_norm]; gcongr; exact hjR.trans hRQ
  have herr : ‖project (capPoint (direction k) e (x.1 • x.2)) (phaseFreq j) -
      project (direction k) (phaseFreq j)‖ ≤ 32 * Real.pi * Q * K⁻¹ := by
    refine (project_lipschitz hn hν _).trans ?_
    calc
      _ ≤ 2 * (8 * K⁻¹) * (2 * Real.pi * Q) := by gcongr
      _ = _ := by ring
  have hπ : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hQ0 : 0 < Q := by linarith
  have hRle : Q ≤ K := by nlinarith
  have hRinv : K⁻¹ ≤ Q⁻¹ := inv_anti₀ hQ0 hRle
  have herr' : 32 * Real.pi * Q * K⁻¹ ≤ Real.pi * Q⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hK0]
    have haux : 32 * Q ^ 2 ≤ K := by nlinarith
    have h := mul_le_mul_of_nonneg_left haux (show 0 ≤ Real.pi * Q⁻¹ by positivity)
    convert h using 1
    field_simp
  have hbase' : 2 * Real.pi * Q⁻¹ ≤ ‖project (direction k) (phaseFreq j)‖ :=
    (mul_le_mul_of_nonneg_left (inv_anti₀ (zero_lt_one.trans_le (lattice_norm_ge hk)) hkQ) (by positivity)).trans hbase
  have htri := norm_le_norm_add_norm_sub (project (capPoint (direction k) e (x.1 • x.2)) (phaseFreq j))
    (project (direction k) (phaseFreq j))
  linarith [herr.trans herr', mul_le_mul_of_nonneg_right hπ (inv_nonneg.mpr hQ0.le)]

private theorem pole_active_scale {R : ℕ} {k : PhaseMode (D + 1)} (hk : k ≠ 0) {Q : ℝ} (hkQ : ‖lattice k‖ ≤ Q)
    {e : Point D →ₗᵢ[ℝ] Point (D + 1)} (he : ∀ θ, ⟪direction k, e θ⟫ = 0)
    {K r : ℝ} (hR : 2 ≤ R) (hRQ : (R : ℝ) ≤ Q) (hK : 128 * Q ^ 2 ≤ K) (hr : r ≤ K⁻¹)
    {x : ℝ × Point D} (hx : x ∈ Ioo (-r) r ×ˢ wideAngles D) (hρ : 0 < x.1) :
    activeModes R (capPoint (direction k) e (x.1 • x.2)) = nonzeroModes (D + 1) R := by
  have hK_R : 128 * (R : ℝ) ^ 2 ≤ K := le_trans (by gcongr) hK
  have hK8 := (pole_base_size hR hK_R).1
  have hr8 : r ≤ 1 / 8 := hr.trans (by simpa using inv_anti₀ (show (0 : ℝ) < 8 by norm_num) hK8)
  apply activeModes_eq
  intro j hj
  rcases slow_or_fast (direction k) hj with hs | hf
  · exact pole_slow_frequency (direction_unit hk) he (cap_input_small hr8 hx) hx.2 hρ.ne' hs
  · exact norm_pos_iff.mp ((inv_pos.mpr (by linarith)).trans_le
      (pole_fast_frequency_scale hk hkQ he ((show (2 : ℝ) ≤ R by exact_mod_cast hR).trans hRQ) hRQ hK hr hx hf))

private theorem cap_poleFamily_scale :
    ∃ a : ℕ → ℕ, 1 ≤ a 0 ∧
    ∀ (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
      (R : ℕ) (k : PhaseMode (D + 1)) (e : Point D →ₗᵢ[ℝ] Point (D + 1)) (Q K ell M : ℝ),
      2 ≤ R → (R : ℝ) ≤ Q → k ≠ 0 → ‖lattice k‖ ≤ Q → (∀ θ, ⟪direction k, e θ⟫ = 0) →
      128 * Q ^ 2 ≤ K → ((modeBall (D + 1) R).card : ℝ) ≤ K → M ≤ K → K⁻¹ ≤ ell →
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
  intro L R k e Q K ell M hR hRQ hk hkQ he hK hcard hM hell hL
  let ν := direction k
  let A := slowModes R ν
  let F := activeModes R ν
  let J := nonzeroModes (D + 1) R
  let B := modeBall (D + 1) R
  let r := (K ^ a 0)⁻¹
  let U := Ioo (-r) r ×ˢ wideAngles D
  let n := fun x : ℝ × Point D => capPoint ν e (x.1 • x.2)
  let o := poleLayer L R ν e
  have hK_R : 128 * (R : ℝ) ^ 2 ≤ K := le_trans (by gcongr) hK
  have hK8 := (pole_base_size hR hK_R).1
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
    have hbase := (pole_base_size hR hK_R).2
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
    exact ball_layer L R J (n x) (hn x hx) hJB (pole_base_size hR hK_R).2 hM hell hL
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
      (fun j hj => pole_fast_frequency_scale hk hkQ he ((show (2 : ℝ) ≤ R by
          exact_mod_cast hR).trans hRQ) hRQ hK hr hx hj) f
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

theorem polar_estimates_scale (h : RegPoleValue.Stmt) :
    ∃ (b : ℕ) (p : ℕ → ℕ), 1 ≤ b ∧
    ∀ (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
      (R : ℕ) (k : PhaseMode (D + 1)) (e : Point D →ₗᵢ[ℝ] Point (D + 1)) (Q K ell M : ℝ),
      2 ≤ R → (R : ℝ) ≤ Q → k ≠ 0 → ‖lattice k‖ ≤ Q → (∀ θ, ⟪direction k, e θ⟫ = 0) →
      128 * Q ^ 2 ≤ K → ((modeBall (D + 1) R).card : ℝ) ≤ K → M ≤ K → K⁻¹ ≤ ell →
      0 < ell → PhaseAccretive ell M L →
      let ν := direction k
      let n := fun z : ℝ × Point D => capPoint ν e (z.1 • z.2)
      let S := Ioo 0 (K ^ b)⁻¹ ×ˢ narrowAngles D
      PowerBound S K p (fun x => ballFlux L R (unitNormal (n x))) ∧
      PowerBound S K p (fun x => ballGradient L R (unitNormal (n x))) ∧
      ∀ y : Point D, ‖y‖ < (K ^ b)⁻¹ →
        ‖ballFlux L R (unitNormal (capPoint ν e y)) - ballFlux L R (unitNormal ν)‖ ≤ K ^ p 0 * ‖y‖ ∧
        ‖ballGradient L R (unitNormal (capPoint ν e y)) - ballGradient L R (unitNormal ν)‖ ≤ K ^ p 0 * ‖y‖ := by
  obtain ⟨a, ha0, ha⟩ := cap_poleFamily_scale (D := D) (m := m)
  obtain ⟨b, p, hab, h⟩ := h a
  have hb : 1 ≤ b := ha0.trans hab
  let p' := fun j => p j + b
  refine ⟨b, p', hb, ?_⟩
  intro L R k e Q K ell M hR hRQ hk hkQ he hK hcard hM hell hell0 hL
  let ν := direction k
  let J := nonzeroModes (D + 1) R
  let F := activeModes R ν
  let B := modeBall (D + 1) R
  let o := poleLayer L R ν e
  let n := fun x : ℝ × Point D => capPoint ν e (x.1 • x.2)
  let fast : ModeArray F (PhaseVec (Fin m)) →L[ℂ] ModeArray J (PhaseVec (Fin m)) := includeArray F J
  let S := Ioo 0 (K ^ b)⁻¹ ×ˢ narrowAngles D
  have hK_R : 128 * (R : ℝ) ^ 2 ≤ K := le_trans (by gcongr) hK
  have h8 := (pole_base_size hR hK_R).1
  have hK2 : 2 ≤ K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  have hν := direction_unit hk
  have hAK : (K ^ a 0)⁻¹ ≤ K⁻¹ := inv_anti₀ hK0 (le_self_pow₀ hK1 (by omega))
  have hBK : (K ^ b)⁻¹ ≤ K⁻¹ := inv_anti₀ hK0 (le_self_pow₀ hK1 (by omega))
  have hK8 : K⁻¹ ≤ 1 / 8 := by simpa using inv_anti₀ (show (0 : ℝ) < 8 by norm_num) h8
  have hS : IsOpen S := isOpen_Ioo.prod narrowAngles_open
  have hFam := ha L R k e Q K ell M hR hRQ hk hkQ he hK hcard hM hell hL
  have hbuf (θ : Point D) (hθ : θ ∈ narrowAngles D) :
      Metric.ball θ (K ^ a 0)⁻¹ ⊆ wideAngles D :=
    angles_buffer (hAK.trans (hK8.trans (by norm_num))) hθ
  let V := PhaseVec (Fin m)
  obtain ⟨X, X', Y, Y', hX, hG, hvals⟩ :=
    h (slowModes R ν) (Point D) V (ModeArray F V) (ModeArray J V)
      (ModeArray B V) (ModeArray B (PhaseGrad (D + 1) m))
      K (wideAngles D) (narrowAngles D) (fun j => oneMode J j) fast o
      (fun j x => phaseA (n x) j) (fun j => poleTau R ν e j)
      hK2 hFam narrowAngles_open hbuf
  let G := fun x => (o x).tangent.comp ((X' x).comp (ContinuousLinearMap.adjoint (o x).tangent))
  have hData (x : ℝ × Point D) (hx : x ∈ S) :
      ‖n x‖ = 1 ∧ activeModes R (n x) = J := by
    have hx' : x ∈ Ioo (-(K ^ b)⁻¹) (K ^ b)⁻¹ ×ˢ wideAngles D :=
      ⟨⟨(neg_lt_zero.mpr (by positivity)).trans hx.1.1, hx.1.2⟩, narrow_subset_wide hx.2⟩
    exact ⟨cap_norm hν he (cap_input_small (hBK.trans hK8) hx'),
      pole_active_scale hk hkQ he hR hRQ hK hBK hx' hx.1.1⟩
  have hOut (x : ℝ × Point D) (hx : x ∈ S) :
      ballFlux L R (unitNormal (n x)) = (arrayExtend J _).comp ((X x).comp (arrayRestrict J _)) ∧
      ballGradient L R (unitNormal (n x)) = (arrayExtend B _).comp ((G x).comp (arrayRestrict B _)) := by
    obtain ⟨hn, hac⟩ := hData x hx
    obtain ⟨hi, hp, hX', _⟩ := hvals x hx
    exact pole_local_eq L R (n x) hL hell0 hn hac (X x) (X' x) hi hp hX'
  have hFb := pb_comp_contractions (arrayExtend J (PhaseVec (Fin m))) (arrayRestrict J (PhaseVec (Fin m)))
    (extend_norm_le _) (restrict_norm_le _) hX hS
  have hGb := pb_comp_contractions (arrayExtend B (PhaseGrad (D + 1) m)) (arrayRestrict B (PhaseGrad (D + 1) m))
    (extend_norm_le _) (restrict_norm_le _) hG hS
  refine ⟨pb_mono (pb_on_congr hFb hS (fun x hx => (hOut x hx).1.symm)) hK1
      (fun j => Nat.le_add_right _ _),
    pb_mono (pb_on_congr hGb hS (fun x hx => (hOut x hx).2.symm)) hK1
      (fun j => Nat.le_add_right _ _), ?_⟩
  intro y hy
  by_cases hy0 : y = 0
  · simp [hy0, cap_zero]
  let z := (‖y‖, unitNormal y)
  have hzy : z.1 • z.2 = y := by
    dsimp [z, unitNormal]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy0), one_smul]
  have hz : z ∈ S := ⟨⟨norm_pos_iff.mpr hy0, hy⟩, by
    change 1 / 2 < ‖unitNormal y‖ ∧ ‖unitNormal y‖ < 2
    rw [unitNormal_norm hy0]
    norm_num⟩
  obtain ⟨_, _, _, hYi, hYp, hY', hFlim, hGlim⟩ := hvals z hz
  have ho0 : o (0, z.2) = ballOps L R J ν := by simp [o, poleLayer, cap_zero, J]
  rw [ho0] at hYi hGlim
  obtain ⟨hFY, hGY⟩ := pole_center_eq L R ν hL hell0 hν Y Y' hYi hYp hY'
  obtain ⟨hFX', hGX'⟩ := hOut z hz
  change ballFlux L R (unitNormal (capPoint ν e (z.1 • z.2))) = _ at hFX'
  change ballGradient L R (unitNormal (capPoint ν e (z.1 • z.2))) = _ at hGX'
  rw [hzy] at hFX' hGX'
  have hpp : K ^ b ≤ K ^ p' 0 := pow_le_pow_right₀ hK1 (Nat.le_add_left _ _)
  have hprod := mul_le_mul_of_nonneg_right hpp (norm_nonneg y)
  have hFc := compress_sub_le (arrayExtend J V) (arrayRestrict J V)
    (extend_norm_le J) (restrict_norm_le J) (X z) (fast.comp (Y.comp (ContinuousLinearMap.adjoint fast)))
  let T0 := (ballOps L R J ν).tangent.comp fast
  have hGc := compress_sub_le (arrayExtend B (PhaseGrad (D + 1) m))
    (arrayRestrict B (PhaseGrad (D + 1) m)) (extend_norm_le B) (restrict_norm_le B)
    (G z) (T0.comp (Y'.comp (ContinuousLinearMap.adjoint T0)))
  rw [hFX', hGX', hFY, hGY]
  exact ⟨hFc.trans (hFlim.trans hprod), hGc.trans (hGlim.trans hprod)⟩

end BoundaryLayers.Order
