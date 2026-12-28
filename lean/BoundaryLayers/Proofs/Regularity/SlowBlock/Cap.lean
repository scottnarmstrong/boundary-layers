/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Ball.Polar
import all BoundaryLayers.Proofs.Regularity.Ball.PoleFamily
import all BoundaryLayers.Proofs.Regularity.Layer.Family

/-! Cap coordinates including cutoff one. -/

open Set ContinuousLinearMap
open scoped RealInnerProductSpace

namespace BoundaryLayers.RegSlowBlock

open Ball RegLayer

variable {D m : ℕ}

public theorem base_size {K : ℝ} {R : ℕ} (hR : 1 ≤ R) (hK : 128 * (R : ℝ) ^ 2 ≤ K) :
    8 ≤ K ∧ 4 * Real.pi * R ≤ K := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hπ := Real.pi_lt_four
  have hs : (R : ℝ) ≤ (R : ℝ) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hR') (show (0 : ℝ) ≤ R by positivity)]
  constructor
  · nlinarith
  · nlinarith [mul_nonneg (show 0 ≤ (R : ℝ) by linarith) (sub_nonneg.mpr hπ.le)]

public theorem fast_frequency {R : ℕ} {k : PhaseMode (D + 1)} (hk : k ≠ 0) (hkR : ‖lattice k‖ ≤ R)
    {e : Point D →ₗᵢ[ℝ] Point (D + 1)} (he : ∀ θ, ⟪direction k, e θ⟫ = 0)
    {K r : ℝ} (hR : 1 ≤ R) (hK : 128 * (R : ℝ) ^ 2 ≤ K) (hr : r ≤ K⁻¹)
    {x : ℝ × Point D} (hx : x ∈ Ioo (-r) r ×ˢ wideAngles D)
    {j : PhaseMode (D + 1)} (hj : j ∈ activeModes R (direction k)) :
    K⁻¹ ≤ ‖project (capPoint (direction k) e (x.1 • x.2)) (phaseFreq j)‖ := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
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
  have hfreq : ‖phaseFreq j‖ ≤ 2 * Real.pi * R := by rw [phaseFreq_norm]; gcongr
  have herr : ‖project (capPoint (direction k) e (x.1 • x.2)) (phaseFreq j) -
      project (direction k) (phaseFreq j)‖ ≤ 32 * Real.pi * R * K⁻¹ := by
    refine (project_lipschitz hn hν _).trans ?_
    calc
      _ ≤ 2 * (8 * K⁻¹) * (2 * Real.pi * R) := by gcongr
      _ = _ := by ring
  have hπ : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hR0 : (0 : ℝ) < R := by linarith
  have hRle : (R : ℝ) ≤ K := by nlinarith
  have hRinv : K⁻¹ ≤ (R : ℝ)⁻¹ := inv_anti₀ hR0 hRle
  have herr' : 32 * Real.pi * R * K⁻¹ ≤ Real.pi * (R : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hK0]
    have haux : 32 * (R : ℝ) ^ 2 ≤ K := by nlinarith
    have h := mul_le_mul_of_nonneg_left haux (show 0 ≤ Real.pi * (R : ℝ)⁻¹ by positivity)
    convert h using 1
    field_simp
  have hbase' : 2 * Real.pi * (R : ℝ)⁻¹ ≤ ‖project (direction k) (phaseFreq j)‖ :=
    (mul_le_mul_of_nonneg_left (inv_anti₀ (zero_lt_one.trans_le (lattice_norm_ge hk)) hkR) (by positivity)).trans hbase
  have htri := norm_le_norm_add_norm_sub (project (capPoint (direction k) e (x.1 • x.2)) (phaseFreq j))
    (project (direction k) (phaseFreq j))
  linarith [herr.trans herr', mul_le_mul_of_nonneg_right hπ (inv_nonneg.mpr hR0.le)]

public theorem cap_family :
    ∃ a : ℕ → ℕ, 1 ≤ a 0 ∧
    ∀ (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
      (R : ℕ) (k : PhaseMode (D + 1)) (e : Point D →ₗᵢ[ℝ] Point (D + 1)) (K ell M : ℝ),
      1 ≤ R → k ≠ 0 → ‖lattice k‖ ≤ R → (∀ θ, ⟪direction k, e θ⟫ = 0) →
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
  have hK8 := (base_size hR hK).1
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
    have hbase := (base_size hR hK).2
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
    exact ball_layer L R J (n x) (hn x hx) hJB (base_size hR hK).2 hM hell hL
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
      (fun j hj => fast_frequency hk hkR he hR hK hr hx hj) f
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

public theorem active {R : ℕ} {k : PhaseMode (D + 1)} (hk : k ≠ 0) (hkR : ‖lattice k‖ ≤ R)
    {e : Point D →ₗᵢ[ℝ] Point (D + 1)} (he : ∀ θ, ⟪direction k, e θ⟫ = 0)
    {K r : ℝ} (hR : 1 ≤ R) (hK : 128 * (R : ℝ) ^ 2 ≤ K) (hr : r ≤ K⁻¹)
    {x : ℝ × Point D} (hx : x ∈ Ioo (-r) r ×ˢ wideAngles D) (hρ : 0 < x.1) :
    activeModes R (capPoint (direction k) e (x.1 • x.2)) = nonzeroModes (D + 1) R := by
  have hK8 := (base_size hR hK).1
  have hr8 : r ≤ 1 / 8 := hr.trans (by simpa using inv_anti₀ (show (0 : ℝ) < 8 by norm_num) hK8)
  apply activeModes_eq
  intro j hj
  rcases slow_or_fast (direction k) hj with hs | hf
  · exact pole_slow_frequency (direction_unit hk) he (cap_input_small hr8 hx) hx.2 hρ.ne' hs
  · exact norm_pos_iff.mp ((inv_pos.mpr (by linarith)).trans_le
      (fast_frequency hk hkR he hR hK hr hx hf))

end BoundaryLayers.RegSlowBlock
