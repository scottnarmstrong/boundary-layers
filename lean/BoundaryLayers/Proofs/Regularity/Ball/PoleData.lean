/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Ball.Away
public import BoundaryLayers.Proofs.Regularity.Ball.PoleAlgebra
public import BoundaryLayers.Proofs.Regularity.Ball.Family
import all BoundaryLayers.Proofs.Regularity.Layer.Family

/-! Frequency bounds at a pole. -/

open Set ContinuousLinearMap
open scoped RealInnerProductSpace

namespace BoundaryLayers.Ball

open RegLayer

variable {D m : ℕ}

@[expose] public noncomputable def slowModes (R : ℕ) (ν : Point (D + 1)) : Finset (PhaseMode (D + 1)) :=
  open Classical in (nonzeroModes (D + 1) R).filter fun k => project ν (phaseFreq k) = 0

public theorem mem_slowModes {R : ℕ} {ν : Point (D + 1)} {k : PhaseMode (D + 1)} :
    k ∈ slowModes R ν ↔ k ∈ nonzeroModes (D + 1) R ∧ project ν (phaseFreq k) = 0 :=
  Finset.mem_filter

public theorem slowModes_subset (R : ℕ) (ν : Point (D + 1)) :
    slowModes R ν ⊆ nonzeroModes (D + 1) R := fun _ hk => (mem_slowModes.mp hk).1

public theorem slow_fast_disjoint (R : ℕ) (ν : Point (D + 1)) :
    Disjoint (slowModes R ν) (activeModes R ν) := by
  rw [Finset.disjoint_left]
  exact fun _ hs hf => (Finset.mem_filter.mp hf).2 (mem_slowModes.mp hs).2

public theorem slow_or_fast {R : ℕ} (ν : Point (D + 1)) {k : PhaseMode (D + 1)}
    (hk : k ∈ nonzeroModes (D + 1) R) : k ∈ slowModes R ν ∨ k ∈ activeModes R ν := by
  by_cases hp : project ν (phaseFreq k) = 0
  · exact Or.inl (mem_slowModes.mpr ⟨hk, hp⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨nonzeroModes_subset _ _ hk, hp⟩)

@[expose] public noncomputable def poleLayer
    (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
    (R : ℕ) (ν : Point (D + 1)) (e : Point D →ₗᵢ[ℝ] Point (D + 1)) (x : ℝ × Point D) :=
  ballOps L R (nonzeroModes (D + 1) R) (capPoint ν e (x.1 • x.2))

@[expose] public noncomputable def poleTau (R : ℕ) (ν : Point (D + 1))
    (e : Point D →ₗᵢ[ℝ] Point (D + 1)) (j : PhaseMode (D + 1)) (x : ℝ × Point D) :
    PhaseVec (Fin m) →L[ℂ] ModeArray (modeBall (D + 1) R) (PhaseGrad (D + 1) m) :=
  (oneMode _ j).comp (Complex.I • normalMap (phaseA ν j • slowVector ν e x))

public theorem cap_input_small {r : ℝ} {x : ℝ × Point D}
    (hr : r ≤ 1 / 8) (hx : x ∈ Ioo (-r) r ×ˢ wideAngles D) :
    ‖x.1 • x.2‖ ≤ 1 := by
  have hx1 : |x.1| ≤ r := abs_le.mpr ⟨hx.1.1.le, hx.1.2.le⟩
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ r * 4 := mul_le_mul hx1 hx.2.2.le (norm_nonneg _) ((abs_nonneg _).trans hx1)
    _ ≤ 1 := by linarith

private theorem slow_freq {R : ℕ} {ν : Point (D + 1)} {j : PhaseMode (D + 1)}
    (hj : j ∈ slowModes R ν) : phaseFreq j = phaseA ν j • ν :=
  sub_eq_zero.mp (mem_slowModes.mp hj).2

private theorem slow_phase_large {R : ℕ} {ν : Point (D + 1)} {j : PhaseMode (D + 1)}
    (hν : ‖ν‖ = 1) (hj : j ∈ slowModes R ν) : 2 * Real.pi ≤ |phaseA ν j| := by
  have h : ‖phaseFreq j‖ = |phaseA ν j| := by
    rw [slow_freq hj, norm_smul, hν, mul_one, Real.norm_eq_abs]
  rw [← h, phaseFreq_norm]
  exact le_mul_of_one_le_right (by positivity) (lattice_norm_ge (mem_nonzeroModes.mp (mem_slowModes.mp hj).1).1)

public theorem pole_fast_frequency {R : ℕ} {k : PhaseMode (D + 1)} (hk : k ≠ 0) (hkR : ‖lattice k‖ ≤ R)
    {e : Point D →ₗᵢ[ℝ] Point (D + 1)} (he : ∀ θ, ⟪direction k, e θ⟫ = 0)
    {K r : ℝ} (hR : 2 ≤ R) (hK : 128 * (R : ℝ) ^ 2 ≤ K) (hr : r ≤ K⁻¹)
    {x : ℝ × Point D} (hx : x ∈ Ioo (-r) r ×ˢ wideAngles D)
    {j : PhaseMode (D + 1)} (hj : j ∈ activeModes R (direction k)) :
    K⁻¹ ≤ ‖project (capPoint (direction k) e (x.1 • x.2)) (phaseFreq j)‖ := by
  have hR' : (2 : ℝ) ≤ R := by exact_mod_cast hR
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

public theorem pole_slow_frequency {R : ℕ} {ν : Point (D + 1)} (hν : ‖ν‖ = 1)
    {e : Point D →ₗᵢ[ℝ] Point (D + 1)} (he : ∀ θ, ⟪ν, e θ⟫ = 0) {x : ℝ × Point D}
    (hx : ‖x.1 • x.2‖ ≤ 1) (hθ : x.2 ∈ wideAngles D) (hρ : x.1 ≠ 0)
    {j : PhaseMode (D + 1)} (hj : j ∈ slowModes R ν) :
    project (capPoint ν e (x.1 • x.2)) (phaseFreq j) ≠ 0 := by
  rw [slow_freq hj, cap_project_slow hν he x hx]
  apply smul_ne_zero hρ
  apply smul_ne_zero (abs_pos.mp (lt_of_lt_of_le (by positivity) (slow_phase_large hν hj)))
  exact norm_pos_iff.mp (by rw [slowVector_norm hν he x hx]; linarith [hθ.1])

public theorem pole_tangent_slow
    (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
    {R : ℕ} {ν : Point (D + 1)} (hν : ‖ν‖ = 1)
    {e : Point D →ₗᵢ[ℝ] Point (D + 1)} (he : ∀ θ, ⟪ν, e θ⟫ = 0) {x : ℝ × Point D}
    (hx : ‖x.1 • x.2‖ ≤ 1) {j : PhaseMode (D + 1)} (hj : j ∈ slowModes R ν) (v : PhaseVec (Fin m)) :
    (poleLayer L R ν e x).tangent (oneMode _ j v) = (x.1 : ℂ) • poleTau R ν e j x v := by
  rw [poleLayer, tangent_oneMode L R _ (slowModes_subset R ν hj), slow_freq hj,
    cap_project_slow hν he x hx]
  have h (z : Point (D + 1)) : normalMap (x.1 • z) v = (x.1 : ℂ) • normalMap z v := by
    apply PiLp.ext
    intro i
    change ((x.1 * z i.1 : ℝ) : ℂ) * v i.2 = (x.1 : ℂ) * ((z i.1 : ℂ) * v i.2)
    rw [Complex.ofReal_mul, mul_assoc]
  rw [h, smul_comm, map_smul]
  rfl

public theorem pole_tau_lower {K : ℝ} (hK : 2 ≤ K) {R : ℕ} {ν : Point (D + 1)} (hν : ‖ν‖ = 1)
    {e : Point D →ₗᵢ[ℝ] Point (D + 1)} (he : ∀ θ, ⟪ν, e θ⟫ = 0) {x : ℝ × Point D}
    (hx : ‖x.1 • x.2‖ ≤ 1) (hθ : x.2 ∈ wideAngles D)
    {j : PhaseMode (D + 1)} (hj : j ∈ slowModes R ν) (v : PhaseVec (Fin m)) :
    K⁻¹ * ‖v‖ ≤ ‖poleTau R ν e j x v‖ := by
  have hjB := nonzeroModes_subset _ _ (slowModes_subset R ν hj)
  rw [poleTau, comp_apply, oneMode_norm hjB, smul_apply, norm_smul, Complex.norm_I, one_mul,
    normal_norm, norm_smul, Real.norm_eq_abs, slowVector_norm hν he x hx]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hα : 2 ≤ |phaseA ν j| := by linarith [slow_phase_large hν hj, Real.pi_gt_three]
  have h : (1 / 2 : ℝ) ≤ |phaseA ν j| * ‖x.2‖ := by
    have h := mul_le_mul hα hθ.1.le (by norm_num) (abs_nonneg _)
    linarith
  exact (inv_anti₀ (by norm_num : (0 : ℝ) < 2) hK).trans (by simpa using h)

end BoundaryLayers.Ball
