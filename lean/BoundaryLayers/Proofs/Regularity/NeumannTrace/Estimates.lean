/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.NeumannTrace.Modes
import all BoundaryLayers.Proofs.Dio.CertificateAndArithmeticTail.NormalArithmetic
import BoundaryLayers.Proofs.Regularity.BallSlope.Geometry
import BoundaryLayers.Proofs.Regularity.SlowSolution.Modes
import BoundaryLayers.Proofs.Regularity.RationalLimit.Geometry

/-! Division by tangential frequencies in the trace estimate. -/

open Filter Set Topology

noncomputable section

namespace BoundaryLayers.NeumannTrace

open Ball BallSlope SlowSolutionProof

variable {d m : ℕ}
local notation "V" => PhaseVec (Fin m)

@[expose] public def gradientMode (n : Point d) (j : PhaseMode d) (a : V) : PhaseGrad d m :=
  -Complex.I • phaseNormal (project n (phaseFreq j)) a

public theorem gradientMode_norm (n : Point d) (j : PhaseMode d) (a : V) :
    ‖gradientMode n j a‖ = phaseP n j * ‖a‖ := by
  unfold gradientMode
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  exact Ball.normal_norm _ _

public theorem gradientMode_sub (n : Point d) (j : PhaseMode d) (a b : V) :
    gradientMode n j (a - b) = gradientMode n j a - gradientMode n j b := by
  change -Complex.I • normalMap (project n (phaseFreq j)) (a - b) = _
  rw [map_sub, smul_sub]
  rfl

public theorem gradientMode_difference (n p : Point d) (j : PhaseMode d) (a : V) :
    ‖gradientMode n j a - gradientMode p j a‖ =
      ‖project n (phaseFreq j) - project p (phaseFreq j)‖ * ‖a‖ := by
  change ‖-Complex.I • normalMap (project n (phaseFreq j)) a -
    -Complex.I • normalMap (project p (phaseFreq j)) a‖ = _
  rw [← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul]
  have h : phaseNormal (project n (phaseFreq j)) a - phaseNormal (project p (phaseFreq j)) a =
      phaseNormal (project n (phaseFreq j) - project p (phaseFreq j)) a := by
    apply PiLp.ext
    intro i
    simp [phaseNormal, Complex.ofReal_sub, sub_mul]
  rw [show normalMap (project n (phaseFreq j)) a - normalMap (project p (phaseFreq j)) a = _ from h]
  exact normal_norm _ _

public theorem phaseFreq_lower {j : PhaseMode d} (hj : j ≠ 0) : 2 * Real.pi ≤ ‖phaseFreq j‖ := by
  rw [phaseFreq_norm]
  exact le_mul_of_one_le_right (by positivity) (lattice_norm_ge hj)

public theorem diophantine_phaseP_pos {n : Point d} (hn : Diophantine n) {j : PhaseMode d} (hj : j ≠ 0) :
    0 < phaseP n j := by
  obtain ⟨_, κ, hκ, h⟩ := hn
  have hh := (mul_pos hκ (Real.rpow_pos_of_pos (zero_lt_one.trans_le (lattice_norm_ge hj)) _)).trans_le (h j hj)
  rw [phaseP, RationalLimit.project_phaseFreq, norm_smul, Real.norm_of_nonneg (by positivity)]
  positivity

private theorem closest_normal {n : Point d} (hn : ‖n‖ = 1) {j : PhaseMode d} (hj : j ≠ 0) :
    ∃ p : Point d, ‖p‖ = 1 ∧ project p (phaseFreq j) = 0 ∧
      ‖n - p‖ ≤ 2 * phaseP n j / ‖phaseFreq j‖ := by
  let ν := direction j
  have hν : ‖ν‖ = 1 := direction_unit hj
  have hνproj : project ν ν = 0 := by simp [project, hν]
  have hl : phaseFreq j = ‖phaseFreq j‖ • ν := by
    rw [phaseFreq_norm]
    change phaseFreq j = (2 * Real.pi * ‖lattice j‖) • (‖lattice j‖⁻¹ • lattice j)
    rw [smul_smul]
    have hpos := zero_lt_one.trans_le (lattice_norm_ge hj)
    have hcancel : (2 * Real.pi * ‖lattice j‖) * ‖lattice j‖⁻¹ = 2 * Real.pi := by field_simp
    rw [hcancel, phaseFreq]
  have hproj : phaseP n j = ‖phaseFreq j‖ * ‖project n ν‖ := by
    unfold phaseP
    conv_lhs => rw [hl, project_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
  have heq : 2 * phaseP n j / ‖phaseFreq j‖ = 2 * ‖project n ν‖ := by
    rw [hproj]
    field_simp [ne_of_gt (Real.two_pi_pos.trans_le (phaseFreq_lower hj))]
  rw [heq]
  by_cases h : 0 ≤ inner ℝ n ν
  · refine ⟨ν, hν, ?_, ?_⟩
    · rw [hl, project_smul, hνproj, smul_zero]
    · simpa only [dist_eq_norm] using dist_le_two_project n ν hn hν h
  · refine ⟨-ν, by rw [norm_neg, hν], ?_, ?_⟩
    · rw [hl, project_smul]
      have he : project (-ν) ν = project ν ν := by simp [project, inner_neg_left, neg_smul]
      rw [he, hνproj, smul_zero]
    · have ha : 0 ≤ inner ℝ n (-ν) := by rw [inner_neg_right]; linarith [lt_of_not_ge h]
      have hd := dist_le_two_project n (-ν) hn (by rw [norm_neg, hν]) ha
      rw [dist_eq_norm, show project n (-ν) = -project n ν by rw [project, project, inner_neg_right, neg_smul]; abel, norm_neg] at hd
      exact hd

public theorem traceBound_of_lipschitz {n : Point d} (hn : Diophantine n)
    {j : PhaseMode d} (hj : j ≠ 0) (Y : Point d → PhaseGrad d m) (a : V) (A : ℝ)
    (hY : Y n = gradientMode n j a) (hzero : ∀ p, ‖p‖ = 1 → project p (phaseFreq j) = 0 → Y p = 0)
    (hLip : ∀ p, ‖p‖ = 1 → ‖Y n - Y p‖ ≤ A * ‖n - p‖) (hA : 0 ≤ A) :
    ‖a‖ ≤ A / Real.pi := by
  obtain ⟨p, hp, hp', hdist⟩ := closest_normal hn.1 hj
  have h := hLip p hp
  rw [hY, hzero p hp hp', sub_zero, gradientMode_norm] at h
  have hp0 := diophantine_phaseP_pos hn hj
  have hj0 := Real.two_pi_pos.trans_le (phaseFreq_lower hj)
  have hb := h.trans (mul_le_mul_of_nonneg_left hdist hA)
  have heq : A * (2 * phaseP n j / ‖phaseFreq j‖) =
      phaseP n j * (2 * A / ‖phaseFreq j‖) := by ring
  rw [heq] at hb
  refine ((mul_le_mul_iff_right₀ hp0).mp hb).trans ?_
  have hd := div_le_div_of_nonneg_left (show 0 ≤ 2 * A by positivity) Real.two_pi_pos (phaseFreq_lower hj)
  convert hd using 1
  field_simp [Real.pi_ne_zero]

public theorem nearPoint_distance {ν ω : Point d} {r : ℝ} (hν : ‖ν‖ = 1) (hω : ‖ω‖ = 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ‖nearPoint ν ω r - ν‖ ≤ 2 * r := by
  let s := √(1 - r ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs1 : s ≤ 1 := by nlinarith
  have hs : 1 - s ≤ r ^ 2 := by nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1)]
  have hh : nearPoint ν ω r - ν = (s - 1) • ν + r • ω := by
    unfold nearPoint
    rw [sub_smul, one_smul]
    abel
  rw [hh]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, hν, hω, mul_one, mul_one, Real.norm_of_nonneg hr,
    Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hs1)]
  linarith [mul_le_of_le_one_right hr hr']

public theorem fast_sub_bound {ν n : Point d} {j : PhaseMode d} {a b : V} {A B r γ : ℝ}
    (hn : ‖n‖ = 1) (hν : ‖ν‖ = 1) (hγ : 0 < γ) (hg : γ ≤ phaseP ν j)
    (hnν : ‖n - ν‖ ≤ 2 * r) (ha : ‖phaseFreq j‖ * ‖a‖ ≤ A)
    (hY : ‖gradientMode n j a - gradientMode ν j b‖ ≤ B * r) :
    ‖a - b‖ ≤ (B + 4 * A) / γ * r := by
  have h := norm_sub_le (gradientMode n j a - gradientMode ν j b)
    (gradientMode n j a - gradientMode ν j a)
  rw [show gradientMode n j a - gradientMode ν j b -
    (gradientMode n j a - gradientMode ν j a) = gradientMode ν j (a - b) by
      rw [gradientMode_sub]; abel, gradientMode_norm, gradientMode_difference] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hγ, mul_comm ‖a - b‖ γ]
  refine (mul_le_mul_of_nonneg_right hg (norm_nonneg _)).trans (h.trans ?_)
  refine (add_le_add hY (mul_le_mul_of_nonneg_right (project_lipschitz hn hν _) (norm_nonneg _))).trans ?_
  calc
    _ = B * r + (2 * ‖n - ν‖) * (‖phaseFreq j‖ * ‖a‖) := by ring
    _ ≤ B * r + (2 * (2 * r)) * A := by
      have hr : 0 ≤ r := by linarith [norm_nonneg (n - ν)]
      gcongr
    _ = _ := by ring

private theorem slow_frequency_shape {k : PhaseMode d} (hk : k ≠ 0) {ω : Point d}
    (hω : ‖ω‖ = 1) (hνω : inner ℝ (direction k) ω = 0) (c : ℤ)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    phaseP (nearPoint (direction k) ω r) (c • k) = r * ‖phaseFreq (c • k)‖ ∧
    ‖project (nearPoint (direction k) ω r) (phaseFreq (c • k)) -
      r • (‖phaseFreq (c • k)‖ • slowFreq c ω)‖ ≤
      2 * ‖phaseFreq (c • k)‖ * r ^ 2 := by
  let ν := direction k
  let t := (c : ℝ) * (2 * Real.pi * ‖lattice k‖)
  let s := √(1 - r ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs1 : s ≤ 1 := by nlinarith
  have hs : 1 - s ≤ r ^ 2 := by nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1)]
  have hν : ‖ν‖ = 1 := direction_unit hk
  have hνω' : inner ℝ ν ω = 0 := hνω
  have hfreq : phaseFreq (c • k) = t • ν := by rw [slow_frequency c hk, smul_smul]
  have hpt : ‖phaseFreq (c • k)‖ = |t| := by rw [hfreq, norm_smul, Real.norm_eq_abs, hν, mul_one]
  have hβ : ‖phaseFreq (c • k)‖ • slowFreq c ω = (-t) • ω := by
    rw [slow_freq_scaled]
    congr 1
    dsimp [t]
    ring
  have hshape : project (nearPoint ν ω r) (phaseFreq (c • k)) = t • (r • (r • ν - s • ω)) := by
    rw [hfreq, project_smul]
    congr 1
    change project (s • ν + r • ω) ν = r • (r • ν - s • ω)
    rw [project, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      show inner ℝ ω ν = 0 from (real_inner_comm ν ω).trans hνω', mul_zero, add_zero, real_inner_self_eq_norm_sq, hν, one_pow,
      mul_one, smul_add, smul_smul, smul_smul, smul_sub, smul_smul, smul_smul]
    have hss : 1 - s * s = r * r := by nlinarith
    rw [show ν - ((s * s) • ν + (s * r) • ω) = (1 - s * s) • ν - (s * r) • ω by
      rw [sub_smul, one_smul]; abel, hss, mul_comm s r]
  have hu : ‖r • ν - s • ω‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, hνω', mul_zero, mul_zero,
      norm_smul, norm_smul, hν, hω, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    linarith
  constructor
  · rw [phaseP, hshape, norm_smul, norm_smul, Real.norm_of_nonneg hr, hu, mul_one, hpt, Real.norm_eq_abs, mul_comm]
  · rw [hshape, hβ]
    have hh : t • (r • (r • ν - s • ω)) - r • (-t • ω) =
        t • (r • (r • ν + (1 - s) • ω)) := by
      rw [sub_smul, one_smul, smul_sub, smul_add, smul_sub, smul_add, smul_sub, smul_comm r (-t), neg_smul]
      module
    rw [hh, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hr, hpt]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_add_le _ _) hr) (abs_nonneg _)).trans ?_
    rw [norm_smul, norm_smul, hν, hω, mul_one, mul_one, Real.norm_of_nonneg hr,
      Real.norm_of_nonneg (sub_nonneg.mpr hs1)]
    calc
      _ ≤ |t| * (r * (r + r)) := by gcongr; exact hs.trans (by simpa only [pow_two] using mul_le_of_le_one_right hr hr')
      _ = _ := by ring

public theorem slow_sub_bound {k : PhaseMode d} (hk : k ≠ 0) {ω : Point d}
    (hω : ‖ω‖ = 1) (hνω : inner ℝ (direction k) ω = 0) {c : ℤ} (hc : c ≠ 0)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) {a b : V} {B : ℝ}
    (hY : ‖gradientMode (nearPoint (direction k) ω r) (c • k) a -
      r • (-Complex.I • phaseNormal (‖phaseFreq (c • k)‖ • slowFreq c ω) b)‖ ≤ B * r ^ 2) :
    ‖a - b‖ ≤ (B / ‖phaseFreq (c • k)‖ + 2 * ‖b‖) * r := by
  let n := nearPoint (direction k) ω r
  let j := c • k
  let l := ‖phaseFreq j‖
  let p := l • slowFreq c ω
  have hl : 0 < l := Real.two_pi_pos.trans_le (phaseFreq_lower (smul_ne_zero hc hk))
  obtain ⟨hpn, hgeom⟩ := slow_frequency_shape hk hω hνω c hr.le (by linarith)
  have hb : ‖gradientMode n j b - r • (-Complex.I • phaseNormal p b)‖ ≤
      2 * l * r ^ 2 * ‖b‖ := by
    have he : gradientMode n j b - r • (-Complex.I • phaseNormal p b) =
        -Complex.I • phaseNormal (project n (phaseFreq j) - r • p) b := by
      apply PiLp.ext
      intro i
      simp [gradientMode, phaseNormal, Complex.real_smul, Complex.ofReal_sub]
      ring
    rw [he, norm_smul, norm_neg, Complex.norm_I, one_mul]
    change ‖normalMap (project n (phaseFreq j) - r • p) b‖ ≤ _
    rw [normal_norm]
    exact mul_le_mul_of_nonneg_right hgeom (norm_nonneg _)
  have hh := norm_sub_le (gradientMode n j a - r • (-Complex.I • phaseNormal p b))
    (gradientMode n j b - r • (-Complex.I • phaseNormal p b))
  rw [show gradientMode n j a - r • (-Complex.I • phaseNormal p b) -
    (gradientMode n j b - r • (-Complex.I • phaseNormal p b)) = gradientMode n j (a - b) by
      rw [gradientMode_sub]; abel, gradientMode_norm, hpn] at hh
  apply (mul_le_mul_iff_right₀ (mul_pos hr hl)).mp
  refine (hh.trans (add_le_add hY hb)).trans_eq ?_
  change B * r ^ 2 + 2 * l * r ^ 2 * ‖b‖ = (r * l) * ((B / l + 2 * ‖b‖) * r)
  field_simp [hl.ne']

end BoundaryLayers.NeumannTrace
