/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Ball.Coordinates
public import BoundaryLayers.Proofs.Regularity.Ball.Modes
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Active modes away from the poles. -/

open Set
open scoped RealInnerProductSpace

namespace BoundaryLayers.Ball

variable {d : ℕ}

@[expose] public noncomputable def nonzeroModes (d R : ℕ) : Finset (PhaseMode d) :=
  (modeBall d R).erase 0

public theorem mem_nonzeroModes {R : ℕ} {k : PhaseMode d} :
    k ∈ nonzeroModes d R ↔ k ≠ 0 ∧ ‖lattice k‖ ≤ R :=
  Finset.mem_erase.trans (and_congr_right fun _ => modeBall_mem)

public theorem nonzeroModes_subset (d R : ℕ) : nonzeroModes d R ⊆ modeBall d R :=
  Finset.erase_subset _ _

public theorem activeModes_subset (R : ℕ) (n : Point d) : activeModes R n ⊆ nonzeroModes d R := by
  intro k hk
  obtain ⟨hk, hp⟩ := Finset.mem_filter.mp hk
  apply Finset.mem_erase.mpr ⟨?_, hk⟩
  rintro rfl
  exact hp (by simp [phaseFreq_zero, project])

public theorem activeModes_eq {R : ℕ} {n : Point d}
    (h : ∀ k ∈ nonzeroModes d R, project n (phaseFreq k) ≠ 0) :
    activeModes R n = nonzeroModes d R :=
  Finset.Subset.antisymm (activeModes_subset _ _) fun k hk =>
    Finset.mem_filter.mpr ⟨nonzeroModes_subset _ _ hk, h k hk⟩

@[expose] public noncomputable def away (R : ℕ) (lo hi δ : ℝ) : Set (Point d) :=
  {x | (lo < ‖x‖ ∧ ‖x‖ < hi) ∧
    ∀ k, PrimitiveVector k → ‖lattice k‖ ≤ R → δ < ‖unitNormal x - direction k‖}

public theorem away_open {R : ℕ} {lo hi δ : ℝ} (hlo : 0 ≤ lo) :
    IsOpen (away (d := d) R lo hi δ) := by
  classical
  let T : Finset (PhaseMode d) := (modeBall d R).filter PrimitiveVector
  let V := {x : Point d | lo < ‖x‖} ∩ {x : Point d | ‖x‖ < hi}
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hsub : V ⊆ ({0} : Set (Point d))ᶜ := by
    intro x hx
    simp only [mem_compl_iff, mem_singleton_iff]
    exact norm_pos_iff.mp (hlo.trans_lt hx.1)
  have h (k : PhaseMode d) : IsOpen (V ∩ {x | δ < ‖unitNormal x - direction k‖}) := by
    have hc : ContinuousOn (fun x => ‖unitNormal x - direction k‖) V :=
      ((unitNormal_contDiff.continuousOn.mono hsub).sub continuousOn_const).norm
    exact hc.isOpen_inter_preimage hV isOpen_Ioi
  have he : away (d := d) R lo hi δ =
      V ∩ ⋂ k ∈ T, (V ∩ {x | δ < ‖unitNormal x - direction k‖}) := by
    ext x
    simp only [away, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨hx, hk⟩
      exact ⟨hx, fun k hkt => ⟨hx, hk k (Finset.mem_filter.mp hkt).2
        (mem_modeBall_norm (Finset.mem_filter.mp hkt).1)⟩⟩
    · rintro ⟨hx, hk⟩
      exact ⟨hx, fun k hp hb => (hk k (Finset.mem_filter.mpr ⟨modeBall_mem.mpr hb, hp⟩)).2⟩
  rw [he]
  exact hV.inter (T.finite_toSet.isOpen_biInter fun k _ => h k)

private theorem project_unit_lower {n μ : Point d} {δ : ℝ} (hn : ‖n‖ = 1) (hμ : ‖μ‖ = 1)
    (hδ : 0 ≤ δ) (hp : δ ≤ ‖n - μ‖) (hm : δ ≤ ‖n + μ‖) :
    δ / 2 ≤ ‖project n μ‖ := by
  let c := ⟪n, μ⟫
  have hp' := pow_le_pow_left₀ hδ hp 2
  have hm' := pow_le_pow_left₀ hδ hm 2
  rw [norm_sub_sq_real, hn, hμ] at hp'
  rw [norm_add_sq_real, hn, hμ] at hm'
  change δ ^ 2 ≤ 1 ^ 2 - 2 * c + 1 ^ 2 at hp'
  change δ ^ 2 ≤ 1 ^ 2 + 2 * c + 1 ^ 2 at hm'
  have he : ‖project n μ‖ ^ 2 = 1 - c ^ 2 := by
    rw [project, ← show c = ⟪n, μ⟫ from rfl, norm_sub_sq_real, hμ, real_inner_smul_right,
      show ⟪μ, n⟫ = c from real_inner_comm n μ, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (norm_nonneg _)
  rw [he]
  by_cases hc : 0 ≤ c
  · have h := mul_nonneg hc (show 0 ≤ 1 - c by nlinarith)
    nlinarith [sq_nonneg δ]
  · have h := mul_nonneg (by linarith [lt_of_not_ge hc] : 0 ≤ -c) (show 0 ≤ 1 + c by nlinarith)
    nlinarith [sq_nonneg δ]

public theorem away_frequency {R : ℕ} {lo hi δ : ℝ} {x : Point d}
    (hlo : 0 ≤ lo) (hδ : 0 ≤ δ) (hx : x ∈ away R lo hi δ) {k : PhaseMode d}
    (hk : k ∈ nonzeroModes d R) :
    δ ≤ ‖project (unitNormal x) (phaseFreq k)‖ := by
  obtain ⟨hk0, hkR⟩ := mem_nonzeroModes.mp hk
  obtain ⟨j, hj, he, hjk⟩ := exists_primitive hk0
  have hp := hx.2 j hj (hjk.trans hkR)
  have hm := hx.2 (-j) (primitive_neg hj) (by rw [lattice_neg, norm_neg]; exact hjk.trans hkR)
  rw [he] at hp
  rw [direction_neg, he, sub_neg_eq_add] at hm
  have hn := unitNormal_norm (norm_pos_iff.mp (hlo.trans_lt hx.1.1))
  have hl := lattice_norm_ge hk0
  have hproj := project_unit_lower hn (direction_unit hk0) hδ hp.le hm.le
  have hf : phaseFreq k = (2 * Real.pi * ‖lattice k‖) • direction k := by
    rw [direction, smul_smul, phaseFreq]
    congr 1
    field_simp [ne_of_gt (zero_lt_one.trans_le hl)]
  rw [hf, project_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hc : 2 ≤ 2 * Real.pi * ‖lattice k‖ := by
    have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    nlinarith [mul_nonneg (sub_nonneg.mpr hπ) (sub_nonneg.mpr hl)]
  calc
    δ = 2 * (δ / 2) := by ring
    _ ≤ _ := mul_le_mul hc hproj (by positivity) (by positivity)

public theorem away_buffer {R a : ℕ} (hR : 2 ≤ R) {r : ℝ} (hr : r ≤ ((R : ℝ) ^ a)⁻¹ / 16)
    {x : Point d} (hx : x ∈ away R (1 / 2) 2 (((R : ℝ) ^ a)⁻¹)) :
    Metric.ball x r ⊆ away R (1 / 4) 4 (((R : ℝ) ^ (a + 1))⁻¹) := by
  have hR' : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  have hRa : ((R : ℝ) ^ a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hx0 : 0 < ‖x‖ := by linarith [hx.1.1]
  intro y hy
  have hd := Metric.mem_ball.mp hy
  rw [dist_eq_norm, norm_sub_rev] at hd
  have hny := abs_norm_sub_norm_le x y
  rw [abs_le] at hny
  have hy1 : 1 / 4 < ‖y‖ := by linarith [hx.1.1, hny.2]
  have hy2 : ‖y‖ < 4 := by linarith [hx.1.2, hny.1]
  refine ⟨⟨hy1, hy2⟩, fun k hk hkR => ?_⟩
  have hy0 : y ≠ 0 := norm_pos_iff.mp (by linarith)
  have hn := unitNormal_dist hx0 hy0
  have hinv : ‖x‖⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hx0]
    linarith [hx.1.1]
  have hdist : ‖unitNormal x - unitNormal y‖ ≤ ((R : ℝ) ^ a)⁻¹ / 4 := by
    calc
      _ ≤ 2 * ‖x‖⁻¹ * ‖x - y‖ := hn
      _ ≤ 2 * 2 * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (by norm_num)) (norm_nonneg _)
      _ ≤ _ := by linarith
  have hs : ((R : ℝ) ^ (a + 1))⁻¹ ≤ ((R : ℝ) ^ a)⁻¹ / 2 := by
    rw [pow_succ, mul_inv]
    have h : (R : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hR'
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((R : ℝ) ^ a)⁻¹)
  have htri : ‖unitNormal x - direction k‖ ≤
      ‖unitNormal x - unitNormal y‖ + ‖unitNormal y - direction k‖ := norm_sub_le_norm_sub_add_norm_sub ..
  have hbig := hx.2 k hk hkR
  linarith [inv_nonneg.mpr (pow_nonneg hR0.le a)]

end BoundaryLayers.Ball
