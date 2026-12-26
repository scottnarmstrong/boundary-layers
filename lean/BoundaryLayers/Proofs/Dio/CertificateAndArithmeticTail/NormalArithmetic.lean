/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Dio.Normals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log

/-! The exponent-two certificate of SZ16 L791–795 and L2722–2737, and
the cap estimate underlying AKMP L495–524. -/

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal BigOperators

namespace BoundaryLayers

variable {d : ℕ}

private def certificates (n : Point d) : Set ℝ :=
  insert 1 ((fun z : Fin d → ℤ => ‖project n (lattice z)‖ * ‖lattice z‖ ^ 2) ''
    {z | z ≠ 0})

private theorem certificates_nonempty (n : Point d) : (certificates n).Nonempty :=
  ⟨1, mem_insert _ _⟩

private theorem certificates_nonneg {n : Point d} {a : ℝ} (ha : a ∈ certificates n) :
    0 ≤ a := by
  rcases mem_insert_iff.mp ha with rfl | ⟨z, _, rfl⟩ <;> positivity

private theorem certificates_bddBelow (n : Point d) : BddBelow (certificates n) :=
  ⟨0, fun _ ha => certificates_nonneg ha⟩

private theorem kappa_lt_iff (n : Point d) (t : ℝ) :
    dioKappa n < t ↔ 1 < t ∨
      ∃ z : Fin d → ℤ, z ≠ 0 ∧ ‖project n (lattice z)‖ * ‖lattice z‖ ^ 2 < t := by
  change sInf (certificates n) < t ↔ _
  rw [csInf_lt_iff (certificates_bddBelow n) (certificates_nonempty n)]
  constructor
  · rintro ⟨a, ha, hat⟩
    rcases mem_insert_iff.mp ha with rfl | ⟨z, hz, rfl⟩
    · exact Or.inl hat
    · exact Or.inr ⟨z, hz, hat⟩
  · rintro (ht | ⟨z, hz, ht⟩)
    · exact ⟨1, mem_insert _ _, ht⟩
    · exact ⟨_, mem_insert_of_mem _ ⟨z, hz, rfl⟩, ht⟩

private theorem measurable_kappa : Measurable (dioKappa (d := d)) := by
  apply measurable_of_Iio
  intro t
  have hs : dioKappa (d := d) ⁻¹' Iio t =
      (⋃ _ : 1 < t, (univ : Set (Point d))) ∪
        ⋃ z : {z : Fin d → ℤ // z ≠ 0},
          {n | ‖project n (lattice z.1)‖ * ‖lattice z.1‖ ^ 2 < t} := by
    ext n
    simp [kappa_lt_iff, Subtype.exists]
  rw [hs]
  refine (MeasurableSet.iUnion fun _ => MeasurableSet.univ).union
    (MeasurableSet.iUnion fun z => ?_)
  have hproject : Continuous (fun n : Point d => project n (lattice z.1)) :=
    continuous_const.sub
      ((Continuous.inner (𝕜 := ℝ) continuous_id (continuous_const (y := lattice z.1))).smul
        continuous_id)
  exact (isOpen_lt (hproject.norm.mul continuous_const) continuous_const).measurableSet

private theorem coord_le_lattice_norm (z : Fin d → ℤ) (i : Fin d) :
    ((z i).natAbs : ℝ) ≤ ‖lattice z‖ := by
  rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
  exact PiLp.norm_apply_le (lattice z) i

private def latticeHeight (z : Fin d → ℤ) : ℕ :=
  Finset.univ.sup fun i => (z i).natAbs

private theorem natAbs_le_height (z : Fin d → ℤ) (i : Fin d) :
    (z i).natAbs ≤ latticeHeight z :=
  Finset.le_sup (f := fun k => (z k).natAbs) (Finset.mem_univ i)

private theorem height_pos {z : Fin d → ℤ} (hz : z ≠ 0) : 0 < latticeHeight z := by
  by_contra! h
  apply hz
  funext i
  have hi := (natAbs_le_height z i).trans h
  simpa using hi

private theorem height_le_norm (z : Fin d → ℤ) :
    (latticeHeight z : ℝ) ≤ ‖lattice z‖ := by
  rw [← Nat.le_floor_iff (norm_nonneg _)]
  exact Finset.sup_le fun i _ =>
    (Nat.le_floor_iff (norm_nonneg _)).mpr (coord_le_lattice_norm z i)

private theorem lattice_norm_pos {z : Fin d → ℤ} (hz : z ≠ 0) :
    0 < ‖lattice z‖ :=
  (Nat.cast_pos.mpr (height_pos hz)).trans_le (height_le_norm z)

private theorem certificate_iff {z : Fin d → ℤ} (hz : z ≠ 0) (n : Point d) (a : ℝ) :
    a * ‖lattice z‖ ^ (-2 : ℝ) ≤ ‖project n (lattice z)‖ ↔
      a ≤ ‖project n (lattice z)‖ * ‖lattice z‖ ^ 2 := by
  rw [Real.rpow_neg (norm_nonneg _), ← Nat.cast_ofNat (R := ℝ) (n := 2),
    Real.rpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos (lattice_norm_pos hz) _)]

/-- SZ16 L791–795 and L2722–2737. -/
public theorem DioKappaFacts.proof : DioKappaFacts.Stmt (d := d) := by
  refine ⟨measurable_kappa, fun n => ?_, fun n hn => ?_⟩
  · change 0 ≤ sInf (certificates n) ∧ sInf (certificates n) ≤ 1
    exact ⟨le_csInf (certificates_nonempty n) (fun _ => certificates_nonneg),
      csInf_le (certificates_bddBelow n) (mem_insert _ _)⟩
  have hcert : ∀ z : Fin d → ℤ, z ≠ 0 →
      dioKappa n * ‖lattice z‖ ^ (-2 : ℝ) ≤ ‖project n (lattice z)‖ := by
    intro z hz
    apply (certificate_iff hz n _).mpr
    exact csInf_le (certificates_bddBelow n) (mem_insert_of_mem _ ⟨z, hz, rfl⟩)
  refine ⟨⟨fun h => ⟨hn, dioKappa n, h, hcert⟩, ?_⟩, hcert⟩
  rintro ⟨_, c, hc, hc_bound⟩
  refine (lt_min (by norm_num : (0 : ℝ) < 1) hc).trans_le
    (le_csInf (certificates_nonempty n) ?_)
  intro a ha
  rcases mem_insert_iff.mp ha with rfl | ⟨z, hz, rfl⟩
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans ((certificate_iff hz n c).mp (hc_bound z hz))

private theorem project_norm_sq (n v : Point d) (hn : ‖n‖ = 1) :
    ‖project n v‖ ^ 2 = ‖v‖ ^ 2 - (inner ℝ n v) ^ 2 := by
  rw [project, norm_sub_sq_real, norm_smul, hn, mul_one, Real.norm_eq_abs,
    sq_abs, real_inner_smul_right, real_inner_comm v n]
  ring

private theorem dist_le_two_project (n v : Point d) (hn : ‖n‖ = 1) (hv : ‖v‖ = 1)
    (ha : 0 ≤ inner ℝ n v) : dist n v ≤ 2 * ‖project n v‖ := by
  have ha₁ : inner ℝ n v ≤ 1 := by
    simpa [hn, hv] using (real_inner_le_norm n v)
  have hsq := project_norm_sq n v hn
  have hdist : (dist n v) ^ 2 = 2 * (1 - inner ℝ n v) := by
    rw [dist_eq_norm, norm_sub_sq_real, hn, hv]
    ring
  have hnonneg := mul_nonneg ha (sub_nonneg.mpr ha₁)
  have hcomp : (dist n v) ^ 2 ≤ (2 * ‖project n v‖) ^ 2 := by
    nlinarith [sq_nonneg ‖project n v‖]
  exact (sq_le_sq₀ dist_nonneg (by positivity)).mp hcomp

private theorem project_smul (n v : Point d) (a : ℝ) :
    project n (a • v) = a • project n v := by
  simp only [project, real_inner_smul_right, smul_sub, smul_smul, mul_comm a]

private theorem two_caps (n w : Point d) (hn : ‖n‖ = 1) (hw : 0 < ‖w‖)
    {t : ℝ} (hbad : ‖project n w‖ * ‖w‖ ^ 2 < t) :
    let v := ‖w‖⁻¹ • w
    n ∈ Metric.ball v (2 * t / ‖w‖ ^ 3) ∪ Metric.ball (-v) (2 * t / ‖w‖ ^ 3) := by
  dsimp only
  let v := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := norm_smul_inv_norm (norm_pos_iff.mp hw)
  have hproj : ‖project n v‖ = ‖w‖⁻¹ * ‖project n w‖ := by
    rw [show v = ‖w‖⁻¹ • w from rfl, project_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hw)]
  have hdist : 2 * ‖project n v‖ < 2 * t / ‖w‖ ^ 3 := by
    rw [hproj, lt_div_iff₀ (pow_pos hw _)]
    calc
      2 * (‖w‖⁻¹ * ‖project n w‖) * ‖w‖ ^ 3 =
          2 * (‖project n w‖ * ‖w‖ ^ 2) := by field_simp
      _ < 2 * t := by linarith
  rcases le_total 0 (inner ℝ n v) with hp | hm
  · exact Or.inl ((dist_le_two_project n v hn hv hp).trans_lt hdist)
  · have hneg : 0 ≤ inner ℝ n (-v) := by simpa only [inner_neg_right, neg_nonneg] using hm
    have hproj_neg : project n (-v) = -project n v := by
      simpa only [neg_one_smul] using project_smul n v (-1)
    apply Or.inr
    apply (dist_le_two_project n (-v) hn (by simpa only [norm_neg] using hv) hneg).trans_lt
    rwa [hproj_neg, norm_neg]

private theorem kappa_lt_lattice {n : Point d} (hn : ‖n‖ = 1) (hd : 2 ≤ d)
    {t : ℝ} (ht : dioKappa n < t) :
    ∃ z : Fin d → ℤ, z ≠ 0 ∧ ‖project n (lattice z)‖ * ‖lattice z‖ ^ 2 < t := by
  rcases (kappa_lt_iff n t).mp ht with ht₁ | h
  · -- A coordinate vector supplies a witness when the inserted candidate 1 is below t.
    let i : Fin d := ⟨0, by omega⟩
    let z : Fin d → ℤ := Pi.single i 1
    have hz : z ≠ 0 := by
      intro h
      have hi := congrFun h i
      simp [z] at hi
    have hl : ‖lattice z‖ = 1 := by
      have he : lattice z = basis i := by
        ext j
        by_cases hji : j = i <;> simp [lattice, vec, z, basis, Pi.single_apply, hji]
      simp [he, basis]
    have hp : ‖project n (lattice z)‖ ≤ 1 := by
      apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [project_norm_sq n _ hn, hl]
      exact sub_le_self _ (sq_nonneg _)
    exact ⟨z, hz, (by simpa only [hl, one_pow, mul_one] using hp.trans_lt ht₁)⟩
  · exact h

private def latticeBox (d : ℕ) (j : ℕ) : Finset (Fin d → ℤ) :=
  let r := (2 : ℤ) ^ (j + 1)
  Fintype.piFinset fun _ : Fin d => Finset.Icc (-r) r

private def latticeShell (d : ℕ) (j : ℕ) : Finset (Fin d → ℤ) :=
  (latticeBox d j).filter fun z => 2 ^ j ≤ latticeHeight z ∧ latticeHeight z < 2 ^ (j + 1)

private theorem mem_own_shell {z : Fin d → ℤ} (hz : z ≠ 0) :
    z ∈ latticeShell d (Nat.log 2 (latticeHeight z)) := by
  let j := Nat.log 2 (latticeHeight z)
  have hupper : latticeHeight z < 2 ^ (j + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (latticeHeight z)
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_,
    Nat.pow_log_le_self 2 (height_pos hz).ne', hupper⟩
  rw [Finset.mem_Icc, ← abs_le, Int.abs_eq_natAbs]
  have hi := (natAbs_le_height z i).trans hupper.le
  exact_mod_cast hi

private theorem shell_card_le (d j : ℕ) :
    ((latticeShell d j).card : ℝ) ≤ (5 * (2 : ℝ) ^ j) ^ d := by
  let r := (2 : ℕ) ^ (j + 1)
  have hcount : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by
    rw [Int.card_Icc]
    omega
  have hbox : (latticeBox d j).card = (2 * r + 1) ^ d := by
    unfold latticeBox
    push_cast [r] at hcount
    rw [Fintype.card_piFinset_const, hcount]
  have hcard : (latticeShell d j).card ≤ (2 * r + 1) ^ d :=
    (Finset.card_filter_le _ _).trans_eq hbox
  have hj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  calc
    ((latticeShell d j).card : ℝ) ≤ (2 * (2 : ℝ) ^ (j + 1) + 1) ^ d := by
      exact_mod_cast hcard
    _ ≤ (5 * (2 : ℝ) ^ j) ^ d := by
      gcongr
      rw [pow_succ]
      linarith

private theorem shell_norm_lower {z : Fin d → ℤ} {j : ℕ} (hz : z ∈ latticeShell d j) :
    (2 : ℝ) ^ j ≤ ‖lattice z‖ := by
  have h := (Finset.mem_filter.mp hz).2.1
  refine le_trans ?_ (height_le_norm z)
  exact_mod_cast h

private def latticeCaps (z : Fin d → ℤ) (s : ℝ) : Set (Point d) :=
  let v := ‖lattice z‖⁻¹ • lattice z
  Metric.ball v s ∪ Metric.ball (-v) s

private theorem measure_lattice_caps {X : Type} [MeasurableSpace X]
    (μ : Measure X) (ν : X → Point d) {A : ℝ} (hA : 0 < A)
    (hcaps : ∀ v : Point d, ‖v‖ = 1 → ∀ s : ℝ, 0 < s →
      μ (ν ⁻¹' Metric.ball v s) ≤ ENNReal.ofReal (A * s ^ (d - 1)))
    {z : Fin d → ℤ} (hz : 0 < ‖lattice z‖) {s : ℝ} (hs : 0 < s) :
    μ (ν ⁻¹' latticeCaps z s) ≤ ENNReal.ofReal (2 * A * s ^ (d - 1)) := by
  let v := ‖lattice z‖⁻¹ • lattice z
  have hv : ‖v‖ = 1 := norm_smul_inv_norm (norm_pos_iff.mp hz)
  change μ (ν ⁻¹' (Metric.ball v s ∪ Metric.ball (-v) s)) ≤ _
  rw [preimage_union]
  have hterm : 0 ≤ A * s ^ (d - 1) := by positivity
  calc
    _ ≤ μ (ν ⁻¹' Metric.ball v s) + μ (ν ⁻¹' Metric.ball (-v) s) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (A * s ^ (d - 1)) + ENNReal.ofReal (A * s ^ (d - 1)) :=
      add_le_add (hcaps v hv s hs) (hcaps (-v) (by simpa only [norm_neg] using hv) s hs)
    _ = _ := by
      rw [← ENNReal.ofReal_add hterm hterm]
      congr 1
      ring

-- Every lattice point in shell j has norm at least 2^j.
private def shellRadius (t : ℝ) (j : ℕ) : ℝ :=
  2 * t / ((2 : ℝ) ^ j) ^ 3

private theorem shell_mass_bound (hd : 2 ≤ d) (j : ℕ) {A t : ℝ}
    (hA : 0 < A) (ht : 0 < t) :
    (5 * (2 : ℝ) ^ j) ^ d * (2 * A * shellRadius t j ^ (d - 1)) ≤
      ((5 : ℝ) ^ d * (2 * A * (2 * t) ^ (d - 1))) * ((2 : ℝ) ^ j)⁻¹ := by
  let r := (2 : ℝ) ^ j
  let M := 2 * A * (2 * t) ^ (d - 1)
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hpow : r ^ (d + 1) ≤ r ^ (3 * (d - 1)) :=
    pow_le_pow_right₀ hr (by omega)
  change (5 * r) ^ d * (2 * A * (2 * t / r ^ 3) ^ (d - 1)) ≤ (5 ^ d * M) * r⁻¹
  rw [mul_pow, div_pow, ← pow_mul]
  calc
    _ = (5 ^ d * M) * (r ^ d / r ^ (3 * (d - 1))) := by
      simp only [M, div_eq_mul_inv]
      ring
    _ ≤ (5 ^ d * M) * (r ^ d / r ^ (d + 1)) := by
      gcongr
    _ = _ := by
      rw [pow_succ]
      field_simp

private theorem measure_shell {X : Type} [MeasurableSpace X]
    (μ : Measure X) (ν : X → Point d) (hd : 2 ≤ d) {A t : ℝ} (hA : 0 < A) (ht : 0 < t)
    (hcaps : ∀ v : Point d, ‖v‖ = 1 → ∀ s : ℝ, 0 < s →
      μ (ν ⁻¹' Metric.ball v s) ≤ ENNReal.ofReal (A * s ^ (d - 1))) (j : ℕ) :
    μ (⋃ z ∈ latticeShell d j, ν ⁻¹' latticeCaps z (shellRadius t j)) ≤
      ENNReal.ofReal (((5 : ℝ) ^ d * (2 * A * (2 * t) ^ (d - 1))) * ((2 : ℝ) ^ j)⁻¹) := by
  let B := 2 * A * shellRadius t j ^ (d - 1)
  have hB : 0 ≤ B := by unfold B shellRadius; positivity
  calc
    _ ≤ ∑ z ∈ latticeShell d j, μ (ν ⁻¹' latticeCaps z (shellRadius t j)) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _z ∈ latticeShell d j, ENNReal.ofReal B := by
      refine Finset.sum_le_sum fun z hz => measure_lattice_caps μ ν hA hcaps ?_ ?_
      · exact (by positivity : (0 : ℝ) < 2 ^ j).trans_le (shell_norm_lower hz)
      · unfold shellRadius
        positivity
    _ = ENNReal.ofReal ((latticeShell d j).card * B) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((5 * (2 : ℝ) ^ j) ^ d * B) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (shell_card_le d j) hB)
    _ ≤ _ := ENNReal.ofReal_le_ofReal (shell_mass_bound hd j hA ht)

private theorem kappa_lt_mem_shell_caps {n : Point d} (hn : ‖n‖ = 1) (hd : 2 ≤ d)
    {t : ℝ} (ht : 0 < t) (hk : dioKappa n < t) :
    ∃ j, ∃ z ∈ latticeShell d j, n ∈ latticeCaps z (shellRadius t j) := by
  obtain ⟨z, hz, hbad⟩ := kappa_lt_lattice hn hd hk
  let j := Nat.log 2 (latticeHeight z)
  have hzj : z ∈ latticeShell d j := mem_own_shell hz
  have hnorm := shell_norm_lower hzj
  have hradius : 2 * t / ‖lattice z‖ ^ 3 ≤ shellRadius t j := by
    unfold shellRadius
    gcongr
  refine ⟨j, z, hzj, ?_⟩
  exact union_subset_union (Metric.ball_subset_ball hradius) (Metric.ball_subset_ball hradius)
    (two_caps n (lattice z) hn (lattice_norm_pos hz) hbad)

/-- AKMP L495–524. The two caps for each lattice point are summed in dyadic shells. -/
public theorem DioTailFromCaps.proof : DioTailFromCaps.Stmt (d := d) := by
  intro hd
  refine ⟨4 * 5 ^ d * 2 ^ (d - 1), by positivity, ?_⟩
  intro X _ μ ν A hA hunit hcaps t ht
  let S := fun j => ⋃ z ∈ latticeShell d j, ν ⁻¹' latticeCaps z (shellRadius t j)
  let K := (5 : ℝ) ^ d * (2 * A * (2 * t) ^ (d - 1))
  have hK : 0 ≤ K := by unfold K; positivity
  have hcover : {x | dioKappa (ν x) < t} ≤ᵐ[μ] ⋃ j, S j := by
    filter_upwards [hunit] with x hx hk
    obtain ⟨j, z, hz, hcap⟩ := kappa_lt_mem_shell_caps hx hd ht hk
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hz, hcap⟩⟩⟩
  have hgeom (j : ℕ) : ENNReal.ofReal (K * ((2 : ℝ) ^ j)⁻¹) =
      ENNReal.ofReal K * (2⁻¹ : ℝ≥0∞) ^ j := by
    rw [ENNReal.ofReal_mul hK, ← inv_pow, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  calc
    _ ≤ μ (⋃ j, S j) := measure_mono_ae hcover
    _ ≤ ∑' j, μ (S j) := measure_iUnion_le _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (K * ((2 : ℝ) ^ j)⁻¹) :=
      ENNReal.tsum_le_tsum fun j => measure_shell μ ν hd hA ht hcaps j
    _ = ENNReal.ofReal (K * 2) := by
      simp only [hgeom, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two,
        ENNReal.ofReal_mul hK, ENNReal.ofReal_ofNat]
    _ = _ := by
      congr 1
      simp only [K, mul_pow]
      ring

end BoundaryLayers
