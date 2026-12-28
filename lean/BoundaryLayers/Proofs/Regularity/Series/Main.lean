/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Series
public import BoundaryLayers.Proofs.Regularity.Series.Remainder
public import BoundaryLayers.Proofs.Regularity.Series.SmoothSum

import all BoundaryLayers.Proofs.Regularity.Series.Remainder
import all BoundaryLayers.Proofs.Regularity.Series.LevelBounds
import all BoundaryLayers.Proofs.Regularity.Series.Pullback
import all BoundaryLayers.Proofs.Regularity.Series.Slope
import all BoundaryLayers.Proofs.Regularity.Interpolation.Separation

/-! Summation and linear compatibility for the series of cones. -/

open Set Filter
open scoped ContDiff Topology

namespace BoundaryLayers.Series

private noncomputable def scale (i : ℕ) : ℝ := 2 ^ (i + 1)

private theorem scale_ge_two (i : ℕ) : 2 ≤ scale i :=
  dyadic_ge_two i

private theorem scale_pos (i : ℕ) : 0 < scale i := by unfold scale; positivity

private theorem scale_inv (i : ℕ) : (scale i)⁻¹ = (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ i := by
  rw [scale, pow_succ', mul_inv, inv_pow]

private theorem scale_summable : Summable (fun i => (scale i)⁻¹) := by
  simp only [scale_inv]
  exact (summable_geometric_of_norm_lt_one (by norm_num : ‖(2 : ℝ)⁻¹‖ < 1)).mul_left _

private theorem scale_tsum : (∑' i, (scale i)⁻¹) = 1 := by
  simp only [scale_inv, tsum_mul_left]
  rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)]
  norm_num

private def increment {V X : Type} [AddGroup V] (f : ℕ → X → V) (i : ℕ) : X → V :=
  match i with
  | 0 => f 0
  | i + 1 => f (i + 1) - f i

private theorem sum_increment {V X : Type} [AddCommGroup V] (f : ℕ → X → V) (x : X) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), increment f i x = f n x := by
  induction n with
  | zero => simp [increment]
  | succ n ih => rw [Finset.sum_range_succ, ih]; simp [increment]

variable {D b : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)}

private theorem profile_zero_inactive {K : ℝ} {k : Fin (D + 1) → ℤ}
    {G : Point (D + 1) → V} (hk : k ∉ poles _ K) : levelProfile b K e G k = 0 := by
  funext z
  exact ite_eq_right (fun hp => hk (mem_poles.mpr hp))

private theorem cone_zero_inactive {K : ℝ} {k : Fin (D + 1) → ℤ}
    {G : Point (D + 1) → V} (hk : k ∉ poles _ K) (x : Point (D + 1)) :
    levelCone b K e G k x = 0 := by
  simp only [levelCone, profile_zero_inactive hk, capCone]
  split_ifs <;> simp [cone]

private theorem norm_levelCone_le {K M : ℝ} {k : Fin (D + 1) → ℤ}
    {G : Point (D + 1) → V} {x : Point (D + 1)} (hx : x ∈ shell (D + 1)) (hM : 0 ≤ M)
    (hB : ∀ z ∈ polarDomain (Point D), ‖levelProfile b K e G k z‖ ≤ M) :
    ‖levelCone b K e G k x‖ ≤ M := by
  rw [levelCone, capCone]
  split_ifs
  · let y := (e k).toContinuousLinearMap.adjoint (unit x)
    change ‖cone 0 (levelProfile b K e G k) y‖ ≤ M
    by_cases hy : y = 0
    · simpa [cone, hy] using hM
    · rw [cone, sub_zero, norm_smul, norm_norm]
      exact (mul_le_mul_of_nonneg_left (hB _ (coneCoords_mem hy)) (norm_nonneg _)).trans
        (mul_le_of_le_one_left hM (tangential_norm_le (e k) (norm_unit (shell_ne_zero hx))))
  · simpa using hM

private theorem cone_support_unique {K : ℝ} (hK : 2 ≤ K) (he : IsFrame e)
    {G : Point (D + 1) → V} {x : Point (D + 1)} (hx : x ∈ shell (D + 1))
    {k l : Fin (D + 1) → ℤ} (hk : levelCone b K e G k x ≠ 0)
    (hl : levelCone b K e G l x ≠ 0) : k = l := by
  have hk' : k ∈ poles _ K := by by_contra h; exact hk (cone_zero_inactive h x)
  have hl' : l ∈ poles _ K := by by_contra h; exact hl (cone_zero_inactive h x)
  have hd : ‖unit x - direction k‖ < 8 * epsilon b K :=
    lt_of_not_ge (fun h => hk (levelCone_zero_far hK he hk' hx h))
  by_contra hne
  have hd' := dist_other_pole hK hk' hl' (Ne.symm hne)
    (hd.trans (by linarith [epsilon_pos (b := b) hK]))
  exact hl (levelCone_zero_far hK he hl' hx (by linarith [epsilon_pos (b := b) hK]))

open Classical in
private noncomputable def sumR (b : ℕ)
    (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1))
    (F : ℕ → Point (D + 1) → V) (x : Point (D + 1)) : V :=
  if x ∈ shell (D + 1) then ∑' i, levelRemainder b (scale i) e (increment F i) x else 0

open Classical in
private noncomputable def sumB (b : ℕ)
    (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1))
    (F : ℕ → Point (D + 1) → V) (k : Fin (D + 1) → ℤ) (z : ℝ × Point D) : V :=
  if z ∈ polarDomain (Point D) then ∑' i, levelProfile b (scale i) e (increment F i) k z else 0

private theorem sumR_eq (F : ℕ → Point (D + 1) → V) :
    Set.EqOn (sumR b e F) (fun x => ∑' i, levelRemainder b (scale i) e (increment F i) x)
      (shell (D + 1)) := fun _ hx => ite_eq_left hx

private theorem sumB_eq (F : ℕ → Point (D + 1) → V) (k : Fin (D + 1) → ℤ) :
    Set.EqOn (sumB b e F k) (fun z => ∑' i, levelProfile b (scale i) e (increment F i) k z)
      (polarDomain (Point D)) := fun _ hz => ite_eq_left hz

private theorem map_increment {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (J : V →L[ℝ] W) {F : ℕ → Point (D + 1) → V} {G : ℕ → Point (D + 1) → W}
    (h : ∀ i x, J (F i x) = G i x) (i : ℕ) (x : Point (D + 1)) :
    J (increment F i x) = increment G i x := by
  cases i <;> simp [increment, h, map_sub]

private theorem map_levelProfile {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (J : V →L[ℝ] W) {F : Point (D + 1) → V} {G : Point (D + 1) → W}
    (h : ∀ x, J (F x) = G x) (K : ℝ) (k : Fin (D + 1) → ℤ) (z : ℝ × Point D) :
    J (levelProfile b K e F k z) = levelProfile b K e G k z := by
  have heq : J ∘ chart e k F = chart e k G := funext fun _ => h _
  simp only [levelProfile]
  split_ifs
  · rw [map_cutoffProfile, heq, h]
  · exact map_zero _

private theorem map_levelRemainder {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (J : V →L[ℝ] W) {F : Point (D + 1) → V} {G : Point (D + 1) → W}
    (h : ∀ x, J (F x) = G x) (K : ℝ) (x : Point (D + 1)) :
    J (levelRemainder b K e F x) = levelRemainder b K e G x := by
  simp only [levelRemainder, map_sub, map_sum, h, levelCone, map_capCone]
  congr 1
  exact Finset.sum_congr rfl fun k _ => congrArg (fun B => capCone (direction k) (e k) B (unit x))
    (funext (map_levelProfile J h K k))

private theorem sumR_summable {F : ℕ → Point (D + 1) → V} {R : ℕ → ℕ → ℝ}
    [CompleteSpace V] (hR : ∀ i j N x, x ∈ shell (D + 1) →
      ‖iteratedFDeriv ℝ j (levelRemainder b (scale i) e (increment F i)) x‖ ≤ R j N * (scale i ^ N)⁻¹)
    (x : Point (D + 1)) (hx : x ∈ shell (D + 1)) :
    Summable (fun i => levelRemainder b (scale i) e (increment F i) x) :=
  (scale_summable.mul_left (R 0 1)).of_norm_bounded fun i => by
    simpa only [norm_iteratedFDeriv_zero, pow_one] using hR i 0 1 x hx

private theorem levelProfile_summable {F : ℕ → Point (D + 1) → V} {P : ℕ → ℕ → ℝ}
    [CompleteSpace V] (hP : ∀ i k, PrimitiveVector k → ∀ N, ConeProfile
      (fun j => P j N * (scale i ^ N)⁻¹) (levelProfile b (scale i) e (increment F i) k))
    (k : Fin (D + 1) → ℤ) (z : ℝ × Point D) (hz : z ∈ polarDomain (Point D)) :
    Summable (fun i => levelProfile b (scale i) e (increment F i) k z) := by
  by_cases hk : PrimitiveVector k
  · exact (scale_summable.mul_left (P 0 1)).of_norm_bounded fun i => by
      simpa only [norm_iteratedFDeriv_zero, pow_one] using (hP i k hk 1).2.1 0 z hz
  · have hzero (i : ℕ) : levelProfile b (scale i) e (increment F i) k z = 0 :=
      congrFun (profile_zero_inactive (fun h => hk (mem_poles.mp h).1)) z
    simp [hzero]

private theorem sum_level_evaluation [CompleteSpace V]
    {F : ℕ → Point (D + 1) → V} {R P : ℕ → ℕ → ℝ} (he : IsFrame e)
    (hPN : ∀ j N, 0 ≤ P j N)
    (hR : ∀ i j N x, x ∈ shell (D + 1) →
      ‖iteratedFDeriv ℝ j (levelRemainder b (scale i) e (increment F i)) x‖ ≤ R j N * (scale i ^ N)⁻¹)
    (hP : ∀ i k, PrimitiveVector k → ∀ N, ConeProfile
      (fun j => P j N * (scale i ^ N)⁻¹) (levelProfile b (scale i) e (increment F i) k))
    (x : Point (D + 1)) (hx : ‖x‖ = 1) :
    ∃ L : V, Tendsto (fun i => F i x) atTop (𝓝 L) ∧
      HasSum (fun k : {k : Fin (D + 1) → ℤ // PrimitiveVector k} =>
        capCone (direction k.1) (e k.1) (sumB b e F k.1) x) (L - sumR b e F x) := by
  have hxS : x ∈ shell (D + 1) := by change 1 / 2 < ‖x‖ ∧ ‖x‖ < 2; rw [hx]; norm_num
  let T := Fin (D + 1) → ℤ
  let a (i : ℕ) (k : T) := levelCone b (scale i) e (increment F i) k x
  let r (i : ℕ) := levelRemainder b (scale i) e (increment F i) x
  have hr := sumR_summable hR x hxS
  have ha (i : ℕ) (k : T) : ‖a i k‖ ≤ P 0 1 * (scale i)⁻¹ := by
    by_cases hk : k ∈ poles _ (scale i)
    · refine norm_levelCone_le hxS (mul_nonneg (hPN _ _) (by positivity [scale_pos i])) fun z hz => ?_
      simpa only [norm_iteratedFDeriv_zero, pow_one] using
        (hP i k (mem_poles.mp hk).1 1).2.1 0 z hz
    · rw [show a i k = 0 from cone_zero_inactive hk x, norm_zero]
      exact mul_nonneg (hPN _ _) (by positivity [scale_pos i])
  have hrow (i : ℕ) : HasSum (a i) (∑ k ∈ poles _ (scale i), a i k) :=
    hasSum_sum_of_ne_finset_zero fun k hk => cone_zero_inactive hk x
  have hrownorm (i : ℕ) : Summable (fun k => ‖a i k‖) :=
    (hasSum_sum_of_ne_finset_zero (s := poles _ (scale i)) fun k hk =>
      show ‖a i k‖ = 0 by rw [show a i k = 0 from cone_zero_inactive hk x, norm_zero]).summable
  have hrowle (i : ℕ) : (∑' k, ‖a i k‖) ≤ P 0 1 * (scale i)⁻¹ := by
    by_cases hh : ∃ k, a i k ≠ 0
    · obtain ⟨k, hk⟩ := hh
      rw [tsum_eq_single k]
      · exact ha i k
      · intro l hl
        exact norm_eq_zero.mpr (by by_contra h; exact hl (cone_support_unique (scale_ge_two i) he hxS h hk))
    · have hh' (k : T) : a i k = 0 := by by_contra h; exact hh ⟨k, h⟩
      simpa only [hh', norm_zero, tsum_zero] using mul_nonneg (hPN 0 1) (by positivity [scale_pos i])
  have hprodNorm : Summable (fun u : ℕ × T => ‖a u.1 u.2‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hrownorm,
      (scale_summable.mul_left (P 0 1)).of_nonneg_of_le
        (fun _ => tsum_nonneg fun _ => norm_nonneg _) hrowle⟩
  have hprod := hprodNorm.of_norm.hasSum
  have hrows := hprod.prod_fiberwise hrow
  have hcols' : HasSum (fun u : T × ℕ => a u.2 u.1) (∑' u : ℕ × T, a u.1 u.2) :=
    by
      change HasSum ((fun u : ℕ × T => a u.1 u.2) ∘ Equiv.prodComm T ℕ) _
      exact (Equiv.prodComm T ℕ).hasSum_iff.mpr hprod
  have hxU : unit x = x := by rw [unit, hx, inv_one, one_smul]
  have hcol (k : T) : HasSum (fun i => a i k) (capCone (direction k) (e k) (sumB b e F k) x) := by
    have h := capCone_hasSum (ν := direction k) (e := e k) (B₀ := sumB b e F k)
      (fun z hz => by
        rw [sumB_eq F k hz]
        exact (levelProfile_summable hP k z hz).hasSum) (unit x)
    have heq : capCone (direction k) (e k) (sumB b e F k) (unit x) =
        capCone (direction k) (e k) (sumB b e F k) x := congrArg _ hxU
    rw [← heq]
    exact h
  have hcols := hcols'.prod_fiberwise hcol
  have hcolsSub := (hasSum_subtype_iff_of_support_subset (s := {k : T | PrimitiveVector k})
    (f := fun k => capCone (direction k) (e k) (sumB b e F k) x) (fun k hk => by
      by_contra hn
      have hz (i : ℕ) : a i k = 0 := cone_zero_inactive (fun h => hn (mem_poles.mp h).1) x
      have hh := (hcol k).unique (by simpa only [hz] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : V)) 0))
      exact hk hh)).mpr hcols
  have hfull : HasSum (fun i => increment F i x) ((∑' i, r i) + ∑' u : ℕ × T, a u.1 u.2) := by
    refine (hr.hasSum.add hrows).congr_fun fun i => ?_
    have hsum := sub_add_cancel (increment F i x) (∑ k ∈ poles _ (scale i), a i k)
    exact hsum.symm
  have hL := hfull.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine ⟨(∑' i, r i) + (∑' u : ℕ × T, a u.1 u.2), ?_, ?_⟩
  · exact hL.congr' (Eventually.of_forall (sum_increment F x))
  · rw [sumR_eq F hxS]
    change HasSum _ ((∑' i, r i) + (∑' u : ℕ × T, a u.1 u.2) - ∑' i, r i)
    rw [add_sub_cancel_left]
    exact hcolsSub

private theorem sum_level_decomposition [CompleteSpace V]
    {F : ℕ → Point (D + 1) → V} {R P : ℕ → ℕ → ℝ} (he : IsFrame e)
    (hPN : ∀ j N, 0 ≤ P j N)
    (hRs : ∀ i, ContDiffOn ℝ ∞ (levelRemainder b (scale i) e (increment F i)) (shell (D + 1)))
    (hR : ∀ i j N x, x ∈ shell (D + 1) →
      ‖iteratedFDeriv ℝ j (levelRemainder b (scale i) e (increment F i)) x‖ ≤ R j N * (scale i ^ N)⁻¹)
    (hP : ∀ i k, PrimitiveVector k → ∀ N, ConeProfile
      (fun j => P j N * (scale i ^ N)⁻¹) (levelProfile b (scale i) e (increment F i) k))
    (hzP : ∀ i k z, z ∈ polarDomain (Point D) → 1 / 2 ≤ z.1 →
      levelProfile b (scale i) e (increment F i) k z = 0) :
    ContDiffOn ℝ ∞ (sumR b e F) (shell (D + 1)) ∧
    (∀ j x, x ∈ shell (D + 1) → ‖iteratedFDeriv ℝ j (sumR b e F) x‖ ≤ R j 1) ∧
    (∀ k, PrimitiveVector k → ∀ N, ConeProfile
      (fun j => P j (N + 1) * (‖lattice k‖ ^ N)⁻¹) (sumB b e F k)) ∧
    (∀ k z, z ∈ polarDomain (Point D) → 1 / 2 ≤ z.1 → sumB b e F k z = 0) ∧
    ∀ x, ‖x‖ = 1 → ∃ L : V, Tendsto (fun i => F i x) atTop (𝓝 L) ∧
      HasSum (fun k : {k : Fin (D + 1) → ℤ // PrimitiveVector k} =>
        capCone (direction k.1) (e k.1) (sumB b e F k.1) x) (L - sumR b e F x) := by
  have hRs' := smooth_sum_on (isOpen_shell (D + 1)) hRs
    (fun j => scale_summable.mul_left (R j 1))
    (fun j i x hx => by simpa only [pow_one] using hR i j 1 x hx)
  have hBopen : IsOpen (polarDomain (Point D)) := isOpen_Ioi.prod
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  refine ⟨hRs'.1.congr (sumR_eq F), ?_, ?_, ?_, ?_⟩
  · intro j x hx
    have heq : sumR b e F =ᶠ[𝓝 x]
        (fun y => ∑' i, levelRemainder b (scale i) e (increment F i) y) :=
      Filter.mem_of_superset ((isOpen_shell (D + 1)).mem_nhds hx) (sumR_eq F)
    rw [((heq.iteratedFDeriv ℝ j).eq_of_nhds), hRs'.2 j x hx]
    let f (i : ℕ) := iteratedFDeriv ℝ j (levelRemainder b (scale i) e (increment F i)) x
    have hM := scale_summable.mul_left (R j 1)
    have hb (i : ℕ) : ‖f i‖ ≤ R j 1 * (scale i)⁻¹ := by
      simpa only [f, pow_one] using hR i j 1 x hx
    have hs := hM.of_nonneg_of_le (fun _ => norm_nonneg _) hb
    exact (norm_tsum_le_tsum_norm hs).trans (Summable.tsum_le_tsum hb hs hM) |>.trans_eq
      (by rw [tsum_mul_left, scale_tsum, mul_one])
  · intro k hk N
    have hb (j i : ℕ) (z : ℝ × Point D) (hz : z ∈ polarDomain (Point D)) :
        ‖iteratedFDeriv ℝ j (levelProfile b (scale i) e (increment F i) k) z‖ ≤
          (P j (N + 1) * (‖lattice k‖ ^ N)⁻¹) * (scale i)⁻¹ := by
      by_cases hi : ‖lattice k‖ ≤ scale i
      · refine ((hP i k hk (N + 1)).2.1 j z hz).trans ?_
        change P j (N + 1) * (scale i ^ (N + 1))⁻¹ ≤ _
        rw [pow_succ, mul_inv, ← mul_assoc]
        have hh : 0 < ‖lattice k‖ := norm_pos_iff.mpr (Interpolation.lattice_ne_zero hk.1)
        have hle := (inv_le_inv₀ (pow_pos (scale_pos i) N) (pow_pos hh N)).2
          (pow_le_pow_left₀ (norm_nonneg _) hi N)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (hPN j (N + 1)))
          (inv_nonneg.mpr (scale_pos i).le)
      · rw [profile_zero_inactive (fun h => hi (mem_poles.mp h).2)]
        have hn : 0 ≤ (P j (N + 1) * (‖lattice k‖ ^ N)⁻¹) * (scale i)⁻¹ := by
          exact mul_nonneg (mul_nonneg (hPN _ _) (by positivity)) (by positivity [scale_pos i])
        cases j <;> simpa using hn
    have hsum := smooth_sum_on hBopen (fun i => (hP i k hk 0).1)
      (fun j => scale_summable.mul_left (P j (N + 1) * (‖lattice k‖ ^ N)⁻¹)) hb
    refine ⟨hsum.1.congr (sumB_eq F k), fun j z hz => ?_, fun z hz hr => ?_⟩
    · have heq : sumB b e F k =ᶠ[𝓝 z]
          (fun y => ∑' i, levelProfile b (scale i) e (increment F i) k y) :=
        Filter.mem_of_superset (hBopen.mem_nhds hz) (sumB_eq F k)
      rw [((heq.iteratedFDeriv ℝ j).eq_of_nhds), hsum.2 j z hz]
      have hM := scale_summable.mul_left (P j (N + 1) * (‖lattice k‖ ^ N)⁻¹)
      have hs := hM.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hb j i z hz)
      refine (norm_tsum_le_tsum_norm hs).trans (Summable.tsum_le_tsum (fun i => hb j i z hz) hs hM) |>.trans_eq ?_
      rw [tsum_mul_left, scale_tsum, mul_one]
    · rw [sumB_eq F k hz]
      simp [fun i => hzP i k z hz (by linarith : 1 / 2 ≤ z.1)]
  · intro k z hz hr
    rw [sumB_eq F k hz]
    simp [fun i => hzP i k z hz hr]
  · exact sum_level_evaluation he hPN hR hP

private theorem poleBound_zero {K : ℝ} (hK : 0 ≤ K) (b : ℕ) (p : ℕ → ℕ) (q : ℕ → ℕ → ℕ) :
    PoleBound K b p q e (0 : Point (D + 1) → V) := by
  refine ⟨fun _ _ => rfl, fun _ _ _ => powerBound_zero _ hK _,
    fun k hk hh y hy => ?_, fun _ => powerBound_zero _ hK _⟩
  simpa only [Pi.zero_apply, sub_zero, norm_zero] using mul_nonneg (pow_nonneg hK (p 0)) (norm_nonneg y)

private def previous {V X : Type} [Zero V] (F : ℕ → X → V) (i : ℕ) : X → V :=
  match i with
  | 0 => 0
  | i + 1 => F i

omit [NormedSpace ℝ V] in
private theorem increment_eq_sub (F : ℕ → Point (D + 1) → V) (i : ℕ) :
    increment F i = F i - previous F i := by cases i <;> simp [increment, previous]

private noncomputable def amp (δ : ℕ → ℝ) (N : ℕ) := (2 : ℝ) ^ N * max (δ 0) (δ N)

omit [NormedSpace ℝ V] in
private theorem increment_small {F : ℕ → Point (D + 1) → V} {δ : ℕ → ℝ}
    (h₀ : ∀ x, ‖x‖ = 1 → ‖F 0 x‖ ≤ δ 0)
    (h : ∀ N i x, ‖x‖ = 1 → ‖F (i + 1) x - F i x‖ ≤ δ N * (scale i ^ N)⁻¹)
    (i N : ℕ) (x : Point (D + 1)) (hx : ‖x‖ = 1) :
    ‖increment F i x‖ ≤ amp δ N * (scale i ^ N)⁻¹ := by
  cases i with
  | zero =>
    simp only [increment, amp, scale, Nat.zero_add, pow_one]
    change ‖F 0 x‖ ≤ ((2 : ℝ) ^ N * max (δ 0) (δ N)) * ((2 : ℝ) ^ N)⁻¹
    rw [mul_comm ((2 : ℝ) ^ N), mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    exact (h₀ x hx).trans (le_max_left _ _)
  | succ i =>
    refine (h N i x hx).trans ?_
    have hsc : scale (i + 1) = 2 * scale i := by rw [scale, pow_succ', ← scale]
    rw [amp, hsc, mul_pow, mul_inv]
    calc
      _ ≤ max (δ 0) (δ N) * (scale i ^ N)⁻¹ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity [scale_pos i])
      _ = _ := by field_simp [ne_of_gt (scale_pos i)]

private theorem map_series {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace V] {F : ℕ → Point (D + 1) → V} {G : ℕ → Point (D + 1) → W}
    {R P : ℕ → ℕ → ℝ} (J : V →L[ℝ] W) (hj : ∀ i x, J (F i x) = G i x)
    (hR : ∀ i j N x, x ∈ shell (D + 1) →
      ‖iteratedFDeriv ℝ j (levelRemainder b (scale i) e (increment F i)) x‖ ≤ R j N * (scale i ^ N)⁻¹)
    (hP : ∀ i k, PrimitiveVector k → ∀ N, ConeProfile
      (fun j => P j N * (scale i ^ N)⁻¹) (levelProfile b (scale i) e (increment F i) k)) :
    (∀ x, J (sumR b e F x) = sumR b e G x) ∧
      ∀ k z, J (sumB b e F k z) = sumB b e G k z := by
  refine ⟨fun x => ?_, fun k z => ?_⟩
  · simp only [sumR]
    split_ifs with hx
    · rw [J.map_tsum (sumR_summable hR x hx)]
      exact tsum_congr fun i => map_levelRemainder J (map_increment J hj i) (scale i) x
    · exact map_zero _
  · simp only [sumB]
    split_ifs with hz
    · rw [J.map_tsum (levelProfile_summable hP k z hz)]
      exact tsum_congr fun i => map_levelProfile J (map_increment J hj i) (scale i) k z
    · exact map_zero _

end BoundaryLayers.Series

namespace BoundaryLayers

open Series in
/-- The rapidly convergent finite-pole expansion has a common smooth and conical decomposition. -/
public theorem RegSeries.proof : RegSeries.Stmt := by
  classical
  intro D b hD hB
  choose E P hEP hlev using fun p q δ => level_rapid D b p q (amp δ)
  choose R hRpos hrem using fun p q δ => level_remainder_bound D b hD (amp δ)
    (E p q δ) (P p q δ) (fun j N => (hEP p q δ j N).1) (fun j N => (hEP p q δ j N).2)
  let C (p : ℕ → ℕ) (q : ℕ → ℕ → ℕ) (δ : ℕ → ℝ) (j N : ℕ) :=
    max (R p q δ j 1) (P p q δ j (N + 1))
  refine ⟨C, ?_⟩
  intro S W V _ _ _ _ _ _ ι e p q δ F G he _ hG hF hs₀ hs
  let Fs (s : S) (i : ℕ) := F i s
  have hLev (s : S) (i : ℕ) :
      let U := away D (scale i) (2 * (scale i ^ (2 * b + 14))⁻¹)
      (ContDiffOn ℝ ∞ (increment (Fs s) i) U ∧
        ∀ j N x, x ∈ U →
          ‖iteratedFDeriv ℝ j (increment (Fs s) i) x‖ ≤ E (p s) (q s) (δ s) j N * (scale i ^ N)⁻¹) ∧
      ∀ k, PrimitiveVector k → ∀ N, ConeProfile
        (fun j => P (p s) (q s) (δ s) j N * (scale i ^ N)⁻¹)
        (levelProfile b (scale i) e (increment (Fs s) i) k) := by
    have hg : PoleBound (scale i / 2) b (p s) (q s) e (previous (Fs s) i) := by
      cases i with
      | zero => exact poleBound_zero (by positivity [scale_pos 0]) b (p s) (q s)
      | succ i =>
        have heq : scale (i + 1) / 2 = scale i := by rw [scale, pow_succ', ← scale]; ring
        rw [heq]
        exact hF i s
    have hbase : previous (Fs s) i = 0 ∨ 4 ≤ scale i := by
      cases i with
      | zero => exact Or.inl rfl
      | succ i =>
        right
        rw [scale, pow_succ', ← scale]
        linarith [scale_ge_two i]
    rw [increment_eq_sub]
    exact hlev (p s) (q s) (δ s) (V s) e (scale_ge_two i) he (hF i s) hg hbase
      (fun N x hx => by
        simpa only [increment_eq_sub, Pi.sub_apply] using
          increment_small (F := Fs s) (δ := δ s) (hs₀ s) (fun N i x h => hs s N i x h) i N x hx)
  have hProfile (s : S) (i : ℕ) (k : Fin (D + 1) → ℤ) (hk : PrimitiveVector k) (N : ℕ) :=
    (hLev s i).2 k hk N
  have hRem (s : S) (i : ℕ) :=
    hrem (p s) (q s) (δ s) (V s) e (scale_ge_two i) he
      (G := increment (Fs s) i)
      (by
        intro x hx
        cases i with
        | zero => exact (hF 0 s).homogeneous x hx
        | succ i =>
          change F (i + 1) s x - F i s x = F (i + 1) s (unit x) - F i s (unit x)
          rw [(hF (i + 1) s).homogeneous x hx, (hF i s).homogeneous x hx]
          rfl)
      (fun N x hx => increment_small (F := Fs s) (δ := δ s) (hs₀ s) (fun N i x hx => hs s N i x hx) i N x hx)
      (hLev s i).1.1 (hLev s i).1.2 (hLev s i).2
  have hR (s : S) (i j N : ℕ) (x : Point (D + 1)) (hx : x ∈ shell (D + 1)) :=
    (hRem s i).2 j N x hx
  have hZero (s : S) (i : ℕ) (k : Fin (D + 1) → ℤ) (z : ℝ × Point D)
      (hz : z ∈ polarDomain (Point D)) (hr : 1 / 2 ≤ z.1) :
      levelProfile b (scale i) e (increment (Fs s) i) k z = 0 := by
    rw [levelProfile]
    split_ifs
    · exact cutoffProfile_eq_zero (epsilon_pos (scale_ge_two i)) _ _ hz (by
        linarith [(epsilon_small (b := b) (scale_ge_two i)).2.2])
    · rfl
  have hMap (s : S) := map_series (ι s) (fun i x => hG i s x) (hR s) (hProfile s)
  refine ⟨sumR b e G, sumB b e G, fun s => sumR b e (Fs s), fun s => sumB b e (Fs s),
    fun s => (hMap s).1, fun s => (hMap s).2, ?_⟩
  intro s
  obtain ⟨hRs, hRb, hBs, hBz, hsum⟩ := sum_level_decomposition he
    (fun j N => (hEP (p s) (q s) (δ s) j N).2)
    (fun i => (hRem s i).1) (hR s) (hProfile s) (hZero s)
  refine ⟨hRs, (fun j x hx => (hRb j x hx).trans (le_max_left _ _)), ?_, ?_, hsum⟩
  · intro k hk N
    have h := hBs k hk N
    exact ⟨h.1, fun j z hz => (h.2.1 j z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)), h.2.2⟩
  · exact fun k _ z hz hr => hBz k z hz hr

end BoundaryLayers
