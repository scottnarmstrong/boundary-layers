/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Series.Pullback
public import BoundaryLayers.Proofs.Regularity.Series.LevelBounds

import all BoundaryLayers.Proofs.Regularity.Series.Pullback
import all BoundaryLayers.Proofs.Regularity.Series.LevelBounds

/-! Finite-level remainders for the series of cones. -/

open Set Filter Metric
open scoped ContDiff RealInnerProductSpace Topology

namespace BoundaryLayers.Series

variable {D b : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)}

private noncomputable def poles (d : ℕ) (K : ℝ) : Finset (Fin d → ℤ) :=
  (finite_poles d K).toFinset

private theorem mem_poles {d : ℕ} {K : ℝ} {k : Fin d → ℤ} :
    k ∈ poles d K ↔ PrimitiveVector k ∧ ‖lattice k‖ ≤ K := Set.Finite.mem_toFinset _

private noncomputable def levelCone (b : ℕ) (K : ℝ)
    (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1))
    (G : Point (D + 1) → V) (k : Fin (D + 1) → ℤ) (x : Point (D + 1)) : V :=
  capCone (direction k) (e k) (levelProfile b K e G k) (unit x)

private noncomputable def levelRemainder (b : ℕ) (K : ℝ)
    (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1))
    (G : Point (D + 1) → V) (x : Point (D + 1)) : V :=
  G x - ∑ k ∈ poles (D + 1) K, levelCone b K e G k x

private theorem levelCone_zero_far {K : ℝ} (hK : 2 ≤ K) (he : IsFrame e)
    {G : Point (D + 1) → V} {k : Fin (D + 1) → ℤ} (hk : k ∈ poles _ K)
    {x : Point (D + 1)} (hx : x ∈ shell (D + 1)) (hd : 8 * epsilon b K ≤ ‖unit x - direction k‖) :
    levelCone b K e G k x = 0 := by
  have hε := epsilon_pos (b := b) hK
  apply capCone_eq_zero_of_far (norm_direction (mem_poles.mp hk).1) (he k)
    (norm_unit (shell_ne_zero hx)) (ε := 2 * epsilon b K) (by positivity) (by linarith)
  intro z hz hr
  rw [levelProfile, ite_eq_left (mem_poles.mp hk)]
  exact cutoffProfile_eq_zero hε _ _ hz (by linarith)

private theorem dist_other_pole {K : ℝ} (hK : 2 ≤ K)
    {k l : Fin (D + 1) → ℤ} (hk : k ∈ poles _ K) (hl : l ∈ poles _ K) (hne : l ≠ k)
    {x : Point (D + 1)} (hd : ‖unit x - direction k‖ < 16 * epsilon b K) :
    16 * epsilon b K ≤ ‖unit x - direction l‖ := by
  have hsep := primitive_separation (mem_poles.mp hk).1 (mem_poles.mp hl).1 hne.symm
    (mem_poles.mp hk).2 (mem_poles.mp hl).2
  have ht := norm_sub_le_norm_sub_add_norm_sub (direction k) (unit x) (direction l)
  rw [norm_sub_rev (direction k) (unit x)] at ht
  linarith [(epsilon_small (b := b) hK).2.1, epsilon_pos (b := b) hK]

private theorem levelRemainder_near {K : ℝ} (hK : 2 ≤ K) (he : IsFrame e)
    {G : Point (D + 1) → V} {k : Fin (D + 1) → ℤ} (hk : k ∈ poles _ K)
    {x : Point (D + 1)} (hx : x ∈ shell (D + 1)) (hd : ‖unit x - direction k‖ < 16 * epsilon b K) :
    levelRemainder b K e G x = G x - levelCone b K e G k x := by
  classical
  rw [levelRemainder, Finset.sum_eq_single_of_mem k hk]
  exact fun l hl hne => levelCone_zero_far hK he hl hx (by
    linarith [epsilon_pos (b := b) hK, dist_other_pole hK hk hl hne hd])

private theorem levelRemainder_inner {K : ℝ} (hK : 2 ≤ K) (he : IsFrame e)
    {G : Point (D + 1) → V} (hh : ∀ x, x ≠ 0 → G x = G (unit x))
    {k : Fin (D + 1) → ℤ} (hk : k ∈ poles _ K)
    {x : Point (D + 1)} (hx : x ∈ shell (D + 1)) (hd : ‖unit x - direction k‖ < epsilon b K) :
    levelRemainder b K e G x = G (direction k) := by
  have hε := epsilon_pos (b := b) hK
  have hν := norm_direction (mem_poles.mp hk).1
  have hn := norm_unit (shell_ne_zero hx)
  have hpos := inner_pos_of_near hν hn (hd.trans (by linarith [(epsilon_small (b := b) hK).2.2]))
  have hχ : polarCutoff (epsilon b K) (‖(e k).toContinuousLinearMap.adjoint (unit x)‖,
      ‖(e k).toContinuousLinearMap.adjoint (unit x)‖⁻¹ • (e k).toContinuousLinearMap.adjoint (unit x)) = 1 := by
    let y := (e k).toContinuousLinearMap.adjoint (unit x)
    change polarCutoff (epsilon b K) (‖y‖, ‖y‖⁻¹ • y) = 1
    apply polarCutoff_eq_one hε
    have hy := adjoint_norm_le_dist (he k) (unit x)
    by_cases hy0 : y = 0
    · simp [hy0, hε.le]
    · change ‖y‖ * ‖‖y‖⁻¹ • y‖ ≤ _
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0), mul_one]
      exact hy.trans hd.le
  have hprof : levelProfile b K e G k =
      cutoffProfile (epsilon b K) (fun z => G (capPoint (direction k) (e k) (z.1 • z.2)))
        (G (direction k)) := funext fun _ => ite_eq_left (mem_poles.mp hk)
  rw [levelRemainder_near hK he hk hx (by linarith), levelCone, hprof,
    capCone_cutoff hν (he k) hn hpos, hχ, one_smul, hh x (shell_ne_zero hx)]
  exact sub_sub_cancel _ _

private theorem near_open (k : Fin (D + 1) → ℤ) (ρ : ℝ) :
    IsOpen (shell (D + 1) ∩ {x | ‖unit x - direction k‖ < ρ}) := by
  have ho : IsOpen {n : Point (D + 1) | ‖n - direction k‖ < ρ} :=
    isOpen_lt (by fun_prop) continuous_const
  exact (normalize_contDiffOn_shell (D + 1)).continuousOn.isOpen_inter_preimage (isOpen_shell _) ho

private theorem far_open (K ρ : ℝ) :
    IsOpen (away D K ρ) := isOpen_away D K ρ

private theorem level_remainder_bound (D b : ℕ) (hD : 1 ≤ D)
    (A : ℕ → ℝ) (E P : ℕ → ℕ → ℝ) (hE : ∀ j N, 0 ≤ E j N) (hP : ∀ j N, 0 ≤ P j N) :
    ∃ R : ℕ → ℕ → ℝ, (∀ j N, 0 ≤ R j N) ∧
      ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1))
      {K : ℝ} {G : Point (D + 1) → V}, 2 ≤ K → IsFrame e →
      (∀ x, x ≠ 0 → G x = G (unit x)) →
      (∀ N x, ‖x‖ = 1 → ‖G x‖ ≤ A N * (K ^ N)⁻¹) →
      let U := away D K (2 * (K ^ (2 * b + 14))⁻¹)
      ContDiffOn ℝ ∞ G U →
      (∀ j N x, x ∈ U → ‖iteratedFDeriv ℝ j G x‖ ≤ E j N * (K ^ N)⁻¹) →
      (∀ k, PrimitiveVector k → ∀ N, ConeProfile (fun j => P j N * (K ^ N)⁻¹) (levelProfile b K e G k)) →
      ContDiffOn ℝ ∞ (levelRemainder b K e G) (shell (D + 1)) ∧
      ∀ j N x, x ∈ shell (D + 1) → ‖iteratedFDeriv ℝ j (levelRemainder b K e G) x‖ ≤ R j N * (K ^ N)⁻¹ := by
  obtain ⟨C, hC, hcone⟩ := pullback_cone_bound D hD
  let L (j N : ℕ) := N + (2 * b + 11) * j
  let R (j N : ℕ) := max 0 (A N) + E j N + C j * (∑ i ∈ Finset.range (j + 1), P i (L j N))
  have hR0 (j N : ℕ) : 0 ≤ R j N :=
    add_nonneg (add_nonneg (le_max_left _ _) (hE j N))
      (mul_nonneg (hC j) (Finset.sum_nonneg fun i _ => hP i _))
  have hR_A (j N : ℕ) : A N ≤ R j N := by
    dsimp only [R]
    linarith [le_max_right 0 (A N), hE j N,
      mul_nonneg (hC j) (Finset.sum_nonneg (s := Finset.range (j + 1)) fun i _ => hP i (L j N))]
  have hR_E (j N : ℕ) : E j N ≤ R j N := by
    dsimp only [R]
    linarith [le_max_left 0 (A N),
      mul_nonneg (hC j) (Finset.sum_nonneg (s := Finset.range (j + 1)) fun i _ => hP i (L j N))]
  refine ⟨R, hR0, ?_⟩
  intro V _ _ e K G hK he hh hs U hU hb hB
  have hp : 0 < K := by linarith
  have hε := epsilon_pos (b := b) hK
  have hε₁ := (epsilon_small (b := b) hK).2.2
  have hη : 2 * (K ^ (2 * b + 14))⁻¹ < epsilon b K := by
    have h := tiny_le_epsilon (b := b) hK
    have ht : 0 < (K ^ (2 * b + 14))⁻¹ := by positivity
    linarith
  have hlocal (x : Point (D + 1)) (hx : x ∈ shell (D + 1)) :
      ContDiffAt ℝ ∞ (levelRemainder b K e G) x ∧ ∀ j N,
      ‖iteratedFDeriv ℝ j (levelRemainder b K e G) x‖ ≤ R j N * (K ^ N)⁻¹ := by
    by_cases hnear : ∃ k ∈ poles (D + 1) K, ‖unit x - direction k‖ < 16 * epsilon b K
    · obtain ⟨k, hk, hkd⟩ := hnear
      have hprim := (mem_poles.mp hk).1
      by_cases hin : ‖unit x - direction k‖ < epsilon b K
      · have heq : levelRemainder b K e G =ᶠ[𝓝 x] (fun _ => G (direction k)) :=
          Filter.mem_of_superset ((near_open k (epsilon b K)).mem_nhds ⟨hx, hin⟩)
            (fun y hy => levelRemainder_inner hK he hh hk hy.1 hy.2)
        refine ⟨contDiffAt_const.congr_of_eventuallyEq heq, fun j N => ?_⟩
        rw [((heq.iteratedFDeriv ℝ j).eq_of_nhds)]
        cases j with
        | zero =>
          rw [norm_iteratedFDeriv_zero]
          exact (hs N _ (norm_direction hprim)).trans
            (mul_le_mul_of_nonneg_right (hR_A 0 N) (by positivity))
        | succ j =>
          rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
          exact mul_nonneg (hR0 (j + 1) N) (by positivity)
      · have hxU : x ∈ U := by
          refine ⟨hx, fun l hl hlK => ?_⟩
          by_cases hlk : l = k
          · subst l
            exact hη.trans_le (le_of_not_gt hin)
          · exact hη.trans_le ((by linarith : epsilon b K ≤ 16 * epsilon b K).trans
              (dist_other_pole hK hk (mem_poles.mpr ⟨hl, hlK⟩) hlk hkd))
        have hn := norm_unit (shell_ne_zero hx)
        have hν := norm_direction hprim
        have hpos := inner_pos_of_near hν hn (hkd.trans (by linarith))
        have hdist : 0 < ‖unit x - direction k‖ := hε.trans_le (le_of_not_gt hin)
        have heq : levelRemainder b K e G =ᶠ[𝓝 x] G - levelCone b K e G k :=
          Filter.mem_of_superset ((near_open k (16 * epsilon b K)).mem_nhds ⟨hx, hkd⟩)
            (fun y hy => levelRemainder_near hK he hk hy.1 hy.2)
        have hg := hU.contDiffAt ((far_open _ _).mem_nhds hxU)
        have hc (N : ℕ) := hcone V (direction k) (e k) (fun j => P j N * (K ^ N)⁻¹)
          (levelProfile b K e G k) x hν (he k) (hB k hprim N)
          (fun j => mul_nonneg (hP j N) (by positivity)) hx hpos hdist
        refine ⟨(hg.sub (hc 0).1).congr_of_eventuallyEq heq, fun j N => ?_⟩
        let y := (e k).toContinuousLinearMap.adjoint (unit x)
        have hy₁ : ‖y‖ ≤ 1 := tangential_norm_le (e k) hn
        have hy₂ : epsilon b K / 2 ≤ ‖y‖ := by
          have h := dist_capPoint_le (e := e k) hν hy₁
          rw [capPoint_adjoint hν (he k) hn hpos] at h
          linarith [le_of_not_gt hin]
        have hy₀ : 0 < ‖y‖ := by linarith
        have hyInv : ‖y‖⁻¹ ≤ K ^ (2 * b + 11) := by
          refine ((inv_le_inv₀ hy₀ (by positivity : 0 < epsilon b K / 2)).2 hy₂).trans ?_
          rw [div_eq_mul_inv, mul_inv, inv_inv, epsilon, inv_inv,
            show K ^ (2 * b + 11) = K ^ (2 * b + 10) * K from pow_succ K (2 * b + 10), mul_comm 2]
          exact mul_le_mul_of_nonneg_left hK (by positivity)
        have hj : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
        have hc' : ContDiffAt ℝ ∞ (levelCone b K e G k) x := (hc 0).1
        rw [((heq.iteratedFDeriv ℝ j).eq_of_nhds),
          iteratedFDeriv_sub_apply (hg.of_le hj) (hc'.of_le hj)]
        have hcone' := (hc (L j N)).2 j
        refine (norm_sub_le _ _).trans (add_le_add (hb j N x hxU) hcone') |>.trans ?_
        dsimp only [R]
        rw [← Finset.sum_mul]
        have hs' : 0 ≤ ∑ i ∈ Finset.range (j + 1), P i (L j N) :=
          Finset.sum_nonneg fun i _ => hP i _
        calc
          _ ≤ E j N * (K ^ N)⁻¹ + C j * ((∑ i ∈ Finset.range (j + 1), P i (L j N)) *
              (K ^ L j N)⁻¹) * (K ^ (2 * b + 11)) ^ j := by
            gcongr
            exact mul_nonneg (hC j) (mul_nonneg hs' (by positivity))
          _ = (E j N + C j * (∑ i ∈ Finset.range (j + 1), P i (L j N))) * (K ^ N)⁻¹ := by
            rw [← pow_mul]
            simp only [L, pow_add, mul_inv]
            field_simp
          _ ≤ _ := by
            gcongr
            linarith [le_max_left 0 (A N)]
    · have hd (k : Fin (D + 1) → ℤ) (hk : k ∈ poles _ K) :
          16 * epsilon b K ≤ ‖unit x - direction k‖ := le_of_not_gt fun h => hnear ⟨k, hk, h⟩
      have hfar : x ∈ away D K (8 * epsilon b K) := by
        refine ⟨hx, fun k hk hK' => ?_⟩
        change 8 * epsilon b K < ‖unit x - direction k‖
        linarith [hd k (mem_poles.mpr ⟨hk, hK'⟩)]
      have hxU : x ∈ U := ⟨hx, fun k hk hK' => by
        change 2 * (K ^ (2 * b + 14))⁻¹ < ‖unit x - direction k‖
        linarith [hd k (mem_poles.mpr ⟨hk, hK'⟩)]⟩
      have heq : levelRemainder b K e G =ᶠ[𝓝 x] G := by
        refine Filter.mem_of_superset ((far_open _ _).mem_nhds hfar) fun z hz => ?_
        change levelRemainder b K e G z = G z
        rw [levelRemainder, Finset.sum_eq_zero (fun k hk =>
          levelCone_zero_far hK he hk hz.1 (hz.2 k (mem_poles.mp hk).1 (mem_poles.mp hk).2).le), sub_zero]
      refine ⟨(hU.contDiffAt ((far_open _ _).mem_nhds hxU)).congr_of_eventuallyEq heq, fun j N => ?_⟩
      rw [((heq.iteratedFDeriv ℝ j).eq_of_nhds)]
      exact (hb j N x hxU).trans (mul_le_mul_of_nonneg_right (hR_E j N) (by positivity))
  exact ⟨fun x hx => (hlocal x hx).1.contDiffWithinAt, fun j N x hx => (hlocal x hx).2 j N⟩

end BoundaryLayers.Series
