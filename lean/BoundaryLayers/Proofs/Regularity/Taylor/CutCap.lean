/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Taylor.SharpCap
public import BoundaryLayers.Proofs.Regularity.Taylor.Cutoff
public import BoundaryLayers.Proofs.Regularity.LocalForm.Far

import all BoundaryLayers.Proofs.Regularity.KernelExpansion.ConeTerm

/-! Smooth cap remainders after tip removal. -/

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace BoundaryLayers.Taylor

open KernelExpansion

variable {D : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

@[expose] public def collar (D : ℕ) : Set (Point (D + 1) × Point (D + 1)) :=
  {z | 5 / 8 < ‖z.1‖ ∧ ‖z.1‖ < 3 / 2}

public theorem collar_open (D : ℕ) : IsOpen (collar D) := by
  have h : Continuous (fun z : Point (D + 1) × Point (D + 1) => ‖z.1‖) :=
    continuous_fst.norm
  exact (isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)

@[expose] public def cutTerm (ν : Point (D + 1)) (e : Point D →ₗᵢ[ℝ] Point (D + 1))
    (b : (ℝ × Point D) × Point (D + 1) → W) (ε : ℝ)
    (z : Point (D + 1) × Point (D + 1)) : W :=
  (1 - tip e ε z.1) • term ν e b z

variable {ν : Point (D + 1)} {e : Point D →ₗᵢ[ℝ] Point (D + 1)}
  {b : (ℝ × Point D) × Point (D + 1) → W} {β : ℕ → ℝ} {ε : ℝ}

private theorem cut_local_zero (hε : 0 < ε)
    {z : Point (D + 1) × Point (D + 1)} (hz : ‖tang e z.1‖ < ε) :
    cutTerm ν e b ε =ᶠ[𝓝 z] fun _ => 0 := by
  have ho : IsOpen {p : Point (D + 1) × Point (D + 1) | ‖tang e p.1‖ < ε} :=
    isOpen_lt (by fun_prop) continuous_const
  filter_upwards [ho.mem_nhds hz] with p hp
  exact (show cutTerm ν e b ε p = 0 by rw [cutTerm, tip_one hε hp.le, sub_self, zero_smul])

public theorem cut_smooth (hν : ‖ν‖ = 1) (he : ∀ y, ⟪ν, e y⟫ = 0) (hb : Profile b β)
    (hε : 0 < ε) : ContDiffOn ℝ ∞ (cutTerm ν e b ε) (collar D) := by
  intro z hz
  by_cases hs : ‖tang e z.1‖ < ε
  · exact (contDiffAt_const.congr_of_eventuallyEq
      (cut_local_zero (ν := ν) (b := b) hε hs)).contDiffWithinAt
  · have hg : z ∈ good ν e := ⟨hz.1, hz.2, Or.inr (norm_pos_iff.mp (hε.trans_le (le_of_not_gt hs)))⟩
    exact ((contDiffAt_const.sub (tip_smooth e ε).contDiffAt).smul
      ((term_smooth hν he hb).contDiffAt (isOpen_good.mem_nhds hg))).contDiffWithinAt

public theorem cap_size (hD : 0 < D) (hb : Profile b β)
    (z : Point (D + 1) × Point (D + 1)) :
    ‖term ν e b z‖ ≤ min 1 ‖tang e z.1‖ * β 0 := by
  have hβ := hb.nonneg hD 0
  by_cases hp : 0 < ⟪ν, z.1⟫
  · rw [term_formula z hp]
    by_cases hbig : 1 / 2 ≤ ‖tang e z.1‖
    · rw [base_zero hb (w := (tang e z.1, z.2)) hbig, norm_zero]
      exact mul_nonneg (le_min zero_le_one (norm_nonneg _)) hβ
    · rw [min_eq_right (by linarith : ‖tang e z.1‖ ≤ 1)]
      by_cases h0 : tang e z.1 = 0
      · simp [base, h0]
      · rw [base, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_left (by
          rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
          exact hb.bound 0 _ ⟨coords_mem h0, mem_univ _⟩) (norm_nonneg _)
  · rw [term, capCone, ite_eq_right hp, norm_zero]
    exact mul_nonneg (le_min zero_le_one (norm_nonneg _)) hβ

public theorem cut_size (hD : 0 < D) (hb : Profile b β) (z : Point (D + 1) × Point (D + 1)) :
    ‖cutTerm ν e b ε z‖ ≤ β 0 := by
  rw [cutTerm, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (tip_le_one _ _ _))]
  refine (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (tip_nonneg _ _ _))).trans ?_
  exact (cap_size hD hb z).trans (mul_le_of_le_one_left (hb.nonneg hD 0) (min_le_left _ _))

/-- A cut cap has exactly one inverse power less than the order of its jet. -/
public theorem cut_bound (D j : ℕ) (hD : 0 < D) (hj : 1 ≤ j) :
    ∃ c ≥ (0 : ℝ), ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
      (ν : Point (D + 1)) (e : Point D →ₗᵢ[ℝ] Point (D + 1))
      (b : (ℝ × Point D) × Point (D + 1) → W) (β : ℕ → ℝ), ‖ν‖ = 1 →
      (∀ y, ⟪ν, e y⟫ = 0) → Profile b β →
      ∀ ε : ℝ, 0 < ε → ∀ z ∈ collar D,
        ‖iteratedFDeriv ℝ j (cutTerm ν e b ε) z‖ ≤
          c * (∑ i ∈ Finset.range (j + 1), β i) * (ε⁻¹) ^ (j - 1) := by
  have hcs (i : ℕ) := cap_sharp D (i + 1) hD (by omega)
  choose C hC hcap using hcs
  choose M hM hcut using tip_cut_bound D
  let Q i := if i = 0 then (2 : ℝ) else C (i - 1)
  have hQ (i : ℕ) : 0 ≤ Q i := by by_cases h : i = 0 <;> simp [Q, h, hC]
  let A := C (j - 1) + ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * M i * Q (j - i)
  have hA : 0 ≤ A := add_nonneg (hC _) (Finset.sum_nonneg fun i _ => by
    have := hM i
    have := hQ (j - i)
    positivity)
  refine ⟨A, hA, ?_⟩
  intro W _ _ ν e b β hν he hb ε hε z hz
  let B := ∑ i ∈ Finset.range (j + 1), β i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => hb.nonneg hD i
  have hBmono {i : ℕ} (hi : i ≤ j) : (∑ k ∈ Finset.range (i + 1), β k) ≤ B :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun k _ _ => hb.nonneg hD k)
  have hB0 : β 0 ≤ B := Finset.single_le_sum (fun k _ => hb.nonneg hD k) (by simp)
  by_cases hs : ‖tang e z.1‖ < ε
  · rw [((cut_local_zero (ν := ν) (b := b) hε hs).iteratedFDeriv ℝ j).eq_of_nhds]
    cases j with
    | zero => omega
    | succ j =>
      rw [iteratedFDeriv_succ_const]
      simp only [Pi.zero_apply, norm_zero]
      exact mul_nonneg (mul_nonneg hA hB) (by positivity)
  have hrad := le_of_not_gt hs
  have hg : z ∈ good ν e := ⟨hz.1, hz.2, Or.inr (norm_pos_iff.mp (hε.trans_le hrad))⟩
  have hpos (i : ℕ) (hi : i ≤ j) (hi0 : 1 ≤ i) :
      ‖iteratedFDeriv ℝ i (term ν e b) z‖ ≤ C (i - 1) * B * (ε⁻¹) ^ (i - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact (hcap m W ν e b β hν he hb z hg ε hε (fun _ => hrad)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hBmono hi) (hC _)) (by positivity))
  by_cases hfar : 2 * ε < ‖tang e z.1‖
  · have ho : IsOpen {p : Point (D + 1) × Point (D + 1) | 2 * ε < ‖tang e p.1‖} :=
      isOpen_lt continuous_const (by fun_prop)
    have heq : cutTerm ν e b ε =ᶠ[𝓝 z] term ν e b := by
      filter_upwards [ho.mem_nhds hfar] with p hp
      change 2 * ε < ‖tang e p.1‖ at hp
      rw [cutTerm, tip_zero hε hp.le, sub_zero, one_smul]
    rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
    refine (hpos j le_rfl hj).trans ?_
    have hCA : C (j - 1) ≤ A := by
      apply le_add_of_nonneg_right
      exact Finset.sum_nonneg fun i _ => mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (hM i)) (hQ _)
    gcongr
  have hjet (i : ℕ) (hi : i ≤ j) :
      ‖iteratedFDeriv ℝ i (term ν e b) z‖ ≤ Q i * B * (ε * (ε⁻¹) ^ i) := by
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      calc
        _ ≤ ‖tang e z.1‖ * β 0 :=
          (cap_size hD hb z).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (hb.nonneg hD 0))
        _ ≤ (2 * ε) * B := mul_le_mul (le_of_not_gt hfar) hB0 (hb.nonneg hD 0) (by positivity)
        _ = _ := by simp [Q]; ring
    | succ i =>
      have hh := hpos (i + 1) hi (by omega)
      simpa only [Q, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, pow_succ',
        ← mul_assoc ε, mul_inv_cancel₀ hε.ne', one_mul] using hh
  have hcut' : ContDiffOn ℝ ∞ (fun x : Point (D + 1) × Point (D + 1) => 1 - tip e ε x.1)
      (good ν e) := contDiffOn_const.sub (tip_smooth e ε).contDiffOn
  have hj' : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  have hprod := norm_iteratedFDerivWithin_smul_le hcut' (term_smooth hν he hb)
    isOpen_good.uniqueDiffOn hg hj'
  simp_rw [iteratedFDerivWithin_of_isOpen _ isOpen_good hg] at hprod
  refine hprod.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1),
        ((j.choose i : ℝ) * M i * Q (j - i)) * B * (ε * ε⁻¹ ^ j) := by
      apply Finset.sum_le_sum
      intro i hi
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      refine (mul_le_mul
        (mul_le_mul_of_nonneg_left (hcut i e ε hε z) (Nat.cast_nonneg _))
        (hjet (j - i) (Nat.sub_le ..)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hM i) (by positivity)))).trans_eq ?_
      have hpw : (ε⁻¹) ^ j = (ε⁻¹) ^ i * (ε⁻¹) ^ (j - i) :=
        by
          calc
            _ = (ε⁻¹) ^ (i + (j - i)) := congrArg (fun n : ℕ => (ε⁻¹) ^ n) (by omega)
            _ = _ := pow_add _ _ _
      rw [hpw]
      ring
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have hεeq : ε * ε⁻¹ ^ j = ε⁻¹ ^ (j - 1) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul, Nat.succ_sub_one]
      rw [hεeq]
      gcongr
      exact le_add_of_nonneg_left (hC _)

end BoundaryLayers.Taylor
