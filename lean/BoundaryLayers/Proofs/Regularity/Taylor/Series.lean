/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Taylor.FlatCap
public import BoundaryLayers.Proofs.Regularity.Taylor.Decay
public import BoundaryLayers.Proofs.Regularity.Series.SmoothSum
public import BoundaryLayers.Defs.Regularity.Kernel

/-! Summing the truncated caps. -/

open Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BoundaryLayers.Taylor

open KernelExpansion

@[expose] public def kernelTable (D : ℕ) (σ : ℝ) (l : ℕ) (C : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (l + 2), (|C i 0| + |C i (decay D σ l)|)

public theorem kernelTable_nonneg (D : ℕ) (σ : ℝ) (l : ℕ) (C : ℕ → ℕ → ℝ) :
    0 ≤ kernelTable D σ l C := Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)

private theorem table_entry {D l i : ℕ} {σ : ℝ} {C : ℕ → ℕ → ℝ}
    (hi : i ≤ l + 1) : C i 0 ≤ kernelTable D σ l C := by
  have hip : i ∈ Finset.range (l + 2) := Finset.mem_range.mpr (by omega)
  exact (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg (C i (decay D σ l)))).trans
    (Finset.single_le_sum (f := fun i => |C i 0| + |C i (decay D σ l)|)
      (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hip))

private theorem table_sum {D l j : ℕ} {σ : ℝ} {C : ℕ → ℕ → ℝ}
    (hj : j ≤ l + 1) : ∑ i ∈ Finset.range (j + 1), |C i (decay D σ l)| ≤ kernelTable D σ l C := by
  calc
    _ ≤ ∑ i ∈ Finset.range (l + 2), |C i (decay D σ l)| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => abs_nonneg _)
    _ ≤ _ := Finset.sum_le_sum fun _ _ => le_add_of_nonneg_left (abs_nonneg _)

public theorem profile_of_series {D : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {C e K₀ B K} (hK : KernelSeries (D := D) (W := W) C e K₀ B K) (k : Primitive D) (N : ℕ) :
    Profile (B k.1) (fun i => |C i N| * (‖lattice k.1‖ ^ N)⁻¹) :=
  ⟨hK.profile _ k.2, fun i z hz =>
    (hK.profile_bound _ k.2 i N z hz).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)),
    hK.support _ k.2⟩

/-- Uniform joint jets of the truncated kernel and pointwise flat error on the sphere. -/
public theorem smooth_kernel (D : ℕ) (hD : 0 < D) :
    ∃ c : ℕ → ℝ, (∀ l, 0 ≤ c l) ∧
      ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
        (C : ℕ → ℕ → ℝ) (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1))
        K₀ B K, IsFrame e → KernelSeries (W := W) C e K₀ B K →
        ∀ κ σ : ℝ, 0 < κ → κ ≤ 1 → 0 < σ →
          ∃ J : Point (D + 1) × Point (D + 1) → W,
            ContDiffOn ℝ ∞ J (collar D) ∧
            (∀ l j, j ≤ l + 1 → ∀ z ∈ collar D,
              ‖iteratedFDeriv ℝ j J z‖ ≤ c l * kernelTable D σ l C * (κ ^ l)⁻¹) ∧
            ∀ l n n₀ t, ‖n‖ = 1 → (∀ k : Primitive D, radius κ σ k ≤ ‖n₀ - direction k.1‖) →
              ‖K n t - J (n, t)‖ ≤
                c l * kernelTable D σ l C * (κ ^ l)⁻¹ * ‖n - n₀‖ ^ (l + 1) := by
  have hb (j : ℕ) := cut_bound D (j + 1) hD (by omega)
  choose A hA hcut using hb
  let A' (j : ℕ) := 1 + ∑ i ∈ Finset.range (j + 2), A i
  have hA' (j : ℕ) : 1 ≤ A' j :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hA _)
  let w := heightWeight (D := D)
  have hw := height_summable D
  have hw0 (k : Primitive D) : 0 ≤ w k := by dsimp [w, heightWeight]; positivity
  let c l := 1 + A' l * (8 : ℝ) ^ l * (∑' k, w k) +
    (2 : ℝ) ^ (l + 1) * 8 ^ l * (∑' k, w k)
  have hW : 0 ≤ ∑' k, w k := tsum_nonneg hw0
  refine ⟨c, fun l => by have := hA' l; dsimp [c]; positivity, ?_⟩
  intro W _ _ _ C e K₀ B K he hK κ σ hκ hκ1 hσ
  let nrm (k : Primitive D) := direction k.1
  let ε (k : Primitive D) := radius κ σ k / 8
  let R (k : Primitive D) := cutTerm (nrm k) (e k.1) (B k.1) (ε k)
  let J := fun z => K₀ z + ∑' k, R k z
  have hε (k : Primitive D) : 0 < ε k := div_pos (radius_pos hκ k) (by norm_num)
  have hR (k : Primitive D) : ContDiffOn ℝ ∞ (R k) (collar D) :=
    cut_smooth (Series.norm_direction k.2) (he k.1) (profile_of_series hK k 0) (hε k)
  have hbR (l j : ℕ) (hj : j ≤ l + 1) (k : Primitive D) (z : Point (D + 1) × Point (D + 1)) (hz : z ∈ collar D) :
      ‖iteratedFDeriv ℝ j (R k) z‖ ≤
        (A' l * (8 : ℝ) ^ l * kernelTable D σ l C * (κ ^ l)⁻¹) * w k := by
    have hT := kernelTable_nonneg D σ l C
    let N := decay D σ l
    let β i := |C i N| * (‖lattice k.1‖ ^ N)⁻¹
    have hm := profile_of_series hK k N
    have hkpow (i : ℕ) (hi : i ≤ l) :
        (ε k)⁻¹ ^ i * (‖lattice k.1‖ ^ N)⁻¹ ≤ (8 : ℝ) ^ l * (κ ^ l)⁻¹ * w k :=
      radius_weight hκ hκ1 hσ.le k hi
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      refine (cut_size hD hm z).trans ?_
      have hentry : |C 0 N| ≤ kernelTable D σ l C := by
        have hh := table_sum (D := D) (σ := σ) (C := C) (j := 0) (l := l) (by omega)
        simpa [N] using hh
      have hk0 := hkpow 0 (Nat.zero_le l)
      rw [pow_zero, one_mul] at hk0
      calc
        _ ≤ kernelTable D σ l C * ((8 : ℝ) ^ l * (κ ^ l)⁻¹ * w k) :=
          mul_le_mul hentry hk0 (by positivity) hT
        _ ≤ _ := by
          rw [show (A' l * 8 ^ l * kernelTable D σ l C * (κ ^ l)⁻¹) * w k =
            A' l * (kernelTable D σ l C * (8 ^ l * (κ ^ l)⁻¹ * w k)) by ring]
          exact le_mul_of_one_le_left (mul_nonneg hT
            (mul_nonneg (by positivity) (hw0 k))) (hA' l)
    | succ j =>
      refine (hcut j W (nrm k) (e k.1) (B k.1) β (Series.norm_direction k.2) (he k.1)
        hm (ε k) (hε k) z hz).trans ?_
      have hAj : A j ≤ A' l :=
        (Finset.single_le_sum (fun i _ => hA i) (Finset.mem_range.mpr (by omega))).trans
          (le_add_of_nonneg_left zero_le_one)
      have hβ : (∑ i ∈ Finset.range (j + 1 + 1), β i) =
          (∑ i ∈ Finset.range (j + 1 + 1), |C i N|) * (‖lattice k.1‖ ^ N)⁻¹ := by
        dsimp [β]
        rw [Finset.sum_mul]
      rw [hβ, Nat.add_sub_cancel]
      calc
        _ = A j * (∑ i ∈ Finset.range (j + 1 + 1), |C i N|) *
            ((ε k)⁻¹ ^ j * (‖lattice k.1‖ ^ N)⁻¹) := by ring
        _ ≤ A' l * kernelTable D σ l C * ((8 : ℝ) ^ l * (κ ^ l)⁻¹ * w k) := by
          exact mul_le_mul (mul_le_mul hAj (table_sum hj)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _) (zero_le_one.trans (hA' l)))
            (hkpow j (by omega)) (mul_nonneg (pow_nonneg (inv_nonneg.mpr (hε k).le) _) (by
                positivity)) (mul_nonneg (zero_le_one.trans (hA' l)) hT)
        _ = _ := by ring
  let M j (k : Primitive D) := (A' j * (8 : ℝ) ^ j * kernelTable D σ j C * (κ ^ j)⁻¹) * w k
  have hsum := Series.smooth_sum_on (collar_open D) hR
    (M := M) (fun j => hw.mul_left _) (fun j k z hz => hbR j j (by omega) k z hz)
  have hbase : ContDiffOn ℝ ∞ K₀ (collar D) :=
    hK.smooth.mono (fun z hz => ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, mem_univ _⟩)
  refine ⟨J, hbase.add hsum.1, ?_, ?_⟩
  · intro l j hj z hz
    have hT := kernelTable_nonneg D σ l C
    have hκl : 1 ≤ (κ ^ l)⁻¹ := (one_le_inv₀ (by positivity)).mpr
      (pow_le_one₀ hκ.le hκ1)
    have hb₀ := (hK.bound j z ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, mem_univ _⟩).trans
      (table_entry (D := D) (σ := σ) hj)
    have hb' := tsum_of_norm_bounded
      (hw.mul_left (A' l * (8 : ℝ) ^ l * kernelTable D σ l C * (κ ^ l)⁻¹)).hasSum
      (fun k => hbR l j hj k z hz)
    change ‖iteratedFDeriv ℝ j (fun x => K₀ x + ∑' k, R k x) z‖ ≤ _
    have hj' : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
    rw [fun_iteratedFDeriv_add_apply
      ((hbase.contDiffAt ((collar_open D).mem_nhds hz)).of_le hj')
      ((hsum.1.contDiffAt ((collar_open D).mem_nhds hz)).of_le hj'), hsum.2 j z hz]
    refine (norm_add_le _ _).trans (add_le_add hb₀ hb') |>.trans ?_
    rw [tsum_mul_left]
    let p := kernelTable D σ l C * (κ ^ l)⁻¹
    let q := A' l * (8 : ℝ) ^ l * (∑' k, w k)
    let r := (2 : ℝ) ^ (l + 1) * (8 : ℝ) ^ l * (∑' k, w k)
    have hp : 0 ≤ p := mul_nonneg hT (by positivity)
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hTp : kernelTable D σ l C ≤ p :=
      le_mul_of_one_le_right hT hκl
    have hq : (A' l * (8 : ℝ) ^ l * kernelTable D σ l C * (κ ^ l)⁻¹) * (∑' k, w k) = q * p := by
      dsimp [q, p]
      ring
    rw [hq]
    calc
      _ ≤ p + q * p := add_le_add hTp le_rfl
      _ = (1 + q) * p := by ring
      _ ≤ (1 + q + r) * p := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hr) hp
      _ = _ := by dsimp [q, p, r, c]; ring
  · intro l n n₀ t hn hnear
    let z := (n, t)
    have hz : z ∈ collar D := by change 5 / 8 < ‖n‖ ∧ ‖n‖ < 3 / 2; norm_num [hn]
    have hRt : Summable (fun k => R k z) :=
      (hw.mul_left (A' 0 * (8 : ℝ) ^ 0 * kernelTable D σ 0 C * (κ ^ 0)⁻¹)).of_norm_bounded
        (fun k => by simpa only [norm_iteratedFDeriv_zero] using hbR 0 0 (by omega) k z hz)
    have hdiff := (hK.hasSum n hn t).sub hRt.hasSum
    have hdiff' : HasSum (fun k : Primitive D =>
        tip (e k.1) (ε k) n • term (nrm k) (e k.1) (B k.1) z) (K n t - J z) := by
      rw [show K n t - J z = K n t - K₀ z - ∑' k, R k z by dsimp [J]; abel]
      exact hdiff.congr_fun (fun k => by
        change _ = term (nrm k) (e k.1) (B k.1) z - R k z
        simp [R, cutTerm, sub_smul, z])
    let Aflat := (2 : ℝ) ^ (l + 1) * 8 ^ l * kernelTable D σ l C *
      (κ ^ l)⁻¹ * ‖n - n₀‖ ^ (l + 1)
    have hflat (k : Primitive D) :
        ‖tip (e k.1) (ε k) n • term (nrm k) (e k.1) (B k.1) z‖ ≤ Aflat * w k := by
      have hh := removed_bound hD (profile_of_series hK k (decay D σ l))
        (Series.norm_direction k.2) hn (he k.1) (radius_pos hκ k) (hnear k) l t
      have hentry : |C 0 (decay D σ l)| ≤ kernelTable D σ l C := by
        simpa using (table_sum (D := D) (σ := σ) (C := C) (j := 0) (l := l) (by omega))
      have hscale := radius_weight hκ hκ1 hσ.le k (i := l) le_rfl
      refine hh.trans ?_
      calc
        _ = |C 0 (decay D σ l)| * ((2 : ℝ) ^ (l + 1) * ‖n - n₀‖ ^ (l + 1)) *
            ((radius κ σ k)⁻¹ ^ l * (‖lattice k.1‖ ^ decay D σ l)⁻¹) := by ring
        _ ≤ kernelTable D σ l C * ((2 : ℝ) ^ (l + 1) * ‖n - n₀‖ ^ (l + 1)) *
            ((8 : ℝ) ^ l * (κ ^ l)⁻¹ * w k) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right hentry (by positivity))
            ((mul_le_mul_of_nonneg_right (radius_inv_le_eps_inv hκ k l) (by positivity)).trans hscale)
            (mul_nonneg (pow_nonneg (inv_nonneg.mpr (radius_pos hκ k (σ := σ)).le) _) (by positivity))
            (mul_nonneg (kernelTable_nonneg ..) (by positivity))
        _ = _ := by dsimp [Aflat]; ring
    have hh := tsum_of_norm_bounded (hw.mul_left Aflat).hasSum hflat
    rw [hdiff'.tsum_eq, tsum_mul_left] at hh
    refine hh.trans ?_
    let p := kernelTable D σ l C * (κ ^ l)⁻¹ * ‖n - n₀‖ ^ (l + 1)
    let r := (2 : ℝ) ^ (l + 1) * (8 : ℝ) ^ l * (∑' k, w k)
    have hp : 0 ≤ p := by
      have := kernelTable_nonneg D σ l C
      dsimp [p]
      positivity
    have hr : r ≤ c l := by
      have := hA' l
      dsimp [r, c]
      apply le_add_of_nonneg_left
      positivity
    calc
      _ = r * p := by dsimp [Aflat, p, r]; ring
      _ ≤ c l * p := mul_le_mul_of_nonneg_right hr hp
      _ = _ := by dsimp [p]; ring

end BoundaryLayers.Taylor
