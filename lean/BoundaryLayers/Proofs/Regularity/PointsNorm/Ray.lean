/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.PointsNorm.Taylor
import BoundaryLayers.Proofs.Regularity.PointsNorm.Combine
import BoundaryLayers.Proofs.Regularity.Points.Means
import BoundaryLayers.Proofs.Regularity.LocalForm.NearGeometry
import all BoundaryLayers.Proofs.Regularity.MainStructure.Main

/-! Quantitative expansions along a fixed normal ray. -/

open Set MeasureTheory
open scoped ContDiff Nat BigOperators

noncomputable section

namespace BoundaryLayers.PointsNorm

variable {D d : ℕ} {ι : Type} [Fintype ι]

@[expose] public def pair (g : BoundaryInput d ι) (x : Point d) (M : Point d → Vec (ι × ι)) :=
  average fun t => LocalForm.matrixContract (M t) (g (x,t))

private theorem pair_sub_sum (g : BoundaryInput d ι) (hg : SmoothDatum g) (x : Point d)
    {M : Point d → Vec (ι × ι)} {b : ℕ → Point d → Vec (ι × ι)}
    (hM : Continuous M) (hb : ∀ i, Continuous (b i)) (l : ℕ) (r : ℝ) :
    pair g x M - ∑ i ∈ Finset.range (l + 1), r ^ i • pair g x (b i) =
      pair g x (fun t => M t - ∑ i ∈ Finset.range (l + 1), r ^ i • b i t) := by
  have hgx : Continuous (fun t => g (x,t)) :=
    hg.1.continuous.comp (continuous_const.prodMk continuous_id)
  let F := fun M : Point d → Vec (ι × ι) => fun t => LocalForm.matrixContract (M t) (g (x,t))
  have hi {M : Point d → Vec (ι × ι)} (hM : Continuous M) : Integrable (F M) (torus d) :=
    PointExpansion.phase_integrable ((LocalForm.matrixContract.continuous.comp hM).clm_apply hgx)
  have hs (i : ℕ) : r ^ i • pair g x (b i) = ∫ t, r ^ i • F (b i) t ∂torus d :=
    (integral_smul _ _).symm
  simp only [hs]
  rw [← integral_finsetSum _ (f := fun i t => r ^ i • F (b i) t) (fun i _ => (hi (hb i)).smul (r ^ i))]
  have hsum : Integrable (fun t => ∑ i ∈ Finset.range (l+1), r ^ i • F (b i) t) (torus d) :=
    integrable_finsetSum _ (fun i _ => (hi (hb i)).smul (r ^ i))
  change (∫ t, F M t ∂torus d) - (∫ t, ∑ i ∈ Finset.range (l + 1), r ^ i • F (b i) t ∂torus d) = _
  rw [← integral_sub (hi hM) hsum]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  change _ = LocalForm.matrixContract.flip (g (x,t)) (M t - ∑ i ∈ Finset.range (l + 1), r ^ i • b i t)
  rw [map_sub, map_sum]
  simp only [map_smul]
  rfl

private theorem inv_factorial_le_one (j : ℕ) : (j ! : ℝ)⁻¹ ≤ 1 := by
  apply inv_le_one_of_one_le₀
  exact_mod_cast Nat.factorial_pos j

/-- Taylor coefficients of all the paired kernel coefficients combine by total order. -/
public theorem ray_estimate {U T : Set (Point D)} {I : Set ℝ}
    (hU : IsOpen U) (hI : IsOpen I) (hT : IsCompact T) (hTU : T ⊆ U)
    {ψ : Point D → Point d} (hψ : ContDiffOn ℝ ∞ ψ U)
    {g : BoundaryInput d ι} (hg : SmoothDatum g)
    {Y : ℝ → Point D} (hY : ContDiffOn ℝ ∞ Y I) (hYT : MapsTo Y I T)
    {b : ℕ → Point d → Vec (ι × ι)} (hb : ∀ i, ContDiff ℝ ∞ (b i))
    {A : ℕ → ℝ} (hA : ∀ i, 0 ≤ A i) (B : ℕ → ℝ) {N δ : ℝ} (hN : 1 ≤ N)
    (hδ : 0 < δ) (hδI : Icc 0 δ ⊆ I)
    (hbN : ∀ i t, ‖b i t‖ ≤ A i * N ^ i)
    (hBY : ∀ t ∈ Icc 0 δ, ∀ i, ‖iteratedFDeriv ℝ i Y t‖ ≤ B i)
    {K : ℝ → Point d → Vec (ι × ι)} {R : ℕ → ℝ}
    (hK : ∀ r, 0 < r → r ≤ δ → Continuous (K r))
    (hR : ∀ l r, 0 < r → r ≤ δ → ∀ t,
      ‖K r t - ∑ i ∈ Finset.range (l + 1), r ^ i • b i t‖ ≤ R l * N ^ l * r ^ (l + 1)) :
    ∃ c : ℕ → Vec ι,
      (∀ l r, 0 < r → r ≤ δ →
        ‖pair g (ψ (Y r)) (K r) - ∑ i ∈ Finset.range (l + 1), r ^ i • c i‖ ≤
          (|R l| + ∑ i ∈ Finset.range (l + 1),
            (2 : ℝ) ^ (l - i + 1) * A i * (l - i + 1).factorial * (1 + ∑ p ∈ Finset.range (l + 2), |B p|) ^
                (l - i + 1)) *
            chartNorm ψ T g (l + 1) * N ^ l * r ^ (l + 1)) ∧
      (∀ l j, j ≤ l → ‖c j‖ ≤
        (∑ i ∈ Finset.range (j + 1),
          (2 : ℝ) ^ (j - i) * A i * (j - i).factorial * (1 + ∑ p ∈ Finset.range (l + 2), |B p|) ^ (j - i)) *
          chartNorm ψ T g (l + 1) * N ^ l) := by
  let P (i : ℕ) (r : ℝ) := pair g (ψ (Y r)) (b i)
  let Q (i j : ℕ) := (j ! : ℝ)⁻¹ • iteratedDeriv j (P i) 0
  let c (j : ℕ) := ∑ i ∈ Finset.range (j + 1), Q i (j - i)
  let V (l : ℕ) := chartNorm ψ T g (l + 1)
  have hV (l : ℕ) : 0 ≤ V l := LocalForm.chartNorm_nonneg hU hψ hg hT hTU _
  have hm := chartNorm_mono hU hψ hT hTU hg
  have hN0 : 0 ≤ N := by linarith
  let bnd (l : ℕ) := 1 + ∑ p ∈ Finset.range (l + 2), |B p|
  have hbnd (l : ℕ) : 1 ≤ bnd l := LocalForm.padding_ge_one B (l+1)
  have hbnd0 (l : ℕ) : 0 ≤ bnd l := le_trans zero_le_one (hbnd l)
  have hbig {l i : ℕ} (hi : 1 ≤ i) (hil : i ≤ l + 1) : B i ≤ bnd l ^ i :=
    LocalForm.padded_height_pow (l+1) i hi hil
  have h0 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl,hδ.le⟩
  refine ⟨c, ?_, ?_⟩
  · intro l r hr hrδ
    let J := Finset.range (l + 1)
    let a (i : ℕ) := (2 : ℝ) ^ (l - i + 1) * A i * (l - i + 1).factorial * bnd l ^ (l - i + 1)
    have hrI : Icc 0 r ⊆ Icc 0 δ := Icc_subset_Icc_right hrδ
    have hYTr : Y r ∈ T := hYT (hδI ⟨hr.le,hrδ⟩)
    have hsum : Continuous (fun t => ∑ i ∈ J, r ^ i • b i t) :=
      continuous_finsetSum _ fun i _ => by
        change Continuous (r ^ i • b i)
        exact (hb i).continuous.const_smul _
    have hbound (t : Point d) : ‖K r t - ∑ i ∈ J, r ^ i • b i t‖ ≤
        |R l| * N ^ l * r ^ (l + 1) :=
      (hR l r hr hrδ t).trans (by gcongr; exact le_abs_self _)
    have herr := pairing_norm_bound hU hT hTU hψ hg ((hK r hr hrδ).sub hsum)
      (by positivity : 0 ≤ |R l| * N ^ l * r ^ (l + 1)) hbound hYTr (l + 1)
    change ‖pair g (ψ (Y r)) (fun t => K r t - ∑ i ∈ J, r ^ i • b i t)‖ ≤ _ at herr
    rw [← pair_sub_sum g hg _ (hK r hr hrδ) (fun i => (hb i).continuous) l r] at herr
    have hterm (i : ℕ) (hi : i ≤ l) :
        ‖P i r - ∑ j ∈ Finset.range (l + 1 - i), r ^ j • Q i j‖ ≤
          a i * (V l * N ^ l) * r ^ (l + 1 - i) := by
      obtain ⟨s, hs⟩ : ∃ s, l = i + s := ⟨l-i, by omega⟩
      have htail := pairing_taylor hU hI hT hTU hψ hg hY hYT (hb i)
        (mul_nonneg (hA i) (pow_nonneg hN0 _)) (hbnd l) hr (hrI.trans hδI) s (hbN i)
        (fun t ht j hj hj' => (hBY t (hrI ht) j).trans (hbig hj (by omega)))
      have hs' : l - i = s := by omega
      have hsi : s + 1 ≤ l + 1 := by omega
      have hcount : l + 1 - i = s + 1 := by omega
      rw [hcount]
      refine htail.trans ?_
      dsimp only [a, V]
      rw [hs', show (2 : ℝ) ^ (s+1) * (A i * N^i) * (s+1).factorial * bnd l^(s+1) *
          chartNorm ψ T g (s+1) =
        (2 : ℝ) ^ (s+1) * A i * (s+1).factorial * bnd l^(s+1) *
          (chartNorm ψ T g (s+1) * N^i) by ring]
      have ha0 : 0 ≤ A i := hA i
      have hb0 := hbnd0 l
      have hv0 := hV l
      gcongr; exact hm hsi
    have hcomb : ‖(∑ i ∈ J, r ^ i • P i r) - ∑ i ∈ J, r ^ i • c i‖ ≤
        (∑ i ∈ J, a i) * (V l * N ^ l) * r ^ (l+1) :=
      combine_remainders Q (fun i => P i r) l hr.le hterm
    change ‖pair g (ψ (Y r)) (K r) - ∑ i ∈ J, r ^ i • P i r‖ ≤
      |R l| * N ^ l * r ^ (l+1) * V l at herr
    change ‖pair g (ψ (Y r)) (K r) - ∑ i ∈ J, r ^ i • c i‖ ≤
      (|R l| + ∑ i ∈ J, a i) * V l * N ^ l * r ^ (l+1)
    calc
      _ ≤ ‖pair g (ψ (Y r)) (K r) - ∑ i ∈ J, r ^ i • P i r‖ +
          ‖(∑ i ∈ J, r ^ i • P i r) - ∑ i ∈ J, r ^ i • c i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ |R l| * N ^ l * r ^ (l+1) * V l +
          (∑ i ∈ J, a i) * (V l * N ^ l) * r ^ (l+1) := add_le_add herr hcomb
      _ = _ := by ring
  · intro l j hj
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hdj : j - i ≤ l + 1 := by omega
    have hder := pairing_deriv_bound hU hI hT hTU hψ hg hY hYT (hb i)
      (mul_nonneg (hA i) (pow_nonneg hN0 _)) (hbnd l) (hδI h0) (j - i) (hbN i)
      (fun p hp hp' => (hBY 0 h0 p).trans (hbig hp (by omega)))
    change ‖((j - i).factorial : ℝ)⁻¹ • iteratedDeriv (j-i) (P i) 0‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (inv_factorial_le_one _)).trans (hder.trans ?_)
    rw [show (2 : ℝ) ^ (j-i) * (A i * N^i) * (j-i).factorial * bnd l^(j-i) *
        chartNorm ψ T g (j-i) =
      (2 : ℝ) ^ (j-i) * A i * (j-i).factorial * bnd l^(j-i) *
        chartNorm ψ T g (j-i) * N^i by ring]
    have ha0 : 0 ≤ A i := hA i
    have hb0 := hbnd0 l
    have hv0 := hV l
    change (2 : ℝ) ^ (j-i) * A i * _ * bnd l ^ (j-i) * chartNorm ψ T g (j-i) * N^i ≤
      (2 : ℝ) ^ (j-i) * A i * _ * bnd l ^ (j-i) * V l * N^l
    gcongr
    · exact hm hdj
    · exact hij.trans hj

end BoundaryLayers.PointsNorm
