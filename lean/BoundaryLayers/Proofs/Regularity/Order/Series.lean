/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Order.Interfaces
import all BoundaryLayers.Proofs.Regularity.Order.LevelBounds
import all BoundaryLayers.Proofs.Regularity.Series.Main
import all BoundaryLayers.Proofs.Regularity.Series.Remainder
import all BoundaryLayers.Proofs.Regularity.Series.LevelBounds
import all BoundaryLayers.Proofs.Regularity.Series.Slope

/-! The summation step over the dyadic levels. -/

open Set Filter
open scoped ContDiff Topology

namespace BoundaryLayers.Order

open BoundaryLayers.Series

public theorem Series.proof : Series := by
  classical
  intro D b hD hB
  choose mp mo cP hcP hlev using fun p q => level_rapid_orders D b p q
  obtain ⟨cR, hcR, hrem⟩ := level_remainder_orders D b hD
  let a := 2 * b + 10
  let L := fun j N => N + (2 * b + 11) * j
  let E (p q δ) (j N : ℕ) := (2 : ℝ) ^ j * max 1 (amp δ (mo p q j N))
  let P (p q δ) (j N : ℕ) := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
    cP p q i * max 1 (amp δ (mp p q (j - i + 1) (N + a * j)))
  let R (p q δ) (j N : ℕ) := max 0 (amp δ N) + E p q δ j N +
    cR j * (∑ i ∈ Finset.range (j + 1), P p q δ i (L j N))
  let pOrder p q j N := (Finset.range (j + 1)).sup fun i =>
    mp p q (j - i + 1) (N + a * j)
  let rOrder p q j := max 1 (max (mo p q j 1)
    ((Finset.range (j + 1)).sup fun i => pOrder p q i (L j 1)))
  let r p q j N := max (rOrder p q j) (pOrder p q j (N + 1))
  let Pc p q j := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * cP p q i
  let c p q j N := (1 + (2 : ℝ) ^ j + cR j * (∑ i ∈ Finset.range (j + 1), Pc p q i) +
    Pc p q j) * (2 : ℝ) ^ r p q j N
  have hPc (p q) (j : ℕ) : 0 ≤ Pc p q j :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (hcP p q _)
  have hc (p q) (j N : ℕ) : 0 ≤ c p q j N := by
    dsimp only [c]
    have hs := Finset.sum_nonneg (s := Finset.range (j + 1)) fun i _ => hPc p q i
    exact mul_nonneg
      (add_nonneg (add_nonneg (by positivity) (mul_nonneg (hcR j) hs)) (hPc p q j))
      (by positivity)
  have hEP (p q δ) (j N : ℕ) : 0 ≤ E p q δ j N ∧ 0 ≤ P p q δ j N := by
    constructor
    · exact mul_nonneg (by positivity) (zero_le_one.trans (le_max_left _ _))
    · exact Finset.sum_nonneg fun i _ => mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (hcP p q i)) (zero_le_one.trans (le_max_left _ _))
  refine ⟨r, c, hc, ?_⟩
  unfold SeriesEstimate
  intro C S W V _ _ _ _ _ _ ι e p q δ F G he _ hG hF hs₀ hs
  have hlocal (p q δ) (j N : ℕ) :
      R p q δ j 1 ≤ C p q δ j N ∧ P p q δ j (N + 1) ≤ C p q δ j N := by
    let n := r p q j N
    let u := (2 : ℝ) ^ n * (1 + ∑ i ∈ Finset.range (n + 1), |δ i|)
    have hu₁ : 1 ≤ u := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    have hu : 0 ≤ u := zero_le_one.trans hu₁
    have ha (i : ℕ) (hi : i ≤ n) : amp δ i ≤ u := by
      have hsum (t : ℕ) (ht : t ≤ n) : δ t ≤ 1 + ∑ k ∈ Finset.range (n + 1), |δ k| :=
        (le_abs_self _).trans ((Finset.single_le_sum (fun k _ => abs_nonneg (δ k))
          (Finset.mem_range.mpr (by omega : t < n + 1))).trans (le_add_of_nonneg_left zero_le_one))
      unfold amp
      dsimp only [u]
      exact (mul_le_mul_of_nonneg_left (max_le (hsum 0 (Nat.zero_le _)) (hsum i hi)) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi)
          (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
    have hP (i t : ℕ) (hi : pOrder p q i t ≤ n) : P p q δ i t ≤ Pc p q i * u := by
      dsimp only [P, Pc]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (Nat.cast_nonneg _) (hcP p q l))
      exact max_le hu₁ (ha _ ((Finset.le_sup (f := fun l =>
        mp p q (i - l + 1) (t + a * i)) hl).trans hi))
    have hr : rOrder p q j ≤ n := le_max_left _ _
    have hR : R p q δ j 1 ≤
        (1 + (2 : ℝ) ^ j + cR j * (∑ i ∈ Finset.range (j + 1), Pc p q i)) * u := by
      dsimp only [R, E]
      rw [add_mul, add_mul, one_mul, mul_assoc, Finset.sum_mul]
      refine add_le_add (add_le_add (max_le hu (ha 1 ((le_max_left _ _).trans hr))) ?_) ?_
      · exact mul_le_mul_of_nonneg_left (max_le hu₁
          (ha _ ((le_max_left _ _).trans ((le_max_right _ _).trans hr)))) (by positivity)
      · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => hP i _ ?_) (hcR j)
        exact (Finset.le_sup (f := fun i => pOrder p q i (L j 1)) hi).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
    have hPN := hP j (N + 1) (le_max_right _ _)
    have hC : C p q δ j N =
        (1 + (2 : ℝ) ^ j + cR j * (∑ i ∈ Finset.range (j + 1), Pc p q i) + Pc p q j) * u := by
      dsimp only [C, c, u, n]
      rw [mul_assoc]
    rw [hC]
    have hs := Finset.sum_nonneg (s := Finset.range (j + 1)) fun i _ => hPc p q i
    have hn : 0 ≤ 1 + (2 : ℝ) ^ j + cR j * (∑ i ∈ Finset.range (j + 1), Pc p q i) :=
      add_nonneg (by positivity) (mul_nonneg (hcR j) hs)
    exact ⟨hR.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hPc p q j)) hu),
      hPN.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hn) hu)⟩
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
    exact hlev (p s) (q s) (amp (δ s)) (V s) e (scale_ge_two i) he (hF i s) hg hbase
      (fun N x hx => by
        simpa only [increment_eq_sub, Pi.sub_apply] using
          increment_small (F := Fs s) (δ := δ s) (hs₀ s) (fun N i x h => hs s N i x h) i N x hx)
  have hProfile (s : S) (i : ℕ) (k : Fin (D + 1) → ℤ) (hk : PrimitiveVector k) (N : ℕ) :=
    (hLev s i).2 k hk N
  have hRem (s : S) (i : ℕ) :=
    hrem (amp (δ s)) (E (p s) (q s) (δ s)) (P (p s) (q s) (δ s))
      (fun j N => (hEP (p s) (q s) (δ s) j N).1)
      (fun j N => (hEP (p s) (q s) (δ s) j N).2) (V s) e (scale_ge_two i) he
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
  refine ⟨hRs, (fun j x hx => (hRb j x hx).trans (hlocal (p s) (q s) (δ s) j 0).1), ?_, ?_, hsum⟩
  · intro k hk N
    have h := hBs k hk N
    exact ⟨h.1, fun j z hz => (h.2.1 j z hz).trans
      (mul_le_mul_of_nonneg_right (hlocal (p s) (q s) (δ s) j N).2 (by positivity)), h.2.2⟩
  · exact fun k _ z hz hr => hBz k z hz hr

end BoundaryLayers.Order
