/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.Bulk.Green

/-! Dyadic sums: the mass of the source in balls and the integral over annuli around a point.
Expansion paper, proof of Proposition 5.2. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.ExpBulk

variable {d : ℕ} (Ω : SmoothDomain d)

public theorem exists_strip_ball (hd : 2 ≤ d) :
    ∃ C > 0, ∀ (x : Point d) (r s : ℝ), 0 < r → 0 < s →
      volume.real (strip Ω s ∩ ball x r) ≤ C * s * r ^ (d - 1) := by
  obtain ⟨C, hC, h⟩ := Expansion.StripVolume.proof Ω hd
  refine ⟨C, hC, fun x r s hr hs => ?_⟩
  have h1 : strip Ω s ∩ ball x r = {y ∈ Ω.interior ∩ ball x r | Ω.dist y < s} := by
    ext y
    exact ⟨fun hy => ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩, fun hy => ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩⟩
  rw [h1]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h x r s hr hs)

private theorem exists_dyadic (a : ℝ) {b : ℝ} (hb : 0 < b) : ∃ N : ℕ, a < 2 ^ N * b := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (a / b) (one_lt_two (α := ℝ))
  exact ⟨N, (div_lt_iff₀ hb).1 hN⟩

private theorem sum_half (N : ℕ) : ∑ n ∈ Finset.range N, ((1 : ℝ) / 2) ^ n ≤ 2 :=
  sum_geometric_two_le N

/-- A sum of constants on measurable sets bounds the integral. -/
private theorem integral_le_sum_indicator {S : Set (Point d)} (hS : MeasurableSet S)
    (hSfin : volume S ≠ (⊤ : ℝ≥0∞)) {g h : Point d → ℝ} (hg0 : ∀ y ∈ S, 0 ≤ g y)
    (hh : IntegrableOn h S) (N : ℕ) (c : ℕ → ℝ) (T : ℕ → Set (Point d))
    (hT : ∀ n, MeasurableSet (T n))
    (hle : ∀ y ∈ S, g y ≤ ∑ n ∈ Finset.range N, c n * (T n).indicator h y) :
    ∫ y in S, g y ≤ ∑ n ∈ Finset.range N, c n * ∫ y in S ∩ T n, h y := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSfin
  have hi : ∀ n ∈ Finset.range N,
      Integrable (fun y => c n * (T n).indicator h y) (volume.restrict S) :=
    fun n _ => (Integrable.indicator hh (hT n)).const_mul (c n)
  have h1 : ∫ y in S, g y ≤ ∫ y in S, ∑ n ∈ Finset.range N, c n * (T n).indicator h y := by
    refine integral_mono_of_nonneg ?_ (integrable_finsetSum _ hi) ?_
    · filter_upwards [ae_restrict_mem hS] with y hy using hg0 y hy
    · filter_upwards [ae_restrict_mem hS] with y hy using hle y hy
  refine h1.trans (le_of_eq ?_)
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun n _ => by rw [integral_const_mul, setIntegral_indicator (hT n)]

/-- The integral of `g ≤ δ dist⁻ᵈ h` outside the ball of radius `δ/2`, when `h` has mass at most
`Q R^(d-1)` in balls of radius `R`. -/
public theorem integral_annuli (hd : 1 ≤ d) {S : Set (Point d)} (hS : MeasurableSet S)
    (hSΩ : S ⊆ Ω.interior) (x : Point d) {δ Q : ℝ} (hδ : 0 < δ) (hQ : 0 ≤ Q) {g h : Point d → ℝ}
    (hg0 : ∀ y ∈ S, 0 ≤ g y) (hh0 : ∀ y ∈ S, 0 ≤ h y) (hh : IntegrableOn h S)
    (hfar : ∀ y ∈ S, δ / 2 ≤ Dist.dist x y ∧ g y ≤ δ * (Dist.dist x y ^ d)⁻¹ * h y)
    (hmass : ∀ R : ℝ, 0 < R → ∫ y in S ∩ ball x R, h y ≤ Q * R ^ (d - 1)) :
    ∫ y in S, g y ≤ 2 ^ (d + 1) * Q := by
  obtain ⟨R0, hR0⟩ := Ω.bounded.subset_ball x
  obtain ⟨N, hN⟩ := exists_dyadic R0 hδ
  have hSfin : volume S ≠ (⊤ : ℝ≥0∞) :=
    ne_top_of_le_ne_top (volume_interior_ne_top Ω) (measure_mono hSΩ)
  set c : ℕ → ℝ := fun n => δ * ((2 ^ n * δ / 2) ^ d)⁻¹ with hc
  have hc0 : ∀ n, 0 ≤ c n := fun n => by positivity
  refine (integral_le_sum_indicator hS hSfin hg0 hh (N + 1) c (fun n => ball x (2 ^ n * δ))
    (fun _ => measurableSet_ball) fun y hy => ?_).trans ?_
  · have hex : ∃ n : ℕ, Dist.dist x y < 2 ^ n * δ := by
      refine ⟨N, lt_trans ?_ hN⟩
      rw [dist_comm]
      exact mem_ball.1 (hR0 (hSΩ hy))
    classical
    set n := Nat.find hex with hn
    have hnN : n ∈ Finset.range (N + 1) := by
      refine Finset.mem_range_succ_iff.2 (Nat.find_min' hex (lt_trans ?_ hN))
      rw [dist_comm]
      exact mem_ball.1 (hR0 (hSΩ hy))
    have hlow : 2 ^ n * δ / 2 ≤ Dist.dist x y := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0, pow_zero, one_mul]
        exact (hfar y hy).1
      · have := Nat.find_min hex (show n - 1 < Nat.find hex by omega)
        have e : (2 : ℝ) ^ n = 2 ^ (n - 1) * 2 := by
          rw [← pow_succ, Nat.sub_add_cancel h0]
        rw [e]
        linarith [not_lt.1 this]
    have hmem : y ∈ ball x (2 ^ n * δ) := by
      rw [mem_ball']
      exact Nat.find_spec hex
    refine le_trans ?_ (Finset.single_le_sum (fun m _ => mul_nonneg (hc0 m)
      (indicator_apply_nonneg fun _ => hh0 y hy)) hnN)
    rw [indicator_of_mem hmem]
    refine (hfar y hy).2.trans (mul_le_mul_of_nonneg_right ?_ (hh0 y hy))
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hlow d)) hδ.le
  · have hterm : ∀ n : ℕ, c n * ∫ y in S ∩ ball x (2 ^ n * δ), h y ≤
        2 ^ d * Q * (1 / 2) ^ n := by
      intro n
      have hρ : 0 < (2 : ℝ) ^ n * δ := by positivity
      refine (mul_le_mul_of_nonneg_left (hmass _ hρ) (hc0 n)).trans (le_of_eq ?_)
      have e : ((2 : ℝ) ^ n * δ) ^ d = (2 ^ n * δ) ^ (d - 1) * (2 ^ n * δ) := by
        rw [← pow_succ, Nat.sub_add_cancel hd]
      have hp : ((2 : ℝ) ^ n * δ) ^ (d - 1) ≠ 0 := (pow_pos hρ _).ne'
      simp only [hc]
      rw [div_pow, inv_div, e, one_div, inv_pow]
      field_simp
    refine (Finset.sum_le_sum fun n _ => hterm n).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_half _) (by positivity)).trans (le_of_eq ?_)
    ring

/-- The source `τ δ / (τ + δ)³`. -/
@[expose] public def source (τ : ℝ) (y : Point d) : ℝ := τ * Ω.dist y / (τ + Ω.dist y) ^ 3

public theorem source_nonneg {τ : ℝ} (hτ : 0 < τ) (y : Point d) : 0 ≤ source Ω τ y := by
  have := dist_nonneg' Ω y
  unfold source
  positivity

public theorem integrableOn_source {τ : ℝ} (hτ : 0 < τ) {S : Set (Point d)} (hS : S ⊆ Ω.interior) :
    IntegrableOn (source Ω τ) S := by
  have hc : Continuous (source Ω τ) := by
    refine (continuous_const.mul (continuous_dist Ω)).div
      ((continuous_const.add (continuous_dist Ω)).pow 3) fun y => ?_
    have := dist_nonneg' Ω y
    exact (pow_pos (by linarith) 3).ne'
  exact (hc.continuousOn.integrableOn_compact (isCompact_closure_interior Ω)).mono_set
    (hS.trans subset_closure)

/-- The mass of the source in balls, uniformly in `τ`. -/
public theorem exists_mass (hd : 2 ≤ d) :
    ∃ C > 0, ∀ (x : Point d) (τ R : ℝ), 0 < τ → 0 < R →
      ∫ y in Ω.interior ∩ ball x R, source Ω τ y ≤ C * R ^ (d - 1) := by
  obtain ⟨C, hC, hstrip⟩ := exists_strip_ball Ω hd
  refine ⟨16 * C, by positivity, fun x τ R hτ hR => ?_⟩
  have hmeas := (Collar.isOpen_domain Ω).measurableSet
  set S : Set (Point d) := Ω.interior ∩ ball x R with hSdef
  have hS : MeasurableSet S := hmeas.inter measurableSet_ball
  have hSfin : volume S ≠ (⊤ : ℝ≥0∞) :=
    ne_top_of_le_ne_top (volume_interior_ne_top Ω) (measure_mono inter_subset_left)
  obtain ⟨x0, hx0⟩ := Ω.nonempty
  obtain ⟨R0, hR0⟩ := (isCompact_closure_interior Ω).exists_bound_of_continuousOn
    (continuous_dist Ω).continuousOn
  obtain ⟨N, hN⟩ := exists_dyadic R0 hτ
  set c : ℕ → ℝ := fun n => 8 / (4 ^ n * τ) with hc
  have hc0 : ∀ n, 0 ≤ c n := fun n => by positivity
  have h1 : IntegrableOn (fun _ : Point d => (1 : ℝ)) S :=
    integrableOn_const hSfin
  refine (integral_le_sum_indicator hS hSfin (fun y _ => source_nonneg Ω hτ y) h1 (N + 1) c
    (fun n => strip Ω (2 ^ n * τ)) (fun n => measurableSet_strip Ω _) fun y hy => ?_).trans ?_
  · have hyN : Ω.dist y < 2 ^ N * τ := by
      refine lt_of_le_of_lt ((le_abs_self _).trans ?_) hN
      exact hR0 y (subset_closure hy.1)
    have hex : ∃ n : ℕ, Ω.dist y < 2 ^ n * τ := ⟨N, hyN⟩
    classical
    set n := Nat.find hex with hn
    have hnN : n ∈ Finset.range (N + 1) :=
      Finset.mem_range_succ_iff.2 (Nat.find_min' hex hyN)
    have hmem : y ∈ strip Ω (2 ^ n * τ) := ⟨hy.1, Nat.find_spec hex⟩
    have hsum := Finset.single_le_sum
      (f := fun m => c m * (strip Ω (2 ^ m * τ)).indicator (fun _ => (1 : ℝ)) y)
      (fun m _ => mul_nonneg (hc0 m) (indicator_apply_nonneg fun _ => zero_le_one)) hnN
    refine le_trans ?_ hsum
    change source Ω τ y ≤ c n * (strip Ω (2 ^ n * τ)).indicator (fun _ => (1 : ℝ)) y
    rw [indicator_of_mem hmem, mul_one]
    have ht := dist_nonneg' Ω y
    have hup : Ω.dist y < 2 ^ n * τ := Nat.find_spec hex
    unfold source
    simp only [hc]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, pow_zero, one_mul] at hup
      rw [h0, pow_zero, one_mul]
      have h2 : τ * Ω.dist y * τ ≤ τ ^ 3 := by
        have := mul_le_mul_of_nonneg_left hup.le (mul_nonneg hτ.le hτ.le)
        nlinarith only [this]
      have h3 : τ ^ 3 ≤ (τ + Ω.dist y) ^ 3 := pow_le_pow_left₀ hτ.le (by linarith) 3
      have h4 : 0 ≤ (τ + Ω.dist y) ^ 3 := by positivity
      linarith
    · have hlow : 2 ^ n * τ / 2 ≤ Ω.dist y := by
        have := Nat.find_min hex (show n - 1 < Nat.find hex by omega)
        have e : (2 : ℝ) ^ n = 2 ^ (n - 1) * 2 := by
          rw [← pow_succ, Nat.sub_add_cancel h0]
        rw [e]
        linarith [not_lt.1 this]
      set P : ℝ := 2 ^ n with hP
      have hP0 : 0 < P := by positivity
      have h4P : (4 : ℝ) ^ n = P ^ 2 := by
        rw [hP, ← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [h4P]
      have h2 : (P * τ / 2) ^ 3 ≤ (τ + Ω.dist y) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
      have h3 : τ * Ω.dist y * (P ^ 2 * τ) ≤ τ * (P * τ) * (P ^ 2 * τ) := by
        gcongr
      nlinarith only [h2, h3]
  · have hterm : ∀ n : ℕ, c n * ∫ _ in S ∩ strip Ω (2 ^ n * τ), (1 : ℝ) ≤
        8 * C * R ^ (d - 1) * (1 / 2) ^ n := by
      intro n
      have hρ : 0 < (2 : ℝ) ^ n * τ := by positivity
      have h2 : volume.real (S ∩ strip Ω (2 ^ n * τ)) ≤ C * (2 ^ n * τ) * R ^ (d - 1) := by
        refine (measureReal_mono (fun y hy => ?_) ?_).trans (hstrip x R _ hR hρ)
        · exact ⟨hy.2, hy.1.2⟩
        · exact ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)
      rw [setIntegral_const, smul_eq_mul, mul_one]
      refine (mul_le_mul_of_nonneg_left h2 (hc0 n)).trans (le_of_eq ?_)
      have h4P : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by
        rw [← mul_pow]
        norm_num
      simp only [hc]
      rw [h4P, one_div, inv_pow]
      field_simp
    refine (Finset.sum_le_sum fun n _ => hterm n).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_half _) (by positivity)).trans (le_of_eq ?_)
    ring

end BoundaryLayers.ExpBulk
