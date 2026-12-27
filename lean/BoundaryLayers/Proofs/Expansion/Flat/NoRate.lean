/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Expansion
public import BoundaryLayers.Statements.Expansion.Domain
import BoundaryLayers.Proofs.Expansion.Flat.Wave
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-! No rate at a flat piece with a suitable irrational normal. Expansion paper, Proposition 1.4(ii),
Section 10. -/

open MeasureTheory Set Filter LiouvilleNumber
open scoped BigOperators ContDiff Topology Nat

namespace BoundaryLayers.Flat

/-! ### The slope and the integer vectors -/

/-- The slope `∑_{i ≥ 2} 10^(-i!)` of the normal. -/
private noncomputable def θ : ℝ := remainder 10 1

private noncomputable def N (i : ℕ) : ℝ := (10 : ℝ) ^ i !

private def M (i : ℕ) : ℕ := ∑ m ∈ Finset.Ico 2 (i + 1), 10 ^ (Nat.factorial i - Nat.factorial m)

private def kk (i : ℕ) : Fin 2 → ℤ := ![(10 ^ i ! : ℕ), (M i : ℤ)]

private theorem remainder_bounds (i : ℕ) :
    1 / (10 : ℝ) ^ (i + 1)! ≤ remainder 10 i ∧
      remainder 10 i ≤ 10 / 9 * (1 / (10 : ℝ) ^ (i + 1)!) := by
  have h10 : (1 : ℝ) < 10 := by norm_num
  constructor
  · have h := (remainder_summable h10 i).le_tsum 0 (fun _ _ => by positivity)
    rwa [zero_add] at h
  · have h := (remainder_lt' i h10).le
    norm_num only at h ⊢
    exact h

private theorem theta_pos : 0 < θ := remainder_pos (by norm_num) 1

private theorem theta_le : θ ≤ 1 / 50 := by
  have h := (remainder_bounds 1).2
  rw [θ]
  norm_num [Nat.factorial] at h ⊢
  linarith

private theorem theta_irrational : Irrational θ := by
  have h1 : Irrational (liouvilleNumber ((10 : ℕ) : ℝ)) :=
    (liouville_liouvilleNumber (by norm_num : 2 ≤ 10)).irrational
  have h2 : θ = liouvilleNumber ((10 : ℕ) : ℝ) - ((1 / 5 : ℚ) : ℝ) := by
    have h3 := partialSum_add_remainder (m := 10) (by norm_num) 1
    have h4 : partialSum 10 1 = 1 / 5 := by
      norm_num [partialSum, Finset.sum_range_succ]
    rw [h4] at h3
    push_cast
    rw [θ]
    linarith
  rw [h2]
  exact h1.sub_ratCast _

private theorem M_eq {i : ℕ} (hi : 1 ≤ i) : (M i : ℝ) = N i * (θ - remainder 10 i) := by
  have h10 : (1 : ℝ) < 10 := by norm_num
  have h1 := partialSum_add_remainder h10 1
  have h2 := partialSum_add_remainder h10 i
  have h3 : θ - remainder 10 i = ∑ m ∈ Finset.Ico 2 (i + 1), 1 / (10 : ℝ) ^ m ! := by
    rw [Finset.sum_Ico_eq_sub _ (by omega : 2 ≤ i + 1)]
    unfold partialSum at h1 h2
    rw [θ, show (2 : ℕ) = 1 + 1 from rfl]
    linarith
  rw [h3, M, Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ! ≤ i ! := Nat.factorial_le (by rw [Finset.mem_Ico] at hm; omega)
  rw [N, Nat.cast_pow, Nat.cast_ofNat, mul_one_div, eq_div_iff (by positivity), ← pow_add,
    Nat.sub_add_cancel hm']

/-! ### The normal -/

private noncomputable def cθ : ℝ := (‖(vec ![1, θ] : Point 2)‖)⁻¹

private noncomputable def ν : Point 2 := cθ • vec ![1, θ]

private theorem norm_sq_dir : ‖(vec ![1, θ] : Point 2)‖ ^ 2 = 1 + θ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_two]
  change (1 : ℝ) * 1 + θ * θ = _
  ring

private theorem cθ_bounds : 1 / 2 ≤ cθ ∧ cθ ≤ 1 := by
  have h := norm_sq_dir
  have h0 := theta_pos
  have h1 := theta_le
  have hn := norm_nonneg (vec ![1, θ] : Point 2)
  have h2 : 1 ≤ ‖(vec ![1, θ] : Point 2)‖ := by nlinarith
  have h3 : ‖(vec ![1, θ] : Point 2)‖ ≤ 2 := by nlinarith
  unfold cθ
  exact ⟨by rw [one_div]; exact inv_anti₀ (by linarith) h3, inv_le_one_of_one_le₀ h2⟩

private theorem norm_ν : ‖ν‖ = 1 := by
  have h : (vec ![1, θ] : Point 2) ≠ 0 := by
    intro h
    have h1 := congrArg (fun v : Point 2 => v 0) h
    exact one_ne_zero (α := ℝ) h1
  exact norm_smul_inv_norm (𝕜 := ℝ) h

private theorem ν_zero : ν 0 = cθ := by
  change cθ * 1 = cθ
  rw [mul_one]

private theorem ν_one : ν 1 = cθ * θ := rfl

private theorem irrational_normal (k : Fin 2 → ℤ) (hk : k ≠ 0) : project ν (lattice k) ≠ 0 := by
  intro h
  rw [project, sub_eq_zero] at h
  set c := inner ℝ ν (lattice k)
  have h0 : (k 0 : ℝ) = c * cθ := by
    have := congrArg (fun v : Point 2 => v 0) h
    rw [← ν_zero]
    exact this
  have h1 : (k 1 : ℝ) = c * (cθ * θ) := by
    have := congrArg (fun v : Point 2 => v 1) h
    rw [← ν_one]
    exact this
  have h2 : (k 1 : ℝ) = θ * k 0 := by rw [h1, h0]; ring
  by_cases h3 : k 0 = 0
  · rw [h3, Int.cast_zero, mul_zero, Int.cast_eq_zero] at h2
    exact hk (funext fun i => by fin_cases i <;> assumption)
  · exact (theta_irrational.mul_intCast h3).ne_int (k 1) h2.symm

private noncomputable def μ (i : ℕ) : ℝ := cθ * (N i * remainder 10 i)

private theorem inner_kk_perp {i : ℕ} (hi : 1 ≤ i) :
    inner ℝ (lattice (kk i)) (perp ν) = -μ i := by
  rw [inner_two, perp_zero, perp_one, ν_zero, ν_one]
  change (((10 ^ i ! : ℕ) : ℤ) : ℝ) * -(cθ * θ) + ((M i : ℤ) : ℝ) * cθ = _
  rw [Int.cast_natCast, Int.cast_natCast, M_eq hi, μ, N, Nat.cast_pow, Nat.cast_ofNat]
  ring

private theorem N_mul_pow (i : ℕ) : N i * (1 / (10 : ℝ) ^ (i + 1)!) = (N i ^ i)⁻¹ := by
  have h : (i + 1)! = i ! * i + i ! := by rw [Nat.factorial_succ]; ring
  rw [N, h, pow_add, ← pow_mul]
  field_simp

private theorem μ_bounds (i : ℕ) : (N i ^ i)⁻¹ / 2 ≤ μ i ∧ μ i ≤ 2 * (N i ^ i)⁻¹ := by
  have h := remainder_bounds i
  have hc := cθ_bounds
  have hN : 0 < N i := by unfold N; positivity
  have h1 : (N i ^ i)⁻¹ ≤ N i * remainder 10 i := by
    rw [← N_mul_pow]
    exact mul_le_mul_of_nonneg_left h.1 hN.le
  have h2 : N i * remainder 10 i ≤ 10 / 9 * (N i ^ i)⁻¹ := by
    rw [← N_mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.2 hN.le
  have h3 : 0 ≤ (N i ^ i)⁻¹ := by positivity
  have h4 : 0 ≤ N i * remainder 10 i := h3.trans h1
  unfold μ
  constructor
  · have := mul_le_mul_of_nonneg_right hc.1 h4
    linarith
  · have := mul_le_of_le_one_left h4 hc.2
    linarith

private theorem norm_lattice_kk {i : ℕ} (hi : 1 ≤ i) : ‖lattice (kk i)‖ ≤ 2 * N i := by
  have hN : 0 < N i := by unfold N; positivity
  have hM : (M i : ℝ) ≤ N i := by
    rw [M_eq hi]
    refine mul_le_of_le_one_right hN.le ?_
    have := theta_le
    have := remainder_pos (m := 10) (by norm_num) i
    linarith
  have hM0 : (0 : ℝ) ≤ M i := Nat.cast_nonneg _
  have h : ‖lattice (kk i)‖ ^ 2 = N i ^ 2 + (M i : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_two]
    change (((10 ^ i ! : ℕ) : ℤ) : ℝ) * (((10 ^ i ! : ℕ) : ℤ) : ℝ) +
      ((M i : ℤ) : ℝ) * ((M i : ℤ) : ℝ) = _
    rw [Int.cast_natCast, Int.cast_natCast, N, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have h2 := pow_le_pow_left₀ hM0 hM 2
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by nlinarith)

/-! ### The amplitudes -/

/-- The exponent of the amplitude of the mode with index `i`. -/
private def E (i : ℕ) : ℕ := i ! * Nat.sqrt i

private noncomputable def a (n : ℕ) : ℝ := ((10 : ℝ) ^ E (n + 2))⁻¹

private theorem a_pos (n : ℕ) : 0 < a n := by unfold a; positivity

private theorem E_step {i : ℕ} (hi : 1 ≤ i) : E i + i ≤ E (i + 1) := by
  have h1 : 1 ≤ Nat.sqrt i := Nat.le_sqrt.2 (by omega)
  have h2 : Nat.sqrt i ≤ Nat.sqrt (i + 1) := Nat.sqrt_le_sqrt (by omega)
  have h3 : i ≤ i ! * i * Nat.sqrt i := by
    have : 1 * i * 1 ≤ i ! * i * Nat.sqrt i := by
      gcongr
      exact Nat.factorial_pos i
    simpa using this
  have h4 : (i + 1)! * Nat.sqrt i ≤ (i + 1)! * Nat.sqrt (i + 1) := Nat.mul_le_mul_left _ h2
  have h5 : (i + 1)! * Nat.sqrt i = i ! * i * Nat.sqrt i + i ! * Nat.sqrt i := by
    rw [Nat.factorial_succ]
    ring
  unfold E
  omega

private theorem E_add (m k : ℕ) (hk : 1 ≤ k) : E k + m ≤ E (m + k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := E_step (i := m + k) (by omega)
    rw [Nat.add_right_comm]
    omega

private theorem a_add_le (n m : ℕ) : a (n + m) ≤ a m * (1 / 10) ^ n := by
  have h := E_add n (m + 2) (by omega)
  rw [show n + (m + 2) = n + m + 2 by ring] at h
  have h1 : a m * (1 / 10) ^ n = ((10 : ℝ) ^ (E (m + 2) + n))⁻¹ := by
    rw [a, pow_add, mul_inv, one_div, inv_pow]
  rw [h1, a]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h)

private theorem a_le (n : ℕ) : a n ≤ (1 / 10) ^ n := by
  have h0 : a 0 ≤ 1 := by
    unfold a
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have h := a_add_le n 0
  rw [add_zero] at h
  exact h.trans (mul_le_of_le_one_left (by positivity) h0)

private theorem summable_geo : Summable fun n : ℕ => (1 / 10 : ℝ) ^ n :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem summable_a : Summable a :=
  summable_geo.of_nonneg_of_le (fun n => (a_pos n).le) a_le

private theorem tail_le (m : ℕ) : ∑' n, a (n + m) ≤ 2 * a m := by
  have h1 : Summable fun n => a m * (1 / 10) ^ n := summable_geo.mul_left _
  refine (((summable_nat_add_iff m).2 summable_a).tsum_le_tsum (fun n => a_add_le n m) h1).trans ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  have := a_pos m
  linarith

/-! ### The datum -/

private noncomputable def mode (n : ℕ) (y : Point 2) : ℝ :=
  a n * Real.cos (2 * Real.pi * inner ℝ (lattice (kk (n + 2))) y)

private noncomputable def G (y : Point 2) : ℝ := ∑' n, mode n y

private theorem norm_mode_le (n : ℕ) (y : Point 2) : ‖mode n y‖ ≤ a n := by
  rw [mode, Real.norm_eq_abs, abs_mul, abs_of_pos (a_pos n)]
  exact mul_le_of_le_one_right (a_pos n).le (Real.abs_cos_le_one _)

private theorem summable_mode (y : Point 2) : Summable fun n => mode n y :=
  summable_a.of_norm_bounded (fun n => norm_mode_le n y)

private theorem G_contDiff : ContDiff ℝ ∞ G := by
  refine contDiff_tsum (v := fun r n => a n * (4 * Real.pi * N (n + 2)) ^ r) (fun n => ?_)
    (fun r _ => ?_) (fun r n y _ => ?_)
  · exact contDiff_const.mul
      (ContDiff.cos (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)))
  · refine Summable.of_norm_bounded_eventually_nat
      (g := fun n => (4 * Real.pi) ^ r * (1 / 10) ^ n) (summable_geo.mul_left _) ?_
    filter_upwards [eventually_ge_atTop ((r + 1) * (r + 1))] with n hn
    have hN : 0 ≤ N (n + 2) := by unfold N; positivity
    have h0 : 0 ≤ a n * (4 * Real.pi * N (n + 2)) ^ r := by
      have := (a_pos n).le
      positivity
    rw [Real.norm_of_nonneg h0, mul_pow, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hs : r + 1 ≤ Nat.sqrt (n + 2) := Nat.le_sqrt.2 (by omega)
    have hE : (n + 2)! * r + n ≤ E (n + 2) := by
      have h1 : (n + 2)! * (r + 1) ≤ E (n + 2) := Nat.mul_le_mul_left _ hs
      have h2 : n ≤ (n + 2)! := le_trans (by omega) (Nat.self_le_factorial _)
      rw [Nat.mul_add, mul_one] at h1
      omega
    rw [a, N, ← pow_mul, one_div, inv_pow, inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv,
      le_div_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hE
  · set L : Point 2 →L[ℝ] ℝ := (2 * Real.pi) • innerSL ℝ (lattice (kk (n + 2))) with hL
    have h1 : mode n = a n • (Real.cos ∘ L) := by
      funext z
      simp [mode, hL, smul_eq_mul]
    have hc : ContDiff ℝ ∞ (Real.cos ∘ L) := Real.contDiff_cos.comp L.contDiff
    have hr : (r : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
    have hLn : ‖L‖ ≤ 4 * Real.pi * N (n + 2) := by
      rw [hL, norm_smul, innerSL_apply_norm, Real.norm_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_left (norm_lattice_kk (i := n + 2) (by omega))
        (by positivity : 0 ≤ 2 * Real.pi)
      linarith
    have h2 : ‖iteratedFDeriv ℝ r (Real.cos ∘ L) y‖ ≤ (4 * Real.pi * N (n + 2)) ^ r := by
      rw [L.iteratedFDeriv_comp_right (Real.contDiff_cos (n := ∞)) y hr]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (by positivity) (Real.abs_iteratedDeriv_cos_le_one _ _)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hLn r)
    rw [h1, iteratedFDeriv_const_smul_apply (hc.contDiffAt.of_le hr), norm_smul,
      Real.norm_of_nonneg (a_pos n).le]
    exact mul_le_mul_of_nonneg_left h2 (a_pos n).le

private noncomputable def g : TwoScale 2 1 := fun z => (bump ν 2 z.1 * G z.2) • basis 0

private theorem smooth_g : SmoothDatum g := by
  refine ⟨?_, fun x y z => ?_⟩
  · exact (((bump ν 2).contDiff.comp contDiff_fst).mul (G_contDiff.comp contDiff_snd)).smul
      contDiff_const
  · have h : G (y + lattice z) = G y := by
      refine tsum_congr fun n => ?_
      have h1 : inner ℝ (lattice (kk (n + 2))) (lattice z) =
          ((kk (n + 2) 0 * z 0 + kk (n + 2) 1 * z 1 : ℤ) : ℝ) := by
        rw [inner_two]
        push_cast
        rfl
      rw [mode, mode, inner_add_right, h1, mul_add, mul_comm (2 * Real.pi)
        (((kk (n + 2) 0 * z 0 + kk (n + 2) 1 * z 1 : ℤ) : ℝ)), Real.cos_add_int_mul_two_pi]
    simp only [g, h]

/-! ### The solution at the point `x₀` -/

/-- The frequency of the mode with index `n + 2` along the flat piece. -/
private noncomputable def freq (n : ℕ) (ε : ℝ) : ℝ := 2 * Real.pi * μ (n + 2) / ε

private theorem trace_eq {ε : ℝ} {p : Point 2} (hp : p ∈ (dom ν norm_ν 2).boundary) :
    bump ν 2 p * G (ε⁻¹ • p) =
      bump ν 2 p * ∑' n, a n * Real.cos (freq n ε * inner ℝ p (perp ν)) := by
  by_cases h : bump ν 2 p = 0
  · rw [h, zero_mul, zero_mul]
  have h0 : inner ℝ p ν = (0 : ℝ) := by linarith [(bump_support hp h).1]
  congr 1
  refine tsum_congr fun n => ?_
  have h1 : inner ℝ (lattice (kk (n + 2))) p =
      -μ (n + 2) * inner ℝ p (perp ν) := by
    have h2 : ∀ x y : Point 2, inner ℝ x y =
        inner ℝ x ν * inner ℝ y ν + inner ℝ x (perp ν) * inner ℝ y (perp ν) := by
      intro x y
      simp only [inner_two, perp_zero, perp_one]
      linear_combination (-(x 0 * y 0 + x 1 * y 1)) * sq_of_unit norm_ν
    rw [h2, h0, mul_zero, zero_add, inner_kk_perp (by omega)]
  rw [mode, inner_smul_right, h1, ← Real.cos_neg (freq n ε * inner ℝ p (perp ν)), freq]
  congr 2
  ring

private theorem representation {ψ : ℝ → ℝ} {W : ℝ → Point 2 → ℝ}
    (hW : ∀ κ, Harm (dom ν norm_ν 2) (W κ) ∧ ∀ p ∈ (dom ν norm_ν 2).boundary,
      W κ p = bump ν 2 p * Real.cos (κ * inner ℝ p (perp ν)))
    (hψ : ∀ κ, ψ κ = W κ (x₀ ν 2)) {ε : ℝ} {s : Point 2 → ℝ} (hs : Harm (dom ν norm_ν 2) s)
    (hb : ∀ p ∈ (dom ν norm_ν 2).boundary, s p = bump ν 2 p * G (ε⁻¹ • p))
    (m : ℕ) :
    |s (x₀ ν 2) - ∑ n ∈ Finset.range m, a n * ψ (freq n ε)| ≤ ∑' n, a (n + m) := by
  have hsum' : ∑ n ∈ Finset.range m, a n * ψ (freq n ε) =
      ∑ n ∈ Finset.range m, a n * W (freq n ε) (x₀ ν 2) :=
    Finset.sum_congr rfl fun n _ => by rw [hψ]
  rw [hsum']
  have h := hs.sub (Harm.sum (s := fun n y => a n * W (freq n ε) y)
    (fun n => (hW _).1.const_mul _) m)
  refine abs_le_of_harm h (fun p hp => ?_) _ (subset_closure (x₀_mem norm_ν 2))
  set f : ℕ → ℝ := fun n => a n * Real.cos (freq n ε * inner ℝ p (perp ν)) with hf
  have hfn : ∀ n, ‖f n‖ ≤ a n := fun n => by
    rw [hf, Real.norm_eq_abs, abs_mul, abs_of_pos (a_pos n)]
    exact mul_le_of_le_one_right (a_pos n).le (Real.abs_cos_le_one _)
  have hfs : Summable f := summable_a.of_norm_bounded hfn
  have h1 : ∑ n ∈ Finset.range m, a n * W (freq n ε) p =
      bump ν 2 p * ∑ n ∈ Finset.range m, f n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [(hW _).2 p hp, hf]; ring
  rw [hb p hp, trace_eq hp, h1, ← hfs.sum_add_tsum_nat_add m, ← mul_sub, add_sub_cancel_left,
    abs_mul, abs_of_nonneg (bump ν 2).nonneg]
  refine (mul_le_of_le_one_left (abs_nonneg _) (bump ν 2).le_one).trans ?_
  have h2 : Summable fun n => a (n + m) := (summable_nat_add_iff m).2 summable_a
  exact tsum_of_norm_bounded (f := fun n => f (n + m)) h2.hasSum fun n => hfn (n + m)

/-! ### The sequence of scales -/

private def hf (J : ℕ) : ℕ := (J + 2)! / 2

private theorem two_hf (J : ℕ) : 2 * hf J = (J + 2)! :=
  Nat.mul_div_cancel' (Nat.dvd_factorial two_pos (by omega))

private noncomputable def eJ (J : ℕ) : ℝ := ((10 : ℝ) ^ (hf J * (J + 2)))⁻¹

private theorem one_le_hf (J : ℕ) : 1 ≤ hf J := by
  have h := two_hf J
  have := Nat.factorial_pos (J + 2)
  omega

private theorem J_le (J : ℕ) : J ≤ hf J * (J + 2) := by
  have := Nat.mul_le_mul_right (J + 2) (one_le_hf J)
  omega

private theorem eJ_pos (J : ℕ) : 0 < eJ J := by unfold eJ; positivity

private theorem inv_pow_le_geo {m n : ℕ} (h : n ≤ m) : ((10 : ℝ) ^ m)⁻¹ ≤ (1 / 10) ^ n := by
  rw [one_div, inv_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h)

private theorem eJ_tendsto : Tendsto eJ atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall eJ_pos⟩
  exact squeeze_zero (fun J => (eJ_pos J).le) (fun J => inv_pow_le_geo (J_le J))
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

private theorem freq_top (J : ℕ) : freq J (eJ J) ≤ 4 * Real.pi * (1 / 10) ^ J := by
  have h1 := (μ_bounds (J + 2)).2
  have h2 : (N (J + 2) ^ (J + 2))⁻¹ / eJ J = ((10 : ℝ) ^ (hf J * (J + 2)))⁻¹ := by
    have h3 : (J + 2)! * (J + 2) = hf J * (J + 2) + hf J * (J + 2) := by
      rw [← two_hf]
      ring
    rw [N, eJ, ← pow_mul, h3, pow_add]
    field_simp
  have h4 := mul_le_mul_of_nonneg_left (inv_pow_le_geo (J_le J)) (by positivity : 0 ≤ 4 * Real.pi)
  rw [freq]
  refine le_trans ?_ h4
  rw [← h2, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (by nlinarith [Real.pi_pos]) (eJ_pos J).le

private theorem freq_low {n J : ℕ} (h : n < J) :
    1 ≤ freq n (eJ J) ∧ (freq n (eJ J))⁻¹ ≤ eJ J * N (J + 2) := by
  have hμ := (μ_bounds (n + 2)).1
  have hN : 0 < N (n + 2) ^ (n + 2) := by unfold N; positivity
  have he := eJ_pos J
  have h1 : N (n + 2) ^ (n + 2) ≤ N (J + 2) := by
    rw [N, N, ← pow_mul]
    refine pow_le_pow_right₀ (by norm_num) ?_
    calc (n + 2)! * (n + 2) ≤ (n + 2)! * (n + 3) := Nat.mul_le_mul_left _ (by omega)
      _ = (n + 3)! := by rw [mul_comm, ← Nat.factorial_succ]
      _ ≤ (J + 2)! := Nat.factorial_le (by omega)
  have h2 : eJ J * N (J + 2) ≤ 1 := by
    rw [eJ, inv_mul_le_one₀ (by positivity), N, ← two_hf]
    refine pow_le_pow_right₀ (by norm_num) ?_
    rw [mul_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  have h3 : (N (n + 2) ^ (n + 2))⁻¹ ≤ freq n (eJ J) * eJ J := by
    rw [freq, div_mul_cancel₀ _ he.ne']
    have h4 : 2 ≤ Real.pi := Real.two_le_pi
    have h5 : 0 ≤ μ (n + 2) := le_trans (by positivity) hμ
    nlinarith
  have h6 : (eJ J * N (J + 2))⁻¹ ≤ freq n (eJ J) := by
    rw [mul_inv, inv_mul_le_iff₀ he, mul_comm (eJ J)]
    exact (inv_anti₀ hN h1).trans h3
  have h7 : 0 < eJ J * N (J + 2) := mul_pos he (hN.trans_le h1)
  refine ⟨le_trans ?_ h6, ?_⟩
  · exact (one_le_inv₀ h7).2 h2
  · have := inv_anti₀ (inv_pos.2 h7) h6
    rwa [inv_inv] at this

private theorem low_ratio {J : ℕ} (hJ : 100 ≤ J) : eJ J * N (J + 2) ≤ a J * (1 / 10) ^ J := by
  set s := Nat.sqrt (J + 2) with hs
  have h1 : 10 ≤ s := Nat.le_sqrt.2 (by omega)
  have h2 : s * s ≤ J + 2 := Nat.sqrt_le _
  have h3 : 10 * s ≤ J + 2 := (Nat.mul_le_mul_right s h1).trans h2
  have h4 : E (J + 2) + J + hf J * 2 ≤ hf J * (J + 2) := by
    have h5 : E (J + 2) = hf J * (2 * s) := by
      rw [E, ← two_hf, ← hs]
      ring
    have h6 : J ≤ hf J := by
      have h : (J + 2) * 2 ≤ (J + 2)! := by
        rw [Nat.factorial_succ (J + 1)]
        exact Nat.mul_le_mul_left _ (Nat.self_le_factorial (J + 1) |>.trans' (by omega))
      have := two_hf J
      omega
    have h7 : hf J * (2 * s + 1 + 2) ≤ hf J * (J + 2) := Nat.mul_le_mul_left _ (by omega)
    rw [h5]
    linarith
  have h8 : a J * (1 / 10) ^ J = ((10 : ℝ) ^ (E (J + 2) + J))⁻¹ := by
    rw [a, pow_add, mul_inv, one_div, inv_pow]
  rw [h8, eJ, N, ← two_hf, inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), ← pow_add, mul_comm 2]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem high_ratio (J : ℕ) : a (J + 1) ≤ a J * (1 / 10) ^ J := by
  have h := E_step (i := J + 2) (by omega)
  have h1 : a J * (1 / 10) ^ J = ((10 : ℝ) ^ (E (J + 2) + J))⁻¹ := by
    rw [a, pow_add, mul_inv, one_div, inv_pow]
  rw [h1, a]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num)
    (show E (J + 2) + J ≤ E (J + 2 + 1) by omega))

private theorem growth {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun J => eJ J ^ (-γ) * a J) atTop atTop := by
  have h10 : Tendsto (fun J : ℕ => (10 : ℝ) ^ (γ / 2 * J)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 10 (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  refine tendsto_atTop_mono' atTop ?_ h10
  obtain ⟨K, hK⟩ := exists_nat_ge (4 / γ)
  filter_upwards [eventually_ge_atTop (K * K)] with J hJ
  set s := Nat.sqrt (J + 2) with hs
  have h1 : K ≤ s := Nat.le_sqrt.2 (by omega)
  have h2 : s * s ≤ J + 2 := Nat.sqrt_le _
  have h3 : 4 ≤ γ * s := by
    rw [div_le_iff₀ hγ] at hK
    have : (K : ℝ) ≤ s := by exact_mod_cast h1
    nlinarith
  have h4 : 4 * (s : ℝ) ≤ γ * (J + 2) := by
    have h5 : (s : ℝ) * s ≤ J + 2 := by exact_mod_cast h2
    have h6 := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) s)
    have h7 := mul_le_mul_of_nonneg_left h5 hγ.le
    nlinarith
  have h8 : eJ J ^ (-γ) * a J = (10 : ℝ) ^ ((hf J : ℝ) * (γ * (J + 2) - 2 * s)) := by
    have h9 : E (J + 2) = hf J * (2 * s) := by
      rw [E, ← two_hf, ← hs]
      ring
    rw [eJ, a, h9, Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv,
      ← Real.rpow_natCast 10 (hf J * (J + 2)), ← Real.rpow_natCast 10 (hf J * (2 * s)),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num),
      ← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  rw [h8]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have h10 : (1 : ℝ) ≤ hf J := by exact_mod_cast one_le_hf J
  have h11 : γ / 2 * J ≤ γ * (J + 2) - 2 * s := by linarith
  refine h11.trans (le_mul_of_one_le_left (le_trans ?_ h11) h10)
  positivity

end BoundaryLayers.Flat

namespace BoundaryLayers

open Flat

public theorem Expansion.FlatNoRate.of_inputs (hsolve : Expansion.DomainSolve.Stmt) :
    Expansion.FlatNoRate.Stmt := by
  refine ⟨dom ν norm_ν 2, ν, g, x₀ ν 2, flatPiece_dom norm_ν 2, irrational_normal, smooth_g,
    x₀_mem norm_ν 2, fun u hu => ?_⟩
  choose W hW using fun κ => wave_exists hsolve norm_ν 2 κ
  set ψ : ℝ → ℝ := fun κ => W κ (x₀ ν 2) with hψ
  have hx0 : x₀ ν 2 ∈ closure (dom ν norm_ν 2).interior := subset_closure (x₀_mem norm_ν 2)
  have hW0 : ∀ p ∈ (dom ν norm_ν 2).boundary, W 0 p = bump ν 2 p := fun p hp => by
    rw [(hW 0).2 p hp, zero_mul, Real.cos_zero, mul_one]
  have hψ1 : ∀ κ, |ψ κ| ≤ 1 := fun κ => wave_bound (hW κ).1 (hW κ).2 _ hx0
  have hψ0 : 0 < ψ 0 := by
    have h := barrier norm_ν 2 (hW 0).1 hW0
    exact h.1.trans_le h.2
  have hψc : ∀ κ, |ψ κ - ψ 0| ≤ |κ| := fun κ =>
    wave_close (hW κ).1 (hW κ).2 (hW 0).1 hW0 _ hx0
  obtain ⟨C, hC, hdec⟩ := wave_decay norm_ν
  have hψd : ∀ κ ≥ 1, |ψ κ| ≤ C / κ := fun κ hκ => hdec κ hκ _ (hW κ).1 (hW κ).2
  have hterm : ∀ (ε : ℝ) n, ‖a n * ψ (freq n ε)‖ ≤ a n := fun ε n => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (a_pos n)]
    exact mul_le_of_le_one_right (a_pos n).le (hψ1 _)
  have hsum : ∀ ε, Summable fun n => a n * ψ (freq n ε) := fun ε =>
    summable_a.of_norm_bounded (hterm ε)
  set s : ℝ → Point 2 → ℝ := fun ε y => u ε y 0 with hs
  have hrep : ∀ ε > 0, ∀ m, |s ε (x₀ ν 2) - ∑ n ∈ Finset.range m, a n * ψ (freq n ε)| ≤
      ∑' n, a (n + m) := by
    intro ε hε m
    refine representation (W := W) hW (fun _ => rfl)
      (harm_of_field (hu ε hε).smooth (hu ε hε).equation) (fun p hp => ?_) m
    change u ε p 0 = _
    rw [(hu ε hε).trace p hp]
    simp [g, basis]
  have hval : ∀ ε > 0, s ε (x₀ ν 2) = ∑' n, a n * ψ (freq n ε) := by
    intro ε hε
    have h1 : Tendsto (fun m => s ε (x₀ ν 2) - ∑ n ∈ Finset.range m, a n * ψ (freq n ε)) atTop
        (𝓝 0) :=
      squeeze_zero_norm (fun m => hrep ε hε m) (tendsto_sum_nat_add a)
    have h2 := (hsum ε).hasSum.tendsto_sum_nat.const_sub (s ε (x₀ ν 2))
    exact sub_eq_zero.1 (tendsto_nhds_unique h2 h1)
  have hnorm : ∀ ε, ‖u ε (x₀ ν 2)‖ = |s ε (x₀ ν 2)| := by
    intro ε
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  refine ⟨?_, fun γ hγ K => ?_⟩
  · refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have hlim : Tendsto (fun ε => ∑' n, a n * ψ (freq n ε)) (𝓝[>] 0) (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence summable_a (fun n => ?_)
        (Eventually.of_forall fun ε n => hterm ε n)
      have hμ : 0 < 2 * Real.pi * μ (n + 2) := by
        have h1 := (μ_bounds (n + 2)).1
        have h2 : 0 < (N (n + 2) ^ (n + 2))⁻¹ / 2 := by unfold N; positivity
        exact mul_pos (by positivity) (h2.trans_le h1)
      have hf : Tendsto (freq n) (𝓝[>] 0) atTop := by
        unfold freq
        simp only [div_eq_mul_inv]
        exact tendsto_inv_nhdsGT_zero.const_mul_atTop hμ
      have h0 : Tendsto (fun ε => ψ (freq n ε)) (𝓝[>] 0) (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hf (a := C))
        filter_upwards [hf.eventually_ge_atTop 1] with ε hε
        exact hψd _ hε
      simpa using h0.const_mul (a n)
    rw [tsum_zero] at hlim
    have h := hlim.abs
    rw [abs_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [hnorm, hval ε hε]
  · have hA : 0 ≤ ∑' n, a n := tsum_nonneg fun n => (a_pos n).le
    have hfreq : Tendsto (fun J => freq J (eJ J)) atTop (𝓝 0) := by
      refine squeeze_zero (fun J => ?_) freq_top ?_
      · have h1 := (μ_bounds (J + 2)).1
        have h2 : 0 ≤ μ (J + 2) := le_trans (by unfold N; positivity) h1
        have := eJ_pos J
        unfold freq
        positivity
      · have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 10 : ℝ)) (by norm_num)
          (by norm_num)).const_mul (4 * Real.pi)
        rwa [mul_zero] at h
    have hmain : Tendsto (fun J => ψ (freq J (eJ J))) atTop (𝓝 (ψ 0)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero (fun _ => norm_nonneg _) (fun J => hψc _) ?_)
      simpa using hfreq.abs
    have herr : ∀ J ≥ 100, |s (eJ J) (x₀ ν 2) - a J * ψ (freq J (eJ J))| ≤
        (C * (∑' n, a n) + 2) * (1 / 10) ^ J * a J := by
      intro J hJ
      have h1 := hrep (eJ J) (eJ_pos J) (J + 1)
      rw [Finset.sum_range_succ] at h1
      have h2 : |∑ n ∈ Finset.range J, a n * ψ (freq n (eJ J))| ≤
          C * (∑' n, a n) * (1 / 10) ^ J * a J := by
        have h3 : ∀ n ∈ Finset.range J, |a n * ψ (freq n (eJ J))| ≤
            a n * (C * (a J * (1 / 10) ^ J)) := by
          intro n hn
          obtain ⟨h4, h5⟩ := freq_low (Finset.mem_range.1 hn)
          rw [abs_mul, abs_of_pos (a_pos n)]
          refine mul_le_mul_of_nonneg_left ((hψd _ h4).trans ?_) (a_pos n).le
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (h5.trans (low_ratio hJ)) hC.le
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h3).trans ?_)
        rw [← Finset.sum_mul]
        have h6 : ∑ n ∈ Finset.range J, a n ≤ ∑' n, a n :=
          summable_a.sum_le_tsum _ fun n _ => (a_pos n).le
        have := (a_pos J).le
        refine (mul_le_mul_of_nonneg_right h6 (by positivity)).trans_eq ?_
        ring
      have h7 : ∑' n, a (n + (J + 1)) ≤ 2 * (1 / 10) ^ J * a J := by
        refine (tail_le (J + 1)).trans ?_
        rw [mul_assoc, mul_comm ((1 / 10 : ℝ) ^ J)]
        exact mul_le_mul_of_nonneg_left (high_ratio J) zero_le_two
      have h8 := abs_le.1 (h1.trans h7)
      have h9 := abs_le.1 h2
      rw [abs_le]
      constructor <;> linarith [h8.1, h8.2, h9.1, h9.2]
    have hlow : ∀ᶠ J in atTop, ψ 0 / 2 * a J ≤ s (eJ J) (x₀ ν 2) := by
      have h1 : Tendsto (fun J : ℕ => (C * (∑' n, a n) + 2) * (1 / 10 : ℝ) ^ J) atTop (𝓝 0) := by
        have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 10 : ℝ)) (by norm_num)
          (by norm_num)).const_mul (C * (∑' n, a n) + 2)
        rwa [mul_zero] at h
      filter_upwards [eventually_ge_atTop 100,
        h1.eventually_le_const (show 0 < ψ 0 / 4 by positivity),
        hmain.eventually_const_le (show 3 * ψ 0 / 4 < ψ 0 by linarith)] with J hJ h2 h3
      have h4 := (abs_le.1 (herr J hJ)).1
      have h5 := mul_le_mul_of_nonneg_right h2 (a_pos J).le
      have h6 := mul_le_mul_of_nonneg_left h3 (a_pos J).le
      linarith
    refine eJ_tendsto.frequently (Eventually.frequently ?_)
    filter_upwards [hlow, (growth hγ).eventually_ge_atTop (K / (ψ 0 / 2))] with J h1 h2
    rw [div_le_iff₀ (by positivity)] at h2
    have h3 : 0 ≤ eJ J ^ (-γ) := Real.rpow_nonneg (eJ_pos J).le _
    refine h2.trans ?_
    rw [hnorm]
    have h4 := mul_le_mul_of_nonneg_left (h1.trans (le_abs_self _)) h3
    linarith

end BoundaryLayers
