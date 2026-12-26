/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Dio.Moments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Size estimates for the mass tail in PROOF §6.4.
See AKMP L1842–1875, L1941–1948 and SZ16 L2914–2922, L3133–3139.
The contribution below the tail split is included in the integral from zero. -/

open MeasureTheory Set intervalIntegral
open scoped BigOperators ENNReal Interval

namespace BoundaryLayers

variable {d : ℕ}

private theorem integral_size_power {q u : ℝ} (hq : 0 < q) :
    (∫ s in (0 : ℝ)..u, s ^ (q - 1)) = u ^ q / q := by
  rw [integral_rpow (Or.inl (by linarith : -1 < q - 1))]
  rw [sub_add_cancel, Real.zero_rpow hq.ne', sub_zero]

private theorem size_moment_integral
    (S : Finset (Point d)) (a : Point d → ℝ)
    {A h q U : ℝ} (hq : 0 < q) (hh : 0 < h) (hhU : h ≤ U) (hA : 0 < A)
    (ha : ∀ x ∈ S, 0 < a x) (haU : ∀ x ∈ S, a x ≤ U)
    (htail : DioSizeTail S a h A) :
    (∑ x ∈ S, a x ^ ((d - 1 : ℕ) + q : ℝ)) ≤
      A * h ^ q + q * (A * h ^ (d - 1)) *
        (∫ s in h..U, s ^ (q - (d - 1 : ℕ) - 1 : ℝ)) := by
  classical
  let f (x : Point d) : ℝ → ℝ := (Iic (a x)).indicator
    (fun s => a x ^ (d - 1) * s ^ (q - 1))
  let F (s : ℝ) := ∑ x ∈ S, f x s
  have h_int {u v : ℝ} (x : Point d) : IntervalIntegrable (f x) volume u v := by
    apply intervalIntegrable_iff.mpr
    exact ((intervalIntegrable_rpow' (by linarith : -1 < q - 1)).const_mul
      (a x ^ (d - 1))).def'.indicator measurableSet_Iic
  have hF {u v : ℝ} : IntervalIntegrable F volume u v := by
    have hEq : F = ∑ x ∈ S, f x := by
      funext s
      exact (Finset.sum_apply s S f).symm
    rw [hEq]
    exact IntervalIntegrable.sum S (fun x _ => h_int x)
  have hrepr : (∑ x ∈ S, a x ^ ((d - 1 : ℕ) + q : ℝ)) =
      q * ∫ s in (0 : ℝ)..U, F s := by
    rw [show (∫ s in (0 : ℝ)..U, F s) = ∑ x ∈ S, ∫ s in (0 : ℝ)..U, f x s
      from integral_finsetSum (fun x _ => h_int x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    unfold f
    rw [show Iic (a x) = {s | s ≤ a x} from rfl, intervalIntegral.integral_indicator (show a x ∈ Icc (0 : ℝ) U from
      ⟨(ha x hx).le, haU x hx⟩), intervalIntegral.integral_const_mul, integral_size_power hq,
      Real.rpow_add (ha x hx), Real.rpow_natCast]
    field_simp
  have hfactor (s : ℝ) :
      F s = (∑ x ∈ S.filter (fun x => s ≤ a x), a x ^ (d - 1)) * s ^ (q - 1) := by
    rw [Finset.sum_mul, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    simp [f, indicator_apply]
  have hlo : (∫ s in (0 : ℝ)..h, F s) ≤ A * (h ^ q / q) := by
    rw [← integral_size_power hq, ← intervalIntegral.integral_const_mul]
    apply integral_mono_on_of_le_Ioo hh.le hF
      ((intervalIntegrable_rpow' (by linarith : -1 < q - 1)).const_mul A)
    intro s hs
    rw [hfactor]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hs.1.le _)
    exact (htail s hs.1).trans (mul_le_of_le_one_right hA.le (min_le_left _ _))
  have h0 : (0 : ℝ) ∉ [[h, U]] := notMem_uIcc_of_lt hh (hh.trans_le hhU)
  have hhi : (∫ s in h..U, F s) ≤
      (A * h ^ (d - 1)) * (∫ s in h..U, s ^ (q - (d - 1 : ℕ) - 1 : ℝ)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply integral_mono_on hhU hF ((intervalIntegrable_rpow (Or.inr h0)).const_mul _)
    intro s hs
    have hs0 : 0 < s := hh.trans_le hs.1
    rw [hfactor]
    calc
      _ ≤ (A * (h / s) ^ (d - 1)) * s ^ (q - 1) := by
        exact mul_le_mul_of_nonneg_right
          ((htail s hs0).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hA.le))
          (Real.rpow_nonneg hs0.le _)
      _ = (A * h ^ (d - 1)) * s ^ (q - (d - 1 : ℕ) - 1 : ℝ) := by
        rw [div_pow, div_eq_mul_inv, mul_assoc A, ← Real.rpow_natCast s,
          ← Real.rpow_neg hs0.le, mul_assoc (h ^ (d - 1)), ← Real.rpow_add hs0,
          show -(↑(d - 1) : ℝ) + (q - 1) = q - ↑(d - 1) - 1 by ring]
        ring
  rw [hrepr, ← integral_add_adjacent_intervals (hF (u := 0) (v := h)) (hF (u := h) (v := U))]
  calc
    _ ≤ q * (A * (h ^ q / q) + (A * h ^ (d - 1)) *
        (∫ s in h..U, s ^ (q - (d - 1 : ℕ) - 1 : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add hlo hhi) hq.le
    _ = _ := by field_simp

private theorem size_mass_le
    (S : Finset (Point d)) (a : Point d → ℝ) {h A : ℝ} (hA : 0 < A)
    (ha : ∀ x ∈ S, 0 < a x) (htail : DioSizeTail S a h A) :
    (∑ x ∈ S, a x ^ (d - 1)) ≤ A := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨x, hx, hmin⟩ := S.exists_min_image a hS
    have hfilter : S.filter (fun y => a x ≤ a y) = S :=
      Finset.filter_eq_self.mpr hmin
    have hbound := htail (a x) (ha x hx)
    rw [hfilter] at hbound
    exact hbound.trans (mul_le_of_le_one_right hA.le (min_le_left _ _))
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS, hA.le]

private theorem size_le_uniform
    {S : Finset (Point d)} {a : Point d → ℝ} {A : ℝ} (hd : 2 ≤ d)
    (ha : ∀ x ∈ S, 0 < a x) (hmass : (∑ x ∈ S, a x ^ (d - 1)) ≤ A)
    {x : Point d} (hx : x ∈ S) : a x ≤ max 1 A := by
  by_cases h : a x ≤ 1
  · exact h.trans (le_max_left _ _)
  · have hpow := le_self_pow₀ (le_of_lt (lt_of_not_ge h)) (n := d - 1) (by omega)
    exact hpow.trans ((Finset.single_le_sum
      (f := fun y => a y ^ (d - 1)) (fun y hy => pow_nonneg (ha y hy).le _) hx).trans
      (hmass.trans (le_max_right _ _)))

private theorem integral_size_subcritical {q b h U : ℝ} (hqb : q < b)
    (hh : 0 < h) (hhU : h ≤ U) :
    (∫ s in h..U, s ^ (q - b - 1)) ≤ h ^ (q - b) / (b - q) := by
  have h0 : (0 : ℝ) ∉ [[h, U]] := notMem_uIcc_of_lt hh (hh.trans_le hhU)
  rw [integral_rpow (Or.inr ⟨by linarith, h0⟩), sub_add_cancel]
  calc
    _ = (h ^ (q - b) - U ^ (q - b)) / (b - q) := by
      rw [show q - b = -(b - q) by ring, div_neg, ← neg_div, neg_sub]
    _ ≤ _ := div_le_div_of_nonneg_right
      (sub_le_self _ (Real.rpow_nonneg (hh.le.trans hhU) _)) (sub_nonneg.mpr hqb.le)

/-- Integrating the mass tail gives all subcritical size moments and the endpoint. -/
public theorem DioSizeMoments.proof : DioSizeMoments.Stmt (d := d) := by
  intro hd A hA
  let b : ℝ := (d - 1 : ℕ)
  let U := max 1 A
  have hU : 1 ≤ U := le_max_left _ _
  constructor
  · intro q hq hqb
    change q < b at hqb
    refine ⟨A + q * A / (b - q), add_pos_of_pos_of_nonneg hA
      (div_nonneg (mul_nonneg hq hA.le) (sub_pos.mpr hqb).le), ?_⟩
    intro S a h hh hh1 ha htail
    have hmass := size_mass_le S a hA ha htail
    rcases hq.eq_or_lt with hq | hq
    · rw [← hq]
      simpa only [add_zero, Real.rpow_natCast, zero_mul, zero_div, Real.rpow_zero, mul_one]
        using hmass
    have hhU := hh1.trans hU
    have hsum := size_moment_integral S a hq hh hhU hA ha
      (fun _ hx => size_le_uniform hd ha hmass hx) htail
    change (∑ x ∈ S, a x ^ (b + q)) ≤
      A * h ^ q + q * (A * h ^ (d - 1)) * (∫ s in h..U, s ^ (q - b - 1)) at hsum
    calc
      _ ≤ _ := hsum
      _ ≤ A * h ^ q + q * (A * h ^ (d - 1)) * (h ^ (q - b) / (b - q)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (integral_size_subcritical hqb hh hhU)
          (by positivity))
      _ = _ := by
        rw [← Real.rpow_natCast h]
        change A * h ^ q + q * (A * h ^ b) * (h ^ (q - b) / (b - q)) = _
        rw [show q * (A * h ^ b) * (h ^ (q - b) / (b - q)) =
          q * A * (h ^ b * h ^ (q - b)) / (b - q) by ring,
          ← Real.rpow_add hh, show b + (q - b) = q by ring]
        ring
  · have hb : 0 < b := by
      change (0 : ℝ) < ((d - 1 : ℕ) : ℝ)
      exact_mod_cast (show 0 < d - 1 by omega)
    have hlogU := Real.log_nonneg hU
    refine ⟨A + b * A * (1 + Real.log U), by positivity, ?_⟩
    intro S a h hh hh1 ha htail
    have hhU := hh1.trans hU
    have hsum := size_moment_integral S a hb hh hhU hA ha
      (fun _ hx => size_le_uniform hd ha (size_mass_le S a hA ha htail) hx) htail
    change (∑ x ∈ S, a x ^ (b + b)) ≤
      A * h ^ b + b * (A * h ^ (d - 1)) * (∫ s in h..U, s ^ (b - b - 1)) at hsum
    simp only [sub_self, zero_sub, Real.rpow_neg_one, integral_inv_of_pos hh (hh.trans_le hhU)] at hsum
    have hlog : Real.log (U / h) ≤ (1 + Real.log U) * (1 + |Real.log h|) := by
      rw [Real.log_div (hh.trans_le hhU).ne' hh.ne',
        abs_of_nonpos (Real.log_nonpos hh.le hh1)]
      nlinarith [mul_nonneg hlogU (neg_nonneg.mpr (Real.log_nonpos hh.le hh1))]
    have hpow : ∀ x : Point d, a x ^ (b + b) = a x ^ (2 * (d - 1)) := by
      intro x
      rw [← Real.rpow_natCast]
      congr 1
      push_cast
      change b + b = 2 * b
      ring
    simp only [hpow] at hsum
    rw [show h ^ b = h ^ (d - 1) from Real.rpow_natCast h (d - 1)] at hsum
    calc
      _ ≤ _ := hsum
      _ ≤ A * h ^ (d - 1) * (1 + |Real.log h|) +
          b * (A * h ^ (d - 1)) * ((1 + Real.log U) * (1 + |Real.log h|)) :=
        add_le_add (le_mul_of_one_le_right (show 0 ≤ A * h ^ (d - 1) by positivity)
          (show (1 : ℝ) ≤ 1 + |Real.log h| by simp))
          (mul_le_mul_of_nonneg_left hlog (by positivity))
      _ = _ := by ring

private theorem size_moment_with_log {A q : ℝ} (hd : 2 ≤ d) (hA : 0 < A)
    (hq : 0 ≤ q) (hqb : q ≤ (d - 1 : ℕ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : Finset (Point d)) (a : Point d → ℝ) (h : ℝ),
        0 < h → h ≤ 1 → (∀ x ∈ S, 0 < a x) → DioSizeTail S a h A →
        (∑ x ∈ S, a x ^ ((d - 1 : ℕ) + q : ℝ)) ≤ C * h ^ q * (1 + |Real.log h|) := by
  obtain ⟨hsub, hend⟩ := DioSizeMoments.proof (d := d) hd A hA
  rcases hqb.lt_or_eq with hqb | rfl
  · obtain ⟨C, hC, hbound⟩ := hsub q hq hqb
    exact ⟨C, hC, fun S a h hh hh1 ha htail =>
      (hbound S a h hh hh1 ha htail).trans
        (le_mul_of_one_le_right (by positivity) (by simp))⟩
  · obtain ⟨C, hC, hbound⟩ := hend
    refine ⟨C, hC, fun S a h hh hh1 ha htail => ?_⟩
    rw [← two_mul, show 2 * ((d - 1 : ℕ) : ℝ) = ((2 * (d - 1) : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast h]
    simpa only [Real.rpow_natCast] using hbound S a h hh hh1 ha htail

/-- Subadditivity on the padded balls and the moment of order one.
AKMP L1866–1875 and SZ16 L3133–3139. -/
public theorem DioCollarVolume.proof : DioCollarVolume.Stmt (d := d) := by
  intro hd A hA
  have hb : 1 ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ d - 1 by omega)
  obtain ⟨C, hC, hbound⟩ := size_moment_with_log hd hA (q := 1) zero_le_one hb
  let K : ℝ := 3 ^ d * (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))
  have hK : 0 < K := by
    exact mul_pos (by positivity) (div_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity)))
  refine ⟨K * C, mul_pos hK hC, ?_⟩
  intro Ω S a p h hh hh1 ha htail
  have hΩ : IsOpen Ω.interior := by
    obtain ⟨ρ, hρ, hEq, _⟩ := Ω.definingFunction
    rw [hEq]
    exact isOpen_lt hρ.continuous continuous_const
  refine ⟨(hΩ.inter (isOpen_iUnion fun x => isOpen_iUnion fun _ => Metric.isOpen_ball)).measurableSet,
    ?_⟩
  have hsizes : (∑ x ∈ S, a x ^ d) ≤ C * h * (1 + |Real.log h|) := by
    have hd' : (d - 1 : ℕ) + 1 = d := by omega
    have he : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hd'
    simpa only [he, Real.rpow_natCast, Real.rpow_one] using hbound S a h hh hh1 ha htail
  have hball (x : Point d) (hx : x ∈ S) :
      volume (Metric.ball (p x) (3 * a x)) = ENNReal.ofReal (K * a x ^ d) := by
    let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
    have hr : 0 ≤ 3 * a x := mul_nonneg (by norm_num) (ha x hx).le
    rw [EuclideanSpace.volume_ball, Fintype.card_fin, ← ENNReal.ofReal_pow hr,
      ← ENNReal.ofReal_mul (pow_nonneg hr d)]
    congr 1
    dsimp [K]
    rw [mul_pow]
    ring
  calc
    volume (dioCollar Ω S a p) ≤ volume (⋃ x ∈ (S : Set (Point d)), Metric.ball (p x) (3 * a x)) :=
      measure_mono inter_subset_right
    _ ≤ ∑ x ∈ S, volume (Metric.ball (p x) (3 * a x)) := measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal (K * ∑ x ∈ S, a x ^ d) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun x hx =>
        mul_nonneg hK.le (pow_nonneg (ha x hx).le _))]
      exact Finset.sum_congr rfl hball
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsizes hK.le)

private theorem capped_square_le {X q : ℝ} (hX : 0 < X) (hq : 0 ≤ q) (hq2 : q ≤ 2) :
    min 1 X ^ 2 ≤ X ^ (q / 2) := by
  rcases le_total X 1 with h | h
  · rw [min_eq_right h, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hX h (by norm_num; linarith)
  · rw [min_eq_left h, one_pow]
    exact Real.one_le_rpow h (by positivity)

private theorem size_log_loss {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 + |Real.log (ε ^ (1 - δ))| ≤ (1 + δ⁻¹) * ε ^ (-δ) := by
  let u := -Real.log ε
  have hu : 0 ≤ u := neg_nonneg.mpr (Real.log_nonpos hε.le hε1)
  have h_exp : ε ^ (-δ) = Real.exp (δ * u) := by
    rw [Real.rpow_def_of_pos hε]
    congr 1
    dsimp [u]
    ring
  have h_one : 1 ≤ Real.exp (δ * u) := Real.one_le_exp (mul_nonneg hδ.le hu)
  have h_u : u ≤ δ⁻¹ * Real.exp (δ * u) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hδ, mul_comm u δ]
    linarith [Real.add_one_le_exp (δ * u)]
  rw [Real.log_rpow hε, abs_mul, abs_of_nonneg (sub_nonneg.mpr hδ1),
    abs_of_nonpos (Real.log_nonpos hε.le hε1), h_exp, add_mul, one_mul]
  exact (add_le_add le_rfl (mul_le_of_le_one_left hu (by linarith : 1 - δ ≤ 1))).trans
    (add_le_add h_one h_u)

/-- The quadratic cap from PROOF §6.4, with the moment order limited by surface
dimension. Compare AKMP L1489–1512 and L1924–1941. -/
public theorem DioSquaredWeight.proof : DioSquaredWeight.Stmt (d := d) := by
  intro hd A δ hA hδ hδ4
  let b : ℝ := (d - 1 : ℕ)
  let q : ℝ := min 2 b
  have hq : 0 ≤ q := le_min (by norm_num) (Nat.cast_nonneg _)
  have hq2 : q ≤ 2 := min_le_left _ _
  have hqb : q ≤ b := min_le_right _ _
  have hδ1 : δ ≤ 1 := by linarith
  obtain ⟨C, hC, hbound⟩ := size_moment_with_log hd hA hq hqb
  refine ⟨C * (1 + δ⁻¹), by positivity, ?_⟩
  intro S a ε hε hε1 ha htail
  have hh : 0 < ε ^ (1 - δ) := Real.rpow_pos_of_pos hε _
  have hh1 : ε ^ (1 - δ) ≤ 1 := Real.rpow_le_one hε.le hε1 (sub_nonneg.mpr hδ1)
  have hmoment := hbound S a (ε ^ (1 - δ)) hh hh1 ha htail
  have hterm (x : Point d) (hx : x ∈ S) :
      min 1 (a x ^ 2 / ε) ^ 2 * a x ^ (d - 1) ≤ ε ^ (-(q / 2)) * a x ^ (b + q) := by
    have hx0 := ha x hx
    calc
      _ ≤ (a x ^ 2 / ε) ^ (q / 2) * a x ^ (d - 1) :=
        mul_le_mul_of_nonneg_right (capped_square_le (div_pos (pow_pos hx0 _) hε) hq hq2)
          (pow_nonneg hx0.le _)
      _ = _ := by
        rw [Real.div_rpow (pow_nonneg hx0.le _) hε.le,
          ← Real.rpow_natCast (a x) 2, ← Real.rpow_mul hx0.le,
          show ((2 : ℕ) : ℝ) * (q / 2) = q by push_cast; ring,
          div_eq_mul_inv, ← Real.rpow_neg hε.le, Real.rpow_add hx0]
        change a x ^ q * ε ^ (-(q / 2)) * a x ^ (d - 1) =
          ε ^ (-(q / 2)) * (a x ^ b * a x ^ q)
        rw [show a x ^ b = a x ^ (d - 1) from Real.rpow_natCast (a x) (d - 1)]
        ring
  have hqhalf : q / 2 = min 1 (b / 2) := by
    rw [show (1 : ℝ) = 2 / 2 by norm_num, min_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ ∑ x ∈ S, ε ^ (-(q / 2)) * a x ^ (b + q) := Finset.sum_le_sum hterm
    _ = ε ^ (-(q / 2)) * ∑ x ∈ S, a x ^ (b + q) := (Finset.mul_sum ..).symm
    _ ≤ ε ^ (-(q / 2)) * (C * (ε ^ (1 - δ)) ^ q * (1 + |Real.log (ε ^ (1 - δ))|)) :=
      mul_le_mul_of_nonneg_left hmoment (Real.rpow_nonneg hε.le _)
    _ ≤ ε ^ (-(q / 2)) * (C * (ε ^ (1 - δ)) ^ q * ((1 + δ⁻¹) * ε ^ (-δ))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (size_log_loss hε hε1 hδ hδ1) (by positivity))
        (Real.rpow_nonneg hε.le _)
    _ = C * (1 + δ⁻¹) * ε ^ (q / 2 - q * δ - δ) := by
      rw [← Real.rpow_mul hε.le]
      calc
        _ = C * (1 + δ⁻¹) * (ε ^ (-(q / 2)) * ε ^ ((1 - δ) * q) * ε ^ (-δ)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hε, ← Real.rpow_add hε,
            show -(q / 2) + (1 - δ) * q + -δ = q / 2 - q * δ - δ by ring]
    _ ≤ _ := by
      change _ ≤ C * (1 + δ⁻¹) * ε ^ (min 1 (b / 2) - 3 * δ)
      rw [← hqhalf]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hε hε1 (by nlinarith [mul_le_mul_of_nonneg_right hq2 hδ.le]))
        (by positivity)

end BoundaryLayers
