/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Spaces
import all BoundaryLayers.Proofs.Regularity.Cone.Differences
import all BoundaryLayers.Proofs.Regularity.ConeSpaces.Besov
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! The endpoint estimate for one cone, for functions with power bounds. -/

open MeasureTheory Set Filter Metric
open scoped ContDiff ENNReal Topology

namespace BoundaryLayers
namespace SpacesBesov

variable {D : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private noncomputable def ballFactor (D : ℕ) (p : ℝ≥0∞) (R : ℝ) : ℝ :=
  ((volume (closedBall (0 : Point D) R)) ^ (1 / p.toReal)).toReal

private theorem ballFactor_nonneg (D : ℕ) (p : ℝ≥0∞) (R : ℝ) :
    0 ≤ ballFactor D p R := ENNReal.toReal_nonneg

omit [NormedSpace ℝ V] in
private theorem eLpNorm_supported (p : ℝ≥0∞) (a : Point D) {R N : ℝ} {F : Point D → V}
    (hN : 0 ≤ N) (hf : AEStronglyMeasurable F volume) (hb : ∀ x, ‖F x‖ ≤ N)
    (hz : ∀ x, R < ‖x - a‖ → F x = 0) :
    eLpNorm F p volume ≤ ENNReal.ofReal (ballFactor D p R * N) := by
  have he : ∀ x, ‖F x‖ ≤ (closedBall a R).indicator (fun _ => N) x := by
    intro x
    by_cases hx : x ∈ closedBall a R
    · rw [indicator_of_mem hx]
      exact hb x
    · rw [indicator_of_notMem hx, hz x (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx), norm_zero]
  refine (eLpNorm_mono_real hf he).trans ((eLpNorm_indicator_const_le N p
    measurableSet_closedBall.nullMeasurableSet).trans_eq ?_)
  rw [Measure.addHaar_closedBall_center, ← ofReal_norm, Real.norm_of_nonneg hN,
    mul_comm, ENNReal.ofReal_mul (ballFactor_nonneg D p R), ballFactor,
    ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by
        positivity) ((isCompact_closedBall _ _).measure_lt_top.ne))]

omit [NormedSpace ℝ V] in
private theorem continuous_diff {F : Point D → V} (hF : Continuous F) (h : Point D) (j : ℕ) :
    Continuous ((fwdDiff h)^[j] F) := by
  induction j with
  | zero => exact hF
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.comp (continuous_id.add continuous_const)).sub ih

omit [NormedSpace ℝ V] in
private theorem diff_zero_step (F : Point D → V) {J : ℕ} (hJ : 0 < J) :
    (fwdDiff (0 : Point D))^[J] F = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ.ne'
  rw [Function.iterate_succ_apply]
  have hz : fwdDiff (0 : Point D) F = 0 := by funext x; simp [fwdDiff]
  rw [hz]
  exact Function.iterate_fixed (by funext x; simp [fwdDiff]) n

omit [NormedSpace ℝ V] in
private theorem norm_diff_tube {F : Point D → V} {a h : Point D} {R M : ℝ}
    (hb : ∀ y, ‖y - a‖ ≤ R → ‖F y‖ ≤ M) (j : ℕ) (x : Point D)
    (hx : ‖x - a‖ + (j : ℝ) * ‖h‖ ≤ R) :
    ‖((fwdDiff h)^[j] F) x‖ ≤ 2 ^ j * M := by
  induction j generalizing x with
  | zero => simpa using hb x (by simpa using hx)
  | succ j ih =>
    have hshift : ‖x + h - a‖ ≤ ‖x - a‖ + ‖h‖ := by
      rw [show x + h - a = (x - a) + h by abel]
      exact norm_add_le _ _
    push_cast at hx
    rw [Function.iterate_succ_apply', fwdDiff]
    calc
      _ ≤ _ + _ := norm_sub_le _ _
      _ ≤ 2 ^ j * M + 2 ^ j * M := add_le_add (ih _ (by linarith))
        (ih _ (by linarith [norm_nonneg h]))
      _ = _ := by rw [pow_succ]; ring

private theorem tail_eq_inv_pow (k : ℕ) (y : Point D) :
    ConeSpaces.tail D (k + 1) y = (max 1 ‖y‖)⁻¹ ^ k := by
  rw [ConeSpaces.tail, show -(((k + 1 : ℕ) : ℝ) - 1) = -(k : ℝ) by push_cast; ring,
    Real.rpow_neg (zero_le_one.trans (le_max_left _ _)), Real.rpow_natCast, inv_pow]

private theorem power_diff_bound {i J : ℕ} (hiJ : i ≤ J) {a h : Point D}
    (ht : 0 < ‖h‖) {N : ℝ} (hN : 0 ≤ N) {F : Point D → V}
    (hb : ∀ y, ‖F y‖ ≤ N * ‖y - a‖ ^ i) (hf : ContDiffOn ℝ ∞ F {a}ᶜ)
    (hd : ∀ y ≠ a, ‖iteratedFDeriv ℝ J F y‖ ≤ N * (‖y - a‖⁻¹) ^ (J - i)) (x : Point D) :
    let A : ℝ := 2 * (J + 1)
    let K : ℝ := 2 ^ (J - i) + 2 ^ J * (A + J) ^ i * A ^ (J - i)
    ‖((fwdDiff h)^[J] F) x‖ ≤ K * N * ‖h‖ ^ i *
      ConeSpaces.tail D (J - i + 1) (‖h‖⁻¹ • (x - a)) := by
  intro A K
  let t := ‖h‖
  let r := ‖x - a‖
  let k := J - i
  have hJ : i + k = J := Nat.add_sub_of_le hiJ
  have hA : 1 ≤ A := by dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) J]
  have hnorm : ‖t⁻¹ • (x - a)‖ = r / t := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_eq_div]
  have hK : 2 ^ k ≤ K := le_add_of_nonneg_right (by dsimp [A]; positivity)
  rw [tail_eq_inv_pow, hnorm]
  by_cases hfar : A * t < r
  · have hr : 0 < r := (mul_pos (zero_lt_one.trans_le hA) ht).trans hfar
    have hrt : t < r := (le_mul_of_one_le_left ht.le hA).trans_lt hfar
    rw [max_eq_right ((one_le_div ht).mpr hrt.le), inv_div]
    let s := ball x (r / 2)
    have hy : x + (J : ℝ) • h ∈ s := by
      rw [show s = ball x (r / 2) from rfl, mem_ball_iff_norm, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg J)]
      dsimp [A] at hfar
      nlinarith
    have hlower (y) (hy : y ∈ s) : r / 2 < ‖y - a‖ := by
      have hxy : ‖x - y‖ < r / 2 := by
        simpa only [s, mem_ball_iff_norm, norm_sub_rev] using hy
      have htri : r ≤ ‖x - y‖ + ‖y - a‖ := by
        simpa only [r, sub_add_sub_cancel] using norm_add_le (x - y) (y - a)
      linarith
    have hne y (hy : y ∈ s) : y ≠ a :=
      sub_ne_zero.mp (norm_pos_iff.mp ((half_pos hr).trans (hlower y hy)))
    have hlocal y (hy : y ∈ s) : ‖iteratedFDeriv ℝ J F y‖ ≤ N * (2 * r⁻¹) ^ k := by
      apply (hd y (hne y hy)).trans
      have hinv := (inv_le_inv₀ ((half_pos hr).trans (hlower y hy)) (half_pos hr)).mpr
        (hlower y hy).le
      rw [inv_div, div_eq_mul_inv] at hinv
      gcongr
    calc
      _ ≤ N * (2 * r⁻¹) ^ k * t ^ J := Cone.diff_le J isOpen_ball (convex_ball _ _)
        (hf.mono hne) hlocal (mem_ball_self (half_pos hr)) hy
      _ = (2 : ℝ) ^ k * N * t ^ i * (t / r) ^ k := by
        rw [← hJ, pow_add, mul_pow, div_pow, inv_pow, div_eq_mul_inv]
        ring
      _ ≤ _ := by gcongr
  · have hrad : r ≤ A * t := le_of_not_gt hfar
    have htube : r + (J : ℝ) * t ≤ (A + J) * t := by linarith
    have hnear (y) (hy : ‖y - a‖ ≤ (A + J) * t) :
        ‖F y‖ ≤ N * ((A + J) * t) ^ i := by
      apply (hb y).trans
      gcongr
    have hm : max 1 (r / t) ≤ A := max_le hA ((div_le_iff₀ ht).mpr hrad)
    have hmp : 0 < max 1 (r / t) := zero_lt_one.trans_le (le_max_left _ _)
    have hinv : A⁻¹ ≤ (max 1 (r / t))⁻¹ :=
      (inv_le_inv₀ (zero_lt_one.trans_le hA) hmp).mpr hm
    have hK' : (2 : ℝ) ^ J * (A + J) ^ i * A ^ k ≤ K :=
      le_add_of_nonneg_left (by positivity)
    calc
      _ ≤ 2 ^ J * (N * ((A + J) * t) ^ i) := norm_diff_tube hnear J x htube
      _ = (2 ^ J * (A + J) ^ i * A ^ k) * N * t ^ i * A⁻¹ ^ k := by
        rw [mul_pow]
        rw [show (2 : ℝ) ^ J * (A + J) ^ i * A ^ k * N * t ^ i =
          (2 ^ J * (A + J) ^ i * N * t ^ i) * A ^ k by ring,
          mul_assoc, ← mul_pow A A⁻¹ k, mul_inv_cancel₀ (zero_lt_one.trans_le hA).ne', one_pow, mul_one]
        ring
      _ ≤ _ := by gcongr

private theorem power_besov {D i J : ℕ} (hi : 1 ≤ i) (hiJ : i < J) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (hJ : i + D / p.toReal < J) :
    ∃ C > 0, ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (N : ℝ) (a : Point D) (F : Point D → V), 0 ≤ N →
      F a = 0 → (∀ x, 1 ≤ ‖x - a‖ → F x = 0) → ContDiffOn ℝ ∞ F {a}ᶜ →
      (∀ j ≤ J, ∀ x, x ≠ a → ‖iteratedFDeriv ℝ j F x‖ ≤ N * ‖x - a‖ ^ ((i : ℤ) - j)) →
      BesovBound (i + D / p.toReal) p J (C * N) F := by
  let A : ℝ := 2 * (J + 1)
  let k := J - i
  let K : ℝ := 2 ^ k + 2 ^ J * (A + J) ^ i * A ^ k
  let tail := ConeSpaces.tail D (k + 1)
  let I : ℝ := if p = ⊤ then 1 else (∫ y, tail y ^ p.toReal) ^ p.toReal⁻¹
  have hI : 0 ≤ I := by
    dsimp only [I]
    split
    · exact zero_le_one
    · exact Real.rpow_nonneg (integral_nonneg fun y =>
        Real.rpow_nonneg (ConeSpaces.tail_nonneg _ _ y) _) _
  have hK : 0 < K := by dsimp [K, A]; positivity
  let C := 1 + ballFactor D p 1 + K * I
  have hball := ballFactor_nonneg D p 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro V _ _ N a F hN hFa hfar hf hd
  have hb y : ‖F y‖ ≤ N * ‖y - a‖ ^ i := by
    by_cases hy : y = a
    · simp [hy, hFa, Nat.ne_of_gt hi]
    · simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero, zpow_natCast] using
        hd 0 (Nat.zero_le _) y hy
  have hc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y = a
    · subst y
      rw [ContinuousAt, hFa]
      apply squeeze_zero_norm hb
      have hlim : Tendsto (fun x => N * ‖x - a‖ ^ i) (𝓝 a) (𝓝 (N * ‖a - a‖ ^ i)) :=
        (by fun_prop : Continuous (fun x => N * ‖x - a‖ ^ i)).continuousAt
      simpa [Nat.ne_of_gt hi] using hlim
    · exact (hf.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).continuousAt
  have hnorm y : ‖F y‖ ≤ N := by
    by_cases hy : 1 ≤ ‖y - a‖
    · simpa only [hfar y hy, norm_zero] using hN
    · exact (hb y).trans (mul_le_of_le_one_right hN (pow_le_one₀ (norm_nonneg _) (le_of_not_ge hy)))
  refine ⟨hc.aestronglyMeasurable, (eLpNorm_supported p a hN hc.aestronglyMeasurable hnorm
    (fun x hx => hfar x hx.le)).trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [mul_nonneg hK.le hI]) hN
  intro h _
  rcases eq_or_ne h 0 with rfl | hh
  · rw [diff_zero_step F (by omega), eLpNorm_zero]
    exact zero_le
  have ht : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hdJ y (hy : y ≠ a) : ‖iteratedFDeriv ℝ J F y‖ ≤ N * (‖y - a‖⁻¹) ^ k := by
    have he : (i : ℤ) - J = -(k : ℤ) := by dsimp [k]; omega
    simpa only [he, zpow_neg, zpow_natCast, inv_pow] using hd J le_rfl y hy
  have hdiff := power_diff_bound hiJ.le ht hN hb hf hdJ
  have ht₀ (y : Point D) : tail y ≤ 1 := by
    rw [show tail y = _ from tail_eq_inv_pow k y]
    exact pow_le_one₀ (by positivity)
      ((inv_le_one₀ (zero_lt_one.trans_le (le_max_left _ _))).mpr (le_max_left _ _))
  have hKI : K * I ≤ C := by dsimp [C]; linarith
  rcases eq_or_ne p ⊤ with rfl | hp'
  · have hbound x : ‖((fwdDiff h)^[J] F) x‖ ≤ K * N * ‖h‖ ^ i :=
      ((hdiff x).trans (mul_le_of_le_one_right (by positivity) (ht₀ _)))
    have htop := eLpNorm_le_of_ae_bound (μ := volume) (p := (⊤ : ℝ≥0∞)) (continuous_diff hc h J).aestronglyMeasurable
      (Eventually.of_forall hbound)
    simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] at htop
    simp only [ENNReal.toReal_top, div_zero, add_zero, Real.rpow_natCast]
    refine htop.trans (ENNReal.ofReal_le_ofReal ?_)
    have : K ≤ C := by simpa [I] using hKI
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hN) (by positivity)
  · have hp₁ : 1 ≤ p.toReal := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp' hp
    have hp₀ : 0 < p.toReal := zero_lt_one.trans_le hp₁
    have hpJ : (D : ℝ) < (((k + 1 : ℕ) : ℝ) - 1) * p.toReal := by
      push_cast
      rw [add_sub_cancel_right, Nat.cast_sub hiJ.le]
      exact (div_lt_iff₀ hp₀).mp (by linarith)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    let M := K * N * ‖h‖ ^ n
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hdom x : ‖((fwdDiff h)^[J] F) x‖ ≤
        M * ‖h‖ * tail (‖h‖⁻¹ • (x - a)) := by
      change ‖((fwdDiff h)^[J] F) x‖ ≤ (K * N * ‖h‖ ^ n) * ‖h‖ * tail _
      rw [mul_assoc (K * N), ← pow_succ, ← (show i = n + 1 from hn)]
      exact hdiff x
    refine (eLpNorm_mono_real (continuous_diff hc h J).aestronglyMeasurable hdom).trans ?_
    have hscaled := ConeSpaces.eLpNorm_scaled D (k + 1) p.toReal hp₁ hpJ a M ‖h‖ hM ht
    rw [ENNReal.ofReal_toReal hp'] at hscaled
    rw [hscaled]
    refine ENNReal.ofReal_le_ofReal ?_
    have hIs : I = (∫ y, tail y ^ p.toReal) ^ p.toReal⁻¹ := ite_eq_right hp'
    rw [← hIs, show M * ‖h‖ ^ (1 + (D : ℝ) / p.toReal) * I =
      (K * I) * N * ‖h‖ ^ ((i : ℝ) + D / p.toReal) by
        dsimp [M]
        rw [hn, Nat.cast_succ, add_assoc]
        simp only [Real.rpow_add ht, Real.rpow_one, Real.rpow_natCast]
        ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKI hN) (Real.rpow_nonneg ht.le _)

end SpacesBesov

open SpacesBesov in
public theorem RegPowerBesov.proof : RegPowerBesov.Stmt := by
  intro D i J p hD hi hp hJ
  have hiJ : i < J := by
    exact_mod_cast (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg D) ENNReal.toReal_nonneg)).trans_lt hJ
  obtain ⟨C, hC, H⟩ := power_besov hi hiJ p hp hJ
  refine ⟨C, hC, ?_⟩
  intro V _ _ _ N a F hFa hfar hf hd
  let u : Point D := basis ⟨0, hD⟩
  have hu : ‖u‖ = 1 := by simp [u, basis]
  have hne : a + u ≠ a := by
    intro he
    have : u = 0 := add_left_cancel (he.trans (add_zero a).symm)
    simp [this] at hu
  have hN := (norm_nonneg _).trans (hd 0 (Nat.zero_le _) (a + u) hne)
  rw [add_sub_cancel_left, hu, one_zpow, mul_one] at hN
  exact H V N a F hN hFa hfar hf hd

end BoundaryLayers
