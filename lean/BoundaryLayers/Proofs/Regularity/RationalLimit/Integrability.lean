/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Depth integrability from square-integrable tails. -/

open MeasureTheory Set Filter Function
open scoped ENNReal Topology

noncomputable section

namespace BoundaryLayers.RationalLimit

variable {F : Type*} [NormedAddCommGroup F]

private theorem depth_interval {f : ℝ → F} {a b : ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioc a b))) :
    IntegrableOn f (Ioc a b) ∧ (∫ t in Ioc a b, ‖f t‖) ≤
      Real.sqrt (∫ t in Ioc a b, ‖f t‖ ^ 2) * Real.sqrt (max (b - a) 0) := by
  have hμ : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨hf.integrable (by norm_num), ?_⟩
  have h : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hi : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict (Ioc a b)) := memLp_const _
  have hp := integral_mul_le_Lp_mul_Lq_of_nonneg h
    (Eventually.of_forall fun t => norm_nonneg (f t))
    (Eventually.of_forall fun _ => (zero_le_one : (0 : ℝ) ≤ 1))
    (by simpa using hf.norm) (by simpa using hi)
  simpa [Real.sqrt_eq_rpow, Real.rpow_two, measureReal_restrict_apply_univ,
    measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal'] using hp

/-- An exponential bound on the square integral over each tail yields an absolute integral bound. -/
public theorem integrable_depth_tail {f : ℝ → F} (hf : MemLp f 2 (volume.restrict (Ioi 0)))
    {C κ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ)
    (hb : ∀ s ≥ 0, (∫ t in Ioi s, ‖f t‖ ^ 2) ≤ C * Real.exp (-(κ * s)))
    (s : ℝ) (hs : 0 ≤ s) : IntegrableOn f (Ioi s) ∧
    (∫ t in Ioi s, ‖f t‖) ≤
      Real.sqrt C * Real.exp (-(κ * s / 2)) / (1 - Real.exp (-(κ / 2))) := by
  let S := fun k : ℕ => Ioc (s + k) (s + k + 1)
  have hS : ⋃ k, S k = Ioi s := by
    ext t
    constructor
    · intro ht
      obtain ⟨k, hk⟩ := mem_iUnion.mp ht
      exact lt_of_le_of_lt (le_add_of_nonneg_right (Nat.cast_nonneg k)) hk.1
    · intro ht
      let k := ⌈t - s⌉₊ - 1
      have ht' : 0 < t - s := sub_pos.mpr ht
      have hpos : 0 < ⌈t - s⌉₊ := Nat.ceil_pos.mpr ht'
      have hlt := Nat.ceil_lt_add_one (le_of_lt ht')
      have hle := Nat.le_ceil (t - s)
      have hcast : (k : ℝ) + 1 = (⌈t - s⌉₊ : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hpos
      refine mem_iUnion.mpr ⟨k, ?_⟩
      exact ⟨by linarith, by linarith⟩
  have hsub (k : ℕ) : S k ⊆ Ioi 0 := fun _ ht => lt_of_le_of_lt (by positivity) ht.1
  have hI (k : ℕ) := depth_interval (hf.mono_measure (Measure.restrict_mono (hsub k) le_rfl))
  let D := Real.sqrt C * Real.exp (-(κ * s / 2))
  let ρ := Real.exp (-(κ / 2))
  have hρ : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hg : Summable (fun k : ℕ => D * ρ ^ k) :=
    (summable_geometric_of_lt_one hρ.le hρ1).mul_left D
  have hle (k : ℕ) : (∫ t in S k, ‖f t‖) ≤ D * ρ ^ k := by
    have hlen : max (s + (k : ℝ) + 1 - (s + k)) 0 = 1 := by
      rw [show s + (k : ℝ) + 1 - (s + k) = 1 by ring, max_eq_left zero_le_one]
    have h1 := (hI k).2
    rw [hlen, Real.sqrt_one, mul_one] at h1
    have hsq := hf.integrable_norm_pow (p := 2) (by decide)
    have hsq' : IntegrableOn (fun t => ‖f t‖ ^ 2) (Ioi (s + k)) :=
      IntegrableOn.mono_set hsq (Ioi_subset_Ioi (by positivity))
    have hsub' : S k ⊆ Ioi (s + k) := fun _ ht => ht.1
    have hi := setIntegral_mono_set hsq' (Eventually.of_forall fun t => sq_nonneg ‖f t‖)
      (Eventually.of_forall fun _ ht => hsub' ht)
    refine (h1.trans (Real.sqrt_le_sqrt (hi.trans (hb _ (by positivity))))).trans_eq ?_
    rw [Real.sqrt_mul hC, Real.sqrt_eq_rpow (x := Real.exp _), ← Real.exp_mul, ← Real.exp_nat_mul]
    rw [show -(κ * (s + ↑k)) * (1 / 2) = -(κ * s / 2) + -(κ / 2) * ↑k by ring, Real.exp_add]
    simp [D, mul_assoc, mul_comm (κ / 2)]
  have hSeries : Summable (fun k => ∫ t in S k, ‖f t‖) :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) hle hg
  have hi : IntegrableOn f (Ioi s) := hS ▸
    integrableOn_iUnion_of_summable_integral_norm (fun k => (hI k).1) hSeries
  have hd : Pairwise (Disjoint on S) := by
    intro p q hpq
    rcases lt_or_gt_of_ne hpq with h | h
    · change Disjoint (Ioc (s + ↑p) (s + ↑p + 1)) (Ioc (s + ↑q) (s + ↑q + 1))
      apply Ioc_disjoint_Ioc_of_le
      have h' : (p : ℝ) + 1 ≤ q := by exact_mod_cast h
      linarith
    · change Disjoint (Ioc (s + ↑p) (s + ↑p + 1)) (Ioc (s + ↑q) (s + ↑q + 1))
      apply Disjoint.symm
      apply Ioc_disjoint_Ioc_of_le
      have h' : (q : ℝ) + 1 ≤ p := by exact_mod_cast h
      linarith
  refine ⟨hi, ?_⟩
  rw [← hS, integral_iUnion (fun _ => measurableSet_Ioc) hd (hS.symm ▸ hi.norm)]
  calc
    _ ≤ ∑' k : ℕ, D * ρ ^ k := hSeries.tsum_le_tsum hle hg
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hρ.le hρ1, div_eq_mul_inv]

/-- Square-integral convergence with a uniform exponential tail implies absolute-integral convergence. -/
public theorem tendsto_integral_depth [NormedSpace ℝ F] {f : ℝ → F} {g : ℕ → ℝ → F}
    (hf : MemLp f 2 (volume.restrict (Ioi 0)))
    (hg : ∀ R, MemLp (g R) 2 (volume.restrict (Ioi 0)))
    {C κ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ)
    (hb : ∀ R s, 0 ≤ s → (∫ t in Ioi s, ‖g R t‖ ^ 2) ≤ C * Real.exp (-(κ * s)))
    (hl : Tendsto (fun R => ∫ t in Ioi (0 : ℝ), ‖g R t - f t‖ ^ 2) atTop (𝓝 0)) :
    IntegrableOn f (Ioi 0) ∧
      (∫ t in Ioi 0, ‖f t‖) ≤ Real.sqrt (2 * C) / (1 - Real.exp (-(κ / 2))) ∧
      Tendsto (fun R => ∫ t in Ioi 0, g R t) atTop (𝓝 (∫ t in Ioi 0, f t)) := by
  let b := fun s : ℝ => 2 * C * Real.exp (-(κ * s))
  have hle (s : ℝ) (hs : 0 ≤ s) (R : ℕ) :
      (∫ t in Ioi s, ‖f t‖ ^ 2) ≤
        2 * (∫ t in Ioi (0 : ℝ), ‖g R t - f t‖ ^ 2) + b s := by
    have hfi : IntegrableOn (fun t => ‖f t‖ ^ 2) (Ioi 0) := hf.integrable_norm_pow (p := 2) (by decide)
    have hgi : IntegrableOn (fun t => ‖g R t‖ ^ 2) (Ioi 0) :=
      (hg R).integrable_norm_pow (p := 2) (by decide)
    have hdi : IntegrableOn (fun t => ‖g R t - f t‖ ^ 2) (Ioi 0) :=
      ((hg R).sub hf).integrable_norm_pow (p := 2) (by decide)
    have hpoint (t : ℝ) : ‖f t‖ ^ 2 ≤ 2 * ‖g R t - f t‖ ^ 2 + 2 * ‖g R t‖ ^ 2 := by
      have hh := norm_sub_le (g R t) (g R t - f t)
      rw [sub_sub_cancel] at hh
      exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
        (add_sq_le.trans_eq (by ring))
    have hi := integral_mono (hfi.mono_set (Ioi_subset_Ioi hs))
      (((hdi.mono_set (Ioi_subset_Ioi hs)).const_mul 2).add
        ((hgi.mono_set (Ioi_subset_Ioi hs)).const_mul 2)) hpoint
    change (∫ t in Ioi s, ‖f t‖ ^ 2) ≤ ∫ t in Ioi s,
      2 * ‖g R t - f t‖ ^ 2 + 2 * ‖g R t‖ ^ 2 at hi
    rw [integral_add ((hdi.mono_set (Ioi_subset_Ioi hs)).const_mul 2)
      ((hgi.mono_set (Ioi_subset_Ioi hs)).const_mul 2), integral_const_mul, integral_const_mul] at hi
    have htail := setIntegral_mono_set hdi (Eventually.of_forall fun t => sq_nonneg ‖g R t - f t‖)
      (Eventually.of_forall fun _ ht => Ioi_subset_Ioi hs ht)
    exact hi.trans (by dsimp [b]; linarith [hb R s hs])
  have hbf (s : ℝ) (hs : 0 ≤ s) : (∫ t in Ioi s, ‖f t‖ ^ 2) ≤ b s :=
    ge_of_tendsto (by simpa only [mul_zero, zero_add] using (hl.const_mul 2).add_const (b s))
      (Eventually.of_forall fun R => hle s hs R)
  obtain ⟨hfi, hfb⟩ := integrable_depth_tail hf (by positivity : 0 ≤ 2 * C) hκ
    (fun s hs => hbf s hs) 0 le_rfl
  simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one] at hfb
  have hgi (R : ℕ) : IntegrableOn (g R) (Ioi 0) := (integrable_depth_tail (hg R) hC hκ (hb R) 0 le_rfl).1
  refine ⟨hfi, hfb, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  let K := (Real.sqrt C + Real.sqrt (2 * C)) / (1 - Real.exp (-(κ / 2)))
  have hzero : Tendsto (fun s : ℝ => K * Real.exp (-(κ * s / 2))) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (show 0 < κ / 2 by positivity))
    simpa [Function.comp_def, mul_div_assoc, div_mul_eq_mul_div, mul_zero] using hh.const_mul K
  obtain ⟨s, hs, hsmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hzero.eventually_lt_const (show 0 < ε / 2 by positivity))).exists
  have hl' : Tendsto (fun R => Real.sqrt (∫ t in Ioi (0 : ℝ), ‖g R t - f t‖ ^ 2) *
      Real.sqrt (max (s - 0) 0)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.sqrt_zero, zero_mul] using
      ((Real.continuous_sqrt.tendsto (0 : ℝ)).comp hl).mul_const (Real.sqrt (max (s - 0) 0))
  filter_upwards [hl'.eventually_lt_const (show 0 < ε / 2 by positivity)] with R hR
  rw [dist_eq_norm, ← integral_sub (hgi R) hfi]
  let d := fun t => g R t - f t
  have hdi : IntegrableOn d (Ioi 0) := (hgi R).sub hfi
  have hdLp : MemLp d 2 (volume.restrict (Ioi (0 : ℝ))) := (hg R).sub hf
  have hss : Ioc (0 : ℝ) s ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have hst : Ioi s ⊆ Ioi 0 := Ioi_subset_Ioi hs
  have hnorm := norm_integral_le_integral_norm d (μ := volume.restrict (Ioi (0 : ℝ)))
  have hu := setIntegral_union (Ioc_disjoint_Ioi (le_refl s)) measurableSet_Ioi
    ((hdi.mono_set hss).norm) ((hdi.mono_set hst).norm)
  rw [Ioc_union_Ioi_eq_Ioi hs] at hu
  have hlocal := (depth_interval (hdLp.mono_measure (Measure.restrict_mono hss le_rfl))).2
  have hlocal' : (∫ t in Ioc 0 s, ‖d t‖) < ε / 2 := by
    refine (hlocal.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))).trans_lt hR
    exact setIntegral_mono_set (hdLp.integrable_norm_pow (p := 2) (by decide))
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ ht => hss ht)
  have htail : (∫ t in Ioi s, ‖d t‖) < ε / 2 := by
    have hb₁ := (integrable_depth_tail (hg R) hC hκ (hb R) s hs).2
    have hb₂ := (integrable_depth_tail hf (by positivity : 0 ≤ 2 * C) hκ
      (fun t ht => hbf t ht) s hs).2
    have hi := integral_mono ((hdi.mono_set hst).norm)
      (((hgi R).mono_set hst).norm.add (hfi.mono_set hst).norm)
      (fun t => norm_sub_le (g R t) (f t))
    simp only [Pi.add_apply] at hi
    rw [integral_add ((hgi R).mono_set hst).norm (hfi.mono_set hst).norm] at hi
    refine (hi.trans (add_le_add hb₁ hb₂)).trans_lt ?_
    convert hsmall using 1
    ring
  exact hnorm.trans_lt (hu.trans_lt (by linarith))

end BoundaryLayers.RationalLimit
