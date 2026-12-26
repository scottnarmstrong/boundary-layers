/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Data.Surface
import BoundaryLayers.Proofs.Dio.InverseMomentAndSampling.Main
import BoundaryLayers.Proofs.Data.MorreyAndAgreementAtGoodPoints.Morrey
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-! The continuous boundary representative in SZ17 L302–304, with agreement
at every good point using the tail and surface density from AKMP L507–525,
L633–637 and SZ16 L2722–2746. -/

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

noncomputable section

namespace BoundaryLayers

private theorem tendsto_rpow_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun j => f j ^ a) atTop (𝓝 0) := by
  simpa only [Real.zero_rpow ha.ne', Function.comp_def] using
    (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.comp hf

private theorem agree_at_good {d : ℕ} {ι : Type*} [Fintype ι] (Ω : Domain d) (hd : 2 ≤ d)
    {α γ B H : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hγ1 : γ < 1) (hB : 0 ≤ B) (hH : 0 ≤ H)
    {u v : Point d → Vec ι} (hu : DataTwoPointBound Ω γ u B) (hv : DataHolderBound Ω α v H)
    (he : v =ᵐ[surface Ω] u) (x : Point d) (hx : x ∈ boundary Ω) (hk : 0 < boundaryKappa Ω x) :
    v x = u x := by
  obtain ⟨c, hc, hs⟩ := DioGoodSample.proof hd Ω
  let r := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hr1 (j : ℕ) : r j ≤ 1 := by
    dsimp [r]
    exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he' : ∀ᵐ y ∂surface Ω, y ∈ {y | v y = u y} := he
  choose z hz hdelt hcert using fun j => hs {y | v y = u y} he' x hx (r j) (hr j) (hr1 j)
  have huest (j : ℕ) : ‖u x - u (z j)‖ ≤
      B * (boundaryKappa Ω x ^ (-γ) * r j + c ^ (-γ) * r j ^ (1 - γ)) := by
    have hcj := mul_pos hc (hr j)
    have hkj := hcj.trans_le (hcert j)
    have hpow := Real.rpow_le_rpow_of_nonpos hcj (hcert j) (neg_nonpos.mpr hγ.le)
    calc
      _ ≤ B * dist x (z j) * (boundaryKappa Ω x ^ (-γ) + boundaryKappa Ω (z j) ^ (-γ)) :=
        hu.2 x hx hk (z j) (hz j).1 hkj
      _ ≤ B * r j * (boundaryKappa Ω x ^ (-γ) + (c * r j) ^ (-γ)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hdelt j).le hB)
          (add_le_add_right hpow _) (by positivity) (by positivity)
      _ = _ := by
        rw [Real.mul_rpow hc.le (hr j).le, show (1 - γ) = 1 + (-γ) by ring,
          Real.rpow_add (hr j), Real.rpow_one]
        ring
  have hvest (j : ℕ) : ‖v x - v (z j)‖ ≤ H * r j ^ α :=
    (hv x hx (z j) (hz j).1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (hdelt j).le hα.le) hH)
  have ht : Tendsto (fun j => H * r j ^ α +
      B * (boundaryKappa Ω x ^ (-γ) * r j + c ^ (-γ) * r j ^ (1 - γ))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using ((tendsto_rpow_zero hr0 hα).const_mul H).add
      (((hr0.const_mul (boundaryKappa Ω x ^ (-γ))).add
        ((tendsto_rpow_zero hr0 (sub_pos.mpr hγ1)).const_mul (c ^ (-γ)))).const_mul B)
  have hle : ‖v x - u x‖ ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds ht fun j => by
    have hj : v (z j) = u (z j) := (hz j).2
    rw [show v x - u x = (v x - v (z j)) + (u (z j) - u x) by rw [hj]; abel]
    exact (norm_add_le _ _).trans (add_le_add (hvest j)
      ((norm_sub_rev (u (z j)) (u x)).trans_le (huest j)))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

private theorem choose_exponent {d : ℕ} (hd : 2 ≤ d) {α γ : ℝ} (hα0 : 0 < α) (hα : α < 1) (hγ : 0 < γ)
    (hγ' : γ < min (1 / 2) (1 - α)) :
    ∃ p : ℝ, 2 ≤ p ∧ (d : ℝ) - 1 < p ∧ γ * p < (d : ℝ) - 1 ∧
      α < 1 - ((d : ℝ) - 1) / p := by
  let b : ℝ := (d : ℝ) - 1
  have hb : 1 ≤ b := by dsimp [b]; exact le_sub_iff_add_le.mpr (by exact_mod_cast hd)
  have h2 := hγ'.trans_le (min_le_left _ _)
  have h1 := hγ'.trans_le (min_le_right _ _)
  have hα' : 0 < 1 - α := sub_pos.mpr hα
  have hh : max 2 (b / (1 - α)) < b / γ := by
    apply max_lt
    · exact (lt_div_iff₀ hγ).mpr (by linarith)
    · exact div_lt_div_of_pos_left (by linarith) hγ h1
  obtain ⟨p, hpl, hpu⟩ := exists_between hh
  have hp : 2 < p := (le_max_left _ _).trans_lt hpl
  have hpA : b / (1 - α) < p := (le_max_right _ _).trans_lt hpl
  have hpB := (div_lt_iff₀ hα').mp hpA
  refine ⟨p, hp.le, ?_, ?_, ?_⟩
  · have hb' : b ≤ b / (1 - α) := by
      rw [le_div_iff₀ hα']
      nlinarith [mul_nonneg (show 0 ≤ b by linarith) hα0.le]
    exact hb'.trans_lt hpA
  · rw [mul_comm]
    exact (lt_div_iff₀ hγ).mp hpu
  · have := (div_lt_iff₀ (by linarith : 0 < p)).mpr (show b < (1 - α) * p by linarith)
    linarith

private theorem compact_limit {d : ℕ} {ι : Type*} [Fintype ι] (Ω : Domain d) (hd : 2 ≤ d)
    (hboundary : (boundary Ω).Nonempty) {α H : ℝ} (hα : 0 < α) (hH : 0 ≤ H)
    {u : Point d → Vec ι} {w : ℕ → Point d → Vec ι}
    (hw : ∀ j, ContinuousOn (w j) (boundary Ω))
    (hmod : ∀ j, DataHolderBound Ω α (w j) H)
    (he : ∀ j, MemLp (w j - u) 2 (surface Ω))
    (ht : Tendsto (fun j => normLp 2 (surface Ω) (w j - u)) atTop (𝓝 0)) :
    ∃ v : Point d → Vec ι, v =ᵐ[surface Ω] u ∧ DataHolderBound Ω α v H := by
  have hexp : exponent 2 = 2 := by norm_num [exponent]
  have hLp : Tendsto (fun j => eLpNorm (w j - u) 2 (surface Ω)) atTop (𝓝 0) := by
    apply (ENNReal.tendsto_toReal_zero_iff (fun j => (he j).eLpNorm_ne_top)).1
    simpa only [normLp, ← toReal_eLpNorm, hexp] using ht
  obtain ⟨σ, _, hσ⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hLp).exists_seq_tendsto_ae
  obtain ⟨x₀, hx₀⟩ := hboundary
  obtain ⟨_, _, hs⟩ := DioGoodSample.proof hd Ω
  obtain ⟨x, hx, _, _⟩ := hs {y | Tendsto (fun j => w (σ j) y) atTop (𝓝 (u y))}
    hσ x₀ hx₀ 1 zero_lt_one le_rfl
  have hxt : Tendsto (fun j => w (σ j) x) atTop (𝓝 (u x)) := hx.2
  obtain ⟨B, hB⟩ := (isBounded_range_of_tendsto _ hxt).exists_norm_le
  have hbnd := Ω.bounded.closure.subset (frontier_subset_closure (s := Ω.interior))
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 hbnd
  let : CompactSpace (boundary Ω) := isCompact_iff_compactSpace.1
    (hbnd.isCompact_closure.of_isClosed_subset isClosed_frontier subset_closure)
  let f (j : ℕ) : BoundedContinuousFunction (boundary Ω) (Vec ι) :=
    BoundedContinuousFunction.mkOfCompact ⟨(boundary Ω).domRestrict (w (σ j)), continuousOn_iff_continuous_domRestrict.1 (hw _)⟩
  have hF (j : ℕ) (y z : boundary Ω) : dist (f j y) (f j z) ≤ H * dist y z ^ α := by
    change dist (w (σ j) y) (w (σ j) z) ≤ H * dist (y : Point d) (z : Point d) ^ α
    rw [dist_eq_norm (w (σ j) y)]
    exact hmod _ _ y.property _ z.property
  have hmod0 : Tendsto (fun r : ℝ => H * r ^ α) (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hα.ne', mul_zero] using
      ((Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.const_mul H)
  have heq : Equicontinuous (fun g : range f => (g.1 : (boundary Ω) → Vec ι)) :=
    Metric.equicontinuous_of_continuity_modulus _ hmod0 _ fun y z ⟨g, hg⟩ => by
      obtain ⟨j, rfl⟩ := hg
      exact hF j y z
  let R := B + H * D ^ α
  have hR (g : BoundedContinuousFunction (boundary Ω) (Vec ι)) (y : boundary Ω) (hg : g ∈ range f) :
      g y ∈ closedBall 0 R := by
    obtain ⟨j, rfl⟩ := hg
    have hdist : dist y (⟨x, hx.1⟩ : boundary Ω) ≤ D := hD y.property hx.1
    rw [mem_closedBall, dist_zero_right]
    calc
      ‖f j y‖ ≤ ‖f j y - f j ⟨x, hx.1⟩‖ + ‖f j ⟨x, hx.1⟩‖ := by
        simpa only [sub_add_cancel] using norm_add_le (f j y - f j ⟨x, hx.1⟩) (f j ⟨x, hx.1⟩)
      _ ≤ _ := by
        rw [← dist_eq_norm]
        have hh := (hF j y ⟨x, hx.1⟩).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist hα.le) hH)
        exact (add_le_add hh (hB _ (mem_range_self j))).trans_eq (add_comm _ _)
  obtain ⟨g, _, τ, hτ, htτ⟩ := (BoundedContinuousFunction.arzela_ascoli (closedBall 0 R)
    (isCompact_closedBall _ _) (range f) hR heq).tendsto_subseq (fun j => subset_closure (mem_range_self j))
  classical
  let v := fun y : Point d => if hy : y ∈ boundary Ω then g ⟨y, hy⟩ else 0
  have hvg (y : Point d) (hy : y ∈ boundary Ω) : v y = g ⟨y, hy⟩ := by simp [v, hy]
  have ht_eval (y : boundary Ω) : Tendsto (fun j => f (τ j) y) atTop (𝓝 (g y)) :=
    (BoundedContinuousFunction.lipschitz_eval_const y).continuous.continuousAt.tendsto.comp htτ
  refine ⟨v, ?_, fun y hy z hz => ?_⟩
  · filter_upwards [hσ, ae_restrict_mem (isClosed_frontier.measurableSet :
      MeasurableSet (boundary Ω))] with y hy hyb
    rw [hvg y hyb]
    exact tendsto_nhds_unique (ht_eval ⟨y, hyb⟩) (hy.comp hτ.tendsto_atTop)
  · rw [hvg y hy, hvg z hz, ← dist_eq_norm]
    exact le_of_tendsto' ((ht_eval ⟨y, hy⟩).dist (ht_eval ⟨z, hz⟩)) (fun j => hF (τ j) ⟨y, hy⟩ ⟨z, hz⟩)

private theorem lower_holder_power {d : ℕ} {ι : Type*} [Fintype ι] (Ω : Domain d)
    {α β D H : ℝ} (hα : 0 < α) (hβ : α < β) (hH : 0 ≤ H)
    (hdiam : ∀ x ∈ boundary Ω, ∀ y ∈ boundary Ω, dist x y ≤ D)
    {u : Point d → Vec ι} (hu : DataHolderBound Ω β u H) :
    DataHolderBound Ω α u (H * D ^ (β - α)) := by
  intro x hx y hy
  have h := hdiam x hx y hy
  refine (hu x hx y hy).trans ?_
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with hz | hz
  · simp [← hz, Real.zero_rpow hα.ne', Real.zero_rpow (hα.trans hβ).ne']
  · calc
      _ = H * (dist x y ^ (β - α) * dist x y ^ α) := by
        rw [← Real.rpow_add hz, sub_add_cancel]
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow dist_nonneg h (sub_nonneg.mpr hβ.le)) (Real.rpow_nonneg dist_nonneg _)) hH

/-- Approximate in charts, take a compact limit, and sample at a fixed good point. -/
public theorem DataHolderFromPairs.of_inputs (hchart : DataChartMollify.Stmt) :
    DataHolderFromPairs.Stmt := by
  intro d Ω hd ι _ α γ hα hα1 hγ hγ'
  obtain ⟨p, hp, hdp, hgp, hpα⟩ := choose_exponent hd hα hα1 hγ hγ'
  obtain ⟨C₁, hC₁, happ⟩ := hchart Ω hd (ι := ι) p γ hp hγ hgp
  obtain ⟨C₂, hC₂, hmor⟩ := DataSmoothMorrey.proof Ω hd (ι := ι) p hp hdp
  let β := 1 - ((d : ℝ) - 1) / p
  obtain ⟨D₀, hD₀⟩ := Metric.isBounded_iff.1 (Ω.bounded.closure.subset
    (frontier_subset_closure (s := Ω.interior)))
  let D := max 1 D₀
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hdiam (x : Point d) (hx : x ∈ boundary Ω) (y : Point d) (hy : y ∈ boundary Ω) :
      dist x y ≤ D := (hD₀ hx hy).trans (le_max_right _ _)
  let C := (C₂ * (2 * C₁)) * D ^ (β - α)
  have hC : 0 < C := mul_pos (mul_pos hC₂ (mul_pos zero_lt_two hC₁)) (Real.rpow_pos_of_pos hD _)
  refine ⟨C, hC, fun u B hB hu => ?_⟩
  by_cases hb : (boundary Ω).Nonempty
  · obtain ⟨w, hw, hwp, he, ht⟩ := happ u B hB hu
    have hmod (j : ℕ) : DataHolderBound Ω α (w j) (C * B) := by
      have h := (hmor (w j) (hw j)).2.2
      have hle : DataHolderBound Ω β (w j) ((C₂ * (2 * C₁)) * B) := by
        intro x hx y hy
        refine (h x hx y hy).trans ?_
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg dist_nonneg _)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((add_le_add (hwp j).1.2 (hwp j).2.2).trans_eq (by ring)) hC₂.le
      rw [show C * B = (C₂ * (2 * C₁) * B) * D ^ (β - α) by dsimp [C]; ring]
      exact lower_holder_power Ω hα (show α < β from hpα) (mul_nonneg (by positivity) hB) hdiam hle
    have hwc (j : ℕ) : ContinuousOn (w j) (boundary Ω) := by
      obtain ⟨V, _, hV, hcd⟩ := hw j
      exact hcd.continuousOn.mono hV
    obtain ⟨v, hv, hvc⟩ := compact_limit Ω hd hb hα (mul_nonneg hC.le hB) hwc hmod he ht
    exact ⟨v, hv, agree_at_good Ω hd hα hγ
      ((hγ'.trans_le (min_le_left _ _)).trans (by norm_num)) hB (mul_nonneg hC.le hB) hu hvc hv, hvc⟩
  · exact ⟨u, Filter.EventuallyEq.rfl, fun _ _ _ => rfl,
      fun x hx => (hb ⟨x, hx⟩).elim⟩

end BoundaryLayers
