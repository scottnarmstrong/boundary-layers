/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Rescale
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Smooth volume tests for PROOF §8.2 and SZ16 L3769–3778.
The contraction uses the convex domain of AKMP L172–176. -/

open MeasureTheory Set Filter Metric Function
open scoped BigOperators ContDiff Convolution Topology

noncomputable section

namespace BoundaryLayers

private theorem volumeMean_open {d : ℕ} (Ω : Domain d) : IsOpen Ω.interior := by
  obtain ⟨ρ, hρ, hD, _⟩ := Ω.definingFunction
  rw [hD]
  exact isOpen_lt hρ.continuous continuous_const

private theorem volumeMean_compact_integrable {d : ℕ} (Ω : Domain d)
    {f : Point d → ℝ} (hf : Continuous f) : Integrable f (bulk Ω) :=
  (hf.continuousOn.integrableOn_compact Ω.bounded.isCompact_closure).mono_set subset_closure

private theorem volumeMean_coord_contDiff {d : ℕ} {f : Point d → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin d) : ContDiff ℝ ∞ (derivCoord i f) := by
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

private def volumeMean_convolution {d : ℕ} (φ : ContDiffBump (0 : Point d))
    (f : Point d → ℝ) : Point d → ℝ :=
  f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ.normed volume

private theorem volumeMean_convolution_smooth {d : ℕ}
    (φ : ContDiffBump (0 : Point d)) {f : Point d → ℝ} (hf : Integrable f) :
    ContDiff ℝ ∞ (volumeMean_convolution φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_right _ hf.locallyIntegrable φ.contDiff_normed

private theorem volumeMean_convolution_deriv {d : ℕ} {Ω : Domain d}
    {h : Point d → ℝ} {Dh : Fin d → Point d → ℝ} (hh : CellWOneTest Ω h Dh)
    (φ : ContDiffBump (0 : Point d)) (x : Point d)
    (hx : closedBall x φ.rOut ⊆ Ω.interior) (i : Fin d) :
    derivCoord i (volumeMean_convolution φ (Ω.interior.indicator h)) x =
      volumeMean_convolution φ (Ω.interior.indicator (Dh i)) x := by
  let k : Point d → ℝ := φ.normed volume
  let ψ : Point d → ℝ := fun y => k (x - y)
  let f : Point d → ℝ := Ω.interior.indicator h
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hD := (volumeMean_open Ω).measurableSet
  have hf : Integrable f := (integrable_indicator_iff hD).mpr hh.1
  have hk : ContDiff ℝ ∞ k := φ.contDiff_normed
  have hkc : HasCompactSupport k := φ.hasCompactSupport_normed
  have hψ : ContDiff ℝ ∞ ψ := hk.comp (contDiff_const.sub contDiff_id)
  have hψs : tsupport ψ ⊆ closedBall x φ.rOut := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have hy' : x - y ∈ support k := hy
    rw [φ.support_normed_eq, mem_ball_zero_iff] at hy'
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hy'.le
  have hψc : HasCompactSupport ψ :=
    (isCompact_closedBall x φ.rOut).of_isClosed_subset isClosed_closure hψs
  have hneg (y : Point d) : derivCoord i ψ y = -derivCoord i k (x - y) := by
    have hd := ((hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id y))
    have hc := ((hk.differentiable (by simp) (x - y)).hasFDerivAt.comp y hd)
    change fderiv ℝ (k ∘ (x - ·)) y (basis i) = _
    simp [derivCoord, hc.fderiv]
  have hder := (hkc.hasFDerivAt_convolution_right L hf.locallyIntegrable
    (hk.of_le (by simp)) x).fderiv
  have hint : Integrable (fun y => L.precompR (Point d) (f y) (fderiv ℝ k (x - y))) :=
    (hkc.fderiv ℝ).convolutionExists_right (L.precompR (Point d)) hf.locallyIntegrable
      (hk.continuous_fderiv (by simp)) x
  change fderiv ℝ (f ⋆[L, volume] k) x (basis i) = _
  rw [hder, convolution_def, ContinuousLinearMap.integral_apply hint]
  change (∫ y, f y * derivCoord i k (x - y)) =
    ∫ y, Ω.interior.indicator (Dh i) y * ψ y
  rw [show (fun y => f y * derivCoord i k (x - y)) =
      Ω.interior.indicator (fun y => h y * derivCoord i k (x - y)) by
    funext y
    exact (indicator_mul_left _ h (fun y => derivCoord i k (x - y))).symm]
  simp only [← indicator_mul_left, integral_indicator hD]
  have hw := hh.2.2 ψ hψ hψc (hψs.trans hx) i
  simp only [hneg, mul_neg, integral_neg, neg_inj] at hw
  exact hw

private def volumeMean_contract {d : ℕ} (p : Point d) (s : ℝ) (x : Point d) : Point d :=
  (1 - s) • x + s • p

private theorem volumeMean_contract_ball {d : ℕ} (Ω : Domain d)
    {p x : Point d} {r s : ℝ} (hp : ball p r ⊆ Ω.interior) (hx : x ∈ Ω.interior)
    (hs : 0 < s) (hs' : s ≤ 1) :
    ball (volumeMean_contract p s x) (s * r) ⊆ Ω.interior := by
  intro y hy
  let z := p + s⁻¹ • (y - volumeMean_contract p s x)
  have hz : z ∈ ball p r := by
    rw [mem_ball_iff_norm] at hy ⊢
    dsimp [z]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
    exact (inv_mul_lt_iff₀ hs).mpr hy
  have he : (1 - s) • x + s • z = y := by
    rw [show s • z = s • p + (y - volumeMean_contract p s x) by
      rw [show z = p + s⁻¹ • (y - volumeMean_contract p s x) by rfl,
        smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]]
    rw [← add_assoc]
    change volumeMean_contract p s x + (y - volumeMean_contract p s x) = y
    abel
  rw [← he]
  exact Ω.convex hx (hp hz) (sub_nonneg.mpr hs') hs.le (sub_add_cancel _ _)

private theorem volumeMean_contract_integral {d : ℕ} (Ω : Domain d) (p : Point d)
    {s : ℝ} (hs : s < 1 / 2) {f : Point d → ℝ} (hf : Integrable f) :
    Integrable (fun x => f (volumeMean_contract p s x)) (bulk Ω) ∧
    (∫ x, ‖f (volumeMean_contract p s x)‖ ∂bulk Ω) ≤ 2 ^ d * ∫ x, ‖f x‖ := by
  have ht : 0 < 1 - s := by linarith
  have hi : Integrable (fun x => f (volumeMean_contract p s x)) :=
    (hf.comp_add_right (s • p)).comp_smul ht.ne'
  refine ⟨hi.integrableOn, (setIntegral_le_integral hi.norm (ae_of_all _ fun _ => norm_nonneg _)).trans ?_⟩
  change (∫ x, ‖f ((1 - s) • x + s • p)‖) ≤ _
  rw [Measure.integral_comp_smul_of_nonneg volume (fun y => ‖f (y + s • p)‖) _
    (hR := ht.le), integral_add_right_eq_self (s • p) (f := fun y => ‖f y‖)]
  have hc : ((1 - s) ^ Module.finrank ℝ (Point d))⁻¹ ≤ (2 : ℝ) ^ d := by
    rw [finrank_euclideanSpace, Fintype.card_fin, ← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr ht.le) (by
      have hi : (2 : ℝ)⁻¹ ≤ 1 - s := by norm_num; linarith
      exact (inv_le_comm₀ ht (by norm_num)).2 hi) _
  exact mul_le_mul_of_nonneg_right hc (integral_nonneg fun _ => norm_nonneg _)

private theorem volumeMean_convolution_norm {d : ℕ} (φ : ContDiffBump (0 : Point d))
    {f : Point d → ℝ} (hf : Integrable f) :
    (∫ x, ‖volumeMean_convolution φ f x‖) ≤ ∫ x, ‖f x‖ := by
  let k := φ.normed volume
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hineq (x : Point d) : ‖volumeMean_convolution φ f x‖ ≤
      ((fun y => ‖f y‖) ⋆[L, volume] k) x := by
    change ‖∫ y, f y * k (x - y)‖ ≤ ∫ y, ‖f y‖ * k (x - y)
    exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
      (ae_of_all _ fun y => by
        change ‖f y * k (x - y)‖ = _
        rw [norm_mul, Real.norm_of_nonneg (φ.nonneg_normed _)]))
  calc
    (∫ x, ‖volumeMean_convolution φ f x‖) ≤ ∫ x, ((fun y => ‖f y‖) ⋆[L, volume] k) x :=
      integral_mono (hf.integrable_convolution L φ.integrable_normed).norm
        (hf.norm.integrable_convolution L φ.integrable_normed) hineq
    _ = ∫ x, ‖f x‖ := by
      rw [integral_convolution L hf.norm φ.integrable_normed, φ.integral_normed]
      exact mul_one _

private theorem volumeMean_convolution_sub {d : ℕ} (φ : ContDiffBump (0 : Point d))
    {f g : Point d → ℝ} (hf : Integrable f) (hg : Integrable g) :
    volumeMean_convolution φ (f - g) =
      volumeMean_convolution φ f - volumeMean_convolution φ g := by
  funext x
  let L := ContinuousLinearMap.mul ℝ ℝ
  let k := φ.normed volume
  have hi (u : Point d → ℝ) (hu : Integrable u) :
      Integrable (fun y => u y * k (x - y)) := by
    change Integrable (fun y => L (u y) (k (x - y))) volume
    exact (φ.hasCompactSupport_normed.convolutionExists_right L hu.locallyIntegrable
      φ.continuous_normed x).integrable
  change (∫ y, (f y - g y) * k (x - y)) =
    (∫ y, f y * k (x - y)) - ∫ y, g y * k (x - y)
  simp_rw [sub_mul]
  exact integral_sub (hi f hf) (hi g hg)

private theorem volumeMean_convolution_point {d : ℕ} (Ω : Domain d) (p : Point d)
    {g : Point d → ℝ} (hg : Integrable g) {s : ℝ} (hspos : 0 < s)
    {φ : ContDiffBump (0 : Point d)} (hφ : φ.rOut ≤ s) {R η b : ℝ}
    (hR : Ω.interior ⊆ ball p R) (hs₂ : s * (max R 0 + 1) < η) (hb : 0 ≤ b)
    (hgc : ∀ ⦃a c : Point d⦄, dist a c < η → dist (g a) (g c) < b)
    (x : Point d) (hx : x ∈ Ω.interior) :
    ‖volumeMean_convolution φ g (volumeMean_contract p s x) - g x‖ ≤ b := by
  let T := volumeMean_contract p s
  let A := max R 0 + 1
  have hTx : dist (T x) x = s * dist x p := by
    rw [dist_eq_norm, dist_eq_norm]
    have heq : T x - x = s • (p - x) := by
      dsimp [T, volumeMean_contract]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [heq, norm_smul, Real.norm_of_nonneg hspos.le, norm_sub_rev]
  have hc := dist_convolution_le (μ := (volume : Measure (Point d)))
    (x₀ := T x) (z₀ := g x) hb φ.support_normed_eq.subset
    φ.nonneg_normed φ.integral_normed hg.aestronglyMeasurable
    (fun y hy => (hgc (show dist y x < η from
      calc
        dist y x ≤ dist y (T x) + dist (T x) x := dist_triangle _ _ _
        _ ≤ s * A := by
          rw [hTx]
          have hy' : dist y (T x) < φ.rOut := hy
          have hx' : dist x p < R := hR hx
          have hm := mul_le_mul_of_nonneg_left (hx'.le.trans (le_max_left R 0)) hspos.le
          dsimp [A]
          rw [mul_add, mul_one]
          linarith [hy'.le.trans hφ]
        _ < η := hs₂)).le)
  rw [convolution_lsmul] at hc
  rw [← dist_eq_norm, volumeMean_convolution, convolution_mul_swap]
  simp_rw [mul_comm (g _)]
  exact hc

private theorem volumeMean_convolution_error {d : ℕ} (Ω : Domain d) (p : Point d)
    {s : ℝ} (hs₁ : s < 1 / 2) {f g : Point d → ℝ} (hf : Integrable f) (hg : Integrable g) (hgc : Continuous g)
    {e : ℝ} (hfg : (∫ x, ‖f x - g x‖) ≤ e) {φ : ContDiffBump (0 : Point d)}
    {b : ℝ} (hclose : ∀ x ∈ Ω.interior,
      ‖volumeMean_convolution φ g (volumeMean_contract p s x) - g x‖ ≤ b) :
    (∫ x, ‖volumeMean_convolution φ f (volumeMean_contract p s x) - f x‖ ∂bulk Ω) ≤
      (2 : ℝ) ^ d * e + b * (bulk Ω).real univ + e := by
  let T := volumeMean_contract p s
  let K : ℝ := 2 ^ d
  have hK : 0 ≤ K := by positivity
  have hfgc := (hf.sub hg).integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) φ.integrable_normed
  have hfirst := volumeMean_contract_integral Ω p hs₁ hfgc
  have hfirst' : Integrable (fun x => volumeMean_convolution φ (f - g) (T x)) (bulk Ω) :=
    hfirst.1
  have hT : Continuous T := (continuous_id.const_smul (1 - s)).add
    (continuous_const : Continuous (fun _ : Point d => s • p))
  have hsecond : Integrable (fun x => volumeMean_convolution φ g (T x) - g x) (bulk Ω) :=
    volumeMean_compact_integrable Ω (((volumeMean_convolution_smooth φ hg).continuous.comp hT).sub hgc)
  have hthird : Integrable (fun x => g x - f x) (bulk Ω) := (hg.sub hf).integrableOn
  have hmiddle : (∫ x, ‖volumeMean_convolution φ g (T x) - g x‖ ∂bulk Ω) ≤
      b * (bulk Ω).real univ := by
    have : IsFiniteMeasure (bulk Ω) :=
      ⟨by rw [bulk, Measure.restrict_apply_univ]; exact Ω.bounded.measure_lt_top⟩
    calc
      _ ≤ ∫ _ : Point d, b ∂bulk Ω :=
        integral_mono_ae hsecond.norm (integrable_const b)
          ((ae_restrict_iff' (volumeMean_open Ω).measurableSet).mpr (ae_of_all _ hclose))
      _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]
  have hlast : (∫ x, ‖g x - f x‖ ∂bulk Ω) ≤ e := by
    have heq (x : Point d) : ‖g x - f x‖ = ‖f x - g x‖ := norm_sub_rev _ _
    simp_rw [heq]
    exact (setIntegral_le_integral (hf.sub hg).norm (ae_of_all _ fun _ => norm_nonneg _)).trans hfg
  have hbound : (∫ x, ‖volumeMean_convolution φ (f - g) (T x)‖ ∂bulk Ω) ≤ K * e :=
    hfirst.2.trans (mul_le_mul_of_nonneg_left
      ((volumeMean_convolution_norm φ (hf.sub hg)).trans hfg) hK)
  have hsum (x : Point d) :
      volumeMean_convolution φ f (T x) - f x =
        volumeMean_convolution φ (f - g) (T x) +
          (volumeMean_convolution φ g (T x) - g x) + (g x - f x) := by
    rw [volumeMean_convolution_sub φ hf hg, Pi.sub_apply]
    ring
  show (∫ x, ‖volumeMean_convolution φ f (T x) - f x‖ ∂bulk Ω) ≤
      K * e + b * (bulk Ω).real univ + e
  rw [integral_congr_ae (ae_of_all _ fun x => congrArg norm (hsum x))]
  calc
    _ ≤ ∫ x, (‖volumeMean_convolution φ (f - g) (T x)‖ +
        ‖volumeMean_convolution φ g (T x) - g x‖ + ‖g x - f x‖) ∂bulk Ω :=
      integral_mono ((hfirst'.add hsecond).add hthird).norm
        ((hfirst'.norm.add hsecond.norm).add hthird.norm) (fun x =>
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
    _ ≤ _ := by
      have h12 : Integrable (fun x => ‖volumeMean_convolution φ (f - g) (T x)‖ +
          ‖volumeMean_convolution φ g (T x) - g x‖) (bulk Ω) :=
        hfirst'.norm.add hsecond.norm
      rw [integral_add h12 hthird.norm, integral_add hfirst'.norm hsecond.norm]
      exact add_le_add (add_le_add hbound hmiddle) hlast

private theorem volumeMean_convolution_close {d : ℕ} (Ω : Domain d) (p : Point d)
    {f : Point d → ℝ} (hf : Integrable f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ φ : ContDiffBump (0 : Point d), φ.rOut ≤ s →
      (∫ x, ‖volumeMean_convolution φ f (volumeMean_contract p s x) - f x‖ ∂bulk Ω) < ε := by
  let K : ℝ := 2 ^ d
  have hK : 0 ≤ K := by positivity
  let e := ε / (4 * (K + 1))
  have he : 0 < e := by positivity
  obtain ⟨g, hgcs, hfg, hgc, hg⟩ := hf.exists_hasCompactSupport_integral_sub_le he
  have hvol : 0 ≤ (bulk Ω).real univ := ENNReal.toReal_nonneg
  let b := ε / (4 * ((bulk Ω).real univ + 1))
  have hb : 0 < b := by positivity
  have hguc := hgcs.uniformContinuous_of_continuous hgc
  obtain ⟨η, hη, hgc'⟩ := Metric.uniformContinuous_iff.mp hguc b hb
  obtain ⟨R, hR⟩ := Ω.bounded.subset_ball p
  let A := max R 0 + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hevent : ∀ᶠ s : ℝ in 𝓝[>] 0, s < min (1 / 2) (η / A) :=
    (eventually_lt_nhds (show (0 : ℝ) < min (1 / 2) (η / A) by positivity)).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hevent, self_mem_nhdsWithin] with s hs hspos
  have hspos : 0 < s := hspos
  have hs₁ := (lt_min_iff.mp hs).1
  have hs₂ := (lt_div_iff₀ hA).mp (lt_min_iff.mp hs).2
  intro φ hφ
  have hclose := volumeMean_convolution_point Ω p hg hspos hφ hR hs₂ hb.le hgc'
  have hle := volumeMean_convolution_error Ω p hs₁ hf hg hgc hfg hclose
  apply hle.trans_lt
  have heq : K * e + e = ε / 4 := by
    dsimp [e]
    field_simp
  have hb' : b * (bulk Ω).real univ ≤ ε / 4 := by
    dsimp [b]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  linarith

private theorem volumeMean_contract_smooth {d : ℕ} (p : Point d) (s : ℝ) :
    ContDiff ℝ ∞ (volumeMean_contract p s) :=
  (contDiff_id.const_smul _).add contDiff_const

private theorem volumeMean_contract_deriv {d : ℕ} (p : Point d) (s : ℝ)
    {u : Point d → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin d) (x : Point d) :
    derivCoord i (u ∘ volumeMean_contract p s) x =
      (1 - s) * derivCoord i u (volumeMean_contract p s x) := by
  have ht : HasFDerivAt (volumeMean_contract p s)
      ((1 - s) • ContinuousLinearMap.id ℝ (Point d)) x :=
    ((hasFDerivAt_id x).const_smul (1 - s)).add_const (s • p)
  have hd := ((hu.differentiable (by simp) (volumeMean_contract p s x)).hasFDerivAt.comp x ht)
  rw [derivCoord, hd.fderiv]
  simp [derivCoord]

private theorem volumeMean_indicator_close {d : ℕ} (Ω : Domain d) (p : Point d)
    {f : Point d → ℝ} (hf : Integrable f (bulk Ω)) {e : ℝ} (he : 0 < e) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ φ : ContDiffBump (0 : Point d), φ.rOut ≤ s →
      (∫ x, |volumeMean_convolution φ (Ω.interior.indicator f) (volumeMean_contract p s x) -
        f x| ∂bulk Ω) < e := by
  have hD := (volumeMean_open Ω).measurableSet
  have hi : Integrable (Ω.interior.indicator f) := (integrable_indicator_iff hD).2 hf
  filter_upwards [volumeMean_convolution_close Ω p hi he] with s hs
  intro φ hφ
  convert hs φ hφ using 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hD] with x hx
  rw [indicator_of_mem hx, Real.norm_eq_abs]

private theorem volumeMean_weight_error {d : ℕ} (Ω : Domain d) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1) {u f : Point d → ℝ}
    (hu : Integrable u (bulk Ω)) (hf : Integrable f (bulk Ω)) :
    (∫ x, |(1 - s) * u x - f x| ∂bulk Ω) ≤
      (∫ x, |u x - f x| ∂bulk Ω) + s * ∫ x, |f x| ∂bulk Ω := by
  have hi : Integrable (fun x => |u x - f x|) (bulk Ω) := (hu.sub hf).abs
  have hf' := hf.abs.const_mul s
  rw [← integral_const_mul, ← integral_add hi hf']
  apply integral_mono ((hu.const_mul (1 - s)).sub hf).abs (hi.add hf')
  intro x
  change |(1 - s) * u x - f x| ≤ |u x - f x| + s * |f x|
  rw [show (1 - s) * u x - f x = (1 - s) * (u x - f x) + (-s) * f x by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs'), abs_neg, abs_of_nonneg hs]
  have hcoef : 1 - s ≤ 1 := sub_le_self _ hs
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hcoef) le_rfl

/-- Contract into the convex domain and use compactly supported mollifier tests. -/
public theorem CellWOneApproximation.proof : CellWOneApproximation.Stmt := by
  intro d Ω h Dh hh δ hδ
  obtain ⟨p, hp⟩ := Ω.nonempty
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (volumeMean_open Ω) p hp
  let e := δ / (2 * ((d : ℝ) + 2))
  have he : 0 < e := by positivity
  have hD := (volumeMean_open Ω).measurableSet
  have hi : Integrable (Ω.interior.indicator h) := (integrable_indicator_iff hD).2 hh.1
  have hDi (i : Fin d) : Integrable (Ω.interior.indicator (Dh i)) :=
    (integrable_indicator_iff hD).2 (hh.2.1 i)
  have hclose := volumeMean_indicator_close Ω p hh.1 he
  have hdclose := eventually_all.2 (fun i : Fin d => volumeMean_indicator_close Ω p (hh.2.1 i) he)
  have hw : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ i, s * (∫ x, |Dh i x| ∂bulk Ω) < e := by
    apply eventually_all.2
    intro i
    have ht : Tendsto (fun s : ℝ => s * (∫ x, |Dh i x| ∂bulk Ω)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [id_eq, zero_mul] using
        ((continuous_id.mul_const (∫ x, |Dh i x| ∂bulk Ω)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds : Tendsto _ (𝓝[>] (0 : ℝ)) _)
    exact ht.eventually (eventually_lt_nhds he)
  have hs₁ : ∀ᶠ s : ℝ in 𝓝[>] 0, s < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hspos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, hs₁, hs₀, hd₀, hw₀⟩ :=
    (hspos.and (hs₁.and (hclose.and (hdclose.and hw)))).exists
  let ρ := s * min 1 r / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let φ : ContDiffBump (0 : Point d) :=
    ⟨ρ / 2, ρ, by positivity, by linarith⟩
  have hφ : φ.rOut ≤ s := by
    change ρ ≤ s
    dsimp [ρ]
    linarith [mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) r) hs.le]
  have hφr : φ.rOut < s * r := by
    change ρ < s * r
    dsimp [ρ]
    linarith [mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) r) hs.le, mul_pos hs hr]
  let T := volumeMean_contract p s
  let v := volumeMean_convolution φ (Ω.interior.indicator h) ∘ T
  have hv := (volumeMean_convolution_smooth φ hi).comp (volumeMean_contract_smooth p s)
  refine ⟨v, hv, volumeMean_compact_integrable Ω hv.continuous,
    fun i => volumeMean_compact_integrable Ω (volumeMean_coord_contDiff hv i).continuous, ?_⟩
  have hvd (i : Fin d) (x : Point d) (hx : x ∈ Ω.interior) :
      derivCoord i v x = (1 - s) *
        volumeMean_convolution φ (Ω.interior.indicator (Dh i)) (T x) := by
    rw [volumeMean_contract_deriv p s (volumeMean_convolution_smooth φ hi) i x]
    rw [volumeMean_convolution_deriv hh φ (T x) _ i]
    exact (closedBall_subset_ball hφr).trans (volumeMean_contract_ball Ω hball hx hs hs₁.le)
  have herr (i : Fin d) : (∫ x, |derivCoord i v x - Dh i x| ∂bulk Ω) ≤ 2 * e := by
    let u := volumeMean_convolution φ (Ω.interior.indicator (Dh i)) ∘ T
    have hu := volumeMean_compact_integrable Ω
      ((volumeMean_convolution_smooth φ (hDi i)).comp (volumeMean_contract_smooth p s)).continuous
    have heq : (∫ x, |derivCoord i v x - Dh i x| ∂bulk Ω) =
        (∫ x, |(1 - s) * u x - Dh i x| ∂bulk Ω) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hD] with x hx
      rw [hvd i x hx]
      rfl
    rw [heq]
    exact (volumeMean_weight_error Ω hs.le hs₁.le hu (hh.2.1 i)).trans (by
      have ha := hd₀ i φ hφ
      have hb := hw₀ i
      change (∫ x, |u x - Dh i x| ∂bulk Ω) < e at ha
      linarith)
  have htotal := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => herr i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htotal
  have hval : (∫ x, |v x - h x| ∂bulk Ω) < e := hs₀ φ hφ
  have heq : 2 * ((d : ℝ) + 2) * e = δ := by
    dsimp [e]
    exact mul_div_cancel₀ _ (by positivity)
  linarith

end BoundaryLayers
