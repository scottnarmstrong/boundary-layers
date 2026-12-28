/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import BoundaryLayers.Proofs.Regularity.LocalForm.Bounds
public import BoundaryLayers.Statements.Regularity.Cones
import BoundaryLayers.Proofs.Regularity.Series.CapGeometry
import all BoundaryLayers.Proofs.Regularity.LocalForm.ChartMean
import all BoundaryLayers.Proofs.Regularity.LocalForm.Integral

/-! The product and phase average of the kernel and datum expansions. -/

open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal

noncomputable section

namespace BoundaryLayers.ConeHead

variable {X Y Z P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup P] [MeasurableSpace P] [BorelSpace P]

private theorem integrable_of_phase_compact {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {μ : Measure P} [IsFiniteMeasure μ]
    {S : Set P} (hS : IsCompact S) (hμ : ∀ᵐ t ∂μ, t ∈ S) {f : P → W}
    (hf : ContinuousOn f S) : Integrable f μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem hμ]
  exact hf.integrableOn_compact hS

/-- The product of two first-order expansions has a uniform quadratic remainder. -/
public theorem product_error (b : X →L[ℝ] Y →L[ℝ] Z)
    {x x₀ dx : X} {y y₀ dy : Y} {r M N : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hx : ‖x - x₀ - r • dx‖ ≤ M * r ^ 2) (hy : ‖y - y₀ - r • dy‖ ≤ N * r ^ 2)
    (hx₀ : ‖x₀‖ ≤ M) (hdx : ‖dx‖ ≤ M) (hy₀ : ‖y₀‖ ≤ N) (hdy : ‖dy‖ ≤ N) :
    ‖b x y - b x₀ y₀ - r • (b dx y₀ + b x₀ dy)‖ ≤ 6 * ‖b‖ * M * N * r ^ 2 := by
  have hb (a : X) (c : Y) : ‖b a c‖ ≤ ‖b‖ * ‖a‖ * ‖c‖ :=
    ((b a).le_opNorm c).trans (by gcongr; exact b.le_opNorm a)
  have hr2 : r ^ 2 ≤ r := by nlinarith only [mul_nonneg hr (sub_nonneg.mpr hr')]
  have hdx' : ‖x - x₀‖ ≤ 2 * M * r := by
    calc
      ‖x - x₀‖ = ‖(x - x₀ - r • dx) + r • dx‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - x₀ - r • dx‖ + ‖r • dx‖ := norm_add_le _ _
      _ ≤ M * r ^ 2 + r * M := by
        rw [norm_smul, Real.norm_of_nonneg hr]
        gcongr
      _ ≤ 2 * M * r := by nlinarith only [mul_le_mul_of_nonneg_left hr2 hM]
  have hdy' : ‖y - y₀‖ ≤ 2 * N * r := by
    calc
      ‖y - y₀‖ = ‖(y - y₀ - r • dy) + r • dy‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - y₀ - r • dy‖ + ‖r • dy‖ := norm_add_le _ _
      _ ≤ N * r ^ 2 + r * N := by
        rw [norm_smul, Real.norm_of_nonneg hr]
        gcongr
      _ ≤ 2 * N * r := by nlinarith only [mul_le_mul_of_nonneg_left hr2 hN]
  have he :
      b x y - b x₀ y₀ - r • (b dx y₀ + b x₀ dy) =
        (b (x - x₀ - r • dx) y₀ + b x₀ (y - y₀ - r • dy)) + b (x - x₀) (y - y₀) := by
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_add]
    abel
  rw [he]
  calc
    _ ≤ (‖b (x - x₀ - r • dx) y₀‖ + ‖b x₀ (y - y₀ - r • dy)‖) +
          ‖b (x - x₀) (y - y₀)‖ := (norm_add_le _ _).trans
            (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (‖b‖ * (M * r ^ 2) * N + ‖b‖ * M * (N * r ^ 2)) +
          ‖b‖ * (2 * M * r) * (2 * N * r) := by
      refine add_le_add (add_le_add ((hb _ _).trans ?_) ((hb _ _).trans ?_)) ((hb _ _).trans ?_)
      all_goals gcongr
    _ = _ := by ring

/-- A uniformly bounded phasewise remainder stays quadratic after averaging. -/
public theorem average_product_error [CompleteSpace Z] (b : X →L[ℝ] Y →L[ℝ] Z)
    {μ : Measure P} [IsFiniteMeasure μ] {S : Set P} (hS : IsCompact S)
    (hμ : ∀ᵐ t ∂μ, t ∈ S) {x x₀ dx : P → X} {y y₀ dy : P → Y} {r M N : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hc : ContinuousOn x S ∧ ContinuousOn x₀ S ∧ ContinuousOn dx S ∧
      ContinuousOn y S ∧ ContinuousOn y₀ S ∧ ContinuousOn dy S)
    (hx : ∀ t ∈ S, ‖x t - x₀ t - r • dx t‖ ≤ M * r ^ 2)
    (hy : ∀ t ∈ S, ‖y t - y₀ t - r • dy t‖ ≤ N * r ^ 2)
    (hx₀ : ∀ t ∈ S, ‖x₀ t‖ ≤ M) (hdx : ∀ t ∈ S, ‖dx t‖ ≤ M)
    (hy₀ : ∀ t ∈ S, ‖y₀ t‖ ≤ N) (hdy : ∀ t ∈ S, ‖dy t‖ ≤ N) :
    ‖(∫ t, b (x t) (y t) ∂μ) - (∫ t, b (x₀ t) (y₀ t) ∂μ) -
        r • (∫ t, b (dx t) (y₀ t) + b (x₀ t) (dy t) ∂μ)‖ ≤
      (6 * ‖b‖ * M * N * μ.real univ) * r ^ 2 := by
  have hb {f : P → X} {g : P → Y} (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
      ContinuousOn (fun t => b (f t) (g t)) S :=
    (b.continuous.comp_continuousOn hf).clm_apply hg
  have hxy := integrable_of_phase_compact hS hμ (hb hc.1 hc.2.2.2.1)
  have hbase := integrable_of_phase_compact hS hμ (hb hc.2.1 hc.2.2.2.2.1)
  have hlin := integrable_of_phase_compact hS hμ
    ((hb hc.2.2.1 hc.2.2.2.2.1).add (hb hc.2.1 hc.2.2.2.2.2))
  rw [← integral_smul, ← integral_sub hxy hbase]
  change ‖(∫ t, ((fun t => b (x t) (y t)) - fun t => b (x₀ t) (y₀ t)) t ∂μ) -
    (∫ t, (r • ((fun t => b (dx t) (y₀ t)) + fun t => b (x₀ t) (dy t))) t ∂μ)‖ ≤ _
  rw [← integral_sub (hxy.sub hbase) (hlin.smul r)]
  have hh : ∀ᵐ t ∂μ, ‖b (x t) (y t) - b (x₀ t) (y₀ t) -
      r • (b (dx t) (y₀ t) + b (x₀ t) (dy t))‖ ≤ 6 * ‖b‖ * M * N * r ^ 2 :=
    hμ.mono fun t ht => product_error b hr hr' hM hN (hx t ht) (hy t ht)
      (hx₀ t ht) (hdx t ht) (hy₀ t ht) (hdy t ht)
  exact (norm_integral_le_of_norm_le_const hh).trans_eq (by ring)

private theorem quadratic_taylor {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} {V : Set F} (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V)
    {x : F} {M : ℝ} (hM : 0 ≤ M) (hx : Metric.closedBall 0 ‖x‖ ⊆ V)
    (hb : ∀ z ∈ Metric.closedBall 0 ‖x‖, ‖iteratedFDeriv ℝ 2 f z‖ ≤ M) :
    ‖f x - f 0 - fderiv ℝ f 0 x‖ ≤ M * ‖x‖ ^ 2 := by
  let W := Metric.closedBall (0 : F) ‖x‖
  have h0 : 0 ∈ W := Metric.mem_closedBall_self (norm_nonneg _)
  have h1 : x ∈ W := by simp [W]
  have hD (z : F) (hz : z ∈ W) : ContDiffAt ℝ ∞ f z :=
    hf.contDiffAt (hV.mem_nhds (hx hz))
  have hf' (z : F) (hz : z ∈ W) : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hD z hz).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hdist (z : F) (hz : z ∈ W) : ‖fderiv ℝ f z - fderiv ℝ f 0‖ ≤ M * ‖z‖ := by
    simpa only [dist_eq_norm, sub_zero] using
      (convex_closedBall (0 : F) ‖x‖).norm_image_sub_le_of_norm_fderiv_le hf'
        (fun w hw => calc
          ‖fderiv ℝ (fderiv ℝ f) w‖ = ‖iteratedFDeriv ℝ 1 (fderiv ℝ f) w‖ :=
            (norm_iteratedFDeriv_one ..).symm
          _ = ‖iteratedFDeriv ℝ 2 f w‖ := norm_iteratedFDeriv_fderiv (n := 1)
          _ ≤ M := hb w hw) h0 hz
  let q (z : F) := f z - fderiv ℝ f 0 z
  have hq' (z : F) (hz : z ∈ W) :
      HasFDerivAt q (fderiv ℝ f z - fderiv ℝ f 0) z :=
    ((hD z hz).differentiableAt (by simp)).hasFDerivAt.sub
      (ContinuousLinearMap.hasFDerivAt _)
  have hq := (convex_closedBall (0 : F) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (f := q) (fun z hz => (hq' z hz).differentiableAt)
    (fun z hz => by
      rw [(hq' z hz).fderiv]
      exact (hdist z hz).trans (mul_le_mul_of_nonneg_left (by simpa [W] using hz) hM)) h0 h1
  simpa only [dist_eq_norm, sub_zero, q, map_zero, pow_two, mul_assoc, sub_right_comm] using hq

/-- Smooth phase-dependent inputs have a uniform first-order expansion on a compact phase set. -/
public theorem smooth_slice_expansion {F G A : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup A] [NormedSpace ℝ A]
    {V : Set F} (hV : IsOpen V) (h0 : 0 ∈ V) {S : Set A} (hS : IsCompact S)
    {f : F × A → G} (hf : ContDiffOn ℝ ∞ f (V ×ˢ univ)) :
    ∃ δ > 0, ∃ M ≥ 0, (∀ t ∈ S, ‖f (0, t)‖ ≤ M) ∧
      (∀ t ∈ S, ‖fderiv ℝ (fun x => f (x, t)) 0‖ ≤ M) ∧
      ContinuousOn (fun t => fderiv ℝ (fun x => f (x, t)) 0) S ∧
      ∀ x t, ‖x‖ < δ → t ∈ S →
        ‖f (x, t) - f (0, t) - fderiv ℝ (fun z => f (z, t)) 0 x‖ ≤ M * ‖x‖ ^ 2 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV 0 h0
  let W := Metric.closedBall (0 : F) (δ / 2)
  have hWV : W ⊆ V := fun x hx => hball (Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp hx).trans_lt (half_lt_self hδ)))
  have hW : IsCompact W := isCompact_closedBall _ _
  have h0W : 0 ∈ W := Metric.mem_closedBall_self (by positivity)
  have hcompact := hW.prod hS
  have hsub : W ×ˢ S ⊆ V ×ˢ (univ : Set A) := prod_mono hWV (subset_univ _)
  have hj := LocalForm.joint_partial_jet hV (isOpen_univ (X := A)) hf
  let L := ContinuousLinearMap.inl ℝ F A
  have hder (z : F × A) (hz : z ∈ V ×ˢ (univ : Set A)) :
      fderiv ℝ (fun x => f (x, z.2)) z.1 = (fderiv ℝ f z).comp L := by
    have hmap : HasFDerivAt (fun x : F => (x, z.2)) L z.1 := by
      simpa [L] using (L.hasFDerivAt.const_add (0, z.2))
    exact (((hf.contDiffAt ((hV.prod isOpen_univ).mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt.comp z.1 hmap).fderiv
  have hd : ContinuousOn (fun z : F × A => fderiv ℝ (fun x => f (x, z.2)) z.1)
      (V ×ˢ univ) := by
    refine (((hf.continuousOn_fderiv_of_isOpen (hV.prod isOpen_univ) (by simp)).clm_comp
      (continuousOn_const (c := L))).congr ?_)
    exact hder
  have hbound {p : F × A → ℝ} (hp : ContinuousOn p (V ×ˢ univ)) :
      ∃ M : ℝ, ∀ z ∈ W ×ˢ S, p z ≤ M := by
    obtain ⟨M, hM⟩ := hcompact.bddAbove_image (hp.mono hsub)
    exact ⟨M, fun z hz => hM (mem_image_of_mem p hz)⟩
  obtain ⟨M₀, hM₀⟩ := hbound hf.continuousOn.norm
  obtain ⟨M₁, hM₁⟩ := hbound hd.norm
  obtain ⟨M₂, hM₂⟩ := hbound (hj 2).norm
  let M := max 0 (max M₀ (max M₁ M₂))
  have hm0 : M₀ ≤ M := (le_max_left ..).trans (le_max_right ..)
  have hm1 : M₁ ≤ M := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hm2 : M₂ ≤ M := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  refine ⟨δ / 2, half_pos hδ, M, le_max_left .., ?_, ?_, ?_, ?_⟩
  · exact fun t ht => (hM₀ (0, t) ⟨h0W, ht⟩).trans hm0
  · exact fun t ht => (hM₁ (0, t) ⟨h0W, ht⟩).trans hm1
  · exact hd.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨h0, trivial⟩)
  · intro x t hx ht
    have hxW : Metric.closedBall (0 : F) ‖x‖ ⊆ W :=
      Metric.closedBall_subset_closedBall hx.le
    exact quadratic_taylor hV
      (hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn (by
        intro z hz
        exact ⟨hz, trivial⟩)) (le_max_left ..) (hxW.trans hWV)
      (fun z hz => (hM₂ (z, t) ⟨hxW hz, ht⟩).trans hm2)

/-- The slope of the mean is the sum of the slow derivative and the mean kernel slope. -/
public theorem integrated_expansion {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F] [CompleteSpace Z]
    [NormedSpace ℝ P] (b : X →L[ℝ] Y →L[ℝ] Z)
    {μ : Measure P} [IsFiniteMeasure μ] {S : Set P} (hS : IsCompact S)
    (hμ : ∀ᵐ t ∂μ, t ∈ S) {V : Set F} (hV : IsOpen V) (h0 : 0 ∈ V)
    {K : F → P → X} {β : F × P → X} {g : F × P → Y}
    (hbase : ContinuousOn (K 0) S)
    (hβ : ContinuousOn β ({θ : F | ‖θ‖ = 1} ×ˢ S))
    (hg : ContDiffOn ℝ ∞ g (V ×ˢ univ)) {C : ℝ}
    (hK : ∀ θ r, ‖θ‖ = 1 → 0 < r → r ≤ 1 / 2 → ∀ t ∈ S,
      ‖K (r • θ) t - K 0 t - r • β (θ, t)‖ ≤ C * r ^ 2) :
    ∃ δ > 0, ∃ (L : F →L[ℝ] Z) (R : ℝ), ∀ θ r, ‖θ‖ = 1 → 0 < r → r < δ →
      ContinuousOn (K (r • θ)) S →
      ‖(∫ t, b (K (r • θ) t) (g (r • θ, t)) ∂μ) -
        (∫ t, b (K 0 t) (g (0, t)) ∂μ) -
        r • (L θ + ∫ t, b (β (θ, t)) (g (0, t)) ∂μ)‖ ≤ R * r ^ 2 := by
  obtain ⟨δ, hδ, N, hN, hg0, hdg, hdgc, hGt⟩ := smooth_slice_expansion hV h0 hS hg
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hV 0 h0
  let dg (t : P) := fderiv ℝ (fun z => g (z, t)) 0
  let q (t : P) := (b (K 0 t)).comp (dg t)
  have hgC (z : F) (hz : z ∈ V) : ContinuousOn (fun t => g (z, t)) S :=
    hg.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨hz, trivial⟩)
  have hq : ContinuousOn q S := (b.continuous.comp_continuousOn hbase).clm_comp hdgc
  obtain ⟨M₀, hM₀⟩ := hS.bddAbove_image hbase.norm
  have hunit : IsCompact {θ : F | ‖θ‖ = 1} := by
    simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : F) 1
  obtain ⟨M₁, hM₁⟩ := (hunit.prod hS).bddAbove_image hβ.norm
  let M := max 0 (max C (max M₀ M₁))
  have hC : C ≤ M := (le_max_left ..).trans (le_max_right ..)
  have hM₀' : M₀ ≤ M := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hM₁' : M₁ ≤ M := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  let L : F →L[ℝ] Z := ∫ t, q t ∂μ
  refine ⟨min (min δ ε) (1 / 2), lt_min (lt_min hδ hε) (by norm_num),
    L, 6 * ‖b‖ * M * N * μ.real univ, ?_⟩
  intro θ r hθ hr hr' hKr
  have hrδ := ((lt_min_iff.mp hr').1.trans_eq rfl)
  have hrε := (lt_min_iff.mp hrδ).2
  have hrhalf := (lt_min_iff.mp hr').2.le
  have hrnorm : ‖r • θ‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.le, hθ, mul_one]
  have hzV : r • θ ∈ V := hεV (Metric.mem_ball.mpr (by simpa only [dist_zero_right, hrnorm] using hrε))
  have hβC : ContinuousOn (fun t => β (θ, t)) S :=
    hβ.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hθ, ht⟩)
  have hDθ : ContinuousOn (fun t => dg t θ) S := hdgc.clm_apply continuousOn_const
  have hy (t : P) (ht : t ∈ S) :
      ‖g (r • θ, t) - g (0, t) - r • dg t θ‖ ≤ N * r ^ 2 := by
    simpa only [← map_smul (dg t), hrnorm] using hGt (r • θ) t
      (by rw [hrnorm]; exact (lt_min_iff.mp hrδ).1) ht
  have hx (t : P) (ht : t ∈ S) : ‖K (r • θ) t - K 0 t - r • β (θ, t)‖ ≤ M * r ^ 2 :=
    (hK θ r hθ hr hrhalf t ht).trans (mul_le_mul_of_nonneg_right hC (sq_nonneg r))
  have hDy (t : P) (ht : t ∈ S) : ‖dg t θ‖ ≤ N :=
    ((dg t).le_opNorm θ).trans (by rw [hθ, mul_one]; exact hdg t ht)
  have hβb (t : P) (ht : t ∈ S) : ‖β (θ, t)‖ ≤ M := by
    have hmem : (θ, t) ∈ {u : F | ‖u‖ = 1} ×ˢ S := ⟨hθ, ht⟩
    exact (hM₁ (mem_image_of_mem _ hmem)).trans hM₁'
  have hp := average_product_error b hS hμ hr.le (hrhalf.trans (by norm_num))
    (le_max_left 0 _) hN ⟨hKr, hbase, hβC, hgC _ hzV, hgC _ h0, hDθ⟩ hx hy
    (fun t ht => (hM₀ (mem_image_of_mem _ ht)).trans hM₀') hβb hg0 hDy
  have hβI : Integrable (fun t => b (β (θ, t)) (g (0, t))) μ := integrable_of_phase_compact hS hμ
    ((b.continuous.comp_continuousOn hβC).clm_apply (hgC _ h0))
  have hqI := integrable_of_phase_compact hS hμ hq
  have hqθ : Integrable (fun t => b (K 0 t) (dg t θ)) μ :=
    (ContinuousLinearMap.apply ℝ Z θ).integrable_comp hqI
  have hadd : (∫ t, b (β (θ, t)) (g (0, t)) + b (K 0 t) (dg t θ) ∂μ) =
      L θ + ∫ t, b (β (θ, t)) (g (0, t)) ∂μ := by
    rw [integral_add hβI hqθ, add_comm]
    change (∫ t, q t θ ∂μ) + _ = (∫ t, q t ∂μ) θ + _
    rw [ContinuousLinearMap.integral_apply hqI]
  rwa [hadd] at hp

private theorem matrix_mean {d : ℕ} {I J : Type} [Fintype I] [Fintype J]
    {K : Point d → Point d → Vec (I × J)} {g : BoundaryInput d J} {n x : Point d}
    (hi : Integrable (fun t => LocalForm.matrixContract (K n t) (g (x, t))) (torus d)) :
    (∫ t, LocalForm.matrixContract (K n t) (g (x, t)) ∂torus d) = kernelMean K g n x := by
  ext i
  let π : Vec I →L[ℝ] ℝ := PiLp.proj 2 _ i
  change π (∫ t, LocalForm.matrixContract (K n t) (g (x, t)) ∂torus d) = _
  rw [← π.integral_comp_comm hi]
  rfl

/-- The first-order expansion in a normal chart, with its phase average as the angular term. -/
public theorem kernel_expansion_in_chart {D : ℕ} {I J : Type} [Fintype I] [Fintype J]
    {e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)}
    {C : ℕ → ℕ → ℝ} {K₀ B K} {g : BoundaryInput (D + 1) J}
    {k : Fin (D + 1) → ℤ} {V : Set (Point D)} {ψ : Point D → Point (D + 1)}
    (hD : 1 ≤ D) (hk : PrimitiveVector k) (he : IsFrame e)
    (hK : KernelSeries (W := Vec (I × J)) C e K₀ B K)
    (hKc : ContinuousOn (Function.uncurry K) ({n : Point (D + 1) | ‖n‖ = 1} ×ˢ univ))
    (hg : SmoothDatum g) (hV : IsOpen V) (h0 : 0 ∈ V) (hψ : ContDiffOn ℝ ∞ ψ V)
    (h5 : RegKernelExpansion.Stmt) :
    ∃ (Q : Point D → Vec I) (L LF : Point D →L[ℝ] Vec I) (R RF δ : ℝ), 0 < δ ∧
      ContinuousOn Q {θ | ‖θ‖ = 1} ∧
      ∀ θ r, ‖θ‖ = 1 → 0 < r → r < δ →
        ‖kernelMean K g (capPoint (direction k) (e k) (r • θ)) (ψ (r • θ)) -
          kernelMean K g (direction k) (ψ 0) - r • (L θ + Q θ)‖ ≤ R * r ^ 2 ∧
        ‖kernelMean K g (capPoint (direction k) (e k) (r • θ)) (ψ 0) -
          kernelMean K g (direction k) (ψ 0) - r • (LF θ + Q θ)‖ ≤ RF * r ^ 2 := by
  have : IsProbabilityMeasure (torus (D + 1)) := ⟨StageInterior.torus_univ⟩
  obtain ⟨S, hS, hμ⟩ := LocalForm.phase_compact (D + 1)
  obtain ⟨C', hC'⟩ := h5 D C hD
  obtain ⟨β, hβ, _, hβ0, hβK⟩ := (hC' (Vec (I × J)) e K₀ B K he hK).1 k hk
  let ν := direction k
  let F (z : Point D) := K (capPoint ν (e k) z)
  let G (z : Point D × Point (D + 1)) := g (ψ z.1, z.2)
  let b := LocalForm.matrixContract (I := I) (J := J)
  let W : Set (Point D) := {θ | 1 / 2 < ‖θ‖ ∧ ‖θ‖ < 2}
  have hW : IsOpen W :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hunitW : {θ : Point D | ‖θ‖ = 1} ⊆ W := fun θ hθ => by
    change ‖θ‖ = 1 at hθ
    norm_num [W, hθ]
  have hgS : ContDiffOn ℝ ∞ G (V ×ˢ univ) := LocalForm.chart_slice hψ hg
  have hF0 : F 0 = K ν := by simp [F, capPoint]
  have hphase (n : Point (D + 1)) (hn : ‖n‖ = 1) : Continuous (K n) :=
    continuousOn_univ.mp
      (hKc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨hn, trivial⟩))
  have hν := Series.norm_direction hk
  have hrem (θ : Point D) (r : ℝ) (hθ : ‖θ‖ = 1) (hr : 0 < r) (hr' : r ≤ 1 / 2)
      (t : Point (D + 1)) (ht : t ∈ S) :
      ‖F (r • θ) t - F 0 t - r • β 1 (θ, t)‖ ≤ C' 1 * ‖lattice k‖ ^ 1 * r ^ 2 := by
    have hh := hβK 1 r θ t hr hr' hθ
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, one_smul, pow_one, hβ0] at hh
    rw [hF0, sub_sub]
    simpa only [pow_one, Nat.reduceAdd] using hh
  have hFc : ContinuousOn (F 0) S := hF0 ▸ (hphase ν hν).continuousOn
  have hβc := (hβ 1).continuousOn.mono (prod_mono hunitW (subset_univ S))
  obtain ⟨δ, hδ, L, R, hR⟩ := integrated_expansion b hS hμ hV h0 hFc hβc hgS hrem
  let GF (z : Point D × Point (D + 1)) := g (ψ 0, z.2)
  have hGF : ContDiff ℝ ∞ GF := hg.1.comp (contDiff_const.prodMk contDiff_snd)
  obtain ⟨δF, hδF, LF, RF, hRF⟩ := integrated_expansion b hS hμ hV h0 hFc hβc hGF.contDiffOn hrem
  let Q (θ : Point D) := ∫ t, b (β 1 (θ, t)) (g (ψ 0, t)) ∂torus (D + 1)
  have hQ : ContinuousOn Q {θ | ‖θ‖ = 1} := by
    have hG : ContDiffOn ℝ ∞ (fun z : Point D × Point (D + 1) => g (ψ 0, z.2))
        (W ×ˢ univ) := by
      exact hg.1.contDiffOn.comp ((contDiff_const.prodMk contDiff_snd).contDiffOn)
        (mapsTo_univ _ _)
    exact ((LocalForm.smooth_average hW isOpen_univ hS (subset_univ _) hμ
      ((b.contDiff.comp_contDiffOn (hβ 1)).clm_apply hG)).1.continuousOn).mono hunitW
  refine ⟨Q, L, LF, R, RF, min (min δ δF) (1 / 2), lt_min (lt_min hδ hδF) (by norm_num), hQ, ?_⟩
  intro θ r hθ hr hr'
  have hr' := lt_min_iff.mp hr'
  have hn : ‖capPoint ν (e k) (r • θ)‖ = 1 := Series.norm_capPoint hν (he k) (by
    rw [norm_smul, Real.norm_of_nonneg hr.le, hθ, mul_one]
    linarith [hr'.2])
  have hi (n x : Point (D + 1)) (hn : ‖n‖ = 1) :
      Integrable (fun t => b (K n t) (g (x, t))) (torus (D + 1)) :=
    integrable_of_phase_compact hS hμ
      ((b.continuous.comp (hphase n hn)).clm_apply
        (hg.1.continuous.comp (continuous_const.prodMk continuous_id))).continuousOn
  have h := hR θ r hθ hr (lt_min_iff.mp hr'.1).1 (hphase _ hn).continuousOn
  change ‖(∫ t, b (K (capPoint ν (e k) (r • θ)) t) (g (ψ (r • θ), t)) ∂torus (D + 1)) -
    (∫ t, b (F 0 t) (g (ψ 0, t)) ∂torus (D + 1)) - r • (L θ + Q θ)‖ ≤ R * r ^ 2 at h
  rw [hF0, matrix_mean (hi _ _ hn), matrix_mean (hi _ _ hν)] at h
  have hF := hRF θ r hθ hr (lt_min_iff.mp hr'.1).2 (hphase _ hn).continuousOn
  change ‖(∫ t, b (K (capPoint ν (e k) (r • θ)) t) (g (ψ 0, t)) ∂torus (D + 1)) -
    (∫ t, b (F 0 t) (g (ψ 0, t)) ∂torus (D + 1)) - r • (LF θ + Q θ)‖ ≤ RF * r ^ 2 at hF
  rw [hF0, matrix_mean (hi _ _ hn), matrix_mean (hi _ _ hν)] at hF
  exact ⟨h, hF⟩

end BoundaryLayers.ConeHead
