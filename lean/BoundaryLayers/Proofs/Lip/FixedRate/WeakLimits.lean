/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module
public import BoundaryLayers.Statements.Lip.Rate
public import BoundaryLayers.Statements.Found.Integration
public import BoundaryLayers.Proofs.Lip.FixedRate.Smooth
import BoundaryLayers.Proofs.Found.CoerciveGradientSpaceSolve.EnergySolve
import BoundaryLayers.Proofs.Lip.Cutoff.Main
import BoundaryLayers.Proofs.Found.ConvexPoincareAndHardy.PoincareHardy
import BoundaryLayers.Proofs.Found.LocalizedScalarAndFluxLoads.Main
import BoundaryLayers.Proofs.Found.MultiplicativeTraces.Main
import BoundaryLayers.Proofs.Found.SurfaceIntegrationByParts.Main
import BoundaryLayers.Proofs.Found.SmoothAndCompactEnergyDensity.Main
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
/-! Fixed-cutoff approximation for the bulk and boundary estimates of
SLN L2872–2888 and L3547–3557. The boundary derivative is kept in the
surface integration identity for the tangential gradient in SZ17 L1140–1154. -/
open MeasureTheory Set Filter Finset
open scoped BigOperators ContDiff ENNReal Topology
noncomputable section
namespace BoundaryLayers.FixedRate
variable {d m : ℕ}

public theorem source_series (Ω : Domain d) (bc : BoundaryCondition)
    (F : Field d m) (hF : MemLp F 2 (bulk Ω))
    (hmean : bc = .conormal → (∫ x, F x ∂bulk Ω) = 0) :
    ∃ (f : ℕ → Field d m) (hf : ∀ j, MemLp (f j) 2 (bulk Ω)),
      (∀ j, ContDiff ℝ ∞ (f j) ∧ (bc = .conormal → (∫ x, f j x ∂bulk Ω) = 0)) ∧
      HasSum (fun j => (hf j).toLp (f j)) (hF.toLp F) ∧
      (∀ j, normLp 2 (bulk Ω) (f j) ≤ 4 * normLp 2 (bulk Ω) F * (1 / 2 : ℝ) ^ j) := by
  classical
  let μ := bulk Ω
  let s := normLp 2 μ F
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr Ω.bounded.measure_lt_top.ne
  rcases eq_or_lt_of_le (show 0 ≤ s from lpNorm_nonneg) with hs | hs
  · have hzero : hF.toLp F = 0 := by
      apply norm_eq_zero.mp
      simpa only [norm_toLp] using hs.symm
    refine ⟨fun _ => 0, fun _ => MemLp.zero, fun _ => ⟨contDiff_const, by simp⟩, ?_, ?_⟩
    · have he : (fun _ : ℕ => MemLp.toLp (0 : Field d m) (MemLp.zero (μ := μ) (p := 2))) = 0 := by
        funext j
        exact MemLp.toLp_zero (MemLp.zero : MemLp (0 : Field d m) 2 μ)
      rw [he, hzero]
      exact hasSum_zero
    · simp [normLp]
  let isN := match bc with | .conormal => true | .dirichlet => false
  have hN : isN = true → (∫ x, F x ∂μ) = 0 := by
    cases bc
    · simp [isN]
    · exact fun _ => hmean rfl
  obtain ⟨g, hg, hlim⟩ := CompactTestDensity.proof Ω.interior (referenceOpen Ω)
    Ω.nonempty Ω.bounded isN F hF hN
  have hex (j : ℕ) : ∃ k, normLp 2 μ (g k - F) ≤ s * (1 / 2 : ℝ) ^ j := by
    have hpos : 0 < s * (1 / 2 : ℝ) ^ j := by positivity
    exact ((hlim.eventually (gt_mem_nhds hpos)).mono fun k hk => le_of_lt hk).exists
  choose k hk using hex
  let a (j : ℕ) := g (k j)
  have ha j : MemLp (a j) 2 μ := (hg (k j)).2.1
  have ha' j : ContDiff ℝ ∞ (a j) := (hg (k j)).1.1
  have haMean (j : ℕ) (h : bc = .conormal) : (∫ x, a j x ∂μ) = 0 :=
    (hg (k j)).2.2 (by simp [isN, h])
  let f : ℕ → Field d m
    | 0 => a 0
    | j + 1 => a (j + 1) - a j
  have hf (j : ℕ) : MemLp (f j) 2 μ := by
    cases j with
    | zero => exact ha 0
    | succ j => exact (ha (j + 1)).sub (ha j)
  have hf' (j : ℕ) : ContDiff ℝ ∞ (f j) ∧ (bc = .conormal → (∫ x, f j x ∂μ) = 0) := by
    cases j with
    | zero => exact ⟨ha' 0, haMean 0⟩
    | succ j =>
      refine ⟨(ha' (j + 1)).sub (ha' j), fun h => ?_⟩
      change (∫ x, a (j + 1) x - a j x ∂μ) = 0
      rw [integral_sub ((ha _).integrable (by norm_num)) ((ha _).integrable (by norm_num)),
        haMean _ h, haMean _ h, sub_zero]
  have hbound (j : ℕ) : normLp 2 μ (f j) ≤ 4 * s * (1 / 2 : ℝ) ^ j := by
    cases j with
    | zero =>
      have h := dist_triangle ((ha 0).toLp (a 0)) (hF.toLp F) 0
      rw [dist_zero_right, dist_zero_right, lp_dist, norm_toLp, norm_toLp] at h
      have hh := hk 0
      change normLp 2 μ (a 0 - F) ≤ s * (1 / 2 : ℝ) ^ 0 at hh
      simp only [f, pow_zero, mul_one] at hh ⊢
      linarith only [h, hh, hs]
    | succ j =>
      have h := dist_triangle ((ha (j + 1)).toLp (a (j + 1))) (hF.toLp F) ((ha j).toLp (a j))
      rw [dist_comm (hF.toLp F), lp_dist, lp_dist, lp_dist] at h
      have h1 := hk (j + 1)
      have h2 := hk j
      change normLp 2 μ (a (j + 1) - F) ≤ s * (1 / 2 : ℝ) ^ (j + 1) at h1
      change normLp 2 μ (a j - F) ≤ s * (1 / 2 : ℝ) ^ j at h2
      change normLp 2 μ (a (j + 1) - a j) ≤ 4 * s * (1 / 2 : ℝ) ^ (j + 1)
      rw [pow_succ] at h1 ⊢
      nlinarith only [h, h1, h2, mul_nonneg hs.le (pow_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) j)]
  have hsumm := ((hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num)).mul_left (4 * s)).summable
  have habs : Summable (fun j => ‖(hf j).toLp (f j)‖) :=
    hsumm.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => by rw [norm_toLp]; exact hbound j)
  refine ⟨f, hf, hf', (hasSum_iff_tendsto_nat_of_summable_norm habs).mpr ?_, hbound⟩
  have htel (n : ℕ) : (∑ j ∈ range (n + 1), (hf j).toLp (f j)) = (ha n).toLp (a n) := by
    induction n with
    | zero => simp [f]
    | succ n ih =>
      rw [sum_range_succ, ih]
      change (ha n).toLp (a n) + ((ha (n + 1)).sub (ha n)).toLp (a (n + 1) - a n) = _
      rw [MemLp.toLp_sub (ha (n + 1)) (ha n)]
      abel
  apply (tendsto_add_atTop_iff_nat 1).mp
  simp only [htel]
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hb : Tendsto (fun j : ℕ => s * (1 / 2 : ℝ) ^ j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).const_mul s
  exact squeeze_zero (fun _ => dist_nonneg) (fun j => by rw [lp_dist]; exact hk j) hb

public theorem series_limit {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {μ : Measure (Point d)} {f : ℕ → Point d → E} (hf : ∀ j, MemLp (f j) 2 μ)
    {b : ℕ → ℝ} {B : ℝ} (hb : HasSum b B) (h : ∀ j, normLp 2 μ (f j) ≤ b j) :
    ∃ u : Lp E 2 μ, HasSum (fun j => (hf j).toLp (f j)) u ∧ ‖u‖ ≤ B := by
  let x (j : ℕ) := (hf j).toLp (f j)
  have hx (j : ℕ) : ‖x j‖ ≤ b j := (norm_toLp (hf j)).trans_le (h j)
  have hs := hb.summable.of_norm_bounded hx
  exact ⟨∑' j, x j, hs.hasSum, hs.hasSum.norm_le_of_bounded hb hx⟩

private theorem finite_lp_sum {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (Point d)} {f : ℕ → Point d → E} (hf : ∀ j, MemLp (f j) 2 μ)
    (I : Finset ℕ) :
    (memLp_finsetSum' I (fun j _ => hf j)).toLp (∑ j ∈ I, f j) =
      ∑ j ∈ I, (hf j).toLp (f j) := by
  apply Lp.ext
  have ha := (memLp_finsetSum' I (fun j _ => hf j)).coeFn_toLp
  have hb : ∀ᵐ x ∂μ, ∀ j, (hf j).toLp (f j) x = f j x :=
    ae_all_iff.mpr fun j => (hf j).coeFn_toLp
  filter_upwards [ha, hb, Lp.coeFn_finsetSum I (fun j => (hf j).toLp (f j))] with x hx hbx hcx
  rw [hx, hcx, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => (hbx j).symm

private theorem partial_convergence {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (Point d)} {f : ℕ → Point d → E} (hf : ∀ j, MemLp (f j) 2 μ)
    {u : Lp E 2 μ} (h : HasSum (fun j => (hf j).toLp (f j)) u) :
    Tendsto (fun n : ℕ => (memLp_finsetSum' (range n) (fun j _ => hf j)).toLp
      (∑ j ∈ range n, f j)) atTop (𝓝 u) := by
  exact h.tendsto_sum_nat.congr (fun n => (finite_lp_sum hf (range n)).symm)

private theorem partial_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {f : ℕ → Point d → E} (hf : ∀ j, SmoothNear S (f j))
    (I : Finset ℕ) : EqOn (fderiv ℝ (∑ j ∈ I, f j)) (∑ j ∈ I, fderiv ℝ (f j)) S := by
  intro x hx
  rw [fderiv_sum (fun j _ => point_diff (hf j) hx), Finset.sum_apply]

private theorem partial_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {f : ℕ → Point d → E} (hf : ∀ j, SmoothNear S (f j))
    (I : Finset ℕ) : SmoothNear S (∑ j ∈ I, f j) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact smooth_global (show ContDiff ℝ ∞ (fun _ : Point d => (0 : E)) from contDiff_const)
  | @insert j I hj hI =>
    obtain ⟨U, hU, hSU, h⟩ := hf j
    obtain ⟨V, hV, hSV, h'⟩ := hI
    rw [sum_insert hj]
    exact ⟨U ∩ V, hU.inter hV, subset_inter hSU hSV,
      (h.mono inter_subset_left).add (h'.mono inter_subset_right)⟩

public theorem trace_norm (hTrace : DomainTrace.Stmt) (Ω : Domain d) (hd : 2 ≤ d) :
    ∃ C > 0, ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (v : Point d → E), SmoothNear (closure Ω.interior) v →
      MemLp v 2 (surface Ω) ∧
      normLp 2 (surface Ω) v ≤ C *
        (normLp 2 (bulk Ω) v + normLp 2 (bulk Ω) (fderiv ℝ v)) := by
  obtain ⟨D, hD, h⟩ := hTrace Ω hd
  refine ⟨D + 1, by positivity, ?_⟩
  intro E _ _ _ v hv
  obtain ⟨_, _, hmem, hb⟩ := h v hv
  let a := normLp 2 (bulk Ω) v
  let b := normLp 2 (bulk Ω) (fderiv ℝ v)
  have ha : 0 ≤ a := lpNorm_nonneg
  have hb₀ : 0 ≤ b := lpNorm_nonneg
  have hs : 0 ≤ normLp 2 (surface Ω) v := lpNorm_nonneg
  refine ⟨hmem, ?_⟩
  change normLp 2 (surface Ω) v ≤ (D + 1) * (a + b)
  change normLp 2 (surface Ω) v ^ 2 ≤ D * (a * b + a ^ 2) at hb
  have h1 : a * b + a ^ 2 ≤ (a + b) ^ 2 := by nlinarith only [mul_nonneg ha hb₀, sq_nonneg b]
  have h2 : D ≤ (D + 1) ^ 2 := by nlinarith only [hD, sq_nonneg D]
  have h3 : normLp 2 (surface Ω) v ^ 2 ≤ ((D + 1) * (a + b)) ^ 2 := by
    calc
      _ ≤ D * (a + b) ^ 2 := hb.trans (mul_le_mul_of_nonneg_left h1 hD.le)
      _ ≤ (D + 1) ^ 2 * (a + b) ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = _ := by ring
  have h4 : 0 ≤ (D + 1) * (a + b) := by positivity
  nlinarith only [h3, hs, h4]

private theorem bounded_mem {E : Type*} [NormedAddCommGroup E]
    {K : Set (Point d)} (hK : IsCompact K) {μ : Measure (Point d)}
    (hμ : ∀ᵐ x ∂μ, x ∈ K) [IsFiniteMeasure μ]
    {f : Point d → E} (hf : ContinuousOn f K) : MemLp f 2 μ := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image hf.norm
  have hm := hf.aestronglyMeasurable (μ := μ) hK.measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem hμ] at hm
  apply (memLp_const (p := 2) (μ := μ) (1 : ℝ)).of_le_mul hm
  filter_upwards [hμ] with x hx
  simpa using hC (mem_image_of_mem _ hx)

public theorem bulk_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Domain d) {f : Point d → E} (hf : SmoothNear (closure Ω.interior) f) : MemLp f 2 (bulk Ω) := by
  obtain ⟨O, _, hO, h⟩ := hf
  have : IsFiniteMeasure (bulk Ω) := isFiniteMeasure_restrict.mpr Ω.bounded.measure_lt_top.ne
  exact bounded_mem (μ := bulk Ω) Ω.bounded.isCompact_closure
    ((ae_restrict_mem (referenceOpen Ω).measurableSet).mono (fun _ hx => subset_closure hx))
    (h.continuousOn.mono hO)

public theorem grad_deriv_norm (Ω : Domain d) {v : Field d m}
    (hv : SmoothNear (closure Ω.interior) v) (hh : MemLp (hessian v) 2 (bulk Ω)) :
    normLp 2 (bulk Ω) (fderiv ℝ (gradVec v)) ≤
      ‖pack d m‖ * normLp 2 (bulk Ω) (hessian v) := by
  have hm := bulk_mem Ω (smooth_deriv (smooth_grad hv))
  apply norm_le (norm_nonneg (pack d m)) hm.aestronglyMeasurable hh
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Point d)))
    (referenceOpen Ω).measurableSet] with x hx
  have hd := point_diff (smooth_deriv hv) (subset_closure hx)
  change ‖fderiv ℝ ((pack d m) ∘ fderiv ℝ v) x‖ ≤ _
  rw [((pack d m).hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
  have he : ‖fderiv ℝ (fderiv ℝ v) x‖ = ‖hessian v x‖ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    rfl
  exact he ▸ ContinuousLinearMap.opNorm_comp_le (pack d m) (fderiv ℝ (fderiv ℝ v) x)

public theorem finite_surface (Ω : Domain d) (hd : 2 ≤ d) : IsFiniteMeasure (surface Ω) := by
  obtain ⟨C, _, h⟩ := DomainSurfaceBall.proof Ω hd
  obtain ⟨R, hR, hsub⟩ := Ω.bounded.isCompact_closure.isBounded.subset_ball_lt 0 (0 : Point d)
  have hb : boundary Ω ⊆ Metric.ball 0 R :=
    (frontier_subset_closure : frontier Ω.interior ⊆ _).trans hsub
  have he : surface Ω univ = domainSurface Ω.interior (Metric.ball 0 R) := by
    change _ = surface Ω (Metric.ball 0 R)
    rw [surface, Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_ball,
      inter_eq_right.mpr hb]
  exact ⟨(he.trans_le (h Ω.interior Ω.normal (referenceClass Ω) 0 R hR)).trans_lt
    ENNReal.ofReal_lt_top⟩

private theorem restriction_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ ν : Measure (Point d)} (h : μ ≤ ν) {f : ℕ → Point d → E} {g : Point d → E}
    (hf : ∀ j, MemLp (f j) 2 ν) (hg : MemLp g 2 ν)
    (ht : Tendsto (fun j => (hf j).toLp (f j)) atTop (𝓝 (hg.toLp g))) :
    Tendsto (fun j => ((hf j).mono_measure h).toLp (f j)) atTop
      (𝓝 ((hg.mono_measure h).toLp g)) := by
  let L : Lp E 2 ν →L[ℝ] Lp E 2 μ :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by simpa using h)
  have he {v : Point d → E} (hv : MemLp v 2 ν) :
      L (hv.toLp v) = (hv.mono_measure h).toLp v := by
    apply Lp.ext
    exact (Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _).trans
      (((Measure.absolutelyContinuous_of_le h).ae_eq hv.coeFn_toLp).trans
        (MemLp.coeFn_toLp _).symm)
  have hh := (L.continuous.tendsto (hg.toLp g)).comp ht
  simpa only [Function.comp_def, he] using hh

private theorem indicator_limit {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (Point d)} {D : Set (Point d)} (hD : MeasurableSet D)
    {f : ℕ → Point d → E} {g : Point d → E} (hf : ∀ j, MemLp (f j) 2 (μ.restrict D))
    (hg : MemLp g 2 (μ.restrict D))
    (ht : Tendsto (fun j => (hf j).toLp (f j)) atTop (𝓝 (hg.toLp g))) :
    Tendsto (fun j => ((memLp_indicator_iff_restrict hD).mpr (hf j)).toLp (D.indicator (f j)))
      atTop (𝓝 (((memLp_indicator_iff_restrict hD).mpr hg).toLp (D.indicator g))) := by
  rw [tendsto_iff_dist_tendsto_zero] at ht ⊢
  convert ht using 1
  funext j
  simp only [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
  rw [← indicator_sub', eLpNorm_indicator_eq_eLpNorm_restrict hD]

private theorem local_limit (Ω : Domain d) (bc : BoundaryCondition)
    {u : ℕ → Field d m} {G : ℕ → FluxField d m} {v : Field d m} {W : FluxField d m}
    (h : ∀ j, LocalEnergyRepresentative bc Ω.interior (u j) (G j))
    (hu : ∀ j, MemLp (u j) 2 (bulk Ω)) (hG : ∀ j, MemLp (G j) 2 (bulk Ω))
    (hv : MemLp v 2 (bulk Ω)) (hW : MemLp W 2 (bulk Ω))
    (hval : Tendsto (fun j => (hu j).toLp (u j)) atTop (𝓝 (hv.toLp v)))
    (hgrad : Tendsto (fun j => (hG j).toLp (G j)) atTop (𝓝 (hW.toLp W))) :
    LocalEnergyRepresentative bc Ω.interior v W := by
  intro p r hr
  let μ := (volume : Measure (Point d)).restrict (Metric.ball p r)
  let D := Ω.interior
  have hD : MeasurableSet D := (referenceOpen Ω).measurableSet
  have he : μ.restrict D = volume.restrict (D ∩ Metric.ball p r) :=
    Measure.restrict_restrict hD
  have hle : μ.restrict D ≤ bulk Ω := by
    rw [he]
    exact Measure.restrict_mono inter_subset_left le_rfl
  have ht := restriction_limit hle hu hv hval
  have ht' := restriction_limit hle hG hW hgrad
  refine ⟨?_, fun hb => ?_⟩
  · have hl : volume.restrict (D ∩ Metric.ball p r) ≤ bulk Ω :=
      Measure.restrict_mono inter_subset_left le_rfl
    exact weak_limit (fun j => (h j p r hr).1)
      (hv.mono_measure hl) (hW.mono_measure hl)
      (restriction_limit hl hu hv hval) (restriction_limit hl hG hW hgrad)
  · exact weak_limit (fun j => (h j p r hr).2 hb)
      ((memLp_indicator_iff_restrict hD).mpr (hv.mono_measure hle))
      ((memLp_indicator_iff_restrict hD).mpr (hW.mono_measure hle))
      (indicator_limit hD _ _ ht) (indicator_limit hD _ _ ht')

private theorem trace_limit (Ω : Domain d) {u : ℕ → Field d m}
    {v : Lp (Value m) 2 (bulk Ω)} {t : Lp (Value m) 2 (surface Ω)}
    {V : Lp (Point d →L[ℝ] Value m) 2 (bulk Ω)}
    (h : ∀ j, SmoothNear (closure Ω.interior) (u j))
    (hu : ∀ j, MemLp (u j) 2 (bulk Ω))
    (ht : ∀ j, MemLp (u j) 2 (surface Ω))
    (hG : ∀ j, MemLp (fderiv ℝ (u j)) 2 (bulk Ω))
    (hval : Tendsto (fun j => (hu j).toLp (u j)) atTop (𝓝 v))
    (htrace : Tendsto (fun j => (ht j).toLp (u j)) atTop (𝓝 t))
    (hgrad : Tendsto (fun j => (hG j).toLp (fderiv ℝ (u j))) atTop (𝓝 V)) :
    LipTrace (closure Ω.interior) Ω.interior (surface Ω) v t := by
  have hv := Lp.memLp v
  have ht' := Lp.memLp t
  refine ⟨subset_rfl, hv, ht', u, fun j => ⟨h j, (hu j).sub hv, (ht j).sub ht', hG j⟩,
    ?_, ?_, ?_⟩
  · change Tendsto (fun j => normLp 2 (bulk Ω) (u j - (v : Field d m))) atTop (𝓝 0)
    have he := tendsto_iff_dist_tendsto_zero.mp hval
    rw [← Lp.toLp_coeFn v hv] at he
    simpa only [lp_dist] using he
  · have he := tendsto_iff_dist_tendsto_zero.mp htrace
    rw [← Lp.toLp_coeFn t ht'] at he
    simpa only [lp_dist] using he
  · intro b hb
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hgrad.cauchySeq b hb
    refine ⟨N, fun i j hi hj => ?_⟩
    change normLp 2 (bulk Ω) _ < b
    exact (lp_dist (hG i) (hG j)) ▸ hN i hi j hj

public theorem multiplication_on_lp {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ G] {K : Set (Point d)} (hK : IsCompact K)
    {μ : Measure (Point d)} (hμ : ∀ᵐ x ∂μ, x ∈ K)
    (T : Point d → E →L[ℝ] G) (hT : ContinuousOn T K) :
    ∃ L : Lp E 2 μ →L[ℝ] Lp G 2 μ, ∀ f : Lp E 2 μ,
      ⇑(L f) =ᵐ[μ] fun x => T x (f x) := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image hT.norm
  have hm : AEStronglyMeasurable T μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem hμ]
    exact hT.aestronglyMeasurable hK.measurableSet
  have hb (f : Lp E 2 μ) : ∀ᵐ x ∂μ, ‖T x (f x)‖ ≤ max B 0 * ‖f x‖ := by
    filter_upwards [hμ] with x hx
    exact ((T x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hB (mem_image_of_mem _ hx)).trans (le_max_left _ _))
        (norm_nonneg _))
  have hLp (f : Lp E 2 μ) : MemLp (fun x => T x (f x)) 2 μ :=
    (Lp.memLp f).of_le_mul
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hm.prodMk (Lp.aestronglyMeasurable f))) (hb f)
  let A (f : Lp E 2 μ) := (hLp f).toLp (fun x => T x (f x))
  have hAe (f : Lp E 2 μ) : ⇑(A f) =ᵐ[μ] fun x => T x (f x) := (hLp f).coeFn_toLp
  let L : Lp E 2 μ →ₗ[ℝ] Lp G 2 μ :=
    { toFun := A
      map_add' := fun f g => Lp.ext (by
        filter_upwards [hAe (f + g), hAe f, hAe g, Lp.coeFn_add f g, Lp.coeFn_add (A f) (A g)]
          with x hfg hf hg hsum hsum'
        rw [hfg, hsum, Pi.add_apply, hsum', Pi.add_apply, hf, hg, map_add])
      map_smul' := fun a f => Lp.ext (by
        filter_upwards [hAe (a • f), hAe f, Lp.coeFn_smul a f, Lp.coeFn_smul a (A f)]
          with x haf hf hsm hsm'
        change A (a • f) x = (a • A f) x
        rw [haf, hsm, Pi.smul_apply, hsm', Pi.smul_apply, hf, map_smul]) }
  have hn (f : Lp E 2 μ) : ‖L f‖ ≤ max B 0 * ‖f‖ := by
    change ‖A f‖ ≤ _
    have he : normLp 2 μ (f : Point d → E) = ‖f‖ := by
      rw [← norm_toLp (Lp.memLp f), Lp.toLp_coeFn]
    rw [norm_toLp (hLp f), ← he]
    exact norm_le (le_max_right _ _) (hLp f).aestronglyMeasurable (Lp.memLp f) (hb f)
  exact ⟨L.mkContinuous (max B 0) hn, hAe⟩

private theorem lift_apply {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ G] {μ : Measure (Point d)}
    {T : Point d → E →L[ℝ] G} {L : Lp E 2 μ →L[ℝ] Lp G 2 μ}
    (hL : ∀ x : Lp E 2 μ, ⇑(L x) =ᵐ[μ] fun y => T y (x y))
    {f : Point d → E} (hf : MemLp f 2 μ) :
    ∃ hg : MemLp (fun x => T x (f x)) 2 μ,
      L (hf.toLp f) = hg.toLp (fun x => T x (f x)) := by
  have he : ⇑(L (hf.toLp f)) =ᵐ[μ] fun x => T x (f x) := by
    filter_upwards [hL (hf.toLp f), hf.coeFn_toLp] with x ha hb
    rw [ha, hb]
  have hmem := (memLp_congr_ae he).mp (Lp.memLp (L (hf.toLp f)))
  exact ⟨hmem, Lp.ext (he.trans hmem.coeFn_toLp.symm)⟩

public theorem centered_bound (Ω : Domain d) [IsFiniteMeasure (surface Ω)]
    {u : Field d m} (hu : MemLp u 2 (surface Ω)) :
    LpBound 2 (surface Ω) (centerSurface Ω u) (2 * normLp 2 (surface Ω) u) := by
  have h : surfaceMean Ω u = (⨍ x, u x ∂surface Ω) := by
    rw [surfaceMean, MeasureTheory.average_eq, Measure.real]
  have hmem : MemLp (fun _ : Point d => surfaceMean Ω u) 2 (surface Ω) := memLp_const _
  refine ⟨by rw [exponent_two]; exact hu.sub hmem, ?_⟩
  exact (norm_sub_le hu hmem).trans (by rw [h]; linarith only [average_norm hu])

public theorem weak_mean {μ : Measure (Point d)} [IsFiniteMeasure μ] {u : ℕ → Field d m}
    (hu : ∀ j, MemLp (u j) 2 μ) {U : Lp (Value m) 2 μ}
    (h : HasSum (fun j => (hu j).toLp (u j)) U) (hzero : ∀ j, (∫ x, u j x ∂μ) = 0) :
    (∫ x, U x ∂μ) = 0 := by
  apply integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _
    ((Lp.memLp U).integrable (by norm_num))
  intro c
  have hc : MemLp (fun _ : Point d => c) 2 μ := memLp_const c
  let L : Lp (Value m) 2 μ →L[ℝ] ℝ := innerSL ℝ (hc.toLp (fun _ => c))
  have hterm (j : ℕ) : L ((hu j).toLp (u j)) = 0 := by
    change inner ℝ (hc.toLp (fun _ => c)) ((hu j).toLp (u j)) = 0
    rw [(inner_toLp hc (hu j)).2, integral_inner ((hu j).integrable (by norm_num)), hzero j,
      inner_zero_right]
  have hsum := h.mapL L
  simp_rw [hterm] at hsum
  have he := hsum.unique (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0)
  exact ((inner_toLp hc (Lp.memLp U)).2.symm.trans (by simpa [L, Lp.toLp_coeFn] using he))

private theorem pair_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure (Point d)} {f : ℕ → Point d → E} (hf : ∀ j, MemLp (f j) 2 μ)
    {X : Lp E 2 μ} (hX : HasSum (fun j => (hf j).toLp (f j)) X)
    {g : Point d → E} (hg : MemLp g 2 μ) :
    HasSum (fun j => ∫ x, inner ℝ (f j x) (g x) ∂μ) (∫ x, inner ℝ (X x) (g x) ∂μ) := by
  let L : Lp E 2 μ →L[ℝ] ℝ := (innerSL ℝ).flip (hg.toLp g)
  have h := hX.mapL L
  change HasSum (fun j => inner ℝ ((hf j).toLp (f j)) (hg.toLp g)) (inner ℝ X (hg.toLp g)) at h
  simp_rw [(inner_toLp (hf _) hg).2] at h
  have he := (inner_toLp (Lp.memLp X) hg).2
  rw [Lp.toLp_coeFn] at he
  rwa [he] at h

private theorem continuous_coeff_map (Ω : Domain d) (A : Coeff d m)
    (hA : SmoothCoeffNear (closure Ω.interior) A) :
    ∃ T : Point d → Vec (Fin d × Fin m) →L[ℝ] Vec (Fin d × Fin m),
      ContinuousOn T (closure Ω.interior) ∧
      ∀ U : FluxField d m, ∀ x, T x (U x) = actOnGradient A U x := by
  let b := EuclideanSpace.basisFun (Fin d × Fin m) ℝ
  let T (x : Point d) : Vec (Fin d × Fin m) →L[ℝ] Vec (Fin d × Fin m) :=
    ∑ p : Fin d × Fin m, ∑ q : Fin d × Fin m, A x p.1 q.1 p.2 q.2 •
      (EuclideanSpace.proj (𝕜 := ℝ) q).smulRight (b p)
  refine ⟨T, ?_, fun U x => ?_⟩
  · apply continuousOn_finsetSum
    intro p _
    apply continuousOn_finsetSum
    intro q _
    obtain ⟨O, _, hO, ha⟩ := hA p.1 q.1 p.2 q.2
    exact (ha.continuousOn.mono hO).smul continuousOn_const
  · apply WithLp.ofLp_injective 2
    funext p
    simp only [T, _root_.sum_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul]
    simp [b, EuclideanSpace.basisFun_apply, actOnGradient, vec,
      Fintype.sum_prod_type]

public theorem energy_limit (Ω : Domain d) (bc : BoundaryCondition) (A : Coeff d m)
    (hA : SmoothCoeffNear (closure Ω.interior) A)
    {f : ℕ → Field d m} {F : Field d m} {g : ℕ → FluxField d m}
    {W : Lp (Vec (Fin d × Fin m)) 2 (bulk Ω)}
    (hf : ∀ j, MemLp (f j) 2 (bulk Ω)) (hF : MemLp F 2 (bulk Ω))
    (hG : ∀ j, MemLp (g j) 2 (bulk Ω))
    (hsrc : HasSum (fun j => (hf j).toLp (f j)) (hF.toLp F))
    (hgrad : HasSum (fun j => (hG j).toLp (g j)) W)
    (heq : ∀ j, EnergyEquation bc Ω.interior A (volumeLoad Ω.interior (f j) 0) (g j)) :
    EnergyEquation bc Ω.interior A (volumeLoad Ω.interior F 0) W := by
  let μ := bulk Ω
  let S : Set (Lp (Vec (Fin d × Fin m)) 2 μ) :=
    {v | ∃ φ : Field d m, EnergyTest bc Ω.interior φ ∧
        ∃ hφ : MemLp (gradVec φ) 2 μ, v = hφ.toLp (gradVec φ)}
  have hsum (I : Finset ℕ) : EnergyGradient bc Ω.interior (∑ j ∈ I, g j) := by
    classical
    induction I using Finset.induction_on with
    | empty => simpa only [sum_empty] using (EnergyGradientLinear.proof Ω.interior bc).1
    | @insert a I ha ht =>
      rw [sum_insert ha]
      exact (EnergyGradientLinear.proof Ω.interior bc).2.1 _ _ (heq a).1 ht
  have hgclos (I : Finset ℕ) : (∑ j ∈ I, (hG j).toLp (g j)) ∈ closure S := by
    rw [← finite_lp_sum hG]
    exact (hsum I).2
  refine ⟨⟨Lp.memLp W, ?_⟩, ?_⟩
  · change (Lp.memLp W).toLp (W : FluxField d m) ∈ closure S
    rw [Lp.toLp_coeFn]
    exact isClosed_closure.mem_of_tendsto hgrad (Eventually.of_forall hgclos)
  · intro ψ hψ
    have hψL := smooth_mem Ω (smooth_global hψ.1)
    have hψG := smooth_mem Ω (smooth_grad (smooth_global hψ.1))
    obtain ⟨T, hTc, hT⟩ := continuous_coeff_map Ω A hA
    have hae : ∀ᵐ x ∂μ, x ∈ closure Ω.interior :=
      (ae_restrict_mem (referenceOpen Ω).measurableSet).mono (fun _ hx => subset_closure hx)
    obtain ⟨L, hL⟩ := multiplication_on_lp Ω.bounded.isCompact_closure hae T hTc
    choose hmap hEq using fun j => lift_apply hL (hG j)
    have hs := hgrad.mapL L
    simp_rw [hEq] at hs
    have hleft := pair_limit hmap hs hψG
    have hright := pair_limit hf hsrc hψL
    have hi : (∫ x, inner ℝ ((L W) x) (gradVec ψ x) ∂μ) =
        ∫ x, gradientPair A W (gradVec ψ) x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hL W] with x hx
      exact congrArg (fun z => inner ℝ z (gradVec ψ x)) (hx.trans (hT W x))
    have hterm (j : ℕ) :
        (∫ x, inner ℝ (T x (g j x)) (gradVec ψ x) ∂μ) =
          ∫ x, inner ℝ (f j x) (ψ x) ∂μ := by
      simp_rw [hT]
      exact (heq j).2 ψ hψ |>.2.trans (by simp [volumeLoad, μ, bulk])
    simp_rw [hterm, hi] at hleft
    have hR : (∫ x, inner ℝ ((hF.toLp F) x) (ψ x) ∂μ) =
        ∫ x, inner ℝ (F x) (ψ x) ∂μ := integral_congr_ae
      (hF.coeFn_toLp.mono fun x hx => congrArg (fun y => inner ℝ y (ψ x)) hx)
    rw [hR] at hright
    exact ⟨(inner_toLp (action_mem Ω hA (Lp.memLp W)) hψG).1,
      (hleft.unique hright).trans (by simp [volumeLoad, μ, bulk])⟩

public theorem cell_map {A : Coeff d m} {χ : Corrector d m} (hχ : IsCorrector A χ)
    (ε : ℝ) {ζ : Point d → ℝ} {S : Set (Point d)} (hζ : SmoothNear S ζ) :
    ∃ T : Point d → Vec (Fin d × Fin m) →L[ℝ] Value m, ContinuousOn T S ∧
      ∀ (V : FluxField d m) (x : Point d), T x (V x) = lipCellTerm χ ε ζ V x := by
  let T (x : Point d) : Vec (Fin d × Fin m) →L[ℝ] Value m :=
    ε • (ζ x • ∑ k, ∑ β, (EuclideanSpace.proj (𝕜 := ℝ) (k, β)).smulRight
      (χ k β (ε⁻¹ • x)))
  refine ⟨T, ?_, ?_⟩
  · obtain ⟨O, _, hO, hs⟩ := hζ
    have h : ContinuousOn (fun x => ζ x • ∑ k, ∑ β,
        (EuclideanSpace.proj (𝕜 := ℝ) (k, β)).smulRight (χ k β (ε⁻¹ • x))) S := by
      apply (hs.continuousOn.mono hO).smul
      apply continuousOn_finsetSum
      intro k _
      apply continuousOn_finsetSum
      intro β _
      exact (((ContinuousLinearMap.smulRightL ℝ _ _) (EuclideanSpace.proj (k, β))).continuous.comp
        ((hχ k β).1.continuous.comp (continuous_const (y := ε⁻¹) |>.smul continuous_id))).continuousOn
    exact h.const_smul ε
  · intro V x
    simp only [T, lipCellTerm, _root_.smul_apply, _root_.sum_apply,
      ContinuousLinearMap.smulRight_apply, PiLp.proj_apply]
private def spatialRow (α : Fin m) : Vec (Fin d × Fin m) →L[ℝ] Point d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => vec fun i => w (i, α)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
private def insertRow (α : Fin m) : Point d →L[ℝ] Vec (Fin m × Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => vec fun p => if p.1 = α then w p.2 else 0
      map_add' := by
        intro u v
        apply WithLp.ofLp_injective 2
        funext p
        by_cases hp : p.1 = α <;> simp [vec, hp]
      map_smul' := by
        intro c u
        apply WithLp.ofLp_injective 2
        funext p
        by_cases hp : p.1 = α <;> simp [vec, hp] }

private theorem inner_insert (V : Vec (Fin m × Fin d)) (α : Fin m) (X : Point d) :
    inner ℝ V (insertRow α X) = inner ℝ (BoundaryLayers.row V α) X := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
    insertRow, BoundaryLayers.row, vec]
  rw [Finset.sum_comm]
  simp

private theorem normal_unit (Ω : Domain d) {x : Point d} (hx : x ∈ boundary Ω) :
    ‖Ω.normal x‖ = 1 := by
  obtain ⟨_, _, _, h⟩ := Ω.definingFunction
  exact (h x hx).2.1

private theorem tangent_project (n a : Point d) (hn : ‖n‖ = 1) :
    inner ℝ (project n a) n = 0 := by
  simp [project, inner_sub_left, real_inner_smul_left, real_inner_comm a n, hn]

private theorem tangent_inner (n a b : Point d) (h : inner ℝ b n = 0) :
    inner ℝ (project n a) b = inner ℝ a b := by
  have h' : inner ℝ n b = 0 := (real_inner_comm b n).trans h
  simp [project, inner_sub_left, real_inner_smul_left, h']

private theorem surface_operator (Ω : Domain d) :
    ∃ T : Point d → Vec (Fin d × Fin m) →L[ℝ] Vec (Fin m × Fin d),
      ContinuousOn T (boundary Ω) ∧
      ∀ x V α, BoundaryLayers.row (T x V) α = project (Ω.normal x) (spatialRow α V) := by
  let T (x : Point d) : Vec (Fin d × Fin m) →L[ℝ] Vec (Fin m × Fin d) :=
    ∑ α, ((insertRow α).comp (spatialRow α) -
      ((ContinuousLinearMap.smulRightL ℝ _ _)
        ((innerSL ℝ (Ω.normal x)).comp (spatialRow α))) (insertRow α (Ω.normal x)))
  obtain ⟨O, _, hO, hn⟩ := Ω.smoothNormal
  have hn' := hn.continuousOn.mono hO
  refine ⟨T, ?_, ?_⟩
  · unfold T
    apply continuousOn_finsetSum
    intro α _
    apply continuousOn_const.sub
    have hinner : ContinuousOn (fun x => (innerSL ℝ (Ω.normal x)).comp (spatialRow α))
        (boundary Ω) := by
      exact ((ContinuousLinearMap.compL ℝ _ _ _).flip (spatialRow α)).continuous.comp_continuousOn
        ((innerSL ℝ).continuous.comp_continuousOn hn')
    exact (((ContinuousLinearMap.smulRightL ℝ _ _).continuous.comp_continuousOn hinner).clm_apply
      ((insertRow α).continuous.comp_continuousOn hn'))
  · intro x V α
    apply WithLp.ofLp_injective 2
    funext i
    change (T x V) (α, i) = project (Ω.normal x) (spatialRow α V) i
    have hEq (c : Fin m) :
        (((insertRow c).comp (spatialRow c) -
          ((innerSL ℝ (Ω.normal x)).comp (spatialRow c)).smulRight
            (insertRow c (Ω.normal x)) : Vec (Fin d × Fin m) →L[ℝ] Vec (Fin m × Fin d)) V) (α, i) =
        if α = c then project (Ω.normal x) (spatialRow c V) i else 0 := by
      change ((if α = c then (spatialRow c V) i else 0) -
        inner ℝ (Ω.normal x) (spatialRow c V) * (if α = c then Ω.normal x i else 0)) = _
      by_cases h : α = c <;> simp [h, project]
    have hsum :
        (T x V) (α, i) = ∑ c,
          (((insertRow c).comp (spatialRow c) -
            ((innerSL ℝ (Ω.normal x)).comp (spatialRow c)).smulRight
              (insertRow c (Ω.normal x)) : Vec (Fin d × Fin m) →L[ℝ] Vec (Fin m × Fin d)) V) (α, i) := by
      simp only [T, ContinuousLinearMap.smulRightL_apply_apply, _root_.sum_apply,
        WithLp.ofLp_sum, Finset.sum_apply]
    rw [hsum]
    simp_rw [hEq]
    simp

private theorem smooth_tangent (Ω : Domain d) {Y : Point d → Point d}
    (hY : ContDiff ℝ ∞ Y) : SmoothNear (boundary Ω) (tangentField Ω Y) := by
  obtain ⟨O, hO, hS, hn⟩ := Ω.smoothNormal
  refine ⟨O, hO, hS, ?_⟩
  exact hY.contDiffOn.sub ((hn.inner ℝ hY.contDiffOn).smul hn)

private theorem smooth_surface_div (Ω : Domain d) {X : Point d → Point d}
    (hX : SmoothNear (boundary Ω) X) : SmoothNear (boundary Ω) (surfaceDiv Ω X) := by
  obtain ⟨O, hO, hS, h⟩ := smooth_deriv hX
  obtain ⟨V, hV, hSV, hn⟩ := Ω.smoothNormal
  refine ⟨V ∩ O, hV.inter hO, subset_inter hSV hS, ContDiffOn.sum fun i _ => ?_⟩
  have hn' := hn.mono (inter_subset_left : V ∩ O ⊆ V)
  exact (contDiffOn_const.sub ((hn'.inner ℝ contDiffOn_const).smul hn')).inner ℝ
    ((h.mono inter_subset_right).clm_apply contDiffOn_const)

private theorem gradient_coordinate {u : Field d m} (x : Point d) (α : Fin m) (X : Point d) :
    fderiv ℝ (fun y => u y α) x X =
      inner ℝ (spatialRow α (gradVec u x)) X ∨ ¬ DifferentiableAt ℝ u x := by
  by_cases hu : DifferentiableAt ℝ u x
  · left
    have he : (fderiv ℝ (fun y => u y α) x) =
        (EuclideanSpace.proj (𝕜 := ℝ) α).comp (fderiv ℝ u x) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) α).hasFDerivAt.comp x hu.hasFDerivAt).fderiv
    rw [he, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr X]
    simp [spatialRow, vec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, gradVec,
      derivCoord, EuclideanSpace.basisFun_apply, basis]
  · exact Or.inr hu

public theorem surface_limit (hGreen : SurfaceGreen.Stmt) (Ω : Domain d) (hd : 2 ≤ d) :
    ∃ C > 0, ∀ {v : ℕ → Field d m} {s : Lp (Value m) 2 (surface Ω)}
      {G : Lp (Vec (Fin d × Fin m)) 2 (surface Ω)}
      (_hv : ∀ j, SmoothNear (closure Ω.interior) (v j))
      (hvs : ∀ j, MemLp (v j) 2 (surface Ω)) (hvg : ∀ j, MemLp (gradVec (v j)) 2 (surface Ω)),
      HasSum (fun j => (hvs j).toLp (v j)) s →
      HasSum (fun j => (hvg j).toLp (gradVec (v j))) G →
      BoundaryWOneBound Ω 2 s (‖s‖ + C * ‖G‖) := by
  let σ := surface Ω
  have : IsFiniteMeasure σ := finite_surface Ω hd
  have hk : IsCompact (boundary Ω) :=
    Ω.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hae : ∀ᵐ x ∂σ, x ∈ boundary Ω := ae_restrict_mem isClosed_frontier.measurableSet
  obtain ⟨T, hTc, hT⟩ := surface_operator (m := m) Ω
  obtain ⟨L, hL⟩ := multiplication_on_lp hk hae T hTc
  refine ⟨‖L‖ + 1, by positivity, ?_⟩
  intro v s G hv hvs hvg hs hG
  let P := L G
  have hP : MemLp P 2 σ := Lp.memLp P
  have hsL : MemLp s 2 σ := Lp.memLp s
  have hPt : ∀ᵐ x ∂σ, ∀ α, inner ℝ (BoundaryLayers.row (P x) α) (Ω.normal x) = 0 := by
    filter_upwards [hL G, hae] with x hx hx'
    intro α
    rw [show P x = T x (G x) from hx, hT]
    exact tangent_project _ _ (normal_unit Ω hx')
  refine ⟨by rw [exponent_two]; exact hsL, P, ⟨hsL.integrable (by norm_num),
    hP.integrable (by norm_num), hPt, ?_⟩, by rw [exponent_two]; exact hP, ?_⟩
  · intro α Y hY
    let X := tangentField Ω Y
    have hX := smooth_tangent Ω hY
    have hproj (x : Point d) (hx : x ∈ boundary Ω) : inner ℝ (X x) (Ω.normal x) = 0 :=
      tangent_project _ _ (normal_unit Ω hx)
    let l (x : Point d) : Value m := surfaceDiv Ω X x • EuclideanSpace.single α 1
    let r (x : Point d) : Vec (Fin m × Fin d) := insertRow α (X x)
    have hlc : ContinuousOn l (boundary Ω) := by
      obtain ⟨O, _, hO, h⟩ := smooth_surface_div Ω hX
      exact (h.continuousOn.mono hO).smul continuousOn_const
    have hrc : ContinuousOn r (boundary Ω) := by
      obtain ⟨O, _, hO, h⟩ := hX
      exact (insertRow α).continuous.comp_continuousOn (h.continuousOn.mono hO)
    have hl := bounded_mem hk hae hlc
    have hr := bounded_mem hk hae hrc
    have hlEq (f : Field d m) (x : Point d) :
        inner ℝ (f x) (l x) = f x α * surfaceDiv Ω X x := by
      simp [l, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        mul_comm]
    have hrEq (W : Point d → Vec (Fin m × Fin d)) (x : Point d) :
        inner ℝ (W x) (r x) = inner ℝ (BoundaryLayers.row (W x) α) (X x) :=
      inner_insert _ _ _
    refine ⟨by simpa only [hlEq] using (inner_toLp hsL hl).1,
      by simpa only [hrEq] using (inner_toLp hP hr).1, ?_⟩
    choose hmap hEq using fun j => lift_apply hL (hvg j)
    have hprojSum := hG.mapL L
    simp_rw [hEq] at hprojSum
    have hleft := pair_limit hvs hs hl
    have hright := (pair_limit hmap hprojSum hr).neg
    simp_rw [hlEq] at hleft
    have hrEq' (w : Vec (Fin m × Fin d)) (x : Point d) :
        inner ℝ w (r x) = inner ℝ (BoundaryLayers.row w α) (X x) :=
      inner_insert w α (X x)
    simp_rw [hrEq'] at hright
    have he (j : ℕ) : (∫ x, v j x α * surfaceDiv Ω X x ∂σ) =
        -(∫ x, inner ℝ (BoundaryLayers.row (T x (gradVec (v j) x)) α) (X x) ∂σ) := by
      obtain ⟨O, hO, hS, hc⟩ := hv j
      have hc' : SmoothNear (boundary Ω) (fun x => v j x α) :=
        ⟨O, hO, frontier_subset_closure.trans hS,
          (EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.comp_contDiffOn hc⟩
      have hg := (hGreen Ω hd (fun x => v j x α) X hc' hX hproj).2.2
      rw [hg]
      congr 1
      apply integral_congr_ae
      filter_upwards [hae] with x hx
      rw [hT, tangent_inner _ _ _ (hproj x hx)]
      exact (gradient_coordinate x α (X x)).resolve_right
        (fun h => h (point_diff (hv j) (frontier_subset_closure hx)))
    have hleft' := hleft.congr_fun (fun j => (he j).symm)
    exact hleft'.unique hright
  · change normLp 2 σ s + normLp 2 σ P ≤ _
    rw [← norm_toLp hsL, ← norm_toLp hP, Lp.toLp_coeFn, Lp.toLp_coeFn]
    exact add_le_add le_rfl ((L.le_opNorm G).trans (by
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))

private theorem weak_add {D : Set (Point d)} {u v : Field d m} {U V : FluxField d m}
    (hu : HasWeakGradientOn D u U) (hv : HasWeakGradientOn D v V) :
    HasWeakGradientOn D (u + v) (U + V) := by
  refine ⟨hu.1.add hv.1, hu.2.1.add hv.2.1, fun i ψ hψ => ?_⟩
  obtain ⟨hu₁, hu₂, hu₃⟩ := hu.2.2 i ψ hψ
  obtain ⟨hv₁, hv₂, hv₃⟩ := hv.2.2 i ψ hψ
  have he (x : Point d) : fluxRow (U + V) i x = fluxRow U i x + fluxRow V i x :=
    (row i).map_add _ _
  simp only [Pi.add_apply, he, inner_add_left, integral_add hu₁ hv₁, integral_add hu₂ hv₂]
  exact ⟨hu₁.add hv₁, hu₂.add hv₂, by rw [hu₃, hv₃, neg_add]⟩

private theorem local_add {D : Set (Point d)} {bc : BoundaryCondition}
    {u v : Field d m} {U V : FluxField d m}
    (hu : LocalEnergyRepresentative bc D u U) (hv : LocalEnergyRepresentative bc D v V) :
    LocalEnergyRepresentative bc D (u + v) (U + V) := by
  intro p R hR
  refine ⟨weak_add (hu p R hR).1 (hv p R hR).1, ?_⟩
  intro hb
  simpa only [indicator_add'] using weak_add ((hu p R hR).2 hb) ((hv p R hR).2 hb)

private theorem weak_zero (D : Set (Point d)) :
    HasWeakGradientOn D (0 : Field d m) 0 := by
  refine ⟨MemLp.zero, MemLp.zero, fun i ψ _ => ?_⟩
  have hrow (x : Point d) : fluxRow (0 : FluxField d m) i x = 0 := (row i).map_zero
  simp only [Pi.zero_apply, inner_zero_left, hrow, integral_zero, neg_zero]
  exact ⟨integrable_zero _ _ _, integrable_zero _ _ _, trivial⟩

private theorem local_partial {D : Set (Point d)} {bc : BoundaryCondition}
    {f : ℕ → Field d m} {g : ℕ → FluxField d m}
    (h : ∀ j, LocalEnergyRepresentative bc D (f j) (g j)) (I : Finset ℕ) :
    LocalEnergyRepresentative bc D (∑ j ∈ I, f j) (∑ j ∈ I, g j) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    intro p R _
    refine ⟨weak_zero _, fun _ => ?_⟩
    have he (E : Type) [Zero E] : D.indicator (0 : Point d → E) = 0 := by
      funext x
      by_cases hx : x ∈ D <;> simp [hx]
    have h₁ := he (Value m)
    have h₂ := he (Vec (Fin d × Fin m))
    exact h₁.symm ▸ h₂.symm ▸ weak_zero _
  | @insert j I hj hI =>
    simp only [sum_insert hj]
    exact local_add (h j) hI

private theorem weak_partial {D : Set (Point d)} {f : ℕ → Field d m} {g : ℕ → FluxField d m}
    (h : ∀ j, HasWeakGradientOn D (f j) (g j)) (I : Finset ℕ) :
    HasWeakGradientOn D (∑ j ∈ I, f j) (∑ j ∈ I, g j) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    exact weak_zero D
  | @insert j I hj hI =>
    rw [sum_insert hj, sum_insert hj]
    exact weak_add (h j) hI

public theorem toLp_eq_ae {E : Type*} [NormedAddCommGroup E] {μ : Measure (Point d)}
    {f g : Point d → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (he : f =ᵐ[μ] g) : hf.toLp f = hg.toLp g :=
  Lp.ext (hf.coeFn_toLp.trans (he.trans hg.coeFn_toLp.symm))

private theorem partial_convergence_ae {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (Point d)} {f g : ℕ → Point d → E}
    (hf : ∀ j, MemLp (f j) 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
    {D : Lp E 2 μ} (h : HasSum (fun j => (hf j).toLp (f j)) D)
    (he : ∀ n, g n =ᵐ[μ] ∑ j ∈ range n, f j) :
    Tendsto (fun n => (hg n).toLp (g n)) atTop (𝓝 D) := by
  apply (partial_convergence hf h).congr
  intro n
  exact (toLp_eq_ae (hg n) (memLp_finsetSum' (range n) (fun j _ => hf j)) (he n)).symm

public theorem sum_trace (Ω : Domain d) {v : ℕ → Field d m}
    {u : Lp (Value m) 2 (bulk Ω)} {t : Lp (Value m) 2 (surface Ω)}
    {D : Lp (Point d →L[ℝ] Value m) 2 (bulk Ω)}
    (hv : ∀ j, SmoothNear (closure Ω.interior) (v j))
    (hV : ∀ j, MemLp (v j) 2 (bulk Ω)) (hS : ∀ j, MemLp (v j) 2 (surface Ω))
    (hD : ∀ j, MemLp (fderiv ℝ (v j)) 2 (bulk Ω))
    (hu : HasSum (fun j => (hV j).toLp (v j)) u)
    (ht : HasSum (fun j => (hS j).toLp (v j)) t)
    (hder : HasSum (fun j => (hD j).toLp (fderiv ℝ (v j))) D) :
    LipTrace (closure Ω.interior) Ω.interior (surface Ω) u t := by
  let U (n : ℕ) : Field d m := ∑ j ∈ range n, v j
  have hUs (n : ℕ) : SmoothNear (closure Ω.interior) (U n) := partial_smooth hv _
  have hUD (n : ℕ) : MemLp (fderiv ℝ (U n)) 2 (bulk Ω) :=
    bulk_mem Ω (smooth_deriv (hUs n))
  let μ := bulk Ω
  let σ := surface Ω
  have hU (n : ℕ) : MemLp (U n) 2 μ := memLp_finsetSum' _ (fun j _ => hV j)
  have hT (n : ℕ) : MemLp (U n) 2 σ := memLp_finsetSum' _ (fun j _ => hS j)
  have hU' : Tendsto (fun j => (hU j).toLp (U j)) atTop (𝓝 u) :=
    partial_convergence hV hu
  have hT' : Tendsto (fun j => (hT j).toLp (U j)) atTop (𝓝 t) :=
    partial_convergence hS ht
  let f (j : ℕ) := fderiv ℝ (v j)
  let g (n : ℕ) := fderiv ℝ (U n)
  have he (n : ℕ) : g n =ᵐ[μ] ∑ j ∈ range n, f j := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Point d)))
      (referenceOpen Ω).measurableSet] with x hx
    exact partial_deriv hv (range n) (subset_closure hx)
  have hD' : Tendsto (fun j => (hUD j).toLp (g j)) atTop (𝓝 D) :=
    partial_convergence_ae (f := f) (g := g) hD hUD hder he
  exact trace_limit Ω (u := U) (v := u) (t := t) (V := D) hUs hU hT hUD hU' hT' hD'

public theorem sum_local (Ω : Domain d) {bc : BoundaryCondition}
    {f : ℕ → Field d m} {g : ℕ → FluxField d m}
    {u : Lp (Value m) 2 (bulk Ω)} {W : Lp (Vec (Fin d × Fin m)) 2 (bulk Ω)}
    (h : ∀ j, LocalEnergyRepresentative bc Ω.interior (f j) (g j))
    (hf : ∀ j, MemLp (f j) 2 (bulk Ω)) (hg : ∀ j, MemLp (g j) 2 (bulk Ω))
    (hu : HasSum (fun j => (hf j).toLp (f j)) u)
    (hW : HasSum (fun j => (hg j).toLp (g j)) W) :
    LocalEnergyRepresentative bc Ω.interior u W := by
  apply local_limit Ω bc (fun n => local_partial h (range n))
    (fun n => memLp_finsetSum' (range n) (fun j _ => hf j))
    (fun n => memLp_finsetSum' (range n) (fun j _ => hg j)) (Lp.memLp u) (Lp.memLp W)
  · simpa only [Lp.toLp_coeFn] using partial_convergence hf hu
  · simpa only [Lp.toLp_coeFn] using partial_convergence hg hW

public theorem sum_weak (Ω : Domain d) {f : ℕ → Field d m} {g : ℕ → FluxField d m}
    {u : Field d m} {W : FluxField d m}
    (h : ∀ j, HasWeakGradientOn Ω.interior (f j) (g j))
    (hu : MemLp u 2 (bulk Ω)) (hW : MemLp W 2 (bulk Ω))
    (hval : HasSum (fun j => (h j).1.toLp (f j)) (hu.toLp u))
    (hgrad : HasSum (fun j => (h j).2.1.toLp (g j)) (hW.toLp W)) :
    HasWeakGradientOn Ω.interior u W := by
  exact weak_limit (fun n => weak_partial h (range n)) hu hW
    (partial_convergence (fun j => (h j).1) hval) (partial_convergence (fun j => (h j).2.1) hgrad)

public theorem smooth_weak (Ω : Domain d) (hd : 2 ≤ d) {u : Field d m}
    (hu : SmoothNear (closure Ω.interior) u) : HasWeakGradientOn Ω.interior u (gradVec u) := by
  obtain ⟨p, _, R, hR, hball⟩ := reference_ball Ω hd
  have he : Ω.interior ∩ Metric.ball p R = Ω.interior := inter_eq_left.mpr hball
  have h := SmoothLocalEnergy.proof Ω Ω.interior Ω.normal hd (referenceClass Ω)
    .conormal u hu (by simp) p R hR
  exact he ▸ h.1

public theorem difference_series {E : Type*} [NormedAddCommGroup E] {μ : Measure (Point d)}
    {f g : ℕ → Point d → E} (hf : ∀ j, MemLp (f j) 2 μ) (hg : ∀ j, MemLp (g j) 2 μ)
    {u v : Lp E 2 μ}
    (hu : HasSum (fun j => (hf j).toLp (f j)) u) (hv : HasSum (fun j => (hg j).toLp (g j)) v) :
    HasSum (fun j => ((hf j).sub (hg j)).toLp (f j - g j)) (u - v) := by
  have h := hu.sub hv
  exact h.congr_fun (fun j => (MemLp.toLp_sub (hf j) (hg j)).symm)

public theorem norm_difference {E : Type*} [NormedAddCommGroup E] {μ : Measure (Point d)}
    (u v : Lp E 2 μ) : normLp 2 μ ((u : Point d → E) - (v : Point d → E)) = ‖u - v‖ := by
  rw [← norm_toLp ((Lp.memLp u).sub (Lp.memLp v)), MemLp.toLp_sub (Lp.memLp u) (Lp.memLp v),
    Lp.toLp_coeFn, Lp.toLp_coeFn]
end BoundaryLayers.FixedRate
