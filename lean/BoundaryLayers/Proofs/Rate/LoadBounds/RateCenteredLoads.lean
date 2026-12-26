/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.Problems
public import BoundaryLayers.Statements.Found.Integration
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Dio.SurfaceTails.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Centering and tangential compatibility for SZ16 L113–164 and L3472–3486. -/

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem tangent_coord_integral (hGreen : TangentialGreen.Stmt)
    (Ω : Domain d) (hd : 2 ≤ d) {g : Point d → Vec (NeumannIndex d m)}
    (hg : ContDiff ℝ ∞ g) (i j : Fin d) (α : Fin m) :
    let f := fun x => fderiv ℝ g x (tangent (Ω.normal x) i j) (i, j, α)
    Integrable f (surface Ω) ∧ (∫ x, f x ∂surface Ω) = 0 := by
  let L : Vec (NeumannIndex d m) →L[ℝ] Value 1 :=
    (EuclideanSpace.proj (i, j, α)).smulRight (basis 0)
  let u : Field d 1 := fun x => L (g x)
  have hu : SmoothNear (boundary Ω) u :=
    ⟨univ, isOpen_univ, subset_univ _, (L.contDiff.comp hg).contDiffOn⟩
  have hv : SmoothNear (boundary Ω) (fun _ : Point d => basis (0 : Fin 1)) :=
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  obtain ⟨hf, _, hz⟩ := hGreen Ω hd i j u (fun _ => basis 0) hu hv
  have heq (x : Point d) :
      inner ℝ (fderiv ℝ u x (tangent (Ω.normal x) i j)) (basis 0) =
        fderiv ℝ g x (tangent (Ω.normal x) i j) (i, j, α) := by
    rw [show fderiv ℝ u x = L.comp (fderiv ℝ g x) from
      ((L.hasFDerivAt).comp x ((hg.differentiable (by simp) x).hasFDerivAt)).fderiv]
    simp [L, basis, EuclideanSpace.inner_single_right]
  simp only [heq] at hf hz
  exact ⟨hf, by simpa using hz⟩

private theorem smooth_tangential (Ω : Domain d) {g : Point d → Vec (NeumannIndex d m)}
    (hg : ContDiff ℝ ∞ g) : SmoothNear (boundary Ω) (TangentialDatum Ω g) := by
  obtain ⟨U, hU, hsub, hn⟩ := Ω.smoothNormal
  refine ⟨U, hU, hsub, ?_⟩
  unfold TangentialDatum vec
  apply PiLp.contDiff_toLp.comp_contDiffOn
  apply contDiffOn_pi.mpr
  intro α
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  have ht : ContDiffOn ℝ ∞ (fun x => tangent (Ω.normal x) i j) U :=
    (((EuclideanSpace.proj i).contDiff.comp_contDiffOn hn).smul contDiffOn_const).sub
      (((EuclideanSpace.proj j).contDiff.comp_contDiffOn hn).smul contDiffOn_const)
  exact (EuclideanSpace.proj (𝕜 := ℝ) (i, j, α)).contDiff.comp_contDiffOn
    ((hg.contDiffOn.fderiv_of_isOpen hU (by simp)).clm_apply ht)

private theorem aeboundary (Ω : Domain d) : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
  ae_restrict_mem isClosed_frontier.measurableSet

private theorem boundary_compact (Ω : Domain d) : IsCompact (boundary Ω) :=
  Ω.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

private theorem surface_mass (Ω : Domain d) (hd : 2 ≤ d) :
    0 < surface Ω univ ∧ IsFiniteMeasure (surface Ω) := by
  have href : InDomainClass Ω Ω.interior Ω.normal :=
    Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], fun x _ => by simp⟩
  have hproper : Ω.interior ≠ univ := by
    intro h
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    exact (NormedSpace.unbounded_univ ℝ (Point d)) (h ▸ Ω.bounded)
  obtain ⟨x, hx⟩ := (DomainClassBasic.proof Ω Ω.interior Ω.normal hd href).2.2.2.1 hproper
  obtain ⟨c, hc, hlower⟩ := DioSurfaceBallLower.proof hd Ω
  obtain ⟨C, _, hupper⟩ := DomainSurfaceBall.proof Ω hd
  obtain ⟨r, hr, hsub⟩ :=
    (Ω.bounded.closure.subset frontier_subset_closure).subset_ball_lt 0 (0 : Point d)
  refine ⟨?_, ⟨?_⟩⟩
  · have hb : ENNReal.ofReal c ≤ surface Ω (Metric.ball x 1) := by
      simpa using hlower x hx 1 zero_lt_one
    exact (ENNReal.ofReal_pos.mpr hc).trans_le (hb.trans (measure_mono (subset_univ _)))
  · exact (measure_mono_ae ((aeboundary Ω).mono fun x hx _ => hsub hx)).trans_lt
      ((hupper Ω.interior Ω.normal href 0 r hr).trans_lt ENNReal.ofReal_lt_top)

private theorem surface_memLp (Ω : Domain d) [IsFiniteMeasure (surface Ω)] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Point d → E} (hf : ContinuousOn f (boundary Ω)) :
    MemLp f ⊤ (surface Ω) := by
  obtain ⟨M, hM⟩ := (boundary_compact Ω).bddAbove_image hf.norm
  exact MemLp.of_bound (hf.aestronglyMeasurable isClosed_frontier.measurableSet) M
    ((aeboundary Ω).mono fun x hx => hM (mem_image_of_mem _ hx))

private theorem smooth_diagonal {ι : Type*} [Fintype ι] {g : BoundaryInput d ι}
    (hg : SmoothDatum g) (ε : ℝ) : ContDiff ℝ ∞ (diagonalDatum g ε) :=
  hg.1.comp (contDiff_id.prodMk (contDiff_id.const_smul ε⁻¹))

/-- The order-zero fast jet bounds the value at every phase. -/
public theorem RateDatumBound.value_le {ι : Type*} [Fintype ι] {Ω : Domain d}
    {g : BoundaryInput d ι} {B : ℝ} (h : RateDatumBound Ω 0 g B)
    {x : Point d} (hx : x ∈ boundary Ω) (θ : Point d) : ‖g (x, θ)‖ ≤ B := by
  simpa only [norm_iteratedFDeriv_zero] using (h.2 x hx θ).2 0 le_rfl

/-- An almost-everywhere bound controls the real-valued essential supremum. -/
public theorem rateLpNormTop_le {E X : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E} {B : ℝ} (hf : MemLp f ⊤ μ) (hB : 0 ≤ B)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ B) : lpNorm f ⊤ μ ≤ B := by
  rw [← toReal_eLpNorm, eLpNorm_exponent_top hf.aestronglyMeasurable, ← ENNReal.toReal_ofReal hB]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound h)

private theorem average_continuous (Ω : Domain d) [IsProbabilityMeasure (torus d)]
    {g : BoundaryInput d (Fin m)} (hg : SmoothDatum g) :
    ContinuousOn (averageFlux g) (boundary Ω) := by
  let K : Set (Point d) :=
    (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)) ⁻¹' (univ.pi fun _ => Icc 0 1)
  have hK : IsCompact K :=
    (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isCompact_preimage.mpr
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have hcell : cell d ⊆ K := fun θ hθ => mem_univ_pi.mpr fun i => Ico_subset_Icc_self (hθ i)
  have hmeas : MeasurableSet (cell d) := by
    have heq : cell d = ⋂ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Ico 0 1 := by
      ext θ
      simp [cell]
    rw [heq]
    exact MeasurableSet.iInter fun i =>
      measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable
  obtain ⟨M, hM⟩ := ((boundary_compact Ω).prod hK).bddAbove_image hg.1.continuous.norm.continuousOn
  change ContinuousOn (fun x => ∫ θ, g (x, θ) ∂torus d) (boundary Ω)
  apply continuousOn_of_dominated (bound := fun _ => M)
  · intro x _
    exact (hg.1.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro x hx
    exact (ae_restrict_mem (μ := volume) hmeas).mono fun θ hθ =>
      hM (mem_image_of_mem _ ⟨hx, hcell hθ⟩)
  · exact integrable_const _
  · exact Eventually.of_forall fun θ =>
      (hg.1.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn

private theorem center_integral (Ω : Domain d) [IsFiniteMeasure (surface Ω)]
    (hpos : 0 < surface Ω univ) {f : Field d m} (hf : Integrable f (surface Ω)) :
    Integrable (centerSurface Ω f) (surface Ω) ∧
      (∫ x, centerSurface Ω f x ∂surface Ω) = 0 := by
  have hmass : 0 < (surface Ω).real univ :=
    ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  refine ⟨hf.sub (integrable_const _), ?_⟩
  change (∫ x, f x - surfaceMean Ω f ∂surface Ω) = 0
  rw [integral_sub hf (integrable_const _), integral_const]
  simp only [surfaceMean, smul_smul, measureReal_def] at *
  rw [mul_inv_cancel₀ hmass.ne', one_smul, sub_self]

private theorem center_bound (Ω : Domain d) [IsFiniteMeasure (surface Ω)]
    {f : Field d m} (hf : MemLp (centerSurface Ω f) ⊤ (surface Ω))
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ᵐ x ∂surface Ω, ‖f x‖ ≤ B) :
    lpNorm (centerSurface Ω f) ⊤ (surface Ω) ≤ 2 * B := by
  have hm : ‖surfaceMean Ω f‖ ≤ B := by
    change ‖((surface Ω).real univ)⁻¹ • (∫ x, f x ∂surface Ω)‖ ≤ B
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    by_cases hz : (surface Ω).real univ = 0
    · simp [hz, hB]
    · have hpos : 0 < (surface Ω).real univ := lt_of_le_of_ne (by positivity) (Ne.symm hz)
      calc
        _ ≤ ((surface Ω).real univ)⁻¹ * (B * (surface Ω).real univ) :=
          mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const h) (by positivity)
        _ = B := by field_simp
  apply rateLpNormTop_le hf (by positivity)
  filter_upwards [h] with x hx
  exact (norm_sub_le _ _).trans (by linarith)

private theorem tangent_integral (hGreen : TangentialGreen.Stmt) (Ω : Domain d)
    [IsFiniteMeasure (surface Ω)] (hd : 2 ≤ d) {g : Point d → Vec (NeumannIndex d m)}
    (hg : ContDiff ℝ ∞ g) :
    Integrable (TangentialDatum Ω g) (surface Ω) ∧
      (∫ x, TangentialDatum Ω g x ∂surface Ω) = 0 := by
  obtain ⟨U, _, hsub, hU⟩ := smooth_tangential Ω hg
  have hi := (surface_memLp Ω (hU.continuousOn.mono hsub)).integrable (by simp)
  refine ⟨hi, ?_⟩
  ext α
  change (EuclideanSpace.proj α) (∫ x, TangentialDatum Ω g x ∂surface Ω) = 0
  rw [← (EuclideanSpace.proj α).integral_comp_comm hi]
  let f (i j : Fin d) (x : Point d) :=
    fderiv ℝ g x (tangent (Ω.normal x) i j) (i, j, α)
  have h (i j : Fin d) : Integrable (f i j) (surface Ω) ∧
      (∫ x, f i j x ∂surface Ω) = 0 := tangent_coord_integral hGreen Ω hd hg i j α
  change (∫ x, ∑ i, ∑ j, f i j x ∂surface Ω) = 0
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => (h i j).1)]
  have hz (i : Fin d) : (∫ x, ∑ j, f i j x ∂surface Ω) = 0 := by
    rw [integral_finsetSum _ (fun j _ => (h i j).1)]
    simp [fun j => (h i j).2]
  simp [hz]

/-- The constant test removes the tangential term and the centered zero-order load. -/
public theorem RateCenteredLoads.of_inputs (hGreen : TangentialGreen.Stmt) :
    RateCenteredLoads.Stmt := by
  intro d m Ω hd
  obtain ⟨hpos, hfinite⟩ := surface_mass Ω hd
  let : IsFiniteMeasure (surface Ω) := hfinite
  let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  refine ⟨2, by norm_num, ?_⟩
  intro g₀ g hg₀ hg
  have havg := average_continuous Ω hg₀
  have havgi := (surface_memLp Ω havg).integrable (by simp)
  have havgCenter := center_integral Ω hpos havgi
  have havgLp : MemLp (centeredAverageLoad Ω g₀) ⊤ (surface Ω) :=
    surface_memLp Ω (havg.sub continuousOn_const)
  have hdiag (ε : ℝ) := smooth_diagonal hg₀ ε
  refine ⟨⟨hpos, measure_lt_top _ _, ?_, havgi, ?_⟩, ?_, havgLp, ?_, ?_⟩
  · intro x _
    have hs : TorusSmooth (fun θ => g₀ (x, θ)) :=
      ⟨hg₀.1.comp (contDiff_const.prodMk contDiff_id), hg₀.2 x⟩
    exact ((TorusSmoothData.proof d _ hs).1 []).2
  · intro ε _
    exact (surface_memLp Ω (hdiag ε).continuous.continuousOn).integrable (by simp)
  · exact ⟨by simp, havgCenter.1, by simpa only [centeredAverageLoad, Pi.zero_apply, integral_zero, zero_add] using havgCenter.2⟩
  · intro B hB
    apply center_bound Ω havgLp hB.1
    filter_upwards [aeboundary Ω] with x hx
    exact (norm_integral_le_of_norm_le_const
      (Eventually.of_forall fun θ => hB.value_le hx θ)).trans_eq (by simp)
  · intro ε _
    have hgd := smooth_diagonal hg ε
    have hqd : ContDiff ℝ ∞ (centeredOscillatingLoad Ω g₀ ε) :=
      (hdiag ε).sub contDiff_const
    have hqLp : MemLp (centeredOscillatingLoad Ω g₀ ε) ⊤ (surface Ω) :=
      surface_memLp Ω hqd.continuous.continuousOn
    obtain ⟨hqi, hqz⟩ := center_integral Ω hpos
      ((surface_memLp Ω (hdiag ε).continuous.continuousOn).integrable (by simp))
    obtain ⟨U, hU, hsub, htU⟩ := smooth_tangential Ω hgd
    obtain ⟨hti, htz⟩ := tangent_integral hGreen Ω hd hgd
    refine ⟨⟨univ, isOpen_univ, subset_univ _, hgd.contDiffOn⟩,
      ⟨univ, isOpen_univ, subset_univ _, (hdiag ε).contDiffOn⟩,
      ⟨univ, isOpen_univ, subset_univ _, hqd.contDiffOn⟩,
      ⟨U, hU, hsub, htU.add hqd.contDiffOn⟩,
      ⟨by simp, hti.add hqi, ?_⟩, hqi, hqLp, ?_⟩
    · simp only [Pi.zero_apply, integral_zero, zero_add, oscillatingFlux, centeredOscillatingLoad]
      rw [integral_add hti hqi, htz, hqz, add_zero]
    · intro B hB
      exact center_bound Ω hqLp hB.1 ((aeboundary Ω).mono fun x hx => hB.value_le hx _)

end BoundaryLayers
