/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Charts
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import BoundaryLayers.Proofs.Dio.SurfaceTails.Main

/-! Local coordinates of the boundary: existence, differentiability along the boundary, and uniqueness of the
continuous representative. -/

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology

namespace BoundaryLayers.RegCharts

variable {D d : ℕ}

private theorem equiv_of_injective {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (T : E →L[ℝ] F) (h : Function.Injective T) (hd : Module.finrank ℝ E = Module.finrank ℝ F) :
    ∃ e : E ≃L[ℝ] F, (e : E →L[ℝ] F) = T :=
  ⟨(LinearMap.linearEquivOfInjective T.toLinearMap h hd).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

/-- A zero of the defining function at which it increases in some direction is a boundary point. -/
private theorem mem_frontier_of_zero {ρ : Point d → ℝ} (hρ : Differentiable ℝ ρ) {x ν : Point d}
    (h0 : ρ x = 0) (hpos : 0 < fderiv ℝ ρ x ν) : x ∈ frontier {z | ρ z < 0} := by
  have hopen : IsOpen {z | ρ z < 0} := isOpen_lt hρ.continuous continuous_const
  rw [hopen.frontier_eq]
  refine ⟨?_, fun h => (ne_of_lt h) h0⟩
  have hline : HasDerivAt (fun t : ℝ => x + t • ν) ν 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add x
  have hx : x + (0 : ℝ) • ν = x := by simp
  have hρx : HasFDerivAt ρ (fderiv ℝ ρ x) (x + (0 : ℝ) • ν) := by
    rw [hx]
    exact (hρ x).hasFDerivAt
  have hg := hρx.comp_hasDerivAt (0 : ℝ) hline
  have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ), x + t • ν ∈ {z | ρ z < 0} := by
    filter_upwards [hg.tendsto_slope_zero_left.eventually (eventually_gt_nhds hpos),
      self_mem_nhdsWithin] with t ht htneg
    have ht0 : t < 0 := htneg
    simp only [zero_add, Function.comp_apply, hx, h0, sub_zero, smul_eq_mul] at ht
    exact neg_of_mul_pos_right ht (inv_lt_zero.mpr ht0).le
  have htend : Tendsto (fun t : ℝ => x + t • ν) (𝓝[<] (0 : ℝ)) (𝓝 x) := by
    have := hline.continuousAt.tendsto
    rw [hx] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto htend hev

/-- There is a smooth chart around every boundary point. -/
private theorem exists_chart (Ω : Domain (D + 1)) {q : Point (D + 1)} (hq : q ∈ boundary Ω) :
    ∃ (U : Set (Point D)) (ψ : Point D → Point (D + 1)), BoundaryChart Ω U ψ ∧ q ∈ ψ '' U := by
  obtain ⟨ρ, hρ, hset, hb⟩ := Ω.definingFunction
  obtain ⟨hρq, hν, c, hc, hder⟩ := hb q hq
  set ν := Ω.normal q with hνdef
  have hρd : Differentiable ℝ ρ := hρ.differentiable (by simp)
  have hνν : inner ℝ ν ν = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have hν0 : ν ≠ 0 := by
    intro h
    rw [h, norm_zero] at hν
    exact zero_ne_one hν
  have hqpos : 0 < fderiv ℝ ρ q ν := by rw [hder, hνν, mul_one]; exact hc
  set K : Submodule ℝ (Point (D + 1)) := (ℝ ∙ ν)ᗮ with hK
  have : Fact (Module.finrank ℝ (Point (D + 1)) = D + 1) := ⟨by simp⟩
  have hKdim : Module.finrank ℝ K = Module.finrank ℝ (Point D) := by
    rw [hK, Submodule.finrank_orthogonal_span_singleton (n := D) hν0]
    simp
  set A : Point (D + 1) →L[ℝ] Point D :=
    (ContinuousLinearEquiv.ofFinrankEq hKdim : K →L[ℝ] Point D).comp K.orthogonalProjectionOnto with hA
  set F : Point (D + 1) → Point D × ℝ := fun x => (A x, ρ x) with hF
  have hFs : ContDiff ℝ ∞ F := A.contDiff.prodMk hρ
  have hFd : ∀ x, HasFDerivAt F (A.prod (fderiv ℝ ρ x)) x := fun x =>
    A.hasFDerivAt.prodMk (hρd x).hasFDerivAt
  have hequiv : ∀ x, 0 < fderiv ℝ ρ x ν →
      ∃ e : Point (D + 1) ≃L[ℝ] Point D × ℝ, (e : Point (D + 1) →L[ℝ] Point D × ℝ) =
        A.prod (fderiv ℝ ρ x) := by
    intro x hx
    refine equiv_of_injective _ ?_ (by simp [Module.finrank_prod])
    apply (A.prod (fderiv ℝ ρ x)).toLinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hv1 : A v = 0 := congrArg Prod.fst hv
    have hv2 : fderiv ℝ ρ x v = 0 := congrArg Prod.snd hv
    have hp : K.orthogonalProjectionOnto v = 0 :=
      (ContinuousLinearEquiv.ofFinrankEq hKdim).injective (by simpa [hA] using hv1)
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, hK, Submodule.orthogonal_orthogonal] at hp
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hp
    rw [map_smul, smul_eq_mul] at hv2
    rw [(mul_eq_zero.mp hv2).resolve_right hx.ne', zero_smul]
  obtain ⟨e₀, he₀⟩ := hequiv q hqpos
  have hF0 : HasFDerivAt F (e₀ : Point (D + 1) →L[ℝ] Point D × ℝ) q := he₀ ▸ hFd q
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  set e := hFs.contDiffAt.toOpenPartialHomeomorph F hF0 hn with he
  have hecoe : (e : Point (D + 1) → Point D × ℝ) = F :=
    hFs.contDiffAt.toOpenPartialHomeomorph_coe hF0 hn
  have hqs : q ∈ e.source := hFs.contDiffAt.mem_toOpenPartialHomeomorph_source hF0 hn
  set V := e.target ∩ e.symm ⁻¹' {x | 0 < fderiv ℝ ρ x ν} with hV
  have hVo : IsOpen V := e.isOpen_inter_preimage_symm
    (isOpen_lt continuous_const ((hρ.continuous_fderiv (by simp)).clm_apply continuous_const))
  set ψ : Point D → Point (D + 1) := fun y => e.symm (y, 0) with hψ
  set U : Set (Point D) := (fun y : Point D => (y, (0 : ℝ))) ⁻¹' V with hU
  have hUo : IsOpen U := hVo.preimage (continuous_id.prodMk continuous_const)
  have hFψ : ∀ y ∈ U, F (ψ y) = (y, 0) := by
    intro y hy
    have := e.right_inv hy.1
    rwa [hecoe] at this
  have hsmooth : ContDiffOn ℝ ∞ ψ U := by
    intro y hy
    obtain ⟨e₁, he₁⟩ := hequiv _ hy.2
    have h : ContDiffAt ℝ ∞ e.symm (y, 0) := by
      refine e.contDiffAt_symm (f₀' := e₁) hy.1 ?_ ?_
      · rw [hecoe, he₁]; exact hFd _
      · rw [hecoe]; exact hFs.contDiffAt
    exact (h.comp y (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
  have hAψ : ∀ y ∈ U, A (ψ y) = y := fun y hy => congrArg Prod.fst (hFψ y hy)
  have hchart : BoundaryChart Ω U ψ := by
    refine ⟨hUo, hsmooth, fun y hy => ?_, fun y hy z hz h => ?_, fun y hy => ?_⟩
    · unfold boundary
      rw [hset]
      exact mem_frontier_of_zero hρd (congrArg Prod.snd (hFψ y hy)) hy.2
    · rw [← hAψ y hy, ← hAψ z hz, h]
    · have hd := ((hsmooth y hy).contDiffAt (hUo.mem_nhds hy)).differentiableAt (by simp)
      have h1 := A.hasFDerivAt.comp y hd.hasFDerivAt
      have h2 : HasFDerivAt (A ∘ ψ) (ContinuousLinearMap.id ℝ (Point D)) y :=
        (hasFDerivAt_id y).congr_of_eventuallyEq (eventually_of_mem (hUo.mem_nhds hy) hAψ)
      have h3 := h1.unique h2
      intro v w hvw
      have hv := DFunLike.congr_fun h3 v
      have hw := DFunLike.congr_fun h3 w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv hw
      rw [← hv, ← hw, hvw]
  have hFq : F q = (A q, 0) := by simp [hF, hρq]
  have hsq : e.symm (A q, 0) = q := by
    have := e.left_inv hqs
    rwa [hecoe, hFq] at this
  refine ⟨U, ψ, hchart, A q, ⟨?_, ?_⟩, hsq⟩
  · have := e.map_source hqs
    rwa [hecoe, hFq] at this
  · change 0 < fderiv ℝ ρ (e.symm (A q, 0)) ν
    rw [hsq]
    exact hqpos

/-- In a chart, differentiability of the composition implies differentiability along the boundary. -/
private theorem differentiableWithinAt_of_chart {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Domain (D + 1)} {U : Set (Point D)} {ψ : Point D → Point (D + 1)} (h : BoundaryChart Ω U ψ)
    {v : Point (D + 1) → V} {y : Point D} (hy : y ∈ U) (hv : DifferentiableAt ℝ (v ∘ ψ) y) :
    DifferentiableWithinAt ℝ v (boundary Ω) (ψ y) := by
  obtain ⟨ρ, hρ, -, hb⟩ := Ω.definingFunction
  obtain ⟨-, hν, c, hc, hder⟩ := hb _ (h.mapsTo y hy)
  set ν := Ω.normal (ψ y) with hνdef
  have hρd : Differentiable ℝ ρ := hρ.differentiable (by simp)
  have hνν : inner ℝ ν ν = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have hUy := h.isOpen.mem_nhds hy
  have hψs : ContDiffAt ℝ ∞ ψ y := (h.smooth y hy).contDiffAt hUy
  have hψd := hψs.differentiableAt (by simp)
  have htan : ∀ w, inner ℝ ν (fderiv ℝ ψ y w) = 0 := by
    intro w
    have h1 := (hρd (ψ y)).hasFDerivAt.comp y hψd.hasFDerivAt
    have h2 : HasFDerivAt (ρ ∘ ψ) (0 : Point D →L[ℝ] ℝ) y := by
      refine (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq (eventually_of_mem hUy fun z hz => ?_)
      exact (hb _ (h.mapsTo z hz)).1
    have h3 := DFunLike.congr_fun (h1.unique h2) w
    rw [ContinuousLinearMap.comp_apply, hder] at h3
    exact (mul_eq_zero.mp h3).resolve_left hc.ne'
  set Ψ : Point D × ℝ → Point (D + 1) := fun z => ψ z.1 + z.2 • ν with hΨ
  set T : Point D × ℝ →L[ℝ] Point (D + 1) :=
    (fderiv ℝ ψ y).comp (ContinuousLinearMap.fst ℝ (Point D) ℝ) +
      (ContinuousLinearMap.snd ℝ (Point D) ℝ).smulRight ν with hT
  have hTinj : Function.Injective T := by
    apply T.toLinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro z hz
    change fderiv ℝ ψ y z.1 + z.2 • ν = 0 at hz
    have h1 := congrArg (inner ℝ ν) hz
    rw [inner_add_right, htan, real_inner_smul_right, hνν, mul_one, zero_add, inner_zero_right] at h1
    rw [h1, zero_smul, add_zero] at hz
    exact Prod.ext (h.immersion y hy (by simpa using hz)) h1
  obtain ⟨e₀, he₀⟩ := equiv_of_injective T hTinj (by simp [Module.finrank_prod])
  have hΨs : ContDiffAt ℝ ∞ Ψ (y, 0) :=
    (hψs.comp (y, (0 : ℝ)) contDiffAt_fst).add (contDiffAt_snd.smul contDiffAt_const)
  have hΨd : HasFDerivAt Ψ T (y, 0) := by
    have h1 : HasFDerivAt (fun z : Point D × ℝ => ψ z.1)
        ((fderiv ℝ ψ y).comp (ContinuousLinearMap.fst ℝ (Point D) ℝ)) (y, 0) :=
      HasFDerivAt.comp (g := ψ) (y, (0 : ℝ)) hψd.hasFDerivAt
        (ContinuousLinearMap.fst ℝ (Point D) ℝ).hasFDerivAt
    exact h1.add ((ContinuousLinearMap.snd ℝ (Point D) ℝ).hasFDerivAt.smul_const ν)
  have hF0 : HasFDerivAt Ψ (e₀ : Point D × ℝ →L[ℝ] Point (D + 1)) (y, 0) := he₀ ▸ hΨd
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  set e := hΨs.toOpenPartialHomeomorph Ψ hF0 hn with he
  have hecoe : (e : Point D × ℝ → Point (D + 1)) = Ψ := hΨs.toOpenPartialHomeomorph_coe hF0 hn
  have hsrc : (y, (0 : ℝ)) ∈ e.source := hΨs.mem_toOpenPartialHomeomorph_source hF0 hn
  have hΨ0 : Ψ (y, 0) = ψ y := by simp [hΨ]
  have htar : ψ y ∈ e.target := by
    have := e.map_source hsrc
    rwa [hecoe, hΨ0] at this
  have hsymm : e.symm (ψ y) = (y, 0) := by
    have := e.left_inv hsrc
    rwa [hecoe, hΨ0] at this
  have hΦd : DifferentiableAt ℝ e.symm (ψ y) := by
    have h1 : ContDiffAt ℝ ∞ e.symm (ψ y) := by
      refine e.contDiffAt_symm (f₀' := e₀) htar ?_ ?_
      · rw [hsymm, hecoe]; exact hF0
      · rw [hsymm, hecoe]; exact hΨs
    exact h1.differentiableAt (by simp)
  -- near `(y, 0)` the defining function increases in the normal direction
  have hgood : ∀ᶠ z in 𝓝 (y, (0 : ℝ)), z.1 ∈ U ∧ 0 < fderiv ℝ ρ (Ψ z) ν := by
    refine ((continuous_fst.tendsto (y, (0 : ℝ))).eventually hUy).and ?_
    have hcont : ContinuousAt (fun z => fderiv ℝ ρ (Ψ z) ν) (y, 0) :=
      (((hρ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt).comp
        hΨs.continuousAt
    refine hcont.eventually (eventually_gt_nhds ?_)
    change 0 < fderiv ℝ ρ (Ψ (y, 0)) ν
    rw [hΨ0, hder, hνν, mul_one]
    exact hc
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hgood
  have hΦc : Tendsto e.symm (𝓝 (ψ y)) (𝓝 (y, 0)) := hsymm ▸ hΦd.continuousAt.tendsto
  have heq : v =ᶠ[𝓝[boundary Ω] (ψ y)] (v ∘ ψ) ∘ fun z => (e.symm z).1 := by
    have h1 : ∀ᶠ z in 𝓝 (ψ y), e.symm z ∈ ball (y, (0 : ℝ)) δ := hΦc (ball_mem_nhds _ hδ)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1,
      mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds htar), self_mem_nhdsWithin]
      with z hz hzt hzb
    set p := e.symm z with hp
    have hzp : Ψ p = z := by
      have := e.right_inv hzt
      rwa [hecoe] at this
    rw [← ball_prod_same] at hz hball
    have hmono : StrictMonoOn (fun s => ρ (ψ p.1 + s • ν)) (ball (0 : ℝ) δ) := by
      have hg : ∀ s : ℝ, HasDerivAt (fun s => ρ (ψ p.1 + s • ν))
          (fderiv ℝ ρ (ψ p.1 + s • ν) ν) s := by
        intro s
        have hline : HasDerivAt (fun s : ℝ => ψ p.1 + s • ν) ν s := by
          simpa using ((hasDerivAt_id s).smul_const ν).const_add (ψ p.1)
        exact (hρd _).hasFDerivAt.comp_hasDerivAt s hline
      refine strictMonoOn_of_deriv_pos (convex_ball _ _)
        (fun s _ => (hg s).continuousAt.continuousWithinAt) fun s hs => ?_
      rw [(hg s).deriv]
      exact (hball (p.1, s) ⟨hz.1, interior_subset hs⟩).2
    have hpU : p.1 ∈ U := (hball p hz).1
    have h0 : p.2 = 0 := by
      refine hmono.injOn hz.2 (mem_ball_self hδ) ?_
      change ρ (Ψ p) = ρ (ψ p.1 + (0 : ℝ) • ν)
      rw [hzp, zero_smul, add_zero, (hb z hzb).1, (hb _ (h.mapsTo _ hpU)).1]
    have hz' : ψ p.1 = z := by
      rw [← hzp]
      simp [hΨ, h0]
    change v z = v (ψ p.1)
    rw [hz']
  have hfst : DifferentiableAt ℝ (fun z => (e.symm z).1) (ψ y) := hΦd.fst
  have hcomp : DifferentiableAt ℝ ((v ∘ ψ) ∘ fun z => (e.symm z).1) (ψ y) := by
    refine DifferentiableAt.comp _ ?_ hfst
    rw [hsymm]
    exact hv
  refine hcomp.differentiableWithinAt.congr_of_eventuallyEq heq ?_
  change v (ψ y) = v (ψ (e.symm (ψ y)).1)
  rw [hsymm]

/-- Two continuous representatives of the same class agree on the boundary. -/
private theorem eqOn_of_continuousDatum (hD : 1 ≤ D) (Ω : Domain (D + 1)) {ι : Type*} [Fintype ι]
    {gbar v w : Point (D + 1) → Vec ι} (hv : ContinuousDatum Ω gbar v) (hw : ContinuousDatum Ω gbar w) :
    EqOn v w (boundary Ω) := by
  intro x hx
  by_contra hne
  have hev : ∀ᶠ z in 𝓝[boundary Ω] x, v z - w z ≠ 0 :=
    ((hv.1 x hx).sub (hw.1 x hx)).eventually_ne (sub_ne_zero.mpr hne)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  obtain ⟨c, hc, hlow⟩ := DioSurfaceBallLower.proof (d := D + 1) (by omega) Ω
  have hmem : ∀ᵐ z ∂surface Ω, z ∈ boundary Ω :=
    ae_restrict_mem (isClosed_frontier.measurableSet)
  have hae : ∀ᵐ z ∂surface Ω, z ∉ ball x r := by
    filter_upwards [hmem, hv.2, hw.2] with z hz h1 h2 hzr
    exact hsub ⟨hzr, hz⟩ (by rw [h1, h2, sub_self])
  have hzero : surface Ω (ball x r) = 0 := by
    have := ae_iff.mp hae
    simpa only [not_not, ofPred_mem_eq] using this
  have hpos := hlow x hx r hr
  rw [hzero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hpos
  exact absurd hpos (not_le.mpr (mul_pos hc (pow_pos (lt_min hr one_pos) _)))

public theorem proof : RegCharts.Stmt := by
  intro D Ω hD
  refine ⟨fun x hx => exists_chart Ω hx, ?_, ?_⟩
  · intro V _ _ U ψ v h y hy
    refine ⟨differentiableWithinAt_of_chart h hy, fun hv => ?_⟩
    have hψ := (((h.smooth y hy).contDiffAt (h.isOpen.mem_nhds hy)).differentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)).differentiableWithinAt (s := U)
    exact (hv.comp y hψ h.mapsTo).differentiableAt (h.isOpen.mem_nhds hy)
  · intro ι _ gbar v w hv hw
    exact eqOn_of_continuousDatum hD Ω hv hw

end BoundaryLayers.RegCharts
