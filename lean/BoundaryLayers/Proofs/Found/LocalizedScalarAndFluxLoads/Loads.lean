/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Loads
public import BoundaryLayers.Statements.Found.Poincare
public import BoundaryLayers.Statements.Found.Class
import BoundaryLayers.Proofs.Found.CoerciveGradientSpaceSolve.EnergySolve
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Localized energy loads and flux representation. SLN L580–593 gives the weak
volume pairing, and SLN L615–637 gives compatibility and the Neumann energy solve.
Here the scalar source is localized to a cap, as in PROOF §§1.2 and 3.3. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem identityAct (W : FluxField d m) (x : Point d) :
    actOnGradient (fun _ i j α β => if j = i then if β = α then 1 else 0 else 0) W x = W x := by
  classical
  apply WithLp.ofLp_injective 2
  funext ⟨i, α⟩
  change (∑ j, ∑ β, (if j = i then if β = α then (1 : ℝ) else 0 else 0) * W x (j, β)) =
    W x (i, α)
  rw [Finset.sum_eq_single i]
  · simp [ite_mul]
  · intro j _ hj
    simp [hj]
  · simp

private theorem identityElliptic :
    Elliptic 1 (fun (_ : Point d) (i j : Fin d) (α β : Fin m) =>
      if j = i then if β = α then 1 else 0 else 0) := by
  classical
  refine ⟨zero_lt_one, fun x ξ => ?_⟩
  have he : energyForm (fun _ i j α β => if j = i then if β = α then 1 else 0 else 0) x ξ =
      gradientNormSq ξ := by
    unfold energyForm gradientNormSq
    congr 1
    funext i
    rw [Finset.sum_comm]
    simp [mul_ite, ite_mul, pow_two]
  simp [he]

private theorem innerIntegralBound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure (Point d)} {f v : Point d → E}
    (hf : MemLp f 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => inner ℝ (f x) (v x)) μ ∧
      |∫ x, inner ℝ (f x) (v x) ∂μ| ≤ normLp 2 μ f * normLp 2 μ v := by
  let F := hf.toLp f
  let V := hv.toLp v
  have hae : (fun x => inner ℝ (F x) (V x)) =ᵐ[μ]
      (fun x => inner ℝ (f x) (v x)) :=
    hf.coeFn_toLp.comp₂ (inner ℝ) hv.coeFn_toLp
  refine ⟨(L2.integrable_inner F V).congr hae, ?_⟩
  rw [← integral_congr_ae hae, ← L2.inner_def]
  simpa [F, V, Lp.norm_toLp, normLp, exponent, lpNorm] using abs_real_inner_le_norm F V

private theorem indicator_eq_of_ae_zero {E : Type*} [Zero E] {D U : Set (Point d)}
    {f : Point d → E} (hU : MeasurableSet U) (hUD : U ⊆ D)
    (hf : f =ᵐ[volume.restrict (D \ U)] 0) :
    U.indicator f =ᵐ[volume.restrict D] f := by
  have ha : volume.restrict D = volume.restrict U + volume.restrict (D \ U) := by
    rw [← Measure.restrict_inter_add_sdiff D hU, inter_eq_right.mpr hUD]
  rw [ha, Filter.EventuallyEq, ae_add_measure_iff]
  refine ⟨(ae_restrict_mem hU).mono (fun x hx => indicator_of_mem hx f), ?_⟩
  have hout := (ae_restrict_mem (μ := volume) hU.compl).filter_mono
    (ae_mono (Measure.restrict_mono_set volume (sdiff_subset_compl D U)))
  filter_upwards [hout, hf] with x hx hz
  rw [indicator_of_notMem hx, hz]
  rfl

private theorem integral_on_cap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D U : Set (Point d)} {f : Point d → E} (hU : MeasurableSet U) (hUD : U ⊆ D)
    (hf : f =ᵐ[volume.restrict (D \ U)] 0) (hint : Integrable f (volume.restrict U)) :
    Integrable f (volume.restrict D) ∧ (∫ x in D, f x) = ∫ x in U, f x := by
  have hae := indicator_eq_of_ae_zero hU hUD hf
  refine ⟨?_, ?_⟩
  · apply (integrable_indicator_iff hU).2 ?_ |>.congr hae
    simpa only [IntegrableOn, Measure.restrict_restrict_of_subset hUD] using hint
  · rw [← integral_congr_ae hae, integral_indicator hU, Measure.restrict_restrict_of_subset hUD]

private theorem memLp_on_cap {E : Type*} [NormedAddCommGroup E]
    {D U : Set (Point d)} {f : Point d → E} (hU : MeasurableSet U) (hUD : U ⊆ D)
    (hf : f =ᵐ[volume.restrict (D \ U)] 0) (hlp : MemLp f 2 (volume.restrict U)) :
    MemLp f 2 (volume.restrict D) ∧ normLp 2 (volume.restrict D) f =
      normLp 2 (volume.restrict U) f := by
  have hae := indicator_eq_of_ae_zero hU hUD hf
  refine ⟨?_, ?_⟩
  · have hind : MemLp (U.indicator f) 2 (volume.restrict D) :=
      (memLp_indicator_iff_restrict hU).2 (by rwa [Measure.restrict_restrict_of_subset hUD])
    exact (memLp_congr_ae hae).mp hind
  · simp only [normLp, lpNorm, ← eLpNorm_congr_ae hae,
      eLpNorm_indicator_eq_eLpNorm_restrict hU, Measure.restrict_restrict_of_subset hUD]

private theorem testGradMemLp {bc : BoundaryCondition} {D : Set (Point d)}
    {φ : Field d m} (hφ : EnergyTest bc D φ) :
    MemLp (gradVec φ) 2 (volume.restrict D) := by
  let stack (T : Point d →L[ℝ] Value m) : Vec (Fin d × Fin m) :=
    vec (fun i => T (basis i.1) i.2)
  have hc : Continuous stack :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      (PiLp.continuous_apply 2 _ i.2).comp (ContinuousLinearMap.apply ℝ _ (basis i.1)).continuous)
  exact (hc.comp (hφ.1.continuous_fderiv (by simp))).memLp_of_hasCompactSupport
    ((hφ.2.1.fderiv (𝕜 := ℝ)).comp_left (g := stack) (by simp [stack, vec, Pi.zero_def]))

private theorem testSmoothNear {bc : BoundaryCondition} {D S : Set (Point d)}
    {φ : Field d m} (hφ : EnergyTest bc D φ) : SmoothNear S φ :=
  ⟨univ, isOpen_univ, subset_univ _, hφ.1.contDiffOn⟩

private theorem capGeometry {D : Set (Point d)} {p : Point d} {r : ℝ}
    (hD : IsOpen D) (hconv : Convex ℝ D) (hp : p ∈ closure D) (hr : 0 < r) :
    IsOpen (D ∩ Metric.ball p r) ∧ (D ∩ Metric.ball p r).Nonempty ∧
      Convex ℝ (D ∩ Metric.ball p r) ∧
      ∀ x ∈ D ∩ Metric.ball p r, ∀ y ∈ D ∩ Metric.ball p r, dist x y ≤ 2 * r := by
  refine ⟨hD.inter Metric.isOpen_ball, ?_, hconv.inter (convex_ball p r), ?_⟩
  · obtain ⟨x, hx, hdist⟩ := Metric.mem_closure_iff.mp hp r hr
    exact ⟨x, hx, by simpa [Metric.mem_ball, dist_comm] using hdist⟩
  · intro x hx y hy
    calc
      dist x y ≤ dist x p + dist y p := dist_triangle_right x y p
      _ ≤ 2 * r := by linarith [Metric.mem_ball.mp hx.2, Metric.mem_ball.mp hy.2]

private theorem capFinite (D : Set (Point d)) (p : Point d) (r : ℝ) :
    IsFiniteMeasure (volume.restrict (D ∩ Metric.ball p r)) :=
  isFiniteMeasure_restrict.mpr
    ((measure_mono (inter_subset_right.trans Metric.ball_subset_closedBall)).trans_lt
      (isCompact_closedBall p r).measure_lt_top).ne

private theorem capSmoothMemLp {D : Set (Point d)} {p : Point d} {r : ℝ}
    (hD : IsOpen D) {f : Field d m} (hf : SmoothNear (closure D) f) :
    MemLp f 2 (volume.restrict (D ∩ Metric.ball p r)) := by
  let _ := capFinite D p r
  obtain ⟨S, _, hS, hs⟩ := hf
  have hsub : closure (D ∩ Metric.ball p r) ⊆ closure D :=
    closure_mono inter_subset_left
  have hc := hs.continuousOn.mono (hsub.trans hS)
  have hk : IsCompact (closure (D ∩ Metric.ball p r)) :=
    (isCompact_closedBall p r).of_isClosed_subset isClosed_closure
      (closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall)
        Metric.isClosed_closedBall)
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hc
  have hm : MeasurableSet (D ∩ Metric.ball p r) :=
    (hD.inter Metric.isOpen_ball).measurableSet
  exact MemLp.of_bound ((hc.mono subset_closure).aestronglyMeasurable hm) C
    ((ae_restrict_mem hm).mono fun x hx => hC x (subset_closure hx))

private theorem capMeanBound {U : Set (Point d)} {f φ : Field d m} {B : ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (hfi : Integrable f (volume.restrict U))
    (hz : (∫ x in U, f x) = 0)
    (hmean : LpBound 2 (volume.restrict U) (fun x => φ x - volumeMean U φ) B) :
    |∫ x in U, inner ℝ (f x) (φ x)| ≤ normLp 2 (volume.restrict U) f * B := by
  have hφ : MemLp (fun x => φ x - volumeMean U φ) 2 (volume.restrict U) := by
    simpa [exponent] using hmean.1
  have hpair := innerIntegralBound hf hφ
  have hc : (∫ x in U, inner ℝ (f x) (volumeMean U φ)) = 0 := by
    calc
      _ = ∫ x in U, inner ℝ (volumeMean U φ) (f x) :=
        integral_congr_ae (ae_of_all _ fun x => real_inner_comm _ _)
      _ = 0 := by rw [integral_inner hfi, hz, inner_zero_right]
  have he : (∫ x in U, inner ℝ (f x) (φ x)) =
      ∫ x in U, inner ℝ (f x) (φ x - volumeMean U φ) := by
    have hp : (fun x => inner ℝ (f x) (φ x)) =
        fun x => inner ℝ (f x) (φ x - volumeMean U φ) + inner ℝ (f x) (volumeMean U φ) := by
      funext x
      rw [inner_sub_right, sub_add_cancel]
    rw [hp, integral_add hpair.1 (hfi.inner_const _), hc, add_zero]
  rw [he]
  exact hpair.2.trans (mul_le_mul_of_nonneg_left hmean.2 lpNorm_nonneg)

private theorem volumeLoadBound {D : Set (Point d)} {bc : BoundaryCondition}
    {f : Field d m} {G : FluxField d m} {K : ℝ}
    (hf : MemLp f 2 (volume.restrict D)) (hG : MemLp G 2 (volume.restrict D))
    (hscalar : ∀ φ, EnergyTest bc D φ →
      |∫ x in D, inner ℝ (f x) (φ x)| ≤ K * normLp 2 (volume.restrict D) (gradVec φ)) :
    BoundedEnergyLoad bc D (volumeLoad D f G) (K + normLp 2 (volume.restrict D) G) := by
  have hvalues : ∀ φ : Field d m, EnergyTest bc D φ → MemLp φ 2 (volume.restrict D) :=
    fun φ hφ => hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro u v hu hv
    have hgrad : gradVec (u + v) = gradVec u + gradVec v := by
      funext x
      apply WithLp.ofLp_injective 2
      funext ⟨i, α⟩
      simp [gradVec, derivCoord, vec,
        fderiv_add (hu.1.differentiable (by simp) x) (hv.1.differentiable (by simp) x)]
    unfold volumeLoad
    simp only [hgrad, Pi.add_apply, inner_add_right]
    rw [integral_add (innerIntegralBound hf (hvalues u hu)).1
        (innerIntegralBound hf (hvalues v hv)).1,
      integral_add (innerIntegralBound hG (testGradMemLp hu)).1
        (innerIntegralBound hG (testGradMemLp hv)).1]
    abel
  · intro a u hu
    have hgrad : gradVec (a • u) = a • gradVec u := by
      funext x
      apply WithLp.ofLp_injective 2
      funext ⟨i, α⟩
      simp [gradVec, derivCoord, vec, fderiv_const_smul (hu.1.differentiable (by simp) x)]
    simp only [volumeLoad, hgrad, Pi.smul_apply, real_inner_smul_right, integral_const_mul,
      mul_add]
  · intro φ hφ
    unfold volumeLoad
    rw [add_mul]
    exact (abs_add_le _ _).trans
      (add_le_add (hscalar φ hφ) (innerIntegralBound hG (testGradMemLp hφ)).2)

private theorem normLp_restrict_le {E : Type*} [NormedAddCommGroup E]
    {U D : Set (Point d)} (hUD : U ⊆ D) {f : Point d → E}
    (hf : MemLp f 2 (volume.restrict D)) :
    normLp 2 (volume.restrict U) f ≤ normLp 2 (volume.restrict D) f := by
  have htwo : exponent 2 = 2 := by norm_num [exponent]
  simpa only [normLp, lpNorm, htwo] using
    ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f
      (Measure.restrict_mono_set volume hUD))

private theorem capPairing {U D : Set (Point d)} (hU : MeasurableSet U) (hUD : U ⊆ D)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f v : Point d → E} (hf : MemLp f 2 (volume.restrict U))
    (hv : MemLp v 2 (volume.restrict U)) (hzero : f =ᵐ[volume.restrict (D \ U)] 0) :
    Integrable (fun x => inner ℝ (f x) (v x)) (volume.restrict D) ∧
      (∫ x in D, inner ℝ (f x) (v x)) = ∫ x in U, inner ℝ (f x) (v x) := by
  refine integral_on_cap hU hUD (hzero.mono fun x hx => ?_) (innerIntegralBound hf hv).1
  change f x = 0 at hx
  simp [hx]

/-- Solve the compatible Neumann problem on the cap with identity coefficients
and extend the resulting gradient by zero. -/
public theorem CapFluxRepresentation.of_inputs (hP : ConvexMeanPoincare.Stmt)
    (hClass : DomainClassBasic.Stmt) : CapFluxRepresentation.Stmt := by
  intro d hd
  obtain ⟨C, hC, hP⟩ := hP hd
  refine ⟨2 * C, by positivity, ?_⟩
  intro m Ω D n hDn p hp r hr f hf hsupp hz
  let U := D ∩ Metric.ball p r
  have hUD : U ⊆ D := inter_subset_left
  have hcomp : D \ U = D \ Metric.ball p r := by
    ext x
    simp [U]
  have hsuppU : f =ᵐ[volume.restrict (D \ U)] 0 := by rwa [hcomp]
  obtain ⟨hD, _, hconv, _⟩ := hClass Ω D n hd hDn
  obtain ⟨hU, hne, hcv, hdiam⟩ := capGeometry hD hconv hp hr
  have hfU := hf.mono_measure (Measure.restrict_mono_set volume hUD)
  let _ := capFinite D p r
  have hfi := hfU.integrable (by norm_num)
  obtain ⟨hfiD, hi⟩ := integral_on_cap hU.measurableSet hUD hsuppU hfi
  have hzU : (∫ x in U, f x) = 0 := hi.symm.trans hz
  let A : Coeff d m := fun _ i j α β => if j = i then if β = α then 1 else 0 else 0
  have hAs : SmoothCoeffNear (closure U) A := fun _ _ _ _ =>
    ⟨univ, isOpen_univ, subset_univ _, contDiff_const.contDiffOn⟩
  have hAb : ScaledCoeffBound 0 1 U 1 A := by
    intro i j α β k hk x _
    have : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, A]
    split_ifs <;> norm_num
  let K := 2 * C * r * normLp 2 (volume.restrict U) f
  have hK : 0 ≤ K := mul_nonneg (by positivity) lpNorm_nonneg
  have hl : BoundedEnergyLoad .conormal U (volumeLoad U f 0) K := by
    have hB : ∀ φ, EnergyTest .conormal U φ →
        |∫ x in U, inner ℝ (f x) (φ x)| ≤ K * normLp 2 (volume.restrict U) (gradVec φ) := by
      intro φ hφ
      have hm := (hP U (2 * r) hU hne hcv (by positivity) hdiam φ (testSmoothNear hφ)).2.2
      calc
        _ ≤ normLp 2 (volume.restrict U) f *
            (C * (2 * r) * normLp 2 (volume.restrict U) (gradVec φ)) :=
          capMeanBound hfU hfi hzU hm
        _ = _ := by unfold K; ring
    simpa [normLp, lpNorm_zero] using volumeLoadBound hfU (G := 0) MemLp.zero hB
  obtain ⟨W, hW, hWb, _⟩ :=
    EnergySolve.proof U .conormal A 1 1 K hU identityElliptic hK hAs hAb _ hl
  let G := U.indicator W
  have hGzero : EqOn G 0 (D \ U) := fun _ hx => indicator_of_notMem hx.2 W
  have hGae : G =ᵐ[volume.restrict (D \ U)] 0 :=
    (ae_restrict_mem (hD.measurableSet.diff hU.measurableSet)).mono hGzero
  have hGU : MemLp G 2 (volume.restrict U) :=
    (memLp_congr_ae ((ae_restrict_mem hU.measurableSet).mono
      (fun x hx => indicator_of_mem hx W))).mpr hW.1.choose
  have hGnorm : normLp 2 (volume.restrict U) G = normLp 2 (volume.restrict U) W :=
    congrArg ENNReal.toReal (eLpNorm_congr_ae ((ae_restrict_mem hU.measurableSet).mono
      (fun x hx => indicator_of_mem hx W)))
  obtain ⟨hGD, hGn⟩ := memLp_on_cap hU.measurableSet hUD hGae hGU
  refine ⟨G, hcomp ▸ hGzero, hfiD, ⟨?_, ?_⟩, ?_⟩
  · simpa [exponent] using hGD
  · rw [hGn, hGnorm]
    exact (by simpa using hWb : normLp 2 (volume.restrict U) W ≤ K).trans
      (mul_le_mul_of_nonneg_left (normLp_restrict_le hUD hf) (by positivity))
  · intro φ hφ
    have ht : EnergyTest .conormal U φ := ⟨hφ.1, hφ.2.1, by simp⟩
    have hv : MemLp φ 2 (volume.restrict U) :=
      hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
    obtain ⟨hfp, hfint⟩ := capPairing hU.measurableSet hUD hfU hv hsuppU
    obtain ⟨hGp, hGint⟩ := capPairing hU.measurableSet hUD hGU (testGradMemLp ht) hGae
    refine ⟨hfp, hGp, ?_⟩
    rw [hfint, hGint]
    have he := (hW.2 φ ht).2
    simp only [gradientPair, show ∀ x, actOnGradient A W x = W x from identityAct W,
      volumeLoad, Pi.zero_apply, inner_zero_left, integral_zero, add_zero] at he
    rw [← he]
    exact integral_congr_ae ((ae_restrict_mem hU.measurableSet).mono fun x hx =>
      congrArg (fun w => inner ℝ w (gradVec φ x)) (indicator_of_mem hx W).symm)

/-- The Dirichlet test vanishes on the true face. For a conormal test the
mean-zero scalar source cancels the cap mean. -/
public theorem LocalizedVolumeLoad.of_inputs (hP : ConvexMeanPoincare.Stmt)
    (hZero : CapZeroPoincare.Stmt) (hClass : DomainClassBasic.Stmt) :
    LocalizedVolumeLoad.Stmt := by
  intro d hd
  obtain ⟨C, hC, hP⟩ := hP hd
  obtain ⟨C₀, hC₀, hZero⟩ := hZero hd
  refine ⟨2 * C + C₀, by positivity, ?_⟩
  intro m Ω D n hDn bc p r hp hpD hr f G hf hsupp hz hG
  let U := D ∩ Metric.ball p r
  have hUD : U ⊆ D := inter_subset_left
  obtain ⟨hD, _, hconv, _⟩ := hClass Ω D n hd hDn
  obtain ⟨hU, hne, hcv, hdiam⟩ := capGeometry hD hconv hp hr
  have hsuppU : f =ᵐ[volume.restrict (D \ U)] 0 := by
    have hcomp : D \ U = D \ Metric.ball p r := by
      ext x
      simp [U]
    rw [hcomp]
    exact (ae_restrict_mem (hD.measurableSet.diff Metric.isOpen_ball.measurableSet)).mono hsupp
  have hfU := capSmoothMemLp hD hf (p := p) (r := r)
  let _ := capFinite D p r
  have hfi := hfU.integrable (by norm_num)
  obtain ⟨hfiD, hi⟩ := integral_on_cap hU.measurableSet hUD hsuppU hfi
  obtain ⟨hfD, hfn⟩ := memLp_on_cap hU.measurableSet hUD hsuppU hfU
  refine ⟨hfiD, hfD, volumeLoadBound hfD hG ?_⟩
  intro φ hφ
  have hφU : MemLp φ 2 (volume.restrict U) :=
    hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  have hgrad := testGradMemLp hφ
  rw [(capPairing hU.measurableSet hUD hfU hφU hsuppU).2, hfn]
  have hb : |∫ x in U, inner ℝ (f x) (φ x)| ≤
      (2 * C + C₀) * r * normLp 2 (volume.restrict U) f *
        normLp 2 (volume.restrict U) (gradVec φ) := by
    cases bc with
    | dirichlet =>
      have hvanish : EqOn φ 0 (frontier D ∩ Metric.ball p r) := by
        intro x hx
        apply image_eq_zero_of_notMem_tsupport
        intro hxs
        have hxD := hφ.2.2 rfl hxs
        exact hx.1.2 (hD.interior_eq.symm ▸ hxD)
      have hb₀ := (hZero Ω D n hDn p (hpD rfl) r hr φ (testSmoothNear hφ) hvanish).2
      calc
        _ ≤ normLp 2 (volume.restrict U) f * normLp 2 (volume.restrict U) φ :=
          (innerIntegralBound hfU hφU).2
        _ ≤ normLp 2 (volume.restrict U) f *
            ((2 * C + C₀) * r * normLp 2 (volume.restrict U) (gradVec φ)) := by
          apply mul_le_mul_of_nonneg_left _ lpNorm_nonneg
          exact hb₀.2.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) hr.le) lpNorm_nonneg)
        _ = _ := by ring
    | conormal =>
      have hm := (hP U (2 * r) hU hne hcv (by positivity) hdiam φ (testSmoothNear hφ)).2.2
      calc
        _ ≤ normLp 2 (volume.restrict U) f *
            (C * (2 * r) * normLp 2 (volume.restrict U) (gradVec φ)) :=
          capMeanBound hfU hfi (hi.symm.trans (hz rfl)) hm
        _ ≤ normLp 2 (volume.restrict U) f *
            ((2 * C + C₀) * r * normLp 2 (volume.restrict U) (gradVec φ)) := by
          apply mul_le_mul_of_nonneg_left _ lpNorm_nonneg
          exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hC₀.le hr.le]) lpNorm_nonneg
        _ = _ := by ring
  exact hb.trans (mul_le_mul_of_nonneg_left (normLp_restrict_le hUD hgrad)
    (mul_nonneg (by positivity) lpNorm_nonneg))

end BoundaryLayers
