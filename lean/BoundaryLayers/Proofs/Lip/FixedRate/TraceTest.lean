/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lip.TraceTest
public import BoundaryLayers.Statements.Found.Density
public import BoundaryLayers.Statements.Rate.Problems
import BoundaryLayers.Proofs.Found.SmoothAndCompactEnergyDensity.Main
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Extend the Neumann weak identity of SLN L581–591 to the supplied trace.
The raw datum contributes with a positive sign. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.FixedRate

variable {d m : ℕ}

public theorem referenceClass (Ω : Domain d) :
    InDomainClass Ω Ω.interior Ω.normal := by
  left
  refine ⟨1, le_rfl, 0, ?_, ?_⟩
  · simp [dilatedDomain]
  · intro x _
    simp

public theorem referenceOpen (Ω : Domain d) : IsOpen Ω.interior := by
  obtain ⟨ρ, hρ, he, _⟩ := Ω.definingFunction
  rw [he]
  exact isOpen_lt hρ.continuous continuous_const

public theorem norm_toLp {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (Point d)} {f : Point d → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ = normLp 2 μ f := by
  rw [Lp.norm_toLp, normLp, ← toReal_eLpNorm]
  simp [exponent]

public theorem lp_dist {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (Point d)} {f g : Point d → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    dist (hf.toLp f) (hg.toLp g) = normLp 2 μ (f - g) := by
  rw [dist_eq_norm, ← MemLp.toLp_sub, norm_toLp]

public theorem inner_toLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure (Point d)} {f g : Point d → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ ∧
      inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, inner ℝ (f x) (g x) ∂μ := by
  have heq : (fun x => inner ℝ (hf.toLp f x) (hg.toLp g x)) =ᵐ[μ]
      fun x => inner ℝ (f x) (g x) := by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [hx, hy]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr heq,
    (L2.inner_def _ _).trans (integral_congr_ae heq)⟩

public theorem toLp_limit {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (Point d)} {f : ℕ → Point d → E} {g : Point d → E}
    (hf : ∀ j, MemLp (f j) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun j => normLp 2 μ (f j - g)) atTop (𝓝 0)) :
    Tendsto (fun j => (hf j).toLp (f j)) atTop (𝓝 (hg.toLp g)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [lp_dist] using h

@[expose] public def pack (d m : ℕ) : (Point d →L[ℝ] Value m) →L[ℝ] Vec (Fin d × Fin m) where
  toFun L := vec fun i => L (basis i.1) i.2
  map_add' _ _ := WithLp.ofLp_injective 2 rfl
  map_smul' _ _ := WithLp.ofLp_injective 2 rfl
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (PiLp.continuous_apply 2 _ i.2).comp
      (continuous_id.clm_apply continuous_const))

@[expose] public def row (i : Fin d) : Vec (Fin d × Fin m) →L[ℝ] Value m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => vec fun α => w (i, α)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

public theorem linear_toLp {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : Measure (Point d)}
    (L : E →L[ℝ] G) {f : Point d → E} (hf : MemLp f 2 μ) :
    L.compLpL 2 μ (hf.toLp f) = (hf.continuousLinearMap_comp L).toLp (L ∘ f) := by
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL (hf.toLp f), hf.coeFn_toLp,
    (hf.continuousLinearMap_comp L).coeFn_toLp] with x ha hb hc
  exact (ha.trans (congrArg L hb)).trans hc.symm


public theorem weak_limit {D : Set (Point d)} {f : ℕ → Field d m}
    {G : ℕ → FluxField d m} {u : Field d m} {W : FluxField d m}
    (h : ∀ j, HasWeakGradientOn D (f j) (G j))
    (hu : MemLp u 2 (volume.restrict D)) (hW : MemLp W 2 (volume.restrict D))
    (hv : Tendsto (fun j => (h j).1.toLp (f j)) atTop (𝓝 (hu.toLp u)))
    (hG : Tendsto (fun j => (h j).2.1.toLp (G j)) atTop (𝓝 (hW.toLp W))) :
    HasWeakGradientOn D u W := by
  let μ := (volume : Measure (Point d)).restrict D
  have : IsFiniteMeasureOnCompacts μ := by unfold μ; infer_instance
  refine ⟨hu, hW, ?_⟩
  intro i φ hφ
  have hφL : MemLp φ 2 μ := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  have hdφ : MemLp (derivCoord i φ) 2 μ :=
    ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφ.2.1.fderiv_apply ℝ (basis i))
  have pair {V : FluxField d m} (hV : MemLp V 2 μ) :=
    inner_toLp (hV.continuousLinearMap_comp (row i)) hφL
  refine ⟨(inner_toLp hu hdφ).1, (pair hW).1, ?_⟩
  have hrow := ((row (m := m) i).compLpL 2 μ).continuous.continuousAt.tendsto.comp hG
  simp only [Function.comp_def, linear_toLp] at hrow
  have hleft := hv.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hdφ.toLp _))
  have hright := (hrow.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hφL.toLp φ))).neg
  simp_rw [(inner_toLp (h _).1 hdφ).2, (inner_toLp hu hdφ).2] at hleft
  simp_rw [(pair (h _).2.1).2, (pair hW).2] at hright
  exact tendsto_nhds_unique hleft (hright.congr fun j => ((h j).2.2 i φ hφ).2.2.symm)

private theorem weak_unique (density : CompactTestDensity.Stmt) (Ω : Domain d)
    {u : Field d m} {G W : FluxField d m}
    (hG : HasWeakGradientOn Ω.interior u G) (hW : HasWeakGradientOn Ω.interior u W) :
    G =ᵐ[bulk Ω] W := by
  let μ := bulk Ω
  have hrows (i : Fin d) : fluxRow G i =ᵐ[μ] fluxRow W i := by
    let Y : Field d m := fluxRow G i - fluxRow W i
    have hGL := hG.2.1.continuousLinearMap_comp (row i)
    have hWL := hW.2.1.continuousLinearMap_comp (row i)
    have hY : MemLp Y 2 μ := hGL.sub hWL
    obtain ⟨ψ, hψ, hlim⟩ := density Ω.interior (referenceOpen Ω) Ω.nonempty Ω.bounded
      false Y hY (by simp)
    have hp (j : ℕ) : MemLp (ψ j) 2 μ := (hψ j).2.1
    have hz (j : ℕ) : inner ℝ (hY.toLp Y) ((hp j).toLp (ψ j)) = 0 := by
      rw [(inner_toLp hY (hp j)).2]
      have ha := hG.2.2 i (ψ j) (hψ j).1
      have hb := hW.2.2 i (ψ j) (hψ j).1
      change (∫ x in Ω.interior,
        inner ℝ (fluxRow G i x - fluxRow W i x) (ψ j x)) = 0
      simp only [inner_sub_left]
      rw [integral_sub ha.2.1 hb.2.1]
      linarith [ha.2.2, hb.2.2]
    have ht := (tendsto_const_nhds (x := hY.toLp Y)).inner (𝕜 := ℝ)
      (toLp_limit hp hY hlim)
    have he : hY.toLp Y = 0 := inner_self_eq_zero.mp
      (tendsto_nhds_unique ht (by simpa only [hz] using
        (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop))))
    filter_upwards [hY.coeFn_toLp, Lp.coeFn_zero (E := Value m) (p := 2) (μ := μ)]
      with x hx hx0
    exact sub_eq_zero.mp (hx.symm.trans (by simpa only [he, Pi.zero_apply] using hx0))
  have hall := ae_all_iff.mpr hrows
  filter_upwards [hall] with x hx
  apply WithLp.ofLp_injective 2
  funext a
  exact congrArg (fun v : Value m => v a.2) (hx a.1)

private theorem reference_cutoff (Ω : Domain d) :
    ∃ (R : ℝ) (b : Point d → ℝ), Ω.interior ⊆ Metric.ball 0 R ∧
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ EqOn b 1 (Metric.ball 0 R) := by
  obtain ⟨R, _, hsub⟩ := Ω.bounded.subset_ball_lt 0 (0 : Point d)
  have hsub' : Metric.closedBall (0 : Point d) R ⊆ Metric.ball 0 (R + 1) :=
    Metric.closedBall_subset_ball (lt_add_one R)
  obtain ⟨b, hb, _, hs, hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) (s := Metric.ball (0 : Point d) (R + 1))
    (t := Metric.closedBall 0 R) Metric.isOpen_ball Metric.isClosed_closedBall hsub'
  refine ⟨R, b, hsub, hb, ?_, fun x hx => (hone x).1 (Metric.ball_subset_closedBall hx)⟩
  change IsCompact (closure (Function.support b))
  rw [hs]
  exact Metric.isBounded_ball.isCompact_closure

private theorem bump_field (Ω : Domain d) {b : Point d → ℝ} {u : Field d m}
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) (hu : ContDiff ℝ ∞ u) :
    EnergyTest .conormal Ω.interior (fun x => b x • u x) := by
  refine ⟨hb.smul hu, hbc.smul_right (f' := u), ?_⟩
  intro h
  cases h

private theorem compact_test (Ω : Domain d) {u : Field d m} (hu : ContDiff ℝ ∞ u) :
    ∃ v : Field d m, EnergyTest .conormal Ω.interior v ∧
      EqOn v u Ω.interior ∧ EqOn (gradVec v) (gradVec u) Ω.interior := by
  obtain ⟨R, b, hsub, hb, hbc, hone⟩ := reference_cutoff Ω
  let v : Field d m := fun x => b x • u x
  have heq : EqOn v u (Metric.ball (0 : Point d) R) := by
    intro x hx
    change b x • u x = u x
    have h : b x = 1 := hone hx
    rw [h, one_smul]
  have hv : EnergyTest .conormal Ω.interior v := bump_field Ω hb hbc hu
  refine ⟨v, hv, heq.mono hsub, ?_⟩
  intro x hx
  have hn : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball (0 : Point d) R :=
    Metric.isOpen_ball.mem_nhds (hsub hx)
  have h : v =ᶠ[𝓝 x] u := hn.mono (fun y hy => heq hy)
  have hd : fderiv ℝ v x = fderiv ℝ u x := h.fderiv_eq (𝕜 := ℝ)
  change pack d m (fderiv ℝ v x) = pack d m (fderiv ℝ u x)
  rw [hd]

private theorem pair_adjoint (A : Coeff d m) (U W : FluxField d m) (x : Point d) :
    gradientPair (adjoint A) W U x = gradientPair A U W x := by
  let f (a b : Fin d × Fin m) := U x a * A x b.1 a.1 b.2 a.2 * W x b
  calc
    _ = ∑ a : Fin d × Fin m, ∑ b : Fin d × Fin m, f a b := by
      simp only [gradientPair, actOnGradient, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, vec, adjoint, Matrix.transpose_apply, Fintype.sum_prod_type, f,
        Finset.mul_sum, mul_assoc]
    _ = ∑ b : Fin d × Fin m, ∑ a : Fin d × Fin m, f a b := Finset.sum_comm
    _ = _ := by
      simp only [gradientPair, actOnGradient, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, vec, Fintype.sum_prod_type, f, Finset.mul_sum]
      congr 1
      funext i
      apply Finset.sum_congr rfl
      intro α _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro β _
      ring


public theorem action_mem (Ω : Domain d) {A : Coeff d m}
    (hA : SmoothCoeffNear (closure Ω.interior) A) {W : FluxField d m}
    (hW : MemLp W 2 (bulk Ω)) : MemLp (actOnGradient A W) 2 (bulk Ω) := by
  let μ := bulk Ω
  have hterm (i j : Fin d) (α β : Fin m) :
      MemLp (fun x => A x i j α β * W x (j, β)) 2 μ := by
    obtain ⟨O, _, hO, hc⟩ := hA i j α β
    have hcont := hc.continuousOn.mono hO
    obtain ⟨C, hC⟩ := Ω.bounded.isCompact_closure.bddAbove_image hcont.norm
    have ha : AEMeasurable (fun x => A x i j α β) μ :=
      aemeasurable_restrict_of_measurable_subtype (referenceOpen Ω).measurableSet
        (hcont.mono subset_closure).domRestrict.measurable
    have hw : AEMeasurable (fun x => W x (j, β)) μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (j, β)).continuous.measurable.comp_aemeasurable
        hW.aemeasurable
    have he (x : Point d) (hx : x ∈ Ω.interior) : ‖A x i j α β‖ ≤ C :=
      hC (mem_image_of_mem _ (subset_closure hx))
    have hp : ∀ᵐ x ∂μ, ‖A x i j α β * W x (j, β)‖ ≤ C * ‖W x‖ := by
      filter_upwards [ae_restrict_mem (referenceOpen Ω).measurableSet] with x hx
      rw [norm_mul]
      exact mul_le_mul (he x hx) (PiLp.norm_apply_le (W x) _) (norm_nonneg _)
        ((norm_nonneg _).trans (he x hx))
    exact hW.of_le_mul (ha.mul hw).aestronglyMeasurable hp
  let b := EuclideanSpace.basisFun (Fin d × Fin m) ℝ
  have he : ∀ x, actOnGradient A W x = ∑ p,
      (∑ j, ∑ β, A x p.1 j p.2 β * W x (j, β)) • b p :=
    fun x => (b.sum_repr (actOnGradient A W x)).symm
  simp only [funext he]
  apply memLp_finsetSum
  intro p _
  exact (memLp_finsetSum Finset.univ fun j _ =>
    memLp_finsetSum Finset.univ fun β _ => hterm p.1 j p.2 β).continuousLinearMap_comp
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (b p))

private theorem test_adjoint (density : RateSmoothHOneDense.Stmt)
    (Ω : Domain d) (hd : 2 ≤ d) {A : Coeff d m}
    (hA : SmoothCoeffNear (closure Ω.interior) A) {F u : Field d m} {U W : FluxField d m}
    (hF : MemLp F 2 (bulk Ω)) (hu : HasWeakGradientOn Ω.interior u U)
    (heq : EnergyEquation .conormal Ω.interior A (volumeLoad Ω.interior F 0) W) :
    (∫ x, gradientPair A W U x ∂bulk Ω) = ∫ x, inner ℝ (F x) (u x) ∂bulk Ω := by
  obtain ⟨v, hv, hval, hgrad⟩ := density Ω u U hd hu
  choose ψ hψ hψv hψg using fun j => compact_test Ω (hv j).1
  have hA' := action_mem Ω hA heq.1.1
  have ht := (tendsto_const_nhds (x := hA'.toLp _)).inner (𝕜 := ℝ)
    (toLp_limit (fun j => (hv j).2.2) hu.2.1 hgrad)
  have ht' := (tendsto_const_nhds (x := hF.toLp F)).inner (𝕜 := ℝ)
    (toLp_limit (fun j => (hv j).2.1) hu.1 hval)
  simp_rw [(inner_toLp hA' ((hv _).2.2)).2, (inner_toLp hA' hu.2.1).2] at ht
  simp_rw [(inner_toLp hF ((hv _).2.1)).2, (inner_toLp hF hu.1).2] at ht'
  apply tendsto_nhds_unique ht
  refine ht'.congr fun j => ?_
  have he := (heq.2 (ψ j) (hψ j)).2
  simp only [volumeLoad, Pi.zero_apply, inner_zero_left, integral_zero, add_zero] at he
  have hbulk := ae_restrict_mem (μ := (volume : Measure (Point d)))
    (referenceOpen Ω).measurableSet
  calc
    _ = ∫ x, inner ℝ (F x) (ψ j x) ∂bulk Ω :=
      integral_congr_ae (hbulk.mono fun x hx => congrArg (inner ℝ (F x)) (hψv j hx).symm)
    _ = ∫ x, gradientPair A W (gradVec (ψ j)) x ∂bulk Ω := he.symm
    _ = _ := integral_congr_ae (hbulk.mono fun x hx => by
      simp only [gradientPair, hψg j hx])

/-- The smooth trace witnesses recover the supplied weak derivative. -/
private theorem trace_gradient (hSmooth : SmoothLocalEnergy.Stmt)
    (hDensity : CompactTestDensity.Stmt) (Ω : Domain d) (hd : 2 ≤ d)
    {φ t : Field d m} {W : FluxField d m} (hφ : HasWeakGradientOn Ω.interior φ W)
    (ht : LipTrace (closure Ω.interior) Ω.interior (surface Ω) φ t) :
    ∃ (v : ℕ → Field d m) (hv : ∀ j, MemLp (gradVec (v j)) 2 (bulk Ω))
      (hvs : ∀ j, MemLp (v j) 2 (surface Ω)),
      (∀ j, SmoothNear (closure Ω.interior) (v j)) ∧
      Tendsto (fun j => (hv j).toLp (gradVec (v j))) atTop (𝓝 (hφ.2.1.toLp W)) ∧
      Tendsto (fun j => (hvs j).toLp (v j)) atTop (𝓝 (ht.2.2.1.toLp t)) := by
  obtain ⟨_, hφL, htL, v, hv, hval, hsurf, hc⟩ := ht
  let μ := bulk Ω
  let Dv (j : ℕ) := (hv j).2.2.2.toLp (fderiv ℝ (v j))
  have hC : CauchySeq Dv := by
    apply Metric.cauchySeq_iff.mpr
    intro b hb
    obtain ⟨N, hN⟩ := hc b hb
    exact ⟨N, fun i hi j hj => by simpa only [Dv, lp_dist] using hN i j hi hj⟩
  obtain ⟨D, hD⟩ := cauchySeq_tendsto_of_complete hC
  let P := (pack d m).compLpL 2 μ
  let V : FluxField d m := P D
  have hV : MemLp V 2 μ := Lp.memLp (P D)
  have hvg (j : ℕ) : MemLp (gradVec (v j)) 2 μ :=
    (hv j).2.2.2.continuousLinearMap_comp (pack d m)
  have hge : Tendsto (fun j => (hvg j).toLp (gradVec (v j))) atTop (𝓝 (hV.toLp V)) := by
    have he := (P.continuous.tendsto D).comp hD
    rw [Lp.toLp_coeFn (P D) hV]
    refine he.congr fun j => ?_
    exact linear_toLp (pack d m) ((hv j).2.2.2)
  obtain ⟨R, hR, hsub⟩ := Ω.bounded.subset_ball_lt 0 (0 : Point d)
  have hinter : Ω.interior ∩ Metric.ball 0 R = Ω.interior := inter_eq_left.mpr hsub
  have hl (j : ℕ) : HasWeakGradientOn Ω.interior (v j) (gradVec (v j)) := by
    have h := hSmooth Ω Ω.interior Ω.normal hd (referenceClass Ω) .conormal (v j)
      (hv j).1 (by simp) 0 R hR
    simpa only [hinter] using h.1
  have hweak := weak_limit hl hφL hV
    (toLp_limit (fun j => (hl j).1) hφL hval) hge
  have hVW : hV.toLp V = hφ.2.1.toLp W := by
    apply Lp.ext
    exact hV.coeFn_toLp.trans ((weak_unique hDensity Ω hweak hφ).trans hφ.2.1.coeFn_toLp.symm)
  refine ⟨v, hvg, fun j => ?_, fun j => (hv j).1, hVW ▸ hge, ?_⟩
  · have hmem := (hv j).2.2.1.add htL
    rwa [sub_add_cancel] at hmem
  · exact toLp_limit _ htL hsurf

end BoundaryLayers.FixedRate

namespace BoundaryLayers

open FixedRate

public theorem LipNeumannTraceTest.of_inputs (hDensity : RateSmoothHOneDense.Stmt) :
    LipNeumannTraceTest.Stmt := by
  intro d m Ω A hd hA F q u φ t U W hF hq hu _ hprimal hφ hadj ht
  have hAadj : SmoothCoeffNear (closure Ω.interior) (adjoint A) :=
    fun i j α β => hA j i β α
  have hbulk := test_adjoint hDensity Ω hd hAadj hF hu hadj
  simp_rw [pair_adjoint] at hbulk
  have hAU := action_mem Ω hA hu.2.1
  obtain ⟨v, hvg, hvs, hvsmooth, hgrad, hsurf⟩ := trace_gradient SmoothLocalEnergy.proof CompactTestDensity.proof Ω hd hφ ht
  have hlim := (tendsto_const_nhds (x := hAU.toLp _)).inner (𝕜 := ℝ) hgrad
  have hlim' := (tendsto_const_nhds (x := hq.toLp _)).inner (𝕜 := ℝ) hsurf
  simp_rw [(inner_toLp hAU (hvg _)).2, (inner_toLp hAU hφ.2.1).2] at hlim
  simp_rw [(inner_toLp hq (hvs _)).2, (inner_toLp hq ht.2.2.1).2] at hlim'
  refine ⟨(inner_toLp hu.1 hF).1, (inner_toLp hq ht.2.2.1).1, ?_⟩
  calc
    _ = ∫ x, inner ℝ (F x) (u x) ∂bulk Ω := integral_congr_ae
      (Eventually.of_forall fun x => real_inner_comm _ _)
    _ = ∫ x, gradientPair A U W x ∂bulk Ω := hbulk.symm
    _ = _ := tendsto_nhds_unique hlim (hlim'.congr fun j => (hprimal (v j) (hvsmooth j)).symm)

end BoundaryLayers
