/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Density
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
public import BoundaryLayers.Statements.Found.Integration
public import BoundaryLayers.Statements.Found.Surface
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Interior compact tests and the gradient completion of smooth fields.
The compact-test formulation is in SLN L272–301. The boundary cutoff is
used in SLN L2312–2325. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

namespace BoundaryLayers

variable {d m : ℕ}

private theorem tendsto_lpNorm_two_zero {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (Point d)} {f : ℕ → Point d → E} {g : Point d → ℝ}
    (hf : ∀ j, AEStronglyMeasurable (f j) μ) (hg : MemLp g 2 μ)
    (hbound : ∀ j, ∀ᵐ x ∂μ, ‖f j x‖ ≤ ‖g x‖)
    (hzero : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 0)) :
    Tendsto (fun j => lpNorm (f j) 2 μ) atTop (𝓝 0) := by
  have hi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun j x => ‖f j x‖ ^ 2) (f := fun _ => (0 : ℝ)) (fun x => ‖g x‖ ^ 2)
    (fun j => ((hf j).norm.aemeasurable.pow_const 2).aestronglyMeasurable) hi
    (fun j => (hbound j).mono fun x hx => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx _) (hzero.mono fun x hx => by
      simpa using hx.norm.pow 2)
  simp only [integral_zero] at h
  have ht := (Real.continuousAt_rpow_const 0 (2⁻¹ : ℝ) (Or.inr (by positivity))).tendsto.comp h
  simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (2⁻¹ : ℝ) ≠ 0),
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
      (hf _), ENNReal.toReal_ofNat, Real.rpow_two] using ht

private theorem smooth_cutoff {K U : Set (Point d)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ c : Point d → ℝ, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧ tsupport c ⊆ U ∧
      (∀ x, c x ∈ Icc (0 : ℝ) 1) ∧ EqOn c 1 K := by
  obtain ⟨W, hW, hKW, hWc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨V, hV, hKV, hcV⟩ := hK.exists_isOpen_closure_subset
    (subset_interior_iff_mem_nhdsSet.mp (by
      rw [(hU.inter hW).interior_eq]
      exact subset_inter hKU hKW))
  obtain ⟨c, hs, hr, hsup, heq⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV hK.isClosed hKV
  have hts : tsupport c = closure V := congrArg closure hsup
  refine ⟨c, hs, ?_, hts ▸ hcV.trans inter_subset_left, fun x => hr (mem_range_self x),
    fun x hx => (heq x).mp hx⟩
  rw [HasCompactSupport, hts]
  exact hWc.of_isClosed_subset isClosed_closure
    (hcV.trans (inter_subset_right.trans subset_closure))

private theorem normLp_toLp_dist {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (Point d)} {f g : Point d → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    dist (hf.toLp f) (hg.toLp g) = lpNorm (f - g) 2 μ := by
  rw [dist_eq_norm, ← MemLp.toLp_sub hf hg, Lp.norm_toLp, toReal_eLpNorm]

private theorem tendsto_test_cutoffs {U : Set (Point d)} (hU : IsOpen U)
    {v : Field d m} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) :
    ∃ φ : ℕ → Field d m, (∀ j, EnergyTest .dirichlet U (φ j)) ∧
      Tendsto (fun j => lpNorm (φ j - v) 2 (volume.restrict U)) atTop (𝓝 0) := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let K := CompactExhaustion.choice U
  let C (j : ℕ) : Set (Point d) := Subtype.val '' K j
  have hC (j : ℕ) : IsCompact (C j) := (K.isCompact j).image continuous_subtype_val
  have hCU (j : ℕ) : C j ⊆ U := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  choose c hc hs hsub hr hone using fun j => smooth_cutoff (hC j) hU (hCU j)
  refine ⟨fun j x => c j x • v x, fun j => ?_, ?_⟩
  · exact ⟨(hc j).smul hv, (hs j).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_smul_subset_left (c j) v), fun _ =>
        (tsupport_smul_subset_left (c j) v).trans (hsub j)⟩
  · have hvLp : MemLp v 2 (volume.restrict U) :=
      hv.continuous.memLp_of_hasCompactSupport hvc
    apply tendsto_lpNorm_two_zero (g := fun x => ‖v x‖)
    · exact fun j => (((hc j).smul hv).continuous.sub hv.continuous).aestronglyMeasurable
    · exact hvLp.norm
    · intro j
      refine Eventually.of_forall fun x => ?_
      change ‖c j x • v x - v x‖ ≤ ‖‖v x‖‖
      have heq : (c j x - 1) • v x = c j x • v x - v x := by rw [sub_smul, one_smul]
      rw [← heq, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [(hr j x).1, (hr j x).2])
    · filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      obtain ⟨N, hN⟩ := K.exists_mem ⟨x, hx⟩
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with j hj
      have heq : c j x = 1 := hone j ⟨⟨x, hx⟩, K.subset hj hN, rfl⟩
      simp [Pi.sub_apply, heq]

private theorem interior_test_approximation {U : Set (Point d)} (hU : IsOpen U)
    {u : Field d m} (hu : MemLp u 2 (volume.restrict U)) :
    ∃ φ : ℕ → Field d m, (∀ j, EnergyTest .dirichlet U (φ j)) ∧
      Tendsto (fun j => lpNorm (φ j - u) 2 (volume.restrict U)) atTop (𝓝 0) := by
  let μ := volume.restrict U
  let tests : Set (Lp (Value m) 2 μ) :=
    {w | ∃ v : Field d m, EnergyTest .dirichlet U v ∧
        ∃ hv : MemLp v 2 μ, w = hv.toLp v}
  have hc : Dense (closure tests) := by
    apply (Lp.dense_hasCompactSupport_contDiff (μ := μ)
      (E := Point d) (F := Value m) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mono
    rintro w ⟨v, hwv, hvc, hv⟩
    have hvLp : MemLp v 2 μ := hv.continuous.memLp_of_hasCompactSupport hvc
    have hw : w = hvLp.toLp v := Lp.ext (hwv.trans hvLp.coeFn_toLp.symm)
    obtain ⟨φ, hφ, ht⟩ := tendsto_test_cutoffs hU hv hvc
    have hp (j : ℕ) : MemLp (φ j) 2 μ :=
      (hφ j).1.continuous.memLp_of_hasCompactSupport (hφ j).2.1
    rw [hw]
    refine isClosed_closure.mem_of_tendsto
      (b := atTop) (f := fun j => (hp j).toLp (φ j)) ?_ (Eventually.of_forall fun j => ?_)
    · rw [tendsto_iff_dist_tendsto_zero]
      simpa only [normLp_toLp_dist] using ht
    · exact subset_closure ⟨φ j, hφ j, hp j, rfl⟩
  obtain ⟨w, hw, ht⟩ := mem_closure_iff_seq_limit.mp
    (show hu.toLp u ∈ closure tests by simpa only [closure_closure] using hc (hu.toLp u))
  choose φ hφ hp heq using hw
  refine ⟨φ, hφ, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at ht
  simpa only [heq, normLp_toLp_dist] using ht

private theorem integral_norm_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure (Point d)} [IsFiniteMeasure μ] {f : Point d → E} (hf : MemLp f 2 μ) :
    ‖∫ x, f x ∂μ‖ ≤ lpNorm f 2 μ * (μ Set.univ).toReal ^ (2⁻¹ : ℝ) := by
  have htwo : ENNReal.ofReal 2 = 2 := by norm_num
  have hconst : MemLp (fun _ : Point d => (1 : ℝ)) (ENNReal.ofReal 2) μ := memLp_const 1
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp (fun x => ‖f x‖) (ENNReal.ofReal 2) μ by rw [htwo]; exact hf.norm) hconst
  simp only [Real.norm_of_nonneg (norm_nonneg _), norm_one, mul_one, Real.one_rpow, integral_const,
    smul_eq_mul, Measure.real, one_div] at h
  exact (norm_integral_le_integral_norm _).trans (by
    simpa only [lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofNat] using h)

private theorem interior_unit_integral {U : Set (Point d)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ b : Point d → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ U ∧
      (∫ x in U, b x) = 1 := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨c, hsub, hc, hs, h01, hone⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (hU.mem_nhds hp)
  -- Multiplying by the cutoff reflected through p makes the bump symmetric about p.
  let v : Point d → ℝ := fun x => c x * c (p + p - x)
  have hv : ContDiff ℝ ∞ v := hs.mul (hs.comp (contDiff_const.sub contDiff_id))
  have hvc : HasCompactSupport v := hc.mul_right
  have hvs : tsupport v ⊆ U := tsupport_mul_subset_left.trans hsub
  have hpos : 0 < ∫ x in U, v x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => image_eq_zero_of_notMem_tsupport (mt (@hvs x) hx))]
    exact hv.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hvc
      (fun x => mul_nonneg (h01 (mem_range_self x)).1 (h01 (mem_range_self (p + p - x))).1)
      (x := p) (by simp [v, hone])
  let a : ℝ := (∫ x in U, v x)⁻¹
  refine ⟨a • v, hv.const_smul a, hvc.smul_left,
    (tsupport_smul_subset_right (fun _ : Point d => a) v).trans hvs, ?_⟩
  change (∫ x in U, a • v x) = 1
  rw [integral_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne']

/-- On an open set, cut off the ambient (L^2) approximation along a compact exhaustion.
A normalized interior bump imposes the mean constraint of PROOF §§2.2 and 3.1–3.3. -/
public theorem compactTestDensity : CompactTestDensity.Stmt := by
  intro d m U hU hne hbounded meanZero u hu hmean
  have htwo : exponent 2 = 2 := by norm_num [exponent]
  let μ := volume.restrict U
  obtain ⟨φ, hφ, ht⟩ := interior_test_approximation hU hu
  have hp (j : ℕ) : MemLp (φ j) 2 μ :=
    (hφ j).1.continuous.memLp_of_hasCompactSupport (hφ j).2.1
  by_cases hm : meanZero = true
  · let : IsFiniteMeasure μ := ⟨by simpa [μ] using hbounded.measure_lt_top (μ := volume)⟩
    obtain ⟨b, hb, hbc, hsub, hbint⟩ := interior_unit_integral hU hne
    let a (j : ℕ) : Value m := ∫ x, φ j x ∂μ
    let correction (j : ℕ) : Field d m := fun x => b x • a j
    have hc (j : ℕ) : ContDiff ℝ ∞ (correction j) := hb.smul contDiff_const
    have hcs (j : ℕ) : tsupport (correction j) ⊆ tsupport b :=
      tsupport_smul_subset_left b _
    have hcc (j : ℕ) : HasCompactSupport (correction j) :=
      hbc.of_isClosed_subset (isClosed_tsupport _) (hcs j)
    have hcp (j : ℕ) : MemLp (correction j) 2 μ :=
      (hc j).continuous.memLp_of_hasCompactSupport (hcc j)
    refine ⟨fun j => φ j - correction j, fun j => ?_, ?_⟩
    · refine ⟨⟨(hφ j).1.sub (hc j), (hφ j).2.1.sub (hcc j), fun _ => ?_⟩,
        (hp j).sub (hcp j), fun _ => ?_⟩
      · exact (tsupport_sub (φ j) (correction j)).trans
          (union_subset ((hφ j).2.2 rfl) ((hcs j).trans hsub))
      · change (∫ x, φ j x - correction j x ∂μ) = 0
        rw [integral_sub ((hp j).integrable (by norm_num)) ((hcp j).integrable (by norm_num))]
        change a j - (∫ x, b x • a j ∂μ) = 0
        rw [integral_smul_const, hbint, one_smul, sub_self]
    · have ha : Tendsto (fun j => ‖a j‖) atTop (𝓝 0) := by
        apply squeeze_zero (fun _ => norm_nonneg _) (g := fun j =>
          lpNorm (φ j - u) 2 μ * (μ univ).toReal ^ (2⁻¹ : ℝ))
        · intro j
          have h := integral_norm_bound ((hp j).sub hu)
          simp only [Pi.sub_apply] at h
          rw [integral_sub ((hp j).integrable (by norm_num)) (hu.integrable (by norm_num)),
            show (∫ x, u x ∂μ) = 0 from hmean hm, sub_zero] at h
          exact h
        · simpa only [zero_mul] using ht.mul_const ((μ univ).toReal ^ (2⁻¹ : ℝ))
      have hbLp : MemLp b 2 μ := hb.continuous.memLp_of_hasCompactSupport hbc
      have hcb (j : ℕ) : lpNorm (correction j) 2 μ ≤ ‖a j‖ * lpNorm b 2 μ := by
        have heq : lpNorm (‖a j‖ • (fun x => ‖b x‖)) 2 μ = ‖a j‖ * lpNorm b 2 μ := by
          rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (norm_nonneg _), lpNorm_norm hbLp.aestronglyMeasurable]
        rw [← heq]
        apply lpNorm_mono_real (hbLp.norm.const_smul ‖a j‖)
        intro x
        simp only [correction, norm_smul, Pi.smul_apply, smul_eq_mul, mul_comm, le_refl]
      simp only [normLp, htwo]
      apply squeeze_zero (fun _ => lpNorm_nonneg)
        (g := fun j => lpNorm (φ j - u) 2 μ + ‖a j‖ * lpNorm b 2 μ)
      · intro j
        rw [sub_right_comm]
        exact (lpNorm_sub_le ((hp j).sub hu) (by norm_num)).trans (add_le_add_right (hcb j) _)
      · simpa only [zero_mul, add_zero] using ht.add (ha.mul_const (lpNorm b 2 μ))
  · exact ⟨φ, fun j => ⟨hφ j, hp j, fun h => (hm h).elim⟩, by simpa [normLp, htwo] using ht⟩

private def gradientCoordinates (d m : ℕ) :
    (Point d →L[ℝ] Value m) →L[ℝ] Vec (Fin d × Fin m) where
  toFun L := vec fun i => L (basis i.1) i.2
  map_add' L M := by
    apply WithLp.ofLp_injective 2
    funext i
    rfl
  map_smul' a L := by
    apply WithLp.ofLp_injective 2
    funext i
    rfl
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (PiLp.continuous_apply 2 _ i.2).comp
      (continuous_id.clm_apply continuous_const))

private theorem fluxRow_gradient (u : Field d m) (i : Fin d) (x : Point d) :
    fluxRow (gradVec u) i x = derivCoord i u x := by
  apply WithLp.ofLp_injective 2
  rfl

private theorem memLp_on_compact_subset {E : Type*} [NormedAddCommGroup E]
    {K S : Set (Point d)} (hK : IsCompact K) (hS : MeasurableSet S) (hSK : S ⊆ K)
    {f : Point d → E} (hf : ContinuousOn f K) : MemLp f 2 (volume.restrict S) := by
  let : IsFiniteMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono hSK).trans_lt hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.mono hSK).aestronglyMeasurable hS) C
    ((ae_restrict_mem hS).mono fun x hx => hC x (hSK hx))

private theorem compact_gradient_memLp {D : Set (Point d)} {v : Field d m}
    (hv : ContDiff ℝ ∞ v) (hs : HasCompactSupport v) :
    MemLp (gradVec v) 2 (volume.restrict D) := by
  apply Continuous.memLp_of_hasCompactSupport
  · exact (gradientCoordinates d m).continuous.comp (hv.continuous_fderiv (by simp))
  · refine hs.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport _))
    intro x hx
    by_contra h
    have hz : fderiv ℝ v x = 0 := image_eq_zero_of_notMem_tsupport
      (fun hy => h (tsupport_fderiv_subset ℝ hy))
    exact hx (show (gradientCoordinates d m) (fderiv ℝ v x) = 0 by rw [hz, map_zero])

private theorem integral_coord_product_zero (hdiv : DomainDivergence.Stmt)
    {Ω : Domain d} {D : Set (Point d)} {n : Point d → Point d}
    (hd : 2 ≤ d) (hD : InDomainClass Ω D n) (hmD : MeasurableSet D)
    (i : Fin d) {f : Point d → ℝ} (hf : SmoothNear (closure D) f)
    (hfc : HasCompactSupport f) (hzero : EqOn f 0 (frontier D)) :
    (∫ x in D, derivCoord i f x) = 0 := by
  classical
  let G : FluxField d 1 := fun x => f x • vec (fun j => if j.1 = i then 1 else 0)
  have hG : SmoothNear (closure D) G := by
    obtain ⟨U, hU, hsub, hs⟩ := hf
    exact ⟨U, hU, hsub, hs.smul contDiffOn_const⟩
  have hcG : HasCompactSupport G := hfc.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_smul_subset_left f _)
  obtain ⟨hi, _, heq⟩ := hdiv Ω D n hd hD G hG (Or.inr hcG)
  have hnormal : (∫ x, normalFlux n G x ∂domainSurface D) = 0 := by
    rw [← integral_zero (α := Point d) (μ := domainSurface D) (G := Value 1)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (Measure.euclideanHausdorffMeasure (d - 1)))
      isClosed_frontier.measurableSet] with x hx
    have hz : G x = 0 := by simp [G, hzero hx]
    have hrowzero (j : Fin d) : fluxRow G j x = 0 := by
      apply WithLp.ofLp_injective 2
      funext α
      simp [fluxRow, hz, vec]
    simp [normalFlux, hrowzero]
  have hrow (j : Fin d) : fluxRow G j =
      (fun x => f x • vec (fun _ : Fin 1 => if j = i then 1 else 0)) := by
    funext x
    apply WithLp.ofLp_injective 2
    rfl
  have hdiff (x : Point d) (hx : x ∈ D) : DifferentiableAt ℝ f x := by
    obtain ⟨U, hU, hsub, hs⟩ := hf
    exact (hs.contDiffAt (hU.mem_nhds (hsub (subset_closure hx)))).differentiableAt (by simp)
  let proj : Value 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
  have hpoint : (fun x => proj (fluxDiv G x)) =ᵐ[volume.restrict D] derivCoord i f := by
    -- The test flux has just one spatial row.
    filter_upwards [ae_restrict_mem hmD] with x hx
    simp only [fluxDiv, map_sum, hrow, derivCoord, fderiv_smul_const (hdiff x hx),
      ContinuousLinearMap.smulRight_apply]
    simp [proj, vec, PiLp.proj, PiLp.projₗ, mul_ite]
  rw [← integral_congr_ae hpoint, proj.integral_comp_comm hi, heq, hnormal, map_zero]

private theorem local_product_identity (hdiv : DomainDivergence.Stmt)
    {Ω : Domain d} {D : Set (Point d)} {n : Point d → Point d}
    (hd : 2 ≤ d) (hD : InDomainClass Ω D n) (hoD : IsOpen D)
    {u φ : Field d m} {p : Point d} {R : ℝ} (hu : SmoothNear (closure D) u)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Metric.ball p R)
    (hzero : EqOn (fun x => inner ℝ (u x) (φ x)) 0 (frontier D)) (i : Fin d) :
    let S := D ∩ Metric.ball p R
    Integrable (fun x => inner ℝ (u x) (derivCoord i φ x)) (volume.restrict S) ∧
    Integrable (fun x => inner ℝ (derivCoord i u x) (φ x)) (volume.restrict S) ∧
    (∫ x in S, inner ℝ (u x) (derivCoord i φ x)) =
      -(∫ x in S, inner ℝ (derivCoord i u x) (φ x)) := by
  intro S
  let K := closure D ∩ Metric.closedBall p R
  have hK : IsCompact K := (isCompact_closedBall p R).inter_left isClosed_closure
  have hmS : MeasurableSet S := hoD.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hSK : S ⊆ K := inter_subset_inter subset_closure Metric.ball_subset_closedBall
  obtain ⟨V, hV, hDV, huV⟩ := hu
  have huK : ContinuousOn u K := huV.continuousOn.mono (inter_subset_left.trans hDV)
  have hduK : ContinuousOn (derivCoord i u) K :=
    ((huV.continuousOn_fderiv_of_isOpen hV (by simp)).clm_apply continuousOn_const).mono
      (inter_subset_left.trans hDV)
  let a := fun x => inner ℝ (u x) (derivCoord i φ x)
  let b := fun x => inner ℝ (derivCoord i u x) (φ x)
  have hfin : volume S ≠ ⊤ := ((measure_mono hSK).trans_lt hK.measure_lt_top).ne
  have hca : ContinuousOn a K := huK.inner
    (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn)
  have hcb : ContinuousOn b K := hduK.inner hφ.continuous.continuousOn
  have ha : Integrable a (volume.restrict S) :=
    hca.integrableOn_of_subset_isCompact hK hmS hSK hfin
  have hb : Integrable b (volume.restrict S) :=
    hcb.integrableOn_of_subset_isCompact hK hmS hSK hfin
  refine ⟨ha, hb, ?_⟩
  let f := fun x => inner ℝ (u x) (φ x)
  have hfc : HasCompactSupport f := hφc.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun x hx => by
      by_contra h
      exact hx (by simp [f, image_eq_zero_of_notMem_tsupport h])) (isClosed_tsupport _))
  have hf : SmoothNear (closure D) f := ⟨V, hV, hDV, huV.inner ℝ hφ.contDiffOn⟩
  have heq := integral_coord_product_zero hdiv hd hD hoD.measurableSet i hf hfc hzero
  have hrestrict : (∫ x in D, derivCoord i f x) = ∫ x in S, derivCoord i f x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hoD.measurableSet inter_subset_left
    intro x hx
    have hx' : x ∉ tsupport φ := fun h => hx.2 ⟨hx.1, hφs h⟩
    have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport hx'
    have hdφ : derivCoord i φ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx' (tsupport_fderiv_apply_subset ℝ _ h))
    rw [derivCoord, fderiv_inner_apply ℝ
      ((huV.contDiffAt (hV.mem_nhds (hDV (subset_closure hx.1)))).differentiableAt (by simp))
      (hφ.differentiable (by simp) x), ← derivCoord, ← derivCoord, hdφ, hz, inner_zero_right,
      inner_zero_right, add_zero]
  rw [hrestrict, integral_congr_ae (g := fun x => a x + b x) ?_, integral_add ha hb,
    add_eq_zero_iff_eq_neg] at heq
  · exact heq
  · filter_upwards [ae_restrict_mem hmS] with x hx
    exact fderiv_inner_apply ℝ
      ((huV.contDiffAt (hV.mem_nhds (hDV (subset_closure hx.1)))).differentiableAt (by simp))
      (hφ.differentiable (by simp) x) (basis i)

/-- The divergence formula on the true boundary also gives the weak identity
for the Dirichlet zero extension. See SLN L272–301 and SZ16 L1359–1364. -/
public theorem SmoothLocalEnergy.of_inputs (hdiv : DomainDivergence.Stmt) :
    SmoothLocalEnergy.Stmt := by
  intro d m Ω D n hd hD bc u hu htrace p R _
  have hoD := (DomainClassBasic.proof Ω D n hd hD).1
  let B := Metric.ball p R
  let S := D ∩ B
  let K := closure D ∩ Metric.closedBall p R
  have hK : IsCompact K := (isCompact_closedBall p R).inter_left isClosed_closure
  have hmS : MeasurableSet S := hoD.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hSK : S ⊆ K := inter_subset_inter subset_closure Metric.ball_subset_closedBall
  obtain ⟨V, hV, hDV, huV⟩ := hu
  have hKV : K ⊆ V := inter_subset_left.trans hDV
  have hpu := memLp_on_compact_subset hK hmS hSK (huV.continuousOn.mono hKV)
  have hpW : MemLp (gradVec u) 2 (volume.restrict S) :=
    memLp_on_compact_subset hK hmS hSK ((gradientCoordinates d m).continuous.comp_continuousOn
      ((huV.continuousOn_fderiv_of_isOpen hV (by simp)).mono hKV))
  refine ⟨⟨hpu, hpW, ?_⟩, fun hbc => ⟨?_, ?_, ?_⟩⟩
  · intro i φ hφ
    have hzero : EqOn (fun x => inner ℝ (u x) (φ x)) 0 (frontier D) := by
      intro x hx
      have hx' : x ∉ D := by simpa [frontier, hoD.interior_eq] using hx.2
      have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hx' ((hφ.2.2 rfl) h).1)
      simp [hφx]
    simpa only [fluxRow_gradient] using local_product_identity hdiv hd hD hoD
      ⟨V, hV, hDV, huV⟩ hφ.1 hφ.2.1 ((hφ.2.2 rfl).trans inter_subset_right) hzero i
  · rw [memLp_indicator_iff_restrict hoD.measurableSet, Measure.restrict_restrict hoD.measurableSet]
    exact hpu
  · rw [memLp_indicator_iff_restrict hoD.measurableSet, Measure.restrict_restrict hoD.measurableSet]
    exact hpW
  · intro i φ hφ
    have hz : EqOn (fun x => inner ℝ (u x) (φ x)) 0 (frontier D) := by
      intro x hx
      simp [htrace hbc hx]
    have h := local_product_identity hdiv hd hD hoD ⟨V, hV, hDV, huV⟩
      hφ.1 hφ.2.1 (hφ.2.2 rfl) hz i
    have ha : (fun x => inner ℝ (D.indicator u x) (derivCoord i φ x)) =
        D.indicator (fun x => inner ℝ (u x) (derivCoord i φ x)) := by
      funext x
      by_cases hx : x ∈ D <;> simp [hx]
    have hb : (fun x => inner ℝ (fluxRow (D.indicator (gradVec u)) i x) (φ x)) =
        D.indicator (fun x => inner ℝ (derivCoord i u x) (φ x)) := by
      funext x
      by_cases hx : x ∈ D
      · simp only [indicator_of_mem hx]
        rw [show fluxRow (D.indicator (gradVec u)) i x = fluxRow (gradVec u) i x by
          unfold fluxRow; rw [indicator_of_mem hx], fluxRow_gradient]
      · have hrow : fluxRow (D.indicator (gradVec u)) i x = 0 := by
          apply WithLp.ofLp_injective 2
          funext α
          simp [fluxRow, vec, hx]
        simp [hx, hrow]
    rw [ha, hb, integrable_indicator_iff hoD.measurableSet,
      integrable_indicator_iff hoD.measurableSet, integral_indicator hoD.measurableSet,
      integral_indicator hoD.measurableSet]
    simp only [IntegrableOn, Measure.restrict_restrict hoD.measurableSet]
    exact h

private theorem energyGradient_of_test {D : Set (Point d)} {bc : BoundaryCondition}
    {v : Field d m} (hv : EnergyTest bc D v) : EnergyGradient bc D (gradVec v) := by
  have hp := compact_gradient_memLp (D := D) hv.1 hv.2.1
  exact ⟨hp, subset_closure ⟨v, hv, hp, rfl⟩⟩

private theorem energyGradient_of_limit {D : Set (Point d)} {bc : BoundaryCondition}
    {W : FluxField d m} {V : ℕ → FluxField d m} (hW : MemLp W 2 (volume.restrict D))
    (hV : ∀ j, EnergyGradient bc D (V j))
    (ht : Tendsto (fun j => lpNorm (V j - W) 2 (volume.restrict D)) atTop (𝓝 0)) :
    EnergyGradient bc D W := by
  choose hVp hVc using hV
  refine ⟨hW, isClosed_closure.mem_of_tendsto
    (b := atTop) (f := fun j => (hVp j).toLp (V j)) ?_ (Eventually.of_forall hVc)⟩
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [normLp_toLp_dist] using ht

private theorem localize_smooth {K : Set (Point d)} (hK : IsCompact K)
    {u : Field d m} (hu : SmoothNear K u) :
    ∃ v : Field d m, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      ∀ x ∈ K, v =ᶠ[𝓝 x] u := by
  obtain ⟨U, hU, hKU, hs⟩ := hu
  obtain ⟨V, hV, hKV, hcV⟩ := hK.exists_isOpen_closure_subset
    (subset_interior_iff_mem_nhdsSet.mp (hU.interior_eq ▸ hKU))
  obtain ⟨W, hW, hKW, hWc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  let K' := closure (V ∩ W)
  have hK' : IsCompact K' := hWc.of_isClosed_subset isClosed_closure
    (closure_mono inter_subset_right)
  obtain ⟨c, hc, hcc, hcs, _, heq⟩ :=
    smooth_cutoff hK' hU ((closure_mono inter_subset_left).trans hcV)
  refine ⟨fun x => c x • u x, ?_, hcc.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_smul_subset_left c u), ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact hc.contDiffAt.smul (hs.contDiffAt (hU.mem_nhds hx))
    · refine (contDiff_const (c := (0 : Value m))).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hcs h)))] with y hy
      simp [hy]
  · intro x hx
    filter_upwards [(hV.inter hW).mem_nhds ⟨hKV hx, hKW hx⟩] with y hy
    have h : c y = 1 := heq (subset_closure hy)
    exact show c y • u y = u y by rw [h, one_smul]

private theorem compact_fderiv_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Point d → E} (hv : ContDiff ℝ ∞ v) (hs : HasCompactSupport v) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖fderiv ℝ v x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn (hv.continuous_fderiv (by simp)).continuousOn
  exact ⟨max M 0, le_max_right _ _, fun x => by
    by_cases hx : x ∈ tsupport v
    · exact (hM x hx).trans (le_max_left _ _)
    · simp [fderiv_of_notMem_tsupport ℝ hx]⟩

private theorem gradient_product_error {c : Point d → ℝ} {v : Field d m} {x : Point d}
    (hc : DifferentiableAt ℝ c x) (hv : DifferentiableAt ℝ v x)
    (h01 : c x ∈ Icc (0 : ℝ) 1) :
    ‖gradVec (fun y => c y • v y) x - gradVec v x‖ ≤
      ‖gradVec v x‖ + ‖gradientCoordinates d m‖ * (‖fderiv ℝ c x‖ * ‖v x‖) := by
  let L := gradientCoordinates d m
  change ‖L (fderiv ℝ (fun y => c y • v y) x) - L (fderiv ℝ v x)‖ ≤ _
  have hlin : c x • L (fderiv ℝ v x) - L (fderiv ℝ v x) =
      (c x - 1) • L (fderiv ℝ v x) := by rw [sub_smul, one_smul]
  rw [fderiv_fun_smul hc hv, map_add, map_smul, add_sub_right_comm, hlin]
  calc
    _ ≤ ‖(c x - 1) • L (fderiv ℝ v x)‖ + ‖L ((fderiv ℝ c x).smulRight (v x))‖ :=
      norm_add_le _ _
    _ ≤ _ := by
      apply add_le_add
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h01.2)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [h01.1])
      · exact (L.le_opNorm _).trans (by rw [ContinuousLinearMap.norm_smulRight_apply])

private def inverseRadius (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹

private theorem inverseRadius_pos (j : ℕ) : 0 < inverseRadius j := by
  unfold inverseRadius
  positivity

private theorem inverseRadius_le (j : ℕ) : inverseRadius j ≤ 1 := by
  unfold inverseRadius
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])

private theorem inverseRadius_tendsto : Tendsto inverseRadius atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

private theorem collar_product_test {D : Set (Point d)} (ho : IsOpen D)
    {v : Field d m} {c : Point d → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hc : SmoothNear (closure D) c) (hz : EqOn c 0 (frontier D ∪ boundaryStrip D ε))
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) :
    EnergyTest .dirichlet D (D.indicator (fun x => c x • v x)) := by
  let w : Field d m := D.indicator (fun x => c x • v x)
  have hs : tsupport w ⊆ tsupport v :=
    closure_mono fun x hx => by
      by_contra hvx
      apply hx
      have hv0 : v x = 0 := Function.notMem_support.mp hvx
      by_cases h : x ∈ D <;> simp [w, h, hv0]
  have houtside (x : Point d) (hx : x ∉ D) : w =ᶠ[𝓝 x] 0 := by
    by_cases hcl : x ∈ closure D
    · have hfront : x ∈ frontier D := ⟨hcl, by rwa [ho.interior_eq]⟩
      have hdeep : Metric.infEDist x (frontier D) < ENNReal.ofReal ε := by
        rw [Metric.infEDist_zero_of_mem hfront]
        exact ENNReal.ofReal_pos.mpr hε
      filter_upwards [Metric.continuous_infEDist.continuousAt.eventually (gt_mem_nhds hdeep)]
        with y hy
      by_cases hyD : y ∈ D
      · have hcy : c y = 0 := hz (Or.inr ⟨hyD, hy⟩)
        simp [w, hyD, hcy]
      · simp [w, hyD]
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with y hy
      exact indicator_of_notMem (fun h => hy (subset_closure h)) _
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hvc.of_isClosed_subset (isClosed_tsupport _) hs,
    fun _ => by
      intro x hx
      by_contra h
      exact (notMem_tsupport_iff_eventuallyEq.mpr (houtside x h)) hx⟩
  intro x
  by_cases hx : x ∈ D
  · obtain ⟨U, hU, hsub, hsm⟩ := hc
    have hl := (hsm.contDiffAt (hU.mem_nhds (hsub (subset_closure hx)))).smul hv.contDiffAt
    refine hl.congr_of_eventuallyEq ?_
    exact (show ∀ᶠ y in 𝓝 x, y ∈ D from ho.mem_nhds hx).mono fun y hy => indicator_of_mem hy _
  · exact contDiff_const.contDiffAt.congr_of_eventuallyEq (houtside x hx)

private theorem collar_cutoff_near_one {D : Set (Point d)} (ho : IsOpen D)
    {c : Point d → ℝ} {ε : ℝ} (hone : EqOn c 1 (D \ boundaryStrip D (2 * ε)))
    {x : Point d} (hx : x ∈ D)
    (hfar : ENNReal.ofReal (2 * ε) < Metric.infEDist x (frontier D)) :
    c =ᶠ[𝓝 x] 1 := by
  filter_upwards [ho.mem_nhds hx,
    Metric.continuous_infEDist.continuousAt.eventually (lt_mem_nhds hfar)] with y hy hd
  exact hone ⟨hy, fun h => (not_lt_of_ge hd.le) h.2⟩

private theorem norm_le_distance_mul_deriv_bound {v : Field d m} (hv : ContDiff ℝ ∞ v)
    {D : Set (Point d)} (htrace : EqOn v 0 (frontier D)) {M : ℝ}
    (hM : ∀ x, ‖fderiv ℝ v x‖ ≤ M) {x : Point d} {r : ℝ} (hr : 0 ≤ r)
    (hnear : Metric.infEDist x (frontier D) ≤ ENNReal.ofReal r) :
    ‖v x‖ ≤ M * r := by
  have hne : (frontier D).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, Metric.infEDist_empty] at hnear
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hnear)
  obtain ⟨y, hy, hxy⟩ := isClosed_frontier.exists_infDist_eq_dist hne x
  have hdist : dist x y ≤ r := by
    rw [← hxy]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hnear).trans_eq (ENNReal.toReal_ofReal hr)
  have hm := (convex_univ (𝕜 := ℝ) (E := Point d)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hv.differentiable (by simp) y) (fun y _ => hM y)
    (mem_univ y) (mem_univ x)
  have hz : v y = 0 := htrace hy
  rw [hz, sub_zero, ← dist_eq_norm] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left hdist ((norm_nonneg _).trans (hM x)))

private theorem energyGradient_compact_smooth (hcut : CollarCutoff.Stmt)
    {Ω : Domain d} {D : Set (Point d)} {n : Point d → Point d}
    (hd : 2 ≤ d) (hD : InDomainClass Ω D n) (ho : IsOpen D)
    {bc : BoundaryCondition} {v : Field d m} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    (htrace : bc = .dirichlet → EqOn v 0 (frontier D)) :
    EnergyGradient bc D (gradVec v) := by
  cases bc with
  | conormal => exact energyGradient_of_test ⟨hv, hvc, fun h => by cases h⟩
  | dirichlet =>
    obtain ⟨ρ, hρ, C, hC, hcut⟩ := hcut Ω hd
    let ε (j : ℕ) := ρ * inverseRadius j
    have hε (j : ℕ) : 0 < ε j := mul_pos hρ (inverseRadius_pos j)
    have hερ (j : ℕ) : ε j ≤ ρ := mul_le_of_le_one_right hρ.le (inverseRadius_le j)
    choose c hc hbound hz hone using fun j => hcut D n hD (ε j) (hε j) (hερ j)
    let w (j : ℕ) : Field d m := D.indicator (fun x => c j x • v x)
    have hw (j : ℕ) : EnergyTest .dirichlet D (w j) :=
      collar_product_test ho (hε j) (hc j) (hz j) hv hvc
    have hlocal (j : ℕ) {x : Point d} (hx : x ∈ D) :
        w j =ᶠ[𝓝 x] (fun y => c j y • v y) :=
      (show ∀ᶠ y in 𝓝 x, y ∈ D from ho.mem_nhds hx).mono (fun _ hy => indicator_of_mem hy _)
    obtain ⟨M, hM, hdv⟩ := compact_fderiv_bound hv hvc
    let L := gradientCoordinates d m
    let A : ℝ := ‖L‖ * M + ‖L‖ * (2 * C * M)
    let g : Point d → ℝ := (tsupport v).indicator (fun _ => A)
    have hg : MemLp g 2 (volume.restrict D) := memLp_indicator_const 2
      (isClosed_tsupport _).measurableSet A
      (Or.inr ((Measure.restrict_le_self (s := D) (μ := volume) _).trans_lt hvc.measure_lt_top).ne)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    refine energyGradient_of_limit (compact_gradient_memLp hv hvc)
      (fun j => energyGradient_of_test (hw j)) ?_
    apply tendsto_lpNorm_two_zero (g := g)
    · exact fun j => ((compact_gradient_memLp (D := D) (hw j).1 (hw j).2.1).sub
        (compact_gradient_memLp hv hvc)).aestronglyMeasurable
    · exact hg
    · intro j
      filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      by_cases hfar : ENNReal.ofReal (2 * ε j) < Metric.infEDist x (frontier D)
      · have heq : w j =ᶠ[𝓝 x] v := (hlocal j hx).trans (by
          filter_upwards [collar_cutoff_near_one ho (hone j) hx hfar] with y hy
          change c j y = 1 at hy
          simp [hy])
        change ‖L (fderiv ℝ (w j) x) - L (fderiv ℝ v x)‖ ≤ _
        rw [heq.fderiv_eq, sub_self, norm_zero]
        exact norm_nonneg _
      · by_cases hs : x ∈ tsupport v
        · obtain ⟨U, hU, hDU, hcU⟩ := hc j
          have hsx := subset_closure hx
          have hc' := (hcU.contDiffAt (hU.mem_nhds (hDU hsx))).differentiableAt (by simp)
          have hf := hbound j x hsx
          have hprod := gradient_product_error hc' (hv.differentiable (by simp) x) ⟨hf.1, hf.2.1⟩
          have hsmall := norm_le_distance_mul_deriv_bound hv (htrace rfl) hdv
            (mul_nonneg (by norm_num) (hε j).le) (le_of_not_gt hfar)
          have hmul : ‖fderiv ℝ (c j) x‖ * ‖v x‖ ≤ 2 * C * M := calc
            _ ≤ (C / ε j) * (M * (2 * ε j)) :=
              mul_le_mul hf.2.2 hsmall (norm_nonneg _) (div_nonneg hC.le (hε j).le)
            _ = _ := by field_simp [(hε j).ne']
          change ‖L (fderiv ℝ (w j) x) - L (fderiv ℝ v x)‖ ≤ ‖g x‖
          rw [(hlocal j hx).fderiv_eq, show g x = A from indicator_of_mem hs _,
            Real.norm_of_nonneg hA]
          exact hprod.trans (add_le_add ((L.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (hdv x) (norm_nonneg _)))
            (mul_le_mul_of_nonneg_left hmul (norm_nonneg (gradientCoordinates d m))))
        · have hzv := notMem_tsupport_iff_eventuallyEq.mp hs
          have hzw : w j =ᶠ[𝓝 x] 0 := (hlocal j hx).trans (by
            filter_upwards [hzv] with y hy
            change v y = 0 at hy
            simp [hy])
          change ‖L (fderiv ℝ (w j) x) - L (fderiv ℝ v x)‖ ≤ _
          rw [hzw.fderiv_eq, hzv.fderiv_eq, sub_self, norm_zero]
          exact norm_nonneg _
    · filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      have hdist : 0 < Metric.infEDist x (frontier D) :=
        Metric.infEDist_pos_iff_notMem_closure.mpr (by
          rw [isClosed_frontier.closure_eq]
          exact fun h => h.2 (ho.interior_eq.symm ▸ hx))
      have hε0 : Tendsto (fun j => 2 * ε j) atTop (𝓝 0) := by
        simpa only [ε, mul_zero] using (inverseRadius_tendsto.const_mul ρ).const_mul 2
      have hεENN := ENNReal.tendsto_ofReal hε0
      rw [ENNReal.ofReal_zero] at hεENN
      apply tendsto_const_nhds.congr'
      filter_upwards [hεENN.eventually (gt_mem_nhds hdist)] with j hj
      have heq : w j =ᶠ[𝓝 x] v := (hlocal j hx).trans (by
        filter_upwards [collar_cutoff_near_one ho (hone j) hx hj] with y hy
        change c j y = 1 at hy
        simp [hy])
      change 0 = L (fderiv ℝ (w j) x) - L (fderiv ℝ v x)
      rw [heq.fderiv_eq, sub_self]

private theorem radial_cutoffs (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ c : ℕ → Point d → ℝ,
      (∀ j, ContDiff ℝ ∞ (c j) ∧ HasCompactSupport (c j)) ∧
      (∀ j x, c j x ∈ Icc (0 : ℝ) 1 ∧ ‖fderiv ℝ (c j) x‖ ≤ C) ∧
      ∀ x, ∀ᶠ j in atTop, c j =ᶠ[𝓝 x] 1 := by
  let χ : ContDiffBump (0 : Point d) := ⟨1, 2, by norm_num, by norm_num⟩
  have hχs : ContDiff ℝ ∞ (χ : Point d → ℝ) := χ.contDiff
  obtain ⟨C, hC, hχ⟩ := compact_fderiv_bound hχs χ.hasCompactSupport
  let T (j : ℕ) : Point d →L[ℝ] Point d := inverseRadius j • ContinuousLinearMap.id ℝ _
  let c (j : ℕ) : Point d → ℝ := χ ∘ T j
  have hT (j : ℕ) (x : Point d) : T j x = inverseRadius j • x := rfl
  refine ⟨C, hC, c, fun j => ⟨χ.contDiff.comp (T j).contDiff, ?_⟩, ?_, ?_⟩
  · apply (isCompact_closedBall (0 : Point d) (2 / inverseRadius j)).of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal ?_ Metric.isClosed_closedBall)
    intro x hx
    have hχx : T j x ∈ Function.support χ := hx
    rw [χ.support_eq, Metric.mem_ball, dist_zero_right, hT, norm_smul,
      Real.norm_of_nonneg (inverseRadius_pos j).le] at hχx
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ (inverseRadius_pos j), mul_comm]
    exact hχx.le
  · intro j x
    refine ⟨⟨χ.nonneg, χ.le_one⟩, ?_⟩
    change ‖fderiv ℝ (χ ∘ T j) x‖ ≤ C
    rw [fderiv_comp x (hχs.differentiable (by simp) _) (T j).differentiableAt,
      ContinuousLinearMap.fderiv]
    have hb : ‖T j‖ ≤ 1 := calc
      _ = inverseRadius j * ‖ContinuousLinearMap.id ℝ (Point d)‖ := by
        simp only [T, norm_smul, Real.norm_of_nonneg (inverseRadius_pos j).le]
      _ ≤ inverseRadius j := mul_le_of_le_one_right (inverseRadius_pos j).le
        ContinuousLinearMap.norm_id_le
      _ ≤ 1 := inverseRadius_le j
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hb).trans (hχ _))
  · intro x
    have ht : Tendsto (fun j => T j x) atTop (𝓝 (0 : Point d)) := by
      simpa only [hT, zero_smul] using inverseRadius_tendsto.smul_const x
    filter_upwards [ht.eventually (Metric.ball_mem_nhds (0 : Point d) (by norm_num : (0 : ℝ) < 1))]
      with j hj
    filter_upwards [(T j).continuous.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hj)]
      with y hy
    exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)

private theorem localize_cutoff_product {D : Set (Point d)} {u : Field d m}
    (hu : SmoothNear (closure D) u) {c : Point d → ℝ}
    (hc : ContDiff ℝ ∞ c) (hcs : HasCompactSupport c) :
    ∃ v : Field d m, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      ∀ x ∈ closure D, v =ᶠ[𝓝 x] (fun y => c y • u y) := by
  let K := closure D ∩ tsupport c
  have hK : IsCompact K := hcs.inter_left isClosed_closure
  obtain ⟨U, hU, hsub, huU⟩ := hu
  obtain ⟨w, hw, _, heq⟩ := localize_smooth hK
    (show SmoothNear K u from ⟨U, hU, inter_subset_left.trans hsub, huU⟩)
  refine ⟨fun x => c x • w x, hc.smul hw,
    hcs.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left c w), ?_⟩
  intro x hx
  by_cases h : x ∈ tsupport c
  · exact (heq x ⟨hx, h⟩).mono fun y hy => congrArg (c y • ·) hy
  · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
    change c y = 0 at hy
    simp [hy]

/-- Smooth finite-energy fields lie in the compact-test completion by an expanding
ambient cutoff and a vanishing-width Dirichlet collar cutoff. See SLN L272–287
and L2312–2325. -/
public theorem SmoothEnergyMembership.of_inputs (hcut : CollarCutoff.Stmt) :
    SmoothEnergyMembership.Stmt := by
  intro d m Ω D n hd hD bc u hu hfin htrace
  have ho := (DomainClassBasic.proof Ω D n hd hD).1
  obtain ⟨U, hU, hsub, huU⟩ := hu
  have huD (x : Point d) (hx : x ∈ D) : DifferentiableAt ℝ u x :=
    (huU.contDiffAt (hU.mem_nhds (hsub (subset_closure hx)))).differentiableAt (by simp)
  obtain ⟨huLp, hWLp⟩ : MemLp u 2 (volume.restrict D) ∧
      MemLp (gradVec u) 2 (volume.restrict D) := by
    rcases hfin with hb | h
    · have hK : IsCompact (closure D) := Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
      exact ⟨memLp_on_compact_subset hK ho.measurableSet subset_closure
        (huU.continuousOn.mono hsub), memLp_on_compact_subset hK ho.measurableSet subset_closure
        ((gradientCoordinates d m).continuous.comp_continuousOn
          ((huU.continuousOn_fderiv_of_isOpen hU (by simp)).mono hsub))⟩
    · exact h
  obtain ⟨C, hC, c, hc, hb, hnear⟩ := radial_cutoffs d
  choose v hv hvc hloc using fun j =>
    localize_cutoff_product ⟨U, hU, hsub, huU⟩ (hc j).1 (hc j).2
  refine energyGradient_of_limit hWLp (fun j => energyGradient_compact_smooth hcut hd hD ho
    (hv j) (hvc j) (fun hm x hx => ?_)) ?_
  · change v j x = 0
    rw [show v j x = c j x • u x from (hloc j x hx.1).eq_of_nhds,
      show u x = 0 from htrace hm hx, smul_zero]
  · let L := gradientCoordinates d m
    let g := fun x => ‖gradVec u x‖ + (‖L‖ * C) * ‖u x‖
    have hg : MemLp g 2 (volume.restrict D) :=
      hWLp.norm.add (huLp.norm.const_smul (‖L‖ * C))
    apply tendsto_lpNorm_two_zero (g := g)
    · exact fun j => ((compact_gradient_memLp (hv j) (hvc j)).sub hWLp).aestronglyMeasurable
    · exact hg
    · intro j
      filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      have h := gradient_product_error ((hc j).1.differentiable (by simp) x) (huD x hx) (hb j x).1
      have hgx : 0 ≤ g x := by dsimp [g]; positivity
      change ‖L (fderiv ℝ (v j) x) - L (fderiv ℝ u x)‖ ≤ ‖g x‖
      rw [(hloc j x (subset_closure hx)).fderiv_eq, Real.norm_of_nonneg hgx]
      refine h.trans (add_le_add_right ?_ _)
      change _ ≤ (‖L‖ * C) * ‖u x‖
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hb j x).2 (norm_nonneg _))
        (norm_nonneg (gradientCoordinates d m))
    · filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hnear x] with j hj
      have heq : v j =ᶠ[𝓝 x] u := (hloc j x (subset_closure hx)).trans (by
        filter_upwards [hj] with y hy
        change c j y = 1 at hy
        simp [hy])
      change 0 = L (fderiv ℝ (v j) x) - L (fderiv ℝ u x)
      rw [heq.fderiv_eq, sub_self]

end BoundaryLayers
