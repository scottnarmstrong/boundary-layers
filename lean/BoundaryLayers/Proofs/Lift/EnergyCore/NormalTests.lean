/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

import all BoundaryLayers.Proofs.Lift.EnergyCore.Phase
import BoundaryLayers.Proofs.Cell.PeriodicParts.Main
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Distributional tests for the depth recovery in SZ16 L983–1011. -/

open MeasureTheory Set Filter
open scoped ContDiff Topology BigOperators ENNReal

noncomputable section

namespace BoundaryLayers

variable {d : ℕ}

private abbrev Cyl (d : ℕ) := Point d × ℝ

private def InteriorTest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Cyl d → E) : Prop :=
  ContDiff ℝ ∞ f ∧ (∀ t : ℝ, Periodic (fun θ => f (θ, t))) ∧
    ∃ a b : ℝ, 0 < a ∧ ∀ z : Cyl d, z.2 ∉ Icc a b → f z = 0

private theorem interiorTest_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    InteriorTest (0 : Cyl d → E) :=
  ⟨contDiff_const, fun _ _ _ => rfl, 1, 1, zero_lt_one, fun _ _ => rfl⟩

private theorem interiorTest_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Cyl d → E} (hf : InteriorTest f) (hg : InteriorTest g) :
    InteriorTest (f + g) := by
  obtain ⟨a, b, ha, hfs⟩ := hf.2.2
  obtain ⟨c, e, hc, hgs⟩ := hg.2.2
  refine ⟨hf.1.add hg.1, fun t x k => ?_, min a c, max b e, lt_min ha hc, fun z hz => ?_⟩
  · change f (x + lattice k, t) + g (x + lattice k, t) = f (x, t) + g (x, t)
    exact congrArg₂ (· + ·) (hf.2.1 t x k) (hg.2.1 t x k)
  · change f z + g z = 0
    rw [hfs z (fun h => hz ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩),
      hgs z (fun h => hz ⟨(min_le_right _ _).trans h.1, h.2.trans (le_max_right _ _)⟩),
      add_zero]

private theorem interiorTest_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Cyl d → E} (hf : InteriorTest f) (c : ℝ) : InteriorTest (c • f) := by
  obtain ⟨a, b, ha, hfs⟩ := hf.2.2
  exact ⟨hf.1.const_smul c, fun t x k => congrArg (c • ·) (hf.2.1 t x k),
    a, b, ha, fun z hz => by change c • f z = 0; rw [hfs z hz, smul_zero]⟩

private theorem interiorTest_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Cyl d → E} (hf : InteriorTest f) (v : Cyl d) :
    InteriorTest (fun z => fderiv ℝ f z v) := by
  obtain ⟨a, b, ha, hfs⟩ := hf.2.2
  refine ⟨(hf.1.fderiv_right (by simp)).clm_apply contDiff_const, fun t x k => ?_,
    a, b, ha, fun z hz => ?_⟩
  · have h : (fun z : Cyl d => f (z + (lattice k, 0))) = f := by
      funext z
      change f (z.1 + lattice k, z.2 + 0) = f z
      rw [add_zero]
      exact hf.2.1 z.2 z.1 k
    have hfd := congrArg (fun g => fderiv ℝ g (x, t) v) h
    rw [fderiv_comp_add_right] at hfd
    simpa only [Prod.mk_add_mk, add_zero] using hfd
  · have he : f =ᶠ[𝓝 z] (0 : Cyl d → E) :=
      Filter.mem_of_superset ((isClosed_Icc.preimage continuous_snd).isOpen_compl.mem_nhds hz)
        (fun y hy => hfs y hy)
    change fderiv ℝ f z v = 0
    rw [he.fderiv_eq, fderiv_zero]
    rfl

private theorem interiorTest_of_weakTest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Cyl d → E} (hf : SmoothNear (cylinder d) f)
    (hp : ∀ t ≥ 0, Periodic (fun θ => f (θ, t)))
    (hs : ∃ a b : ℝ, 0 < a ∧ ∀ θ t, t ∉ Icc a b → f (θ, t) = 0) :
    InteriorTest f := by
  obtain ⟨U, hU, hsub, hU'⟩ := hf
  obtain ⟨a, b, ha, hfs⟩ := hs
  refine ⟨contDiff_iff_contDiffAt.mpr fun z => ?_, fun t x k => ?_, a, b, ha, fun z hz => hfs z.1 z.2 hz⟩
  · by_cases hz : 0 ≤ z.2
    · exact hU'.contDiffAt (hU.mem_nhds (hsub hz))
    · have hza : z.2 ∉ Icc a b := fun hh => hz (ha.le.trans hh.1)
      have he : f =ᶠ[𝓝 z] (0 : Cyl d → E) :=
        Filter.mem_of_superset ((isClosed_Icc.preimage continuous_snd).isOpen_compl.mem_nhds hza)
          (fun y hy => hfs y.1 y.2 hy)
      exact contDiff_const.contDiffAt.congr_of_eventuallyEq he
  · by_cases ht : 0 ≤ t
    · exact hp t ht x k
    · have hta : t ∉ Icc a b := fun hh => ht (ha.le.trans hh.1)
      change f (x + lattice k, t) = f (x, t)
      rw [hfs _ _ hta, hfs _ _ hta]

private def ScalarTests (d : ℕ) : Submodule ℝ (Cyl d → ℝ) where
  carrier := {f | InteriorTest f}
  zero_mem' := interiorTest_zero
  add_mem' := interiorTest_add
  smul_mem' c _ hf := interiorTest_smul hf c

private abbrev Test (d : ℕ) := ScalarTests d

private def testDeriv (v : Cyl d) : Test d →ₗ[ℝ] Test d where
  toFun f := ⟨fun z => fderiv ℝ f.val z v, interiorTest_derivative f.property v⟩
  map_add' f g := by
    apply Subtype.ext
    funext z
    change fderiv ℝ (f.val + g.val) z v = _
    rw [fderiv_add (f.property.1.differentiable (by simp) z)
      (g.property.1.differentiable (by simp) z)]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext z
    change fderiv ℝ (c • f.val) z v = _
    rw [fderiv_const_smul (f.property.1.differentiable (by simp) z)]
    rfl

private theorem testDeriv_comm (v w : Cyl d) (f : Test d) :
    testDeriv v (testDeriv w f) = testDeriv w (testDeriv v f) := by
  apply Subtype.ext
  funext z
  have hs : ContDiffAt ℝ ∞ f.val z := f.property.1.contDiffAt
  have hs' : ContDiffAt ℝ ∞ (fderiv ℝ f.val) z := hs.fderiv_right (by simp)
  have hd := hs'.differentiableAt (by simp)
  have he (a : Cyl d) : fderiv ℝ (fun y => fderiv ℝ f.val y a) z =
      (ContinuousLinearMap.apply ℝ ℝ a).comp (fderiv ℝ (fderiv ℝ f.val) z) :=
    ((ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => fderiv ℝ f.val y w) z v =
    fderiv ℝ (fun y => fderiv ℝ f.val y v) z w
  rw [he, he]
  exact hs.isSymmSndFDerivAt (by simp) _ _

private def PhaseScalar (d : ℕ) : Subalgebra ℝ (Cyl d → ℝ) where
  carrier := {a | ContDiff ℝ ∞ a ∧ ∀ t : ℝ, Periodic (fun x => a (x, t))}
  zero_mem' := ⟨contDiff_const, fun _ _ _ => rfl⟩
  one_mem' := ⟨contDiff_const, fun _ _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨hf.1.add hg.1, fun t x k => congrArg₂ (· + ·) (hf.2 t x k) (hg.2 t x k)⟩
  mul_mem' := by
    intro f g hf hg
    exact ⟨hf.1.mul hg.1, fun t x k => congrArg₂ (· * ·) (hf.2 t x k) (hg.2 t x k)⟩
  algebraMap_mem' c := ⟨contDiff_const, fun _ _ _ => rfl⟩

private def testMul (a : PhaseScalar d) : Test d →ₗ[ℝ] Test d where
  toFun f := ⟨a.val * f.val, by
    obtain ⟨b, c, hb, hf⟩ := f.property.2.2
    refine ⟨a.property.1.mul f.property.1, fun t x k =>
      congrArg₂ (· * ·) (a.property.2 t x k) (f.property.2.1 t x k), b, c, hb, ?_⟩
    intro z hz
    change a.val z * f.val z = 0
    rw [hf z hz, mul_zero]⟩
  map_add' f g := by
    apply Subtype.ext
    funext z
    exact mul_add _ _ _
  map_smul' c f := by
    apply Subtype.ext
    funext z
    change a.val z * (c * f.val z) = c * (a.val z * f.val z)
    ring

private def scalarDeriv (v : Cyl d) (a : PhaseScalar d) : PhaseScalar d :=
  ⟨fun z => fderiv ℝ a.val z v, (a.property.1.fderiv_right (by simp)).clm_apply contDiff_const,
    fun t x k => by
      have h : (fun z : Cyl d => a.val (z + (lattice k, 0))) = a.val := by
        funext z
        change a.val (z.1 + lattice k, z.2 + 0) = a.val z
        rw [add_zero]
        exact a.property.2 z.2 z.1 k
      have he := congrArg (fun f => fderiv ℝ f (x, t) v) h
      rw [fderiv_comp_add_right] at he
      simpa only [Prod.mk_add_mk, add_zero] using he⟩

private theorem testDeriv_mul (v : Cyl d) (a : PhaseScalar d) (f : Test d) :
    testDeriv v (testMul a f) =
      testMul (scalarDeriv v a) f + testMul a (testDeriv v f) := by
  apply Subtype.ext
  funext z
  change fderiv ℝ (a.val * f.val) z v = _
  rw [fderiv_mul (a.property.1.differentiable (by simp) z)
    (f.property.1.differentiable (by simp) z)]
  change a.val z * fderiv ℝ f.val z v + f.val z * fderiv ℝ a.val z v =
    fderiv ℝ a.val z v * f.val z + a.val z * fderiv ℝ f.val z v
  ring

private abbrev CylinderDist (d : ℕ) := Test d →ₗ[ℝ] ℝ

private def distDeriv (v : Cyl d) (u : CylinderDist d) : CylinderDist d :=
  -(u.comp (testDeriv v))

private def distMul (a : PhaseScalar d) (u : CylinderDist d) : CylinderDist d :=
  u.comp (testMul a)

private theorem distDeriv_comm (v w : Cyl d) (u : CylinderDist d) :
    distDeriv v (distDeriv w u) = distDeriv w (distDeriv v u) := by
  ext f
  simp only [distDeriv, LinearMap.neg_apply, LinearMap.comp_apply, neg_neg, testDeriv_comm w v f]

private theorem distDeriv_mul (v : Cyl d) (a : PhaseScalar d) (u : CylinderDist d) :
    distDeriv v (distMul a u) = distMul (scalarDeriv v a) u + distMul a (distDeriv v u) := by
  ext f
  simp only [distDeriv, distMul, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.add_apply,
    testDeriv_mul, map_add]
  ring

private theorem distMul_mul (a b : PhaseScalar d) (u : CylinderDist d) :
    distMul (a * b) u = distMul a (distMul b u) := by
  ext f
  apply congrArg u
  apply Subtype.ext
  funext z
  change a.val z * b.val z * f.val z = b.val z * (a.val z * f.val z)
  ring

private theorem interiorTest_memLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Cyl d → E} (hf : InteriorTest f) : MemLp f 2 (cylinderMeasure d) := by
  obtain ⟨a, b, ha, hfs⟩ := hf.2.2
  let e := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  let K := e ⁻¹' (univ.pi fun _ => Icc (0 : ℝ) 1)
  let S := K ×ˢ Icc a b
  have hK : IsCompact K := e.isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_Icc)
  have hS : IsCompact S := hK.prod isCompact_Icc
  have hmeasure : cylinderMeasure d S < (∞ : ℝ≥0∞) := by
    let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
    calc
      _ ≤ cylinderMeasure d (univ ×ˢ Icc a b) := measure_mono (fun _ hz => ⟨mem_univ _, hz.2⟩)
      _ ≤ volume (Icc a b) := by
        simp only [cylinderMeasure, Measure.prod_prod, measure_univ, one_mul]
        exact Measure.restrict_le_self _
      _ < (∞ : ℝ≥0∞) := isCompact_Icc.measure_lt_top
  let : IsFiniteMeasure ((cylinderMeasure d).restrict S) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hcon : ContinuousOn f S := hf.1.continuous.continuousOn
  obtain ⟨C, hC⟩ := hS.bddAbove_image hcon.norm
  have hm : MemLp f 2 ((cylinderMeasure d).restrict S) :=
    MemLp.of_bound (hcon.aestronglyMeasurable hS.measurableSet) C
      ((ae_restrict_mem hS.measurableSet).mono fun x hx => hC (mem_image_of_mem _ hx))
  refine ((memLp_indicator_iff_restrict hS.measurableSet).mpr hm).ae_eq ?_
  filter_upwards [ae_cylinder_cell d] with z hz
  by_cases ht : z.2 ∈ Icc a b
  · have hKz : z.1 ∈ K := mem_univ_pi.mpr fun i => Ico_subset_Icc_self (hz i)
    exact indicator_of_mem (show z ∈ S from ⟨hKz, ht⟩) _
  · rw [indicator_of_notMem (fun hzS : z ∈ S => ht hzS.2), hfs z ht]

private abbrev ScalarLp (d : ℕ) := Lp ℝ 2 (cylinderMeasure d)

private def testLp (d : ℕ) : Test d →ₗ[ℝ] ScalarLp d where
  toFun f := (interiorTest_memLp f.property).toLp f.val
  map_add' _ _ := MemLp.toLp_add _ _
  map_smul' c _ := MemLp.toLp_const_smul c _

private def lpDist (u : ScalarLp d) : CylinderDist d :=
  ((innerSL ℝ u).toLinearMap).comp (testLp d)

private theorem lpDist_apply (u : ScalarLp d) (f : Test d) :
    lpDist u f = ∫ z, u z * f.val z ∂cylinderMeasure d := by
  change inner ℝ u (testLp d f) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(interiorTest_memLp f.property).coeFn_toLp] with z hz
  change inner ℝ (u z) ((interiorTest_memLp f.property).toLp f.val z) = _
  rw [hz, real_inner_comm]
  rfl

private theorem lpDist_add (u v : ScalarLp d) : lpDist (u + v) = lpDist u + lpDist v := by
  ext f
  change inner ℝ (u + v) (testLp d f) = inner ℝ u (testLp d f) + inner ℝ v (testLp d f)
  exact inner_add_left u v _

private theorem lpDist_smul (c : ℝ) (u : ScalarLp d) : lpDist (c • u) = c • lpDist u := by
  ext f
  change inner ℝ (c • u) (testLp d f) = c * inner ℝ u (testLp d f)
  exact real_inner_smul_left _ _ _

private theorem lpDist_sub (u v : ScalarLp d) : lpDist (u - v) = lpDist u - lpDist v := by
  ext f
  change inner ℝ (u - v) (testLp d f) = inner ℝ u (testLp d f) - inner ℝ v (testLp d f)
  exact inner_sub_left u v _

private theorem lpDist_zero : lpDist (0 : ScalarLp d) = 0 := by
  ext f
  change inner ℝ (0 : ScalarLp d) (testLp d f) = 0
  simp

private theorem lpDist_mul {a : PhaseScalar d} {C : ℝ}
    (ha : ∀ z, ‖a.val z‖ ≤ C) (u : ScalarLp d) :
    ∃ v : ScalarLp d, lpDist v = distMul a (lpDist u) ∧ ‖v‖ ≤ C * ‖u‖ := by
  let f := fun z => a.val z * u z
  have h : MemLp f 2 (cylinderMeasure d) :=
    (Lp.memLp u).of_le_mul (a.property.1.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
      (ae_of_all _ fun z => by
        change ‖a.val z * u z‖ ≤ C * ‖u z‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (ha z) (norm_nonneg _))
  refine ⟨h.toLp f, ?_, ?_⟩
  · ext ψ
    change lpDist (h.toLp f) ψ = lpDist u (testMul a ψ)
    rw [lpDist_apply, lpDist_apply]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp] with z hz
    rw [hz]
    change a.val z * u z * ψ.val z = u z * (a.val z * ψ.val z)
    ring
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [h.coeFn_toLp] with z hz
    rw [hz]
    change ‖a.val z * u z‖ ≤ C * ‖u z‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (ha z) (norm_nonneg _)

private theorem testDeriv_integrable (v : Cyl d) (f : Test d) :
    Integrable (testDeriv v f).val (cylinderMeasure d) := by
  have h := interiorTest_derivative f.property v
  obtain ⟨a, b, ha, hb⟩ := h.2.2
  let S : Set (Cyl d) := univ ×ˢ Icc a b
  have hμ : cylinderMeasure d S < (∞ : ℝ≥0∞) := by
    let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
    refine lt_of_le_of_lt ?_ ((isCompact_Icc (a := a) (b := b)).measure_lt_top (μ := (volume : Measure ℝ)))
    simp only [S, cylinderMeasure, Measure.prod_prod, measure_univ, one_mul]
    exact Measure.restrict_le_self _
  have hL : IntegrableOn (testDeriv v f).val S (cylinderMeasure d) :=
    (integrableOn_Lp_of_measure_ne_top ((interiorTest_memLp h).toLp _) (by norm_num) hμ.ne).congr
      ((interiorTest_memLp h).coeFn_toLp.filter_mono (ae_mono Measure.restrict_le_self))
  refine (hL.integrable_indicator (MeasurableSet.univ.prod measurableSet_Icc)).congr ?_
  exact ae_of_all _ fun z => by
    by_cases hz : z.2 ∈ Icc a b
    · exact indicator_of_mem (show z ∈ S from ⟨mem_univ _, hz⟩) _
    · rw [indicator_of_notMem (fun h : z ∈ S => hz h.2)]
      exact (hb z hz).symm

private theorem phaseSlice_hasFDeriv {f : Cyl d → ℝ} {x : Point d} {t : ℝ} (hf : DifferentiableAt ℝ f (x, t)) :
    HasFDerivAt (fun y : Point d => f (y, t))
      ((fderiv ℝ f (x, t)).comp (ContinuousLinearMap.inl ℝ (Point d) ℝ)) x := by
  have h : HasFDerivAt (fun y : Point d => (y, t)) (ContinuousLinearMap.inl ℝ (Point d) ℝ) x := by
    have h' := (ContinuousLinearMap.inl ℝ (Point d) ℝ).hasFDerivAt (x := x)
    convert h'.add_const (0, t) using 1
    funext y
    simp
  exact hf.hasFDerivAt.comp x h

private theorem testDeriv_phase_integral (i : Fin d) (f : Test d) :
    ∫ z, (testDeriv (basis i, 0) f).val z ∂cylinderMeasure d = 0 := by
  let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  have h := testDeriv_integrable (basis i, 0) f
  change Integrable _ ((torus d).prod (volume.restrict (Ioi 0))) at h
  change ∫ z, (testDeriv (basis i, 0) f).val z ∂((torus d).prod (volume.restrict (Ioi 0))) = _
  rw [integral_prod_symm _ h]
  have he (t : ℝ) : ∫ x, (testDeriv (basis i, 0) f).val (x, t) ∂torus d = 0 := by
    have hs : ContDiff ℝ ∞ (fun x : Point d => f.val (x, t)) :=
      f.property.1.comp (contDiff_id.prodMk contDiff_const)
    have hdata : TorusSmooth (fun x : Point d => f.val (x, t)) := ⟨hs, f.property.2.1 t⟩
    have ht := (TorusAverageDeriv.proof d _ hdata i).2
    unfold average at ht
    have heq (x : Point d) : derivCoord i (fun x : Point d => f.val (x, t)) x =
        (testDeriv (basis i, 0) f).val (x, t) := by
      unfold derivCoord
      rw [(phaseSlice_hasFDeriv (f.property.1.differentiable (by simp) (x, t))).fderiv]
      rfl
    simpa only [heq] using ht
  simp only [he, integral_zero]

private theorem testDeriv_depth_integral (f : Test d) :
    ∫ z, (testDeriv (0, 1) f).val z ∂cylinderMeasure d = 0 := by
  let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  have h := testDeriv_integrable (0, 1) f
  change Integrable _ ((torus d).prod (volume.restrict (Ioi 0))) at h
  change ∫ z, (testDeriv (0, 1) f).val z ∂((torus d).prod (volume.restrict (Ioi 0))) = _
  rw [integral_prod _ h]
  have he : ∀ᵐ x ∂torus d, ∫ t, (testDeriv (0, 1) f).val (x, t) ∂volume.restrict (Ioi 0) = 0 := by
    filter_upwards [h.prod_right_ae] with x hx
    obtain ⟨a, b, ha, hs⟩ := f.property.2.2
    have hv (t : ℝ) : HasDerivAt (fun t => (x, t)) (0, 1) t := by
      exact HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t)
    have hderiv (t : ℝ) : HasDerivAt (fun s => f.val (x, s))
        ((testDeriv (0, 1) f).val (x, t)) t :=
      (f.property.1.differentiable (by simp) (x, t)).hasFDerivAt.comp_hasDerivAt t (hv t)
    have hl : Tendsto (fun t => f.val (x, t)) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop b] with t ht
      exact (hs (x, t) (fun hh => ht.not_ge hh.2)).symm
    have h0 : f.val (x, 0) = 0 := hs _ (fun hh => ha.not_ge hh.1)
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hderiv t) hx hl, h0, sub_zero]
  rw [integral_congr_ae he, integral_zero]

variable {m : ℕ}

private def coordLp (p : Fin d × Fin m) : LiftLp d m →L[ℝ] ScalarLp d :=
  (PiLp.proj 2 (fun _ : Fin d × Fin m => ℝ) p).compLpL 2 (cylinderMeasure d)

private theorem coordLp_ae (p : Fin d × Fin m) (W : LiftLp d m) :
    ⇑(coordLp p W) =ᵐ[cylinderMeasure d] fun z => W z p :=
  ContinuousLinearMap.coeFn_compLpL _ _

private theorem coordLp_norm (p : Fin d × Fin m) (W : LiftLp d m) :
    ‖coordLp p W‖ ≤ ‖W‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [coordLp_ae p W] with z hz
  rw [hz]
  exact PiLp.norm_apply_le _ _

private def fluxDist (W : LiftLp d m) (p : Fin d × Fin m) : CylinderDist d :=
  lpDist (coordLp p W)

private theorem fluxDist_apply (W : LiftLp d m) (p : Fin d × Fin m) (f : Test d) :
    fluxDist W p f = ∫ z, W z p * f.val z ∂cylinderMeasure d := by
  rw [fluxDist, lpDist_apply]
  exact integral_congr_ae ((coordLp_ae p W).mono fun z hz => congrArg (· * f.val z) hz)

private theorem fluxDist_add (U V : LiftLp d m) :
    fluxDist (U + V) = fluxDist U + fluxDist V := by
  funext p
  simp only [fluxDist, map_add, lpDist_add, Pi.add_apply]

private theorem fluxDist_sub (U V : LiftLp d m) :
    fluxDist (U - V) = fluxDist U - fluxDist V := by
  funext p
  simp only [fluxDist, map_sub, lpDist_sub, Pi.sub_apply]

private theorem fluxDist_smul (c : ℝ) (U : LiftLp d m) :
    fluxDist (c • U) = c • fluxDist U := by
  funext p
  simp only [fluxDist, map_smul, lpDist_smul, Pi.smul_apply]

private theorem fluxDist_zero : fluxDist (0 : LiftLp d m) = 0 := by
  funext p
  simp only [fluxDist, map_zero, lpDist_zero, Pi.zero_apply]

private def scalarTest_coord (f : Test d) (p : Fin d × Fin m) : Cyl d → FluxVec d m :=
  fun z => EuclideanSpace.single p (f.val z)

private theorem scalarTest_coord_test (f : Test d) (p : Fin d × Fin m) :
    InteriorTest (scalarTest_coord f p) := by
  let b := EuclideanSpace.single p (1 : ℝ)
  have he : scalarTest_coord f p = fun z => f.val z • b := by
    funext z
    apply PiLp.ext
    intro j
    by_cases hj : j = p <;> simp [scalarTest_coord, b, hj, EuclideanSpace.single]
  rw [he]
  obtain ⟨a, c, ha, hs⟩ := f.property.2.2
  exact ⟨f.property.1.smul contDiff_const, fun t x k =>
    congrArg (· • b) (f.property.2.1 t x k), a, c, ha, fun z hz => by change f.val z • b = 0; rw [hs z hz, zero_smul]⟩

private theorem scalarTest_coord_deriv (f : Test d) (p : Fin d × Fin m) (v : Cyl d) (z : Cyl d) :
    fderiv ℝ (scalarTest_coord f p) z v = scalarTest_coord (testDeriv v f) p z := by
  let L : ℝ →L[ℝ] FluxVec d m := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single p 1)
  have he (c : ℝ) : L c = EuclideanSpace.single p c := by
    apply PiLp.ext
    intro j
    by_cases hj : j = p <;> simp [L, hj, EuclideanSpace.single]
  have hl : scalarTest_coord f p = L ∘ f.val := by funext z; exact (he _).symm
  rw [hl, (L.hasFDerivAt.comp z (f.property.1.differentiable (by simp) z).hasFDerivAt).fderiv]
  exact he _

private theorem weakStep_fluxDist (i : Option (Fin d)) {W V : LiftLp d m}
    (h : LiftWeakStep i W V) (p : Fin d × Fin m) :
    distDeriv (liftAxis i) (fluxDist W p) = fluxDist V p := by
  ext f
  let ψ := scalarTest_coord f p
  have hψ := scalarTest_coord_test f p
  obtain ⟨a, b, ha, hs⟩ := hψ.2.2
  have hstep := h ψ ⟨univ, isOpen_univ, subset_univ _, hψ.1.contDiffOn⟩
    (fun t _ => hψ.2.1 t) ⟨a, b, ha, fun x t ht => hs (x, t) ht⟩
  change -(fluxDist W p (testDeriv (liftAxis i) f)) = fluxDist V p f
  rw [fluxDist_apply, fluxDist_apply]
  have hleft (z : Cyl d) : inner ℝ (W z) (fderiv ℝ ψ z (liftAxis i)) =
      W z p * (testDeriv (liftAxis i) f).val z := by
    rw [scalarTest_coord_deriv]
    change inner ℝ (W z) (EuclideanSpace.single p _) = _
    rw [EuclideanSpace.inner_single_right]
    simp [mul_comm]
  have hright (z : Cyl d) : inner ℝ (V z) (ψ z) = V z p * f.val z := by
    change inner ℝ (V z) (EuclideanSpace.single p _) = _
    rw [EuclideanSpace.inner_single_right]
    simp [mul_comm]
  have he := hstep.2.2
  simp only [hleft, hright] at he
  linarith

private theorem assembleFlux (U : Fin d × Fin m → ScalarLp d) :
    ∃ V : LiftLp d m, (∀ p, coordLp p V = U p) ∧ ‖V‖ ≤ ∑ p, ‖U p‖ := by
  let L (p : Fin d × Fin m) : ℝ →L[ℝ] FluxVec d m :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single p 1)
  let T (p : Fin d × Fin m) : ScalarLp d →L[ℝ] LiftLp d m :=
    (L p).compLpL 2 (cylinderMeasure d)
  have hT (p : Fin d × Fin m) : ⇑(T p (U p)) =ᵐ[cylinderMeasure d]
      fun z => EuclideanSpace.single p (U p z) := by
    refine (ContinuousLinearMap.coeFn_compLpL (L p) (U p)).mono fun z hz => ?_
    rw [hz]
    apply PiLp.ext
    intro j
    by_cases hj : j = p <;> simp [L, hj, EuclideanSpace.single]
  let V := ∑ p, T p (U p)
  have hV : ⇑V =ᵐ[cylinderMeasure d] fun z => ∑ p, EuclideanSpace.single p (U p z) := by
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    filter_upwards [ae_all_iff.mpr hT] with z hz
    simp only [hz]
  refine ⟨V, fun p => ?_, ?_⟩
  · apply Lp.ext
    filter_upwards [coordLp_ae p V, hV] with z hz hv
    rw [hz, hv]
    have he := map_sum (PiLp.proj 2 (fun _ : Fin d × Fin m => ℝ) p : FluxVec d m →L[ℝ] ℝ)
      (fun j => EuclideanSpace.single j (U j z)) Finset.univ
    change (∑ j, EuclideanSpace.single j (U j z)) p = _
    change (∑ j, EuclideanSpace.single j (U j z)) p = ∑ j, EuclideanSpace.single j (U j z) p at he
    rw [he]
    simp [EuclideanSpace.single]
  · refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro p _
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hT p] with z hz
    rw [hz]
    simp [EuclideanSpace.single, PiLp.norm_single]

private theorem weakStep_of_fluxDist (i : Option (Fin d)) {W V : LiftLp d m}
    (h : ∀ p, distDeriv (liftAxis i) (fluxDist W p) = fluxDist V p) :
    LiftWeakStep i W V := by
  intro ψ hs hp hz
  have hψ := interiorTest_of_weakTest hs hp hz
  have hD := interiorTest_derivative hψ (liftAxis i)
  let E := Fin d × Fin m
  let P (p : E) : FluxVec d m →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) p
  let f (p : E) : Test d := ⟨P p ∘ ψ, by
    obtain ⟨a, b, ha, hsupport⟩ := hψ.2.2
    exact ⟨(P p).contDiff.comp hψ.1, fun t x k => congrArg (P p) (hψ.2.1 t x k),
      a, b, ha, fun z hz => by simp [Function.comp_apply, hsupport z hz]⟩⟩
  have hd (p : E) (z : Cyl d) : (testDeriv (liftAxis i) (f p)).val z =
      fderiv ℝ ψ z (liftAxis i) p := by
    change fderiv ℝ (P p ∘ ψ) z (liftAxis i) = _
    rw [((P p).hasFDerivAt.comp z (hψ.1.differentiable (by simp) z).hasFDerivAt).fderiv]
    rfl
  have hW := interiorTest_memLp hD
  have hV := interiorTest_memLp hψ
  have hiW := (L2.integrable_inner (𝕜 := ℝ) W (hW.toLp _)).congr
    (hW.coeFn_toLp.mono fun z hh => congrArg (inner ℝ (W z)) hh)
  have hiV := (L2.integrable_inner (𝕜 := ℝ) V (hV.toLp _)).congr
    (hV.coeFn_toLp.mono fun z hh => congrArg (inner ℝ (V z)) hh)
  refine ⟨hiW, hiV, ?_⟩
  have hpair (U : LiftLp d m) (g : Test d) (p : E) :
      Integrable (fun z => U z p * g.val z) (cylinderMeasure d) := by
    have hL := L2.integrable_inner (𝕜 := ℝ) (coordLp p U) (testLp d g)
    apply hL.congr
    filter_upwards [coordLp_ae p U, (interiorTest_memLp g.property).coeFn_toLp] with z hu hg
    change inner ℝ (coordLp p U z) ((interiorTest_memLp g.property).toLp g.val z) = _
    rw [hu, hg, real_inner_comm]
    rfl
  have hleft (z : Cyl d) : inner ℝ (W z) (fderiv ℝ ψ z (liftAxis i)) =
      ∑ p : E, W z p * (testDeriv (liftAxis i) (f p)).val z := by
    simp only [hd, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  have hright (z : Cyl d) : inner ℝ (V z) (ψ z) = ∑ p : E, V z p * (f p).val z := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  simp_rw [hleft, hright]
  rw [integral_finsetSum _ (fun p _ => hpair W (testDeriv (liftAxis i) (f p)) p),
    integral_finsetSum _ (fun p _ => hpair V (f p) p), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p _
  have he := congrArg (fun u : CylinderDist d => u (f p)) (h p)
  change -(fluxDist W p (testDeriv (liftAxis i) (f p))) = fluxDist V p (f p) at he
  rw [fluxDist_apply, fluxDist_apply] at he
  linarith

private def distDerivL (v : Cyl d) : CylinderDist d →ₗ[ℝ] CylinderDist d where
  toFun := distDeriv v
  map_add' u w := by
    ext f
    simp only [distDeriv, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.add_apply, neg_add]
  map_smul' c u := by
    ext f
    simp only [distDeriv, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      smul_eq_mul, RingHom.id_apply, mul_neg]

private theorem distDeriv_add_dir (v w : Cyl d) (u : CylinderDist d) :
    distDeriv (v + w) u = distDeriv v u + distDeriv w u := by
  ext f
  have he : testDeriv (v + w) f = testDeriv v f + testDeriv w f := by
    apply Subtype.ext
    funext z
    exact map_add (fderiv ℝ f.val z) v w
  simp only [distDeriv, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.add_apply,
    he, map_add, neg_add]

private theorem distDeriv_smul_dir (c : ℝ) (v : Cyl d) (u : CylinderDist d) :
    distDeriv (c • v) u = c • distDeriv v u := by
  ext f
  have he : testDeriv (c • v) f = c • testDeriv v f := by
    apply Subtype.ext
    funext z
    exact map_smul (fderiv ℝ f.val z) c v
  simp only [distDeriv, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    he, map_smul, smul_eq_mul, mul_neg]

private def distDirection (u : CylinderDist d) : Cyl d →ₗ[ℝ] CylinderDist d where
  toFun v := distDeriv v u
  map_add' v w := distDeriv_add_dir v w u
  map_smul' c v := distDeriv_smul_dir c v u

private theorem testDeriv_integral_zero (v : Cyl d) (f : Test d) :
    ∫ z, (testDeriv v f).val z ∂cylinderMeasure d = 0 := by
  have hsum : ∑ i, v.1 i • basis i = v.1 := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v.1
  have hs : v = (∑ i : Fin d, v.1 i • ((basis i), (0 : ℝ))) + v.2 • ((0 : Point d), (1 : ℝ)) := by
    apply Prod.ext
    · change v.1 = (ContinuousLinearMap.fst ℝ (Point d) ℝ)
        ((∑ i : Fin d, v.1 i • (basis i, (0 : ℝ))) + v.2 • ((0 : Point d), (1 : ℝ)))
      rw [map_add, map_sum, map_smul]
      simpa using hsum.symm
    · change v.2 = (ContinuousLinearMap.snd ℝ (Point d) ℝ)
        ((∑ i : Fin d, v.1 i • (basis i, (0 : ℝ))) + v.2 • ((0 : Point d), (1 : ℝ)))
      rw [map_add, map_sum, map_smul]
      simp
  have he (z : Cyl d) : (testDeriv v f).val z =
      (∑ i : Fin d, v.1 i * (testDeriv (basis i, 0) f).val z) +
        v.2 * (testDeriv (0, 1) f).val z := by
    change fderiv ℝ f.val z v = _
    conv_lhs => rw [hs]
    simp only [map_add, map_sum, map_smul, smul_eq_mul]
    rfl
  simp_rw [he]
  rw [integral_add (integrable_finsetSum _ fun i _ =>
      (testDeriv_integrable (basis i, 0) f).const_mul _) ((testDeriv_integrable (0, 1) f).const_mul _),
    integral_finsetSum _ (fun i _ => (testDeriv_integrable (basis i, 0) f).const_mul _)]
  simp_rw [integral_const_mul, testDeriv_phase_integral, testDeriv_depth_integral, mul_zero]
  simp

private theorem scalar_test_multiply {a : Cyl d → ℝ} (ha : SmoothNear (cylinder d) a)
    (hp : ∀ t ≥ 0, Periodic (fun x => a (x,t))) (f : Test d) :
    InteriorTest (fun z => a z * f.val z) := by
  obtain ⟨U, hU, hsub, ha'⟩ := ha
  obtain ⟨b, c, hb, hs⟩ := f.property.2.2
  apply interiorTest_of_weakTest ⟨U, hU, hsub, ha'.mul f.property.1.contDiffOn⟩
    (fun t ht x k => congrArg₂ (· * ·) (hp t ht x k) (f.property.2.1 t x k))
  exact ⟨b, c, hb, fun x t ht => by change a (x,t) * f.val (x,t) = 0; rw [hs _ ht, mul_zero]⟩

private theorem smoothScalar_ibp {a : Cyl d → ℝ} (ha : SmoothNear (cylinder d) a)
    (hp : ∀ t ≥ 0, Periodic (fun x => a (x,t))) (v : Cyl d) (f : Test d) :
    (∫ z, fderiv ℝ a z v * f.val z ∂cylinderMeasure d) =
      -(∫ z, a z * (testDeriv v f).val z ∂cylinderMeasure d) := by
  obtain ⟨U, hU, hc, ha'⟩ := ha
  let F : Test d := ⟨fun z => a z * f.val z,
    scalar_test_multiply ⟨U, hU, hc, ha'⟩ hp f⟩
  have haD : ContDiffOn ℝ ∞ (fderiv ℝ a) U := ha'.fderiv_of_isOpen hU (by simp)
  have hperD : ∀ t ≥ 0, Periodic (fun x => fderiv ℝ a (x,t) v) := by
    intro t ht x k
    have he : EqOn (fun z : Cyl d => a (z + (lattice k, 0))) a (cylinder d) := by
      intro z hz
      change a (z.1 + lattice k, z.2 + 0) = a z
      rw [add_zero]
      exact hp z.2 hz z.1 k
    have huniq : UniqueDiffOn ℝ (cylinder d) := by
      rw [show cylinder d = (univ : Set (Point d)) ×ˢ Ici 0 by ext z; simp [cylinder]]
      exact uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
    have h1 : DifferentiableAt ℝ (fun z : Cyl d => a (z + (lattice k, 0))) (x,t) := by
      have h2 := (ha'.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hc
        (show (x,t) + (lattice k,0) ∈ cylinder d from by simpa [cylinder] using ht)))
      exact h2.comp (x,t) (differentiableAt_id.add_const _)
    have h2 := (ha'.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hc (show (x,t) ∈ cylinder d from ht)))
    have hfd := fderivWithin_congr (𝕜 := ℝ) he (he (show (x,t) ∈ cylinder d from ht))
    rw [h1.fderivWithin (huniq _ ht), h2.fderivWithin (huniq _ ht), fderiv_comp_add_right] at hfd
    exact congrArg (fun L : Cyl d →L[ℝ] ℝ => L v) (by simpa only [Prod.mk_add_mk, add_zero] using hfd)
  have hA := scalar_test_multiply ⟨U, hU, hc, haD.clm_apply contDiffOn_const⟩ hperD f
  have hB := scalar_test_multiply ⟨U, hU, hc, ha'⟩ hp (testDeriv v f)
  have hi {g : Cyl d → ℝ} (hg : InteriorTest g) : Integrable g (cylinderMeasure d) := by
    obtain ⟨b, c, hb, hs⟩ := hg.2.2
    let S : Set (Cyl d) := univ ×ˢ Icc b c
    have hμ : cylinderMeasure d S < (∞ : ℝ≥0∞) := by
      let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
      refine lt_of_le_of_lt ?_ ((isCompact_Icc (a := b) (b := c)).measure_lt_top (μ := (volume : Measure ℝ)))
      simp only [S, cylinderMeasure, Measure.prod_prod, measure_univ, one_mul]
      exact Measure.restrict_le_self _
    have hm := interiorTest_memLp hg
    have hi : IntegrableOn g S (cylinderMeasure d) :=
      (integrableOn_Lp_of_measure_ne_top (hm.toLp g) (by norm_num) hμ.ne).congr
        (hm.coeFn_toLp.filter_mono (ae_mono Measure.restrict_le_self))
    refine (hi.integrable_indicator (MeasurableSet.univ.prod measurableSet_Icc)).congr ?_
    exact ae_of_all _ fun z => by
      by_cases hz : z.2 ∈ Icc b c
      · exact indicator_of_mem (show z ∈ S from ⟨mem_univ _, hz⟩) _
      · rw [indicator_of_notMem (fun h : z ∈ S => hz h.2)]
        exact (hs z hz).symm
  have hEq : (testDeriv v F).val =ᵐ[cylinderMeasure d]
      fun z => fderiv ℝ a z v * f.val z + a z * (testDeriv v f).val z := by
    filter_upwards [ae_depthInterior d] with z hz
    have had := (ha'.differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds (hc (show 0 ≤ z.2 from (show 0 < z.2 from hz).le)))
    change fderiv ℝ (fun z => a z * f.val z) z v = _
    rw [fderiv_fun_mul had (f.property.1.differentiable (by simp) z)]
    change a z * fderiv ℝ f.val z v + f.val z * fderiv ℝ a z v =
      fderiv ℝ a z v * f.val z + a z * fderiv ℝ f.val z v
    ring
  have h := testDeriv_integral_zero v F
  rw [integral_congr_ae hEq, integral_add (hi hA) (hi hB)] at h
  linarith

private theorem testMul_add (a b : PhaseScalar d) (f : Test d) :
    testMul (a + b) f = testMul a f + testMul b f := by
  apply Subtype.ext
  funext z
  exact add_mul _ _ _

private theorem testMul_one (f : Test d) : testMul (1 : PhaseScalar d) f = f := by
  apply Subtype.ext
  funext z
  exact one_mul _

private theorem testMul_zero (f : Test d) : testMul (0 : PhaseScalar d) f = 0 := by
  apply Subtype.ext
  funext z
  exact zero_mul _

private instance : Module (PhaseScalar d) (CylinderDist d) where
  smul := distMul
  one_smul u := by
    ext f
    change u (testMul 1 f) = u f
    rw [testMul_one]
  mul_smul a b u := distMul_mul a b u
  smul_zero a := by ext f; rfl
  smul_add a u v := by ext f; rfl
  add_smul a b u := by
    ext f
    change u (testMul (a + b) f) = u (testMul a f) + u (testMul b f)
    rw [testMul_add, map_add]
  zero_smul u := by
    ext f
    change u (testMul 0 f) = 0
    rw [testMul_zero, map_zero]

private theorem scalar_smul_eq (c : ℝ) (u : CylinderDist d) :
    (algebraMap ℝ (PhaseScalar d) c) • u = c • u := by
  ext f
  change u (testMul (algebraMap ℝ (PhaseScalar d) c) f) = c * u f
  have he : testMul (algebraMap ℝ (PhaseScalar d) c) f = c • f := by
    apply Subtype.ext
    rfl
  rw [he, map_smul]
  rfl

private def Rep (u : CylinderDist d) (B : ℝ) : Prop :=
  ∃ v : ScalarLp d, lpDist v = u ∧ ‖v‖ ≤ B

private theorem rep_add {u v : CylinderDist d} {B C : ℝ} (hu : Rep u B) (hv : Rep v C) :
    Rep (u + v) (B + C) := by
  obtain ⟨f, hf, hb⟩ := hu
  obtain ⟨g, hg, hc⟩ := hv
  exact ⟨f + g, (lpDist_add _ _).trans (congrArg₂ (· + ·) hf hg),
    (norm_add_le _ _).trans (add_le_add hb hc)⟩

private theorem rep_sub {u v : CylinderDist d} {B C : ℝ} (hu : Rep u B) (hv : Rep v C) :
    Rep (u - v) (B + C) := by
  obtain ⟨f, hf, hb⟩ := hu
  obtain ⟨g, hg, hc⟩ := hv
  exact ⟨f - g, (lpDist_sub _ _).trans (congrArg₂ (· - ·) hf hg),
    (norm_sub_le _ _).trans (add_le_add hb hc)⟩

private theorem rep_smul {u : CylinderDist d} {B : ℝ} (hu : Rep u B) (c : ℝ) :
    Rep (c • u) (‖c‖ * B) := by
  obtain ⟨v, hv, hb⟩ := hu
  exact ⟨c • v, (lpDist_smul _ _).trans (congrArg (c • ·) hv),
    (norm_smul c v).trans_le (mul_le_mul_of_nonneg_left hb (norm_nonneg _))⟩

private theorem rep_mul {u : CylinderDist d} {B C : ℝ} (hu : Rep u B) (hC : 0 ≤ C)
    (a : PhaseScalar d) (ha : ∀ z, ‖a.val z‖ ≤ C) :
    Rep (a • u) (C * B) := by
  obtain ⟨v, hv, hb⟩ := hu
  obtain ⟨w, hw, hc⟩ := lpDist_mul ha v
  exact ⟨w, hw.trans (congrArg (distMul a) hv), hc.trans (mul_le_mul_of_nonneg_left hb hC)⟩

private theorem rep_mono {u : CylinderDist d} {B C : ℝ} (hu : Rep u B) (h : B ≤ C) : Rep u C :=
  ⟨hu.choose, hu.choose_spec.1, hu.choose_spec.2.trans h⟩

private theorem rep_sum {ι : Type*} (s : Finset ι) (u : ι → CylinderDist d) (B : ι → ℝ)
    (h : ∀ i ∈ s, Rep (u i) (B i)) : Rep (∑ i ∈ s, u i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (show Rep (0 : CylinderDist d) 0 from ⟨0, lpDist_zero, norm_zero.le⟩)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact rep_add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end BoundaryLayers
