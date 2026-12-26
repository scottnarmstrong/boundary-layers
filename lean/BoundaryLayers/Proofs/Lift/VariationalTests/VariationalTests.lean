/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lift.Recover
public import BoundaryLayers.Statements.Lift.Energy
import BoundaryLayers.Proofs.Cell.PeriodicParts.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.Fourier.Main
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Tests for the lifted gradient of SZ17 L565–594. The bottom face in the
matched-flux formula uses the outward sign of SZ16 L851, correcting L877.
The gradient class in the uniqueness argument is the finite-energy class
of AKMP L819–824 and SZ16 L1057–1061. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology
noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}
private abbrev CArg (d : ℕ) := Point d × ℝ
private instance : SFinite (torus d) := by unfold torus; infer_instance
private theorem depth_ae : ∀ᵐ z : CArg d ∂cylinderMeasure d, 0 < z.2 := by
  rw [cylinderMeasure, Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)]
  exact ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioi
private theorem smoothAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : CArg d → E} (hv : SmoothNear (cylinder d) v) {z : CArg d} (hz : 0 ≤ z.2) :
    ContDiffAt ℝ ∞ v z := by
  obtain ⟨U, hU, hsub, hv⟩ := hv
  exact hv.contDiffAt (hU.mem_nhds (hsub hz))
private theorem smoothDirection {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : CArg d → E} (hv : SmoothNear (cylinder d) v) (a : CArg d) :
    SmoothNear (cylinder d) (fun z => fderiv ℝ v z a) := by
  obtain ⟨U, hU, hsub, hv⟩ := hv
  exact ⟨U, hU, hsub, (hv.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const⟩
private theorem smooth_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : CArg d → E} (hu : SmoothNear (cylinder d) u) (hv : SmoothNear (cylinder d) v) :
    SmoothNear (cylinder d) (u - v) := by
  obtain ⟨U, hU, huSub, hu⟩ := hu
  obtain ⟨V, hV, hvSub, hv⟩ := hv
  exact ⟨U ∩ V, hU.inter hV, subset_inter huSub hvSub,
    (hu.mono inter_subset_left).sub (hv.mono inter_subset_right)⟩
private theorem proj_basis_sum (n : Point d) (hn : ‖n‖ = 1) :
    (∑ i, n i • (project n (basis i), -n i)) = ((0, -1) : CArg d) := by
  have hn' : ∑ i, n i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hn, one_pow]
  classical
  apply Prod.ext
  · simp only [Prod.fst_sum, Prod.smul_fst, project, basis, EuclideanSpace.inner_single_right,
      conj_trivial, one_mul, smul_sub, Finset.sum_sub_distrib, smul_smul, ← pow_two]
    rw [sub_eq_zero, ← Finset.sum_smul, hn', one_smul]
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
      using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr n
  · simp [Prod.snd_sum, ← pow_two, hn']
private theorem vertical_fderiv (n : Point d) (hn : ‖n‖ = 1) (v : LiftFunction d m) (z : CArg d) :
    fderiv ℝ v z (0, 1) = -(∑ i, n i • liftDeriv n i v z) := by
  have h := congrArg (fderiv ℝ v z) (proj_basis_sum n hn)
  simp only [map_sum, map_smul] at h
  change (∑ i, n i • liftDeriv n i v z) = _ at h
  rw [show ((0, -1) : CArg d) = -((0, 1) : CArg d) by simp, map_neg] at h
  simpa only [neg_neg] using congrArg Neg.neg h.symm
private theorem periodicDirection {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : CArg d → E} (hv : SmoothNear (cylinder d) v) (hp : ∀ t ≥ 0, Periodic (fun θ => v (θ, t))) (a : CArg d) :
    ∀ t ≥ 0, Periodic (fun θ => fderiv ℝ v (θ, t) a) := by
  intro t ht θ k
  let e : CArg d := (lattice k, 0)
  let z : CArg d := (θ, t)
  have hz' : 0 ≤ (z + e).2 := by simpa [z, e] using ht
  have he : EqOn (fun y => v (y + e)) v (cylinder d) := by
    rintro ⟨x,s⟩ hs
    simpa [e] using hp s hs x k
  have hu : UniqueDiffWithinAt ℝ (cylinder d) z := by
    have hc : cylinder d = (univ : Set (Point d)) ×ˢ Ici 0 := by ext x; simp [cylinder]
    rw [hc]
    exact (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici (0 : ℝ))) z ⟨mem_univ _, ht⟩
  have h₂ := (smoothAt hv (z := z) ht).differentiableAt (by simp)
  have h₃ : DifferentiableAt ℝ (fun y => v (y + e)) z :=
    ((smoothAt hv hz').differentiableAt (by simp)).comp z (differentiableAt_id.add_const _)
  have h := fderivWithin_congr' (𝕜 := ℝ) he (show z ∈ cylinder d from ht)
  rw [h₃.fderivWithin hu, h₂.fderivWithin hu, fderiv_comp_add_right] at h
  simpa [z, e] using congrArg (fun L : CArg d →L[ℝ] E => L a) h
private theorem slice_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : CArg d → E} (hv : SmoothNear (cylinder d) v)
    (hp : ∀ t ≥ 0, Periodic (fun θ => v (θ, t))) {t : ℝ} (ht : 0 ≤ t) :
    TorusSmooth (fun θ => v (θ,t)) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun θ => ?_, hp t ht⟩
  exact (smoothAt hv ht).comp θ (contDiffAt_id.prodMk contDiffAt_const)
private theorem time_hasDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : CArg d → E} (hv : SmoothNear (cylinder d) v) (θ : Point d) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => v (θ, s)) (fderiv ℝ v (θ, t) (0, 1)) t := by
  have h : HasDerivAt (fun s : ℝ => (θ, s)) (0, 1) t :=
    (hasDerivAt_const t θ).prodMk (hasDerivAt_id t)
  exact ((smoothAt hv ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t h
private theorem stack_memLp {F : Fin d → LiftFunction d m} (hF : ∀ i, MemLp (F i) 2 (cylinderMeasure d)) :
    MemLp (liftStack F) 2 (cylinderMeasure d) := by
  exact MemLp.of_eval_piLp fun ⟨i, α⟩ => (hF i).eval_piLp α
private theorem gradient_data {n : Point d} {v : LiftFunction d m} (hv : LiftClass n v) :
    LiftFluxData (fun i => liftDeriv n i v) :=
  fun i => ⟨smoothDirection hv.1 _, periodicDirection hv.1 hv.2.1 _, hv.2.2 i⟩
private theorem cell_measurable : MeasurableSet (cell d) := by
  rw [show cell d = ⋂ i : Fin d, {x : Point d | x i ∈ Ico (0 : ℝ) 1} by
    ext x; simp [cell]]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage
    (PiLp.continuous_apply 2 _ i).measurable
private theorem cylinder_measurable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : CArg d → E} (hf : SmoothNear (cylinder d) f) :
    AEStronglyMeasurable f (cylinderMeasure d) := by
  rw [cylinderMeasure, torus, Measure.prod_restrict]
  have hc : ContinuousOn f (cell d ×ˢ Ioi (0 : ℝ)) :=
    fun z hz => (smoothAt hf (z := z) hz.2.le).continuousAt.continuousWithinAt
  exact hc.aestronglyMeasurable (cell_measurable.prod measurableSet_Ioi)
private theorem liftDeriv_sub {u v : LiftFunction d m} (hu : SmoothNear (cylinder d) u)
    (hv : SmoothNear (cylinder d) v) (n : Point d) (i : Fin d) {z : CArg d} (hz : 0 ≤ z.2) :
    liftDeriv n i (u - v) z = (liftDeriv n i u - liftDeriv n i v) z := by
  rw [liftDeriv, fderiv_sub ((smoothAt hu hz).differentiableAt (by simp))
    ((smoothAt hv hz).differentiableAt (by simp))]
  rfl
private theorem class_sub {n : Point d} {u v : LiftFunction d m}
    (hu : LiftClass n u) (hv : LiftClass n v) : LiftClass n (u - v) := by
  refine ⟨smooth_sub hu.1 hv.1, fun t ht θ z => ?_, fun i r => ?_⟩
  · change u (θ + lattice z, t) - v (θ + lattice z, t) = _
    exact congrArg₂ Sub.sub (hu.2.1 t ht θ z) (hv.2.1 t ht θ z)
  · refine MemLp.ae_eq ?_ ((hu.2.2 i r).sub (hv.2.2 i r))
    filter_upwards [depth_ae (d := d)] with z hz
    have he : liftDeriv n i (u - v) =ᶠ[𝓝 z] (liftDeriv n i u - liftDeriv n i v) := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hz] with y hy
      exact liftDeriv_sub hu.1 hv.1 n i hy.le
    rw [he.iteratedFDeriv ℝ r |>.eq_of_nhds]
    exact (fun_iteratedFDeriv_sub_apply ((smoothAt (smoothDirection hu.1 _) hz.le).of_le (by simp))
      ((smoothAt (smoothDirection hv.1 _) hz.le).of_le (by simp))).symm
private theorem phase_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : CArg d → E} (hv : SmoothNear (cylinder d) v) (θ a : Point d) {t : ℝ} (ht : 0 ≤ t) :
    fderiv ℝ (fun x => v (x, t)) θ a = fderiv ℝ v (θ,t) (a, 0) := by
  let L := (ContinuousLinearMap.id ℝ (Point d)).prod
    (0 : Point d →L[ℝ] ℝ)
  have hL : HasFDerivAt (fun x : Point d => (x, t)) L θ :=
    (hasFDerivAt_id θ).prodMk (hasFDerivAt_const t θ)
  exact congrArg (fun D : Point d →L[ℝ] E => D a)
    (((smoothAt hv (z := (θ,t)) ht).differentiableAt (by simp)).hasFDerivAt.comp θ hL).fderiv
private theorem slice_eq_of_zero_gradient {n : Point d} (hn : ‖n‖ = 1)
    {v : LiftFunction d m} (hv : SmoothNear (cylinder d) v) (h : ∀ i θ t, 0 ≤ t → liftDeriv n i v (θ,t) = 0)
    (θ : Point d) {t : ℝ} (ht : 0 ≤ t) : v (θ,t) = v (θ,0) := by
  have hderiv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      HasDerivAt (fun r => v (θ,r)) 0 s := by
    have hd := time_hasDeriv hv θ (t := s) hs.1
    rwa [vertical_fderiv n hn, Finset.sum_eq_zero (fun i _ => by rw [h i θ s hs.1, smul_zero]),
      neg_zero] at hd
  rw [← sub_eq_zero]
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hderiv s (by rwa [uIcc_of_le ht] at hs)) (intervalIntegrable_const (c := 0))]
  exact intervalIntegral.integral_zero
private theorem normalized_trace_zero {n : Point d} (hn : Diophantine n) {v : LiftFunction d m} (hv : LiftClass n v)
    (h : ∀ i θ t, 0 ≤ t → liftDeriv n i v (θ,t) = 0) (hi : Integrable (fun θ => v (θ,0)) (torus d))
    (ha : average (fun θ => v (θ,0)) = 0) (θ : Point d) : v (θ,0) = 0 := by
  classical
  refine PiLp.ext fun α => ?_
  let L : Value m →L[ℝ] ℂ := Complex.ofRealCLM.comp
    (EuclideanSpace.proj α)
  let f : Point d → ℂ := fun x => L (v (x,0))
  have hs := slice_smooth hv.1 hv.2.1 (t := 0) le_rfl
  have hf : TorusSmooth f := ⟨L.contDiff.comp hs.1, fun x k => congrArg L (hs.2 x k)⟩
  have hzgrad (i : Fin d) : (fun x => fderiv ℝ f x (project n (basis i))) = 0 := by
    funext x
    have hd := vertical_fderiv n hn.1 v (x, 0)
    simp only [h _ _ _ le_rfl, smul_zero, Finset.sum_const_zero, neg_zero] at hd
    have hpi := h i x 0 le_rfl
    change fderiv ℝ v (x,0) (project n (basis i), -n i) = 0 at hpi
    rw [show ((project n (basis i), -n i) : CArg d) =
      (project n (basis i), 0) + (-n i) • ((0, 1) : CArg d) by ext <;> simp,
      map_add, map_smul, hd, smul_zero, add_zero] at hpi
    change fderiv ℝ (L ∘ fun x => v (x, 0)) x (project n (basis i)) = 0
    rw [fderiv_comp x L.differentiableAt (hs.1.differentiable (by simp) x), L.fderiv, ContinuousLinearMap.comp_apply,
      phase_fderiv hv.1 x _ le_rfl, hpi, map_zero]
  have hcoef (k : Fin d → ℤ) : cellCoeff f k = 0 := by
    by_cases hk : k = 0
    · subst k
      have hchar (x : Point d) : cellCharacter (0 : Fin d → ℤ) x = 1 := by
        simp [cellCharacter, UnitAddTorus.mFourier_zero]
      have hav := L.integral_comp_comm hi
      change (∫ x, L (v (x,0)) ∂torus d) = L (average (fun θ => v (θ,0))) at hav
      simpa [cellCoeff, hchar, average, f, ha] using hav.trans (by rw [ha, map_zero])
    · obtain ⟨κ, hκ, hlower⟩ := hn.2
      have hproj : project n (lattice k) ≠ 0 := by
        intro he
        have hlat : lattice k ≠ 0 := by
          intro hzero
          apply hk
          ext i
          have hh := congrArg (fun w : Point d => w i) hzero
          exact_mod_cast (show (k i : ℝ) = 0 from hh)
        have hpos := mul_pos hκ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hlat) (-2))
        have hb := hlower k hk
        rw [he, norm_zero] at hb
        exact (not_le_of_gt hpos) hb
      obtain ⟨i, hi⟩ : ∃ i, project n (lattice k) i ≠ 0 := by
        by_contra! hh
        exact hproj (PiLp.ext fun j => hh j)
      have hs : inner ℝ (lattice k) (project n (basis i)) = project n (lattice k) i := by
        simp only [project, inner_sub_right,
          real_inner_smul_right, real_inner_comm (lattice k) n]
        simp [basis, EuclideanSpace.inner_single_right, PiLp.sub_apply, PiLp.smul_apply, mul_comm]
      have hm : cellSymbol k (project n (basis i)) ≠ 0 := by
        unfold cellSymbol
        exact mul_ne_zero (by exact_mod_cast (mul_ne_zero (mul_ne_zero (by norm_num)
          Real.pi_ne_zero) (hs ▸ hi))) Complex.I_ne_zero
      have hb := TorusFourierDerivative.proof d f hf (project n (basis i)) k
      rw [hzgrad i] at hb
      simp [cellCoeff, average] at hb
      exact hb.resolve_left hm
  have hsum := TorusFourierInversion.proof d f hf θ
  have hfzero : f θ = 0 := by simpa only [hcoef, zero_mul, tsum_zero] using hsum.tsum_eq.symm
  simpa [f, L] using congrArg Complex.re hfzero

private def cellBox (d : ℕ) : Set (Point d) :=
  (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)) ⁻¹' (univ.pi fun _ => Icc (0 : ℝ) 1)
private theorem compact_cellBox : IsCompact (cellBox d) :=
  (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)
private theorem cell_subset_box : cell d ⊆ cellBox d :=
  fun _ hx => mem_univ_pi.mpr fun i => Ico_subset_Icc_self (hx i)
private theorem integral_compact_depth {f : CArg d → ℝ} (hc : ContinuousOn f (cylinder d)) {R : ℝ}
    (hR : ∀ θ t, R < t → f (θ,t) = 0) : Integrable f (cylinderMeasure d) := by
  rw [cylinderMeasure, torus, Measure.prod_restrict, ← Measure.volume_eq_prod]
  let K := cellBox d ×ˢ Icc (0 : ℝ) R
  have hK : IsCompact K := compact_cellBox.prod isCompact_Icc
  have hc' : ContinuousOn f K := hc.mono fun _ hz => hz.2.1
  refine ((hc'.integrableOn_compact hK).mono_measure Measure.restrict_le_self)
    |>.integrable_of_ae_notMem_eq_zero ?_
  filter_upwards [ae_restrict_mem (cell_measurable.prod measurableSet_Ioi)] with z hz hnot
  exact hR _ _ (lt_of_not_ge fun ht => hnot ⟨cell_subset_box hz.1, hz.2.le, ht⟩)
private theorem fderiv_zero_above {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : CArg d → E} {R : ℝ} (hR : ∀ θ t, R ≤ t → v (θ,t) = 0) {z : CArg d} (hz : R < z.2) : fderiv ℝ v z = 0 := by
  have he : v =ᶠ[𝓝 z] 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hz] with y hy
    exact hR y.1 y.2 hy.le
  simp only [he.fderiv_eq, fderiv_zero, Pi.zero_apply]
private theorem phase_ibp {u v : LiftFunction d m} (hu : SmoothNear (cylinder d) u) (hv : SmoothNear (cylinder d) v)
    (hup : ∀ t ≥ 0, Periodic (fun θ => u (θ,t))) (hvp : ∀ t ≥ 0, Periodic (fun θ => v (θ,t)))
    {t : ℝ} (ht : 0 ≤ t) (a : Point d) : (∫ θ, (inner ℝ (fderiv ℝ u (θ,t) (a,0)) (v (θ,t)) +
      inner ℝ (u (θ,t)) (fderiv ℝ v (θ,t) (a,0))) ∂torus d) = 0 := by
  classical
  have hb : ∑ i, a i • basis i = a := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, basis]
      using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr a
  have hd {w : LiftFunction d m} (hw : SmoothNear (cylinder d) w) (θ : Point d) :
      fderiv ℝ w (θ,t) (a,0) =
      ∑ i, a i • derivCoord i (fun x => w (x,t)) θ := by
    rw [← phase_fderiv hw θ a ht]
    conv_lhs => rw [← hb, map_sum]
    simp only [map_smul, derivCoord]
  have hI := TorusInnerIBP.proof d m _ _ (slice_smooth hu hup ht) (slice_smooth hv hvp ht)
  simp only [hd hu, hd hv, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  simp_rw [← Finset.sum_add_distrib, ← mul_add]
  rw [integral_finsetSum _ (fun i _ => show Integrable (fun x => a i * (inner ℝ (derivCoord i (fun y => u (y,t)) x) (v (x,t)) +
      inner ℝ (u (x,t)) (derivCoord i (fun y => v (y,t)) x))) (torus d) from
      ((hI i).1.add (hI i).2.1).const_mul (a i))]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, integral_add (hI i).1 (hI i).2.1, (hI i).2.2, neg_add_cancel, mul_zero]
private theorem compact_depth_ibp {u v : LiftFunction d m}
    (hu : SmoothNear (cylinder d) u) (hv : SmoothNear (cylinder d) v) (hup : ∀ t ≥ 0, Periodic (fun θ => u (θ,t)))
    (hvp : ∀ t ≥ 0, Periodic (fun θ => v (θ,t))) {R : ℝ} (hR : ∀ θ t, R ≤ t → v (θ,t) = 0) (a : Point d) (b : ℝ) :
    (∫ z, (inner ℝ (fderiv ℝ u z (a,b)) (v z) +
      inner ℝ (u z) (fderiv ℝ v z (a,b))) ∂cylinderMeasure d) =
      -(b * ∫ θ, inner ℝ (u (θ,0)) (v (θ,0)) ∂torus d) := by
  let J := fun c : CArg d => fun z =>
    inner ℝ (fderiv ℝ u z c) (v z) + inner ℝ (u z) (fderiv ℝ v z c)
  have hI (c : CArg d) : Integrable (J c) (cylinderMeasure d) := by
    apply integral_compact_depth (R := R)
    · intro z hz
      exact (((smoothAt (smoothDirection hu c) hz).continuousAt.inner
        (smoothAt hv hz).continuousAt).add ((smoothAt hu hz).continuousAt.inner
        (smoothAt (smoothDirection hv c) hz).continuousAt)).continuousWithinAt
    · intro θ t ht
      simp [J, hR θ t ht.le, fderiv_zero_above hR (z := (θ,t)) ht]
  have hsplit : J (a,b) = J (a,0) + b • J (0,1) := by
    funext z
    rw [show ((a,b) : CArg d) = (a,0) + b • ((0,1) : CArg d) by ext <;> simp]
    simp only [J, map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change (∫ z, J (a,b) z ∂cylinderMeasure d) = _
  rw [hsplit]
  change (∫ z, J (a,0) z + (b • J (0,1)) z ∂cylinderMeasure d) = _
  rw [integral_add (hI _) ((hI (0,1)).smul b)]
  simp only [Pi.smul_apply, integral_smul]
  have hphase : (∫ z, J (a,0) z ∂cylinderMeasure d) = 0 := by
    rw [cylinderMeasure, integral_prod_symm _ (hI _)]
    exact integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      phase_ibp hu hv hup hvp ht.le a)
  have hvert : (∫ z, J (0,1) z ∂cylinderMeasure d) =
      -(∫ θ, inner ℝ (u (θ,0)) (v (θ,0)) ∂torus d) := by
    rw [cylinderMeasure, integral_prod _ (hI _), ← integral_neg]
    apply integral_congr_ae
    filter_upwards [(hI (0,1)).prod_right_ae] with θ hθ
    have hh (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) :
        HasDerivAt (fun t => inner ℝ (u (θ,t)) (v (θ,t))) (J (0,1) (θ,s)) s := by
      simpa only [J, add_comm] using (time_hasDeriv hu θ hs).inner ℝ (time_hasDeriv hv θ hs)
    have hlim : Tendsto (fun s => inner ℝ (u (θ,s)) (v (θ,s))) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop R] with t ht
      simp [hR θ t ht]
    simpa only [zero_sub] using integral_Ioi_of_hasDerivAt_of_tendsto' hh hθ hlim
  rw [hphase, hvert, zero_add, smul_eq_mul, mul_neg]

private theorem phase_cell_regular : cell d ⊆ closure (interior (cell d)) := by
  let e := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  have he : cell d = e ⁻¹' (univ.pi fun _ => Ico (0 : ℝ) 1) := by
    ext x
    change (∀ i, x i ∈ Ico (0 : ℝ) 1) ↔ _
    exact mem_univ_pi.symm
  rw [he, ← e.preimage_interior, ← e.preimage_closure, interior_pi_set finite_univ,
    closure_pi_set]
  intro x hx
  exact mem_univ_pi.mpr fun i => by
    simpa [interior_Ico, closure_Ioo (zero_ne_one' ℝ)] using
      Ico_subset_Icc_self (mem_univ_pi.mp hx i)
private theorem periodic_zero_of_ae {E : Type} [NormedAddCommGroup E]
    {f : Point d → E} (hc : Continuous f) (hp : Periodic f) (hz : f =ᵐ[torus d] 0) :
    ∀ θ, f θ = 0 := by
  have he := Measure.eqOn_of_ae_eq hz hc.continuousOn continuousOn_const phase_cell_regular
  intro θ
  obtain ⟨x, hx, k, rfl⟩ := TorusCellRepresentative.proof d θ
  exact (hp x k).trans (he hx)
private theorem periodic_cylinder_zero_of_ae {E : Type} [NormedAddCommGroup E]
    {f : CArg d → E} (hc : ContinuousOn f (cylinder d))
    (hp : ∀ t ≥ 0, Periodic (fun θ => f (θ,t))) (hz : f =ᵐ[cylinderMeasure d] 0) :
    ∀ θ t, 0 ≤ t → f (θ,t) = 0 := by
  have hreg : cell d ×ˢ Ioi (0 : ℝ) ⊆ closure (interior (cell d ×ˢ Ioi (0 : ℝ))) := by
    simpa only [interior_prod_eq, isOpen_Ioi.interior_eq, closure_prod_eq]
      using prod_mono phase_cell_regular (subset_closure (s := Ioi (0 : ℝ)))
  rw [cylinderMeasure, torus, Measure.prod_restrict, ← Measure.volume_eq_prod] at hz
  have he := Measure.eqOn_of_ae_eq hz (hc.mono fun _ hz => hz.2.le) continuousOn_const hreg
  intro θ t ht
  obtain ⟨x, hx, k, rfl⟩ := TorusCellRepresentative.proof d θ
  rw [show f (x + lattice k,t) = f (x,t) from hp t ht x k]
  have hsub : cell d ×ˢ Ici (0 : ℝ) ⊆ closure (cell d ×ˢ Ioi (0 : ℝ)) := by
    rw [closure_prod_eq, closure_Ioi]
    exact prod_mono subset_closure subset_rfl
  exact he.of_subset_closure (hc.mono fun _ hz => hz.2) continuousOn_const
    (prod_mono subset_rfl Ioi_subset_Ici_self) hsub (show (x,t) ∈ cell d ×ˢ Ici 0 from ⟨hx, ht⟩)
private theorem test_pair_integrable {u v : LiftFunction d m}
    (hu : SmoothNear (cylinder d) u) (hv : SmoothNear (cylinder d) v) {R : ℝ} (hR : ∀ θ t, R < t → v (θ,t) = 0) :
    Integrable (fun z => inner ℝ (u z) (v z)) (cylinderMeasure d) :=
  integral_compact_depth
    (fun z hz => ((smoothAt hu hz).continuousAt.inner (smoothAt hv hz).continuousAt).continuousWithinAt)
    (fun θ t ht => by rw [hR θ t ht, inner_zero_right])
private theorem stacked_inner (F G : Fin d → LiftFunction d m) (z : CArg d) :
    inner ℝ (liftStack F z) (liftStack G z) = ∑ i, inner ℝ (F i z) (G i z) := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, liftStack, vec]
private theorem test_gradient_ibp {n : Point d} {bc : BoundaryCondition}
    {Q : Fin d → LiftFunction d m} {v : LiftFunction d m} (hQ : ∀ i, SmoothNear (cylinder d) (Q i) ∧
      ∀ t ≥ 0, Periodic (fun θ => Q i (θ,t))) (hv : LiftTest bc v) :
    (∫ z, inner ℝ (liftStack Q z) (liftStack (fun i => liftDeriv n i v) z)
      ∂cylinderMeasure d) =
      -(∫ z, inner ℝ (∑ i, liftDeriv n i (Q i) z) (v z) ∂cylinderMeasure d) +
        ∫ θ, inner ℝ (∑ i, n i • Q i (θ,0)) (v (θ,0)) ∂torus d := by
  classical
  obtain ⟨R, hR⟩ := hv.2.2.1
  let U := fun i z => inner ℝ (liftDeriv n i (Q i) z) (v z)
  let V := fun i z => inner ℝ (Q i z) (liftDeriv n i v z)
  have hU (i) : Integrable (U i) (cylinderMeasure d) :=
    test_pair_integrable (smoothDirection (hQ i).1 _) hv.1 fun θ t ht => hR θ t ht.le
  have hV (i) : Integrable (V i) (cylinderMeasure d) :=
    test_pair_integrable (R := R) (hQ i).1 (smoothDirection hv.1 _) fun θ t ht => by
      simp [liftDeriv, fderiv_zero_above hR (z := (θ,t)) ht]
  have hface (i) : Integrable (fun θ => n i * inner ℝ (Q i (θ,0)) (v (θ,0))) (torus d) := by
    have hs := slice_smooth (hQ i).1 (hQ i).2 (t := 0) le_rfl
    have hs' := slice_smooth hv.1 hv.2.1 (t := 0) le_rfl
    have hc : Continuous (fun θ => inner ℝ (Q i (θ,0)) (v (θ,0))) := hs.1.continuous.inner hs'.1.continuous
    have hi : Integrable (fun θ => inner ℝ (Q i (θ,0)) (v (θ,0))) (torus d) :=
      (hc.continuousOn.integrableOn_compact compact_cellBox).mono_set cell_subset_box
    exact hi.const_mul _
  simp only [stacked_inner, sum_inner, real_inner_smul_left]
  rw [integral_finsetSum _ (fun i _ => hV i), integral_finsetSum _ (fun i _ => hU i),
    integral_finsetSum _ (fun i _ => hface i), ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := compact_depth_ibp (hQ i).1 hv.1 (hQ i).2 hv.2.1 hR (project n (basis i)) (-n i)
  change (∫ z, U i z + V i z ∂cylinderMeasure d) = _ at h
  rw [integral_add (hU i) (hV i), neg_mul, neg_neg] at h
  rw [integral_const_mul]
  linarith

private theorem near_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Finite ι] {F : ι → CArg d → E} (hf : ∀ i, SmoothNear (cylinder d) (F i)) :
    ∃ U, IsOpen U ∧ cylinder d ⊆ U ∧ ∀ i, ContDiffOn ℝ ∞ (F i) U := by
  choose U hU hsub hF using hf
  exact ⟨⋂ i, U i, isOpen_iInter_of_finite hU, subset_iInter hsub,
    fun i => (hF i).mono (iInter_subset U i)⟩
private theorem smooth_sum {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ι → CArg d → E} (hf : ∀ i, SmoothNear (cylinder d) (F i)) :
    SmoothNear (cylinder d) (fun z => ∑ i, F i z) := by
  obtain ⟨U, ho, hs, hm⟩ := near_family hf
  exact ⟨U, ho, hs, ContDiffOn.sum fun i _ => hm i⟩
private def applied (A : Coeff d m) (n : Point d) (F : Fin d → LiftFunction d m) (i : Fin d) : LiftFunction d m :=
  fun z => vec fun α => ∑ j, ∑ β, A (z.1 - z.2 • n) i j α β * F j z β
private theorem smooth_applied {A : Coeff d m} {F : Fin d → LiftFunction d m}
    (hA : SmoothCoefficients A) (hF : ∀ i, SmoothNear (cylinder d) (F i))
    (n : Point d) (i : Fin d) : SmoothNear (cylinder d) (applied A n F i) := by
  obtain ⟨U, hU, hsub, hF⟩ := near_family hF
  refine ⟨U, hU, hsub, (contDiffOn_piLp 2).2 fun α => ?_⟩
  change ContDiffOn ℝ ∞ (fun z : CArg d => ∑ j, ∑ β, A (z.1 - z.2 • n) i j α β * F j z β) U
  have hs : ContDiff ℝ ∞ (fun z : CArg d => z.1 - z.2 • n) := by fun_prop
  exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ =>
    ((hA.2 i j α β).comp hs).contDiffOn.mul ((contDiffOn_piLp 2).1 (hF j) β)
private theorem periodic_applied {A : Coeff d m} {F : Fin d → LiftFunction d m}
    (hA : SmoothCoefficients A) (hF : ∀ i t, 0 ≤ t → Periodic (fun θ => F i (θ,t)))
    (n : Point d) (i : Fin d) : ∀ t ≥ 0, Periodic (fun θ => applied A n F i (θ,t)) := by
  intro t ht θ k
  refine PiLp.ext fun α => ?_
  have he : θ + lattice k - t • n = (θ - t • n) + lattice k := by abel
  simp only [applied, vec, WithLp.ofLp_toLp, he, hA.1 (θ - t • n) k]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ =>
    congrArg (fun x : Value m => A (θ - t • n) i j α β * x β) (hF j t ht θ k)
private theorem memLp_applied {A : Coeff d m} {F : Fin d → LiftFunction d m}
    (hA : SmoothCoefficients A) (hF : LiftFluxData F) (n : Point d) :
    MemLp (liftAct A n (liftStack F)) 2 (cylinderMeasure d) := by
  apply MemLp.of_eval_piLp
  rintro ⟨i,α⟩
  change MemLp (fun z => ∑ j, ∑ β, A (z.1 - z.2 • n) i j α β * F j z β) 2 _
  refine memLp_finsetSum (Finset.univ : Finset (Fin d)) fun j _ =>
    memLp_finsetSum (Finset.univ : Finset (Fin m)) fun β _ => ?_
  let a := fun x : Point d => A x i j α β
  have hs : TorusSmooth a :=
    ⟨hA.2 i j α β, fun x k => congrArg (fun c : Tensor d m => c i j α β) (hA.1 x k)⟩
  obtain ⟨B, _, hB⟩ := (TorusSmoothData.proof d a hs).2 0
  have hj : MemLp (F j) 2 (cylinderMeasure d) :=
    ((hF j).2.2 0).congr_norm (cylinder_measurable (hF j).1)
      (ae_of_all _ fun z => norm_iteratedFDeriv_zero)
  have hf : AEStronglyMeasurable (fun z : CArg d => F j z β) (cylinderMeasure d) :=
    (hj.eval_piLp β).aestronglyMeasurable
  apply (hj.eval_piLp β).of_le_mul (c := B) ((hs.1.continuous.comp
    (show Continuous (fun z : CArg d => z.1 - z.2 • n) by fun_prop)).aestronglyMeasurable.mul hf)
  exact ae_of_all _ fun z => by
    simpa only [Pi.mul_apply, norm_mul, cellDerivs, Function.comp_apply] using
      mul_le_mul_of_nonneg_right (hB [] (by simp) (z.1 - z.2 • n)) (norm_nonneg (F j z β))
private theorem weak_iff_test {A : Coeff d m} {n : Point d} {bc : BoundaryCondition}
    {F G : Fin d → LiftFunction d m} (hA : SmoothCoefficients A) (hF : LiftFluxData F)
    (hg : MemLp (liftStack G) 2 (cylinderMeasure d)) (hf : MemLp (liftStack F) 2 (cylinderMeasure d))
    (hw : hf.toLp (liftStack F) ∈ liftEnergySpace bc n) :
    LiftEnergyEq bc A n (hg.toLp (liftStack G)) (hf.toLp (liftStack F)) ↔
      ∀ v, LiftTest bc v →
        ∀ _h : MemLp (liftStack (fun i => liftDeriv n i v)) 2 (cylinderMeasure d),
        (∫ z, inner ℝ (liftStack (fun i => applied A n F i - G i) z)
            (liftStack (fun i => liftDeriv n i v) z) ∂cylinderMeasure d) = 0 := by
  let P := liftAct A n (liftStack F)
  have hp : MemLp P 2 (cylinderMeasure d) := memLp_applied hA hF n
  let L : LiftLp d m →L[ℝ] ℝ := innerSL ℝ (hp.toLp P - hg.toLp (liftStack G))
  have hAeq : liftAct A n (hf.toLp (liftStack F)) =ᵐ[cylinderMeasure d] ⇑(hp.toLp P) := by
    filter_upwards [hf.coeFn_toLp, hp.coeFn_toLp] with z hz hz'
    simp [liftAct, hz, hz', P]
  have hI (Z : LiftLp d m) : Integrable
      (fun z => inner ℝ (liftAct A n (hf.toLp (liftStack F)) z) (Z z)) (cylinderMeasure d)  :=
    (L2.integrable_inner (𝕜 := ℝ) (hp.toLp P) Z).congr
      (hAeq.mono fun z hz => congrArg (inner ℝ · (Z z)) hz.symm)
  have hL (Z : LiftLp d m) : L Z =
      (∫ z, inner ℝ (liftAct A n (hf.toLp (liftStack F)) z) (Z z) ∂cylinderMeasure d) -
        ∫ z, inner ℝ (hg.toLp (liftStack G) z) (Z z) ∂cylinderMeasure d := by
    simp only [L, innerSL_apply_apply, inner_sub_left, L2.inner_def]
    congr 1
    exact integral_congr_ae (hAeq.mono fun z hz => congrArg (inner ℝ · (Z z)) hz.symm)
  have htest (v) (h : MemLp (liftStack (fun i => liftDeriv n i v)) 2 (cylinderMeasure d)) :
      L (h.toLp _) =
        ∫ z, inner ℝ (liftStack (fun i => applied A n F i - G i) z)
          (liftStack (fun i => liftDeriv n i v) z) ∂cylinderMeasure d := by
    simp only [L, innerSL_apply_apply, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (hp.toLp P) (hg.toLp (liftStack G)), hp.coeFn_toLp,
      hg.coeFn_toLp, h.coeFn_toLp] with z hz hpz hgz htz
    rw [hz, Pi.sub_apply, hpz, hgz, htz]
    congr 1
  constructor
  · intro he v hv h
    have hz : h.toLp _ ∈ liftEnergySpace bc n :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨v, hv, h, rfl⟩)
    rw [← htest v h, hL, (he.2 _ hz).2.2, sub_self]
  · intro he
    have hker : liftEnergySpace bc n ≤ LinearMap.ker L.toLinearMap := by
      apply Submodule.topologicalClosure_minimal
      · apply Submodule.span_le.mpr
        rintro _ ⟨v,hv,h,rfl⟩
        exact (htest v h).trans (he v hv h)
      · exact L.isClosed_ker
    refine ⟨hw, fun Z hZ => ⟨hI Z, L2.integrable_inner (𝕜 := ℝ) _ _, ?_⟩⟩
    have hz : L Z = 0 := hker hZ
    rwa [hL, sub_eq_zero] at hz
private theorem test_memLp {n : Point d} {bc : BoundaryCondition} {v : LiftFunction d m} (h : LiftTest bc v) :
    MemLp (liftStack (fun i => liftDeriv n i v)) 2 (cylinderMeasure d) := by
  obtain ⟨R,hR⟩ := h.2.2.1
  apply stack_memLp
  intro i
  have hs := smoothDirection h.1 (project n (basis i), -n i)
  apply (memLp_two_iff_integrable_sq_norm (cylinder_measurable hs)).2
  apply integral_compact_depth (R := R)
  · intro z hz
    exact (((smoothAt hs hz).continuousAt.norm).pow 2).continuousWithinAt
  · intro θ t ht
    simp [fderiv_zero_above hR (z := (θ,t)) ht]
private theorem smooth_depth_smul {u : LiftFunction d m} {b : ℝ → ℝ}
    (hu : SmoothNear (cylinder d) u) (hb : ContDiff ℝ ∞ b) :
    SmoothNear (cylinder d) (fun z => b z.2 • u z) := by
  obtain ⟨U,hU,hsub,hu⟩ := hu
  exact ⟨U,hU,hsub, (hb.comp contDiff_snd).contDiffOn.smul hu⟩
private theorem weighted_zero {u : LiftFunction d m} {b : ℝ → ℝ} {R : ℝ}
    (hu : SmoothNear (cylinder d) u) (hp : ∀ t ≥ 0, Periodic (fun θ => u (θ,t)))
    (hb : ContDiff ℝ ∞ b) (hb0 : ∀ t, 0 ≤ b t) (hR : ∀ t ≥ R, b t = 0)
    (he : (∫ z, inner ℝ (u z) (b z.2 • u z) ∂cylinderMeasure d) = 0) :
    ∀ θ t, 0 ≤ t → 0 < b t → u (θ,t) = 0 := by
  have hs := smooth_depth_smul hu hb
  have hi := test_pair_integrable (R := R) hu hs fun θ t ht => by simp [hR t ht.le]
  have hAE := (integral_eq_zero_iff_of_nonneg (fun z => by
    rw [real_inner_smul_right]; exact mul_nonneg (hb0 _) real_inner_self_nonneg) hi).1 he
  have hz := periodic_cylinder_zero_of_ae
    (fun z hz => ((smoothAt hs hz).continuousAt.continuousWithinAt))
    (fun t ht θ k => congrArg (b t • ·) (hp t ht θ k))
    (f := fun z => b z.2 • u z) (by
      filter_upwards [hAE] with z hz
      change inner ℝ (u z) (b z.2 • u z) = 0 at hz
      rw [real_inner_smul_right, mul_eq_zero, inner_self_eq_zero] at hz
      rcases hz with hz | hz <;> simp [hz])
  intro θ t ht hbt
  exact (smul_eq_zero.mp (hz θ t ht)).resolve_left hbt.ne'

/-- SZ16 L847–878, with the outward face term from L851. -/
public theorem LiftEnergyStrong.proof : LiftEnergyStrong.Stmt := by
  intro d m bc A n hA _ G F hG hF hg hf Q hw
  rw [weak_iff_test hA hF hg hf hw]
  have hQ (i) : SmoothNear (cylinder d) (Q i) ∧
      ∀ t ≥ 0, Periodic (fun θ => Q i (θ,t)) := by
    refine ⟨smooth_sub (smooth_applied hA (fun j => (hF j).1) n i) (hG i).1, ?_⟩
    intro t ht θ k
    exact congrArg₂ Sub.sub (periodic_applied hA (fun j => (hF j).2.1) n i t ht θ k)
      ((hG i).2.1 t ht θ k)
  let D : LiftFunction d m := fun z => ∑ i, liftDeriv n i (Q i) z
  have hD : SmoothNear (cylinder d) D := smooth_sum fun i => smoothDirection (hQ i).1 _
  have hpD : ∀ t ≥ 0, Periodic (fun θ => D (θ,t)) := fun t ht θ k =>
    Finset.sum_congr rfl fun i _ => periodicDirection (hQ i).1 (hQ i).2 _ t ht θ k
  have hbulk (v : LiftFunction d m) (hd : ∀ θ t, 0 < t → D (θ,t) = 0) :
      (∫ z, inner ℝ (D z) (v z) ∂cylinderMeasure d) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [depth_ae (d := d)] with z hz
    rw [show D z = 0 from hd z.1 z.2 hz, inner_zero_left, Pi.zero_apply]
  constructor
  · intro he
    have hd : ∀ θ t, 0 < t → D (θ,t) = 0 := by
      intro θ t ht
      let b := fun s : ℝ => Real.smoothTransition s * Real.smoothTransition (t + 1 - s)
      let v : LiftFunction d m := fun z => b z.2 • D z
      have hs : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.mul
        (Real.smoothTransition.contDiff.comp (by fun_prop))
      have hnon (s) : 0 ≤ b s := mul_nonneg (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.nonneg _)
      have hR (s) (h : t + 1 ≤ s) : b s = 0 := by
        simp [b, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)]
      have h0 (x) : v (x,0) = 0 := by simp [v, b, Real.smoothTransition.zero]
      have hv : LiftTest bc v := ⟨smooth_depth_smul hD hs,
        fun s hs x k => congrArg (b s • ·) (hpD s hs x k),
        ⟨t + 1, fun x s h => by simp [v, hR s h]⟩, fun _ => h0⟩
      have h := test_gradient_ibp hQ hv (n := n)
      change (∫ z, inner ℝ (liftStack (fun i => applied A n F i - G i) z)
        (liftStack (fun i => liftDeriv n i v) z) ∂cylinderMeasure d) = _ at h
      rw [he v hv (test_memLp hv), show (∫ θ, inner ℝ (∑ i, n i • Q i (θ,0))
        (v (θ,0)) ∂torus d) = 0 by simp [h0], add_zero] at h
      exact weighted_zero hD hpD hs hnon hR (by linarith) θ t ht.le
        (mul_pos (Real.smoothTransition.pos_of_pos ht)
          (Real.smoothTransition.pos_of_pos (by linarith)))
    refine ⟨hd, fun hbc => ?_⟩
    let q : Field d m := fun θ => ∑ i, n i • Q i (θ,0)
    have hq : TorusSmooth q := by
      have hs (i) := slice_smooth (hQ i).1 (hQ i).2 (t := 0) le_rfl
      exact ⟨ContDiff.sum fun i _ => (hs i).1.const_smul _, fun θ k =>
        Finset.sum_congr rfl fun i _ => congrArg (n i • ·) ((hs i).2 θ k)⟩
    let b := fun s : ℝ => Real.smoothTransition (1 - s)
    let v : LiftFunction d m := fun z => b z.2 • q z.1
    have hs : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.comp (by fun_prop)
    have hv : LiftTest bc v := ⟨smooth_depth_smul
      ⟨univ, isOpen_univ, subset_univ _, (hq.1.comp contDiff_fst).contDiffOn⟩ hs,
      fun s _ θ k => congrArg (b s • ·) (hq.2 θ k),
      ⟨1, fun θ s ht => by simp [v, b, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)]⟩,
      fun h => by cases hbc.symm.trans h⟩
    have h0 (θ) : v (θ,0) = q θ := by simp [v, b, Real.smoothTransition.one]
    have hi := test_gradient_ibp hQ hv (n := n)
    have hz := he v hv (test_memLp hv)
    rw [show (∫ z, inner ℝ (liftStack Q z) (liftStack (fun i => liftDeriv n i v) z)
      ∂cylinderMeasure d) = 0 from hz] at hi
    change 0 = -(∫ z, inner ℝ (D z) (v z) ∂cylinderMeasure d) +
      ∫ θ, inner ℝ (q θ) (v (θ,0)) ∂torus d at hi
    simp only [hbulk v hd, neg_zero, zero_add, h0] at hi
    have hnn := ((TorusSmoothData.proof d _ (show TorusSmooth
      (fun θ => inner ℝ (q θ) (q θ)) from ⟨hq.1.inner ℝ hq.1, fun θ k => congrArg₂ (inner ℝ) (hq.2 θ k) (hq.2 θ k)⟩)).1 []).2
    have hAE := (integral_eq_zero_iff_of_nonneg (fun _ => real_inner_self_nonneg) hnn).1 hi.symm
    exact periodic_zero_of_ae hq.1.continuous hq.2 (hAE.mono fun _ hz => inner_self_eq_zero.mp hz)
  · rintro ⟨hd,hq⟩ v hv _
    have hi := test_gradient_ibp hQ hv (n := n)
    change (∫ z, inner ℝ (liftStack (fun i => applied A n F i - G i) z)
      (liftStack (fun i => liftDeriv n i v) z) ∂cylinderMeasure d) = _ at hi
    rw [hi]
    rw [show (∫ z, inner ℝ (∑ i, liftDeriv n i (Q i) z) (v z) ∂cylinderMeasure d) =
      _ from hbulk v hd, neg_zero, zero_add]
    cases bc with
    | dirichlet => simp [hv.2.2.2 rfl]
    | conormal => simp [hq rfl]

private theorem slice_sq_integrable {v : LiftFunction d m} (hv : SmoothNear (cylinder d) v)
    {t : ℝ} (ht : 0 ≤ t) : Integrable (fun θ => ‖v (θ,t)‖ ^ 2) (torus d) := by
  have hs : ContDiff ℝ ∞ (fun θ => v (θ,t)) := contDiff_iff_contDiffAt.mpr fun θ =>
    (smoothAt hv ht).comp θ (contDiffAt_id.prodMk contDiffAt_const)
  exact ((hs.continuous.norm.pow 2).continuousOn.integrableOn_compact compact_cellBox).mono_set cell_subset_box
private theorem point_depth_bound {v : LiftFunction d m} (hv : SmoothNear (cylinder d) v)
    (θ : Point d) {S t : ℝ} (hS : 0 ≤ S) (ht : S ≤ t)
    (hi : IntegrableOn (fun s => ‖fderiv ℝ v (θ,s) (0,1)‖ ^ 2) (Ioi S)) :
    ‖v (θ,t)‖ ^ 2 ≤ 2 * ‖v (θ,S)‖ ^ 2 +
      2 * (t - S) * ∫ s in Ioi S, ‖fderiv ℝ v (θ,s) (0,1)‖ ^ 2 := by
  let f := fun s => fderiv ℝ v (θ,s) (0,1)
  have hc : ContinuousOn f (Icc S t) := by
    intro s hs
    exact ((smoothAt (smoothDirection hv (0,1)) (z := (θ,s)) (hS.trans hs.1)).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => time_hasDeriv hv θ (hS.trans ((uIcc_of_le ht ▸ hs).1)))
    (hc.intervalIntegrable_of_Icc ht)
  have hftc : ‖v (θ,t)‖ ≤ ‖v (θ,S)‖ + ∫ s in Ioc S t, ‖f s‖ := by
    calc
      _ ≤ ‖v (θ,t) - v (θ,S)‖ + ‖v (θ,S)‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := by rw [← he, ← intervalIntegral.integral_of_le ht]
                  exact (add_le_add_left (intervalIntegral.norm_integral_le_integral_norm (f := f) ht) _).trans_eq (add_comm _ _)
  have hsq : MemLp (fun s => ‖f s‖) 2 (volume.restrict (Ioc S t)) := by
    apply (memLp_two_iff_integrable_sq
      ((hc.norm.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).2
    exact hi.mono_set fun _ hs => hs.1
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp (fun s => ‖f s‖) (ENNReal.ofReal 2) (volume.restrict (Ioc S t)) by
      simpa using hsq)
    (show MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal 2) (volume.restrict (Ioc S t)) from
      memLp_const _)
  norm_num only [Real.norm_of_nonneg (norm_nonneg _), norm_one, mul_one, Real.rpow_two,
    integral_const, Measure.restrict_apply_univ, measureReal_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht), smul_eq_mul] at hcs
  simp only [← Real.sqrt_eq_rpow] at hcs
  have hmono := integral_mono_measure
    (Measure.restrict_mono (show Ioc S t ⊆ Ioi S from fun _ hs => hs.1) le_rfl)
    (ae_of_all _ fun s => sq_nonneg ‖f s‖) hi
  have hbd := hftc.trans (add_le_add_right (hcs.trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmono) (Real.sqrt_nonneg _))) _)
  let e := ∫ s in Ioi S, ‖f s‖ ^ 2
  let a := ‖v (θ,S)‖
  let b := √e * √(t-S)
  have he0 : 0 ≤ e := integral_nonneg fun _ => sq_nonneg _
  have hb : b ^ 2 = e * (t-S) := by
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt he0, Real.sq_sqrt (sub_nonneg.mpr ht)]
  change ‖v (θ,t)‖ ^ 2 ≤ 2 * a ^ 2 + 2 * (t-S) * e
  exact (pow_le_pow_left₀ (norm_nonneg _) hbd 2).trans (by
    change (a + b) ^ 2 ≤ _
    nlinarith [sq_nonneg (a-b)])
private theorem slice_sublinear {v : LiftFunction d m} {n : Point d} (hn : ‖n‖ = 1) (hv : LiftClass n v) :
    Tendsto (fun t : ℝ => (∫ θ, ‖v (θ,t)‖ ^ 2 ∂torus d) / t) atTop (𝓝 0) := by
  let f := fun z : CArg d => fderiv ℝ v z (0,1)
  have hm : MemLp f 2 (cylinderMeasure d) := by
    simp only [f, vertical_fderiv n hn]
    apply MemLp.neg
    apply memLp_finsetSum
    intro i _
    exact (((hv.2.2 i 0).congr_norm (cylinder_measurable (smoothDirection hv.1 _))
      (ae_of_all _ fun z => norm_iteratedFDeriv_zero)).const_smul (n i))
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  let M := fun t => ∫ θ, ‖v (θ,t)‖ ^ 2 ∂torus d
  let E := fun S => ∫ t in Ioi S, ∫ θ, ‖f (θ,t)‖ ^ 2 ∂torus d
  have hEt : Tendsto E atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have hE S : 0 ≤ E S := integral_nonneg fun t => integral_nonneg fun θ => sq_nonneg _
  have hM S : 0 ≤ M S := integral_nonneg fun _ => sq_nonneg _
  have hbound S t (hS : 0 ≤ S) (ht : S ≤ t) : M t ≤ 2 * M S + 2 * (t-S) * E S := by
    have hi' : Integrable (fun z => ‖f z‖ ^ 2) ((torus d).prod (volume.restrict (Ioi S))) :=
      hi.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono (Ioi_subset_Ioi hS) le_rfl))
    have hF := hi'.integral_prod_left
    have h := integral_mono_ae (slice_sq_integrable hv.1 (hS.trans ht))
      (((slice_sq_integrable hv.1 hS).const_mul 2).add (hF.const_mul (2 * (t-S)))) (by
        filter_upwards [hi'.prod_right_ae] with θ hθ
        exact point_depth_bound hv.1 θ hS ht hθ)
    simp only [Pi.add_apply, integral_add ((slice_sq_integrable hv.1 hS).const_mul 2)
      (hF.const_mul _), integral_const_mul] at h
    have he : (∫ θ, (∫ r in Ioi S, ‖f (θ,r)‖ ^ 2) ∂torus d) = E S :=
      integral_integral_swap hi'
    rwa [he] at h
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨S, hS, hsmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hEt.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by linarith)))).exists
  have hlim : Tendsto (fun t : ℝ => 2 * M S / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine eventually_atTop.mp ((eventually_ge_atTop (max S 1)).and
    (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith))) |>.mono ?_)
  rintro t ⟨hst, hl⟩
  have ht : 0 < t := zero_lt_one.trans_le ((le_max_right _ _).trans hst)
  have hb := div_le_div_of_nonneg_right (hbound S t hS ((le_max_left _ _).trans hst)) ht.le
  have hEt' : 2 * (t-S) * E S / t ≤ 2 * E S := by
    rw [div_le_iff₀ ht]
    nlinarith [mul_nonneg hS (hE S)]
  rw [dist_zero_right, Real.norm_of_nonneg (div_nonneg (hM t) ht.le)]
  rw [add_div] at hb
  exact hb.trans_lt (by linarith)

private def liftCut (R t : ℝ) : ℝ := Real.smoothTransition (2 - t / R)
private theorem liftCut_smooth (R : ℝ) : ContDiff ℝ ∞ (liftCut R) :=
  Real.smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun t : ℝ => 2 - t / R) by fun_prop)
private theorem liftCut_one {R t : ℝ} (hR : 0 < R) (ht : t ≤ R) : liftCut R t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith [(div_le_iff₀ hR).2 (show t ≤ 1 * R by simpa using ht)])
private theorem liftCut_zero {R t : ℝ} (hR : 0 < R) (ht : 2 * R ≤ t) : liftCut R t = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ hR).2 ht))
private theorem liftCut_deriv_bound : ∃ C ≥ 0, ∀ R > 0, ∀ t,
    ‖deriv (liftCut R) t‖ ≤ C / R ∧ (t ∉ Icc R (2 * R) → deriv (liftCut R) t = 0) := by
  have h0 (x : ℝ) (hx : x ∉ Icc (0 : ℝ) 1) : deriv Real.smoothTransition x = 0 := by
    rcases not_and_or.mp hx with hl | hh
    · have he : (Real.smoothTransition : ℝ → ℝ) =ᶠ[𝓝 x] fun _ => 0 :=
        (show ∀ᶠ y in 𝓝 x, y < 0 from Iio_mem_nhds (lt_of_not_ge hl)).mono fun _ hy => Real.smoothTransition.zero_of_nonpos hy.le
      rw [he.deriv_eq, deriv_const]
    · have he : (Real.smoothTransition : ℝ → ℝ) =ᶠ[𝓝 x] fun _ => 1 :=
        (show ∀ᶠ y in 𝓝 x, 1 < y from Ioi_mem_nhds (lt_of_not_ge hh)).mono fun _ hy => Real.smoothTransition.one_of_one_le hy.le
      rw [he.deriv_eq, deriv_const]
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) (hs.continuous_deriv (by simp)).continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun R hR t => ?_⟩
  have hlin : HasDerivAt (fun s : ℝ => 2 - s / R) (-1 / R) t := by
    simpa [neg_div] using ((hasDerivAt_id t).div_const R).const_sub 2
  have hd : deriv (liftCut R) t = deriv Real.smoothTransition (2 - t / R) * (-1 / R) :=
    ((hs.differentiable (by simp) _).hasDerivAt.comp t hlin).deriv
  have hB (x) : ‖deriv Real.smoothTransition x‖ ≤ max 0 C := by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact (hC x hx).trans (le_max_right _ _)
    · simp [h0 x hx]
  refine ⟨?_, fun ht => ?_⟩
  · rw [hd, norm_mul, norm_div, Real.norm_of_nonneg hR.le, norm_neg, norm_one, one_div, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hB _) hR.le
  · rw [hd, h0, zero_mul]
    intro h
    apply ht
    have h₁ : 1 ≤ t / R := by linarith [h.2]
    have h₂ : t / R ≤ 2 := by linarith [h.1]
    exact ⟨by simpa using (le_div_iff₀ hR).1 h₁, (div_le_iff₀ hR).1 h₂⟩
private theorem cutoff_product_rule {v : LiftFunction d m} (hv : SmoothNear (cylinder d) v)
    (R : ℝ) (n : Point d) (i : Fin d) {z : CArg d} (hz : 0 ≤ z.2) :
    liftDeriv n i (fun z => liftCut R z.2 • v z) z =
      liftCut R z.2 • liftDeriv n i v z - (deriv (liftCut R) z.2 * n i) • v z := by
  have hb := (liftCut_smooth R).differentiable (by simp) z.2
  have hbc : DifferentiableAt ℝ (fun z : CArg d => liftCut R z.2) z :=
    hb.comp z differentiableAt_snd
  have hd : fderiv ℝ (fun z : CArg d => liftCut R z.2) z =
      (fderiv ℝ (liftCut R) z.2).comp (ContinuousLinearMap.snd ℝ (Point d) ℝ) := by
    exact (fderiv_comp z hb differentiableAt_snd).trans (by rw [fderiv_snd])
  unfold liftDeriv
  rw [fderiv_fun_smul hbc
    ((smoothAt hv hz).differentiableAt (by simp)), add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    hd]
  simp [sub_eq_add_neg, neg_smul, mul_comm]
private theorem cutoff_vertical_integrable {v : LiftFunction d m}
    (hv : SmoothNear (cylinder d) v) {R : ℝ} (hR : 0 < R) :
    Integrable (fun z => deriv (liftCut R) z.2 ^ 2 * ‖v z‖ ^ 2) (cylinderMeasure d) := by
  obtain ⟨_, _, h⟩ := liftCut_deriv_bound
  apply integral_compact_depth (R := 2 * R)
  · intro z hz
    exact ((((liftCut_smooth R).continuous_deriv (by simp)).continuousAt.comp
      continuousAt_snd).pow 2 |>.mul ((smoothAt hv hz).continuousAt.norm.pow 2)).continuousWithinAt
  · intro θ t ht
    simp [(h R hR t).2 (fun hs => (not_le_of_gt ht) hs.2)]
private theorem cutoff_vertical_error {v : LiftFunction d m} {n : Point d} (hn : ‖n‖ = 1) (hv : LiftClass n v) :
    Tendsto (fun R : ℝ => ∫ z, deriv (liftCut R) z.2 ^ 2 * ‖v z‖ ^ 2
      ∂cylinderMeasure d) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := liftCut_deriv_bound
  let M := fun t => ∫ θ, ‖v (θ,t)‖ ^ 2 ∂torus d
  let f := fun R (z : CArg d) => deriv (liftCut R) z.2 ^ 2 * ‖v z‖ ^ 2
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  have hsmall : 0 < ε / (4 * (C ^ 2 + 1)) := by positivity
  obtain ⟨S,hS⟩ := eventually_atTop.mp ((slice_sublinear hn hv).eventually (gt_mem_nhds hsmall))
  refine ⟨max 1 S, fun R hR => ?_⟩
  have hR₀ : 0 < R := zero_lt_one.trans_le ((le_max_left _ _).trans hR)
  have hf : Integrable (f R) (cylinderMeasure d) := cutoff_vertical_integrable hv.1 hR₀
  have hnon : 0 ≤ ∫ z, f R z ∂cylinderMeasure d := integral_nonneg fun z =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  change dist (∫ z, f R z ∂cylinderMeasure d) 0 < ε
  rw [dist_zero_right, Real.norm_of_nonneg hnon, cylinderMeasure, integral_prod_symm _ hf]
  have he : (fun t => ∫ θ, f R (θ,t) ∂torus d) =
      fun t => deriv (liftCut R) t ^ 2 * M t := by
    funext t
    exact integral_const_mul (μ := torus d) (deriv (liftCut R) t ^ 2) (fun θ => ‖v (θ,t)‖ ^ 2)
  rw [he]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Icc R (2*R)) (fun t ht => by simp [(hb R hR₀ t).2 ht])]
  rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr
    (show Icc R (2*R) ⊆ Ioi (0 : ℝ) from fun _ ht => hR₀.trans_le ht.1)]
  have hle : (∫ t in Icc R (2*R), deriv (liftCut R) t ^ 2 * M t) ≤
      (C ^ 2 * (2 * (ε / (4 * (C ^ 2 + 1)))) / R) * R := by
    have hm : IntegrableOn (fun t => deriv (liftCut R) t ^ 2 * M t) (Icc R (2*R)) := by
      have hi := hf.integral_prod_right
      rw [he] at hi
      exact hi.mono_measure (Measure.restrict_mono (fun _ ht => hR₀.trans_le ht.1) le_rfl)
    calc
      _ ≤ ∫ t in Icc R (2*R), C ^ 2 * (2 * (ε / (4 * (C ^ 2 + 1)))) / R := by
        apply integral_mono_ae hm (integrable_const _)
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have ht₀ : 0 < t := hR₀.trans_le ht.1
        have hMt := (div_lt_iff₀ ht₀).1 (hS t ((le_max_right _ _).trans (hR.trans ht.1)))
        have hMt' : M t ≤ (ε / (4 * (C ^ 2 + 1))) * (2 * R) :=
          hMt.le.trans (mul_le_mul_of_nonneg_left ht.2 hsmall.le)
        have hd := pow_le_pow_left₀ (norm_nonneg _) (hb R hR₀ t).1 2
        rw [Real.norm_eq_abs, sq_abs] at hd
        refine (mul_le_mul hd hMt' (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).trans_eq ?_
        field_simp
      _ = _ := by
        rw [integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ 2*R-R), smul_eq_mul]
        ring
  refine hle.trans_lt ?_
  rw [div_mul_cancel₀ _ hR₀.ne']
  have hratio : C ^ 2 * (2 * (ε / (4 * (C ^ 2 + 1)))) =
      (2 * C ^ 2 * ε) / (4 * (C ^ 2 + 1)) := by ring
  rw [hratio, div_lt_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg C) hε.le]
private theorem norm_sq_toLp_sub {f g : CArg d → Vec (Fin d × Fin m)}
    (hf : MemLp f 2 (cylinderMeasure d)) (hg : MemLp g 2 (cylinderMeasure d)) :
    ‖hf.toLp f - hg.toLp g‖ ^ 2 = ∫ z, ‖f z - g z‖ ^ 2 ∂cylinderMeasure d := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp]
    with z hz hfz hgz
  rw [real_inner_self_eq_norm_sq, hz, Pi.sub_apply, hfz, hgz]

/-- AKMP L819–824. The cutoff derivative is controlled by the sublinear
growth of the squared phase norm, using the vertical energy tail. -/
public theorem LiftEnergyMembership.proof : LiftEnergyMembership.Stmt := by
  intro d m bc n hn v hv htrace
  let F := liftStack (fun i => liftDeriv n i v)
  have hf : MemLp F 2 (cylinderMeasure d) := stack_memLp fun i =>
    (hv.2.2 i 0).congr_norm (cylinder_measurable (smoothDirection hv.1 _))
      (ae_of_all _ fun _ => norm_iteratedFDeriv_zero)
  let u := fun R (z : CArg d) => liftCut (max 1 R) z.2 • v z
  have htest R : LiftTest bc (u R) := by
    have hp : 0 < max 1 R := zero_lt_one.trans_le (le_max_left _ _)
    exact ⟨smooth_depth_smul hv.1 (liftCut_smooth _),
      fun t ht θ k => congrArg (liftCut (max 1 R) t • ·) (hv.2.1 t ht θ k),
      ⟨2 * max 1 R, fun θ t ht => by simp [u, liftCut_zero hp ht]⟩,
      fun hb θ => by simp [u, htrace hb θ]⟩
  let J := fun R => liftStack (fun i => liftDeriv n i (u R))
  have hj (R) : MemLp (J R) 2 (cylinderMeasure d) := test_memLp (htest R)
  have hc : IsClosed ((liftEnergySpace (m := m) bc n : Submodule ℝ (LiftLp d m)) : Set (LiftLp d m)) := by
    unfold liftEnergySpace
    exact Submodule.isClosed_topologicalClosure _
  refine ⟨hf, hc.mem_of_tendsto (f := fun R => (hj R).toLp (J R)) (b := atTop) ?_ ?_⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    suffices h : Tendsto (fun R => ‖(hj R).toLp (J R) - hf.toLp F‖ ^ 2) atTop (𝓝 0) by
      simpa only [Real.sqrt_zero, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using h.sqrt
    let A := fun R (z : CArg d) => (liftCut (max 1 R) z.2 - 1) ^ 2 * ‖F z‖ ^ 2
    let B := fun R (z : CArg d) => deriv (liftCut (max 1 R)) z.2 ^ 2 * ‖v z‖ ^ 2
    have hAN R z : ‖A R z‖ ≤ ‖F z‖ ^ 2 := by
      rw [Real.norm_of_nonneg (by dsimp [A]; positivity)]
      have hk := Real.smoothTransition.nonneg (2 - z.2 / max 1 R)
      have hk' := Real.smoothTransition.le_one (2 - z.2 / max 1 R)
      change (Real.smoothTransition _ - 1) ^ 2 * _ ≤ _
      exact (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg ‖F z‖)).trans_eq (one_mul _)
    have hAM R : AEStronglyMeasurable (A R) (cylinderMeasure d) := by
      have hc : Continuous (fun z : CArg d => (liftCut (max 1 R) z.2 - 1) ^ 2) := by
        exact (((liftCut_smooth _).continuous.comp continuous_snd).sub continuous_const).pow 2
      exact hc.aestronglyMeasurable.mul (hf.aestronglyMeasurable.norm.pow 2)
    have hAI := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
    have hAt : Tendsto (fun R => ∫ z, A R z ∂cylinderMeasure d) atTop (𝓝 0) := by
      simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence (l := atTop)
        (f := fun _ : CArg d => (0 : ℝ)) (fun z => ‖F z‖ ^ 2) (Eventually.of_forall hAM)
        (Eventually.of_forall fun R => ae_of_all _ (hAN R)) hAI (ae_of_all _ fun z => by
          apply tendsto_const_nhds.congr'
          filter_upwards [eventually_ge_atTop z.2] with R hR
          simp [A, liftCut_one (zero_lt_one.trans_le (le_max_left _ _))
            (hR.trans (le_max_right _ _))])
    have hBt : Tendsto (fun R => ∫ z, B R z ∂cylinderMeasure d) atTop (𝓝 0) := by
      apply (cutoff_vertical_error hn hv).congr'
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      simp [B, max_eq_right hR]
    refine squeeze_zero (fun R => sq_nonneg _) (fun R => ?_)
      (by simpa only [add_zero, mul_zero] using (hAt.add hBt).const_mul 2)
    have hb : Integrable (B R) (cylinderMeasure d) :=
      cutoff_vertical_integrable hv.1 (zero_lt_one.trans_le (le_max_left _ _))
    rw [norm_sq_toLp_sub, ← integral_add (hAI.mono' (hAM _) (ae_of_all _ (hAN _))) hb,
      ← integral_const_mul]
    apply integral_mono_ae
      ((memLp_two_iff_integrable_sq_norm ((hj R).sub hf).aestronglyMeasurable).1 ((hj R).sub hf))
      (((hAI.mono' (hAM _) (ae_of_all _ (hAN _))).add hb).const_mul 2)
    filter_upwards [depth_ae (d := d)] with z hz
    let a := liftCut (max 1 R) z.2 - 1
    let b := deriv (liftCut (max 1 R)) z.2
    let N := liftStack (fun i _ => n i • v z) z
    have hN : ‖N‖ ^ 2 = ‖v z‖ ^ 2 := by
      have hn' : ∑ i, n i ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hn, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
      simp only [N, liftStack, vec, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, mul_pow,
        ← Finset.mul_sum, ← Finset.sum_mul, hn', one_mul, ← EuclideanSpace.real_norm_sq_eq]
    have he : J R z - F z = a • F z - b • N := by
      refine PiLp.ext fun ⟨i, α⟩ => ?_
      simp only [J, F, liftStack, vec, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, u, cutoff_product_rule hv.1 _ _ _ hz.le, a, b, N]
      ring
    have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (a • F z) (b • N)) 2
    rw [norm_smul, norm_smul] at hh
    have hbnd : (‖a‖ * ‖F z‖ + ‖b‖ * ‖N‖) ^ 2 ≤
        2 * ((‖a‖ * ‖F z‖) ^ 2 + (‖b‖ * ‖N‖) ^ 2) := by nlinarith [sq_nonneg (‖a‖ * ‖F z‖ - ‖b‖ * ‖N‖)]
    change ‖J R z - F z‖ ^ 2 ≤ 2 * (a ^ 2 * ‖F z‖ ^ 2 + b ^ 2 * ‖v z‖ ^ 2)
    rw [he]
    simpa only [mul_pow, Real.norm_eq_abs, sq_abs, hN] using hh.trans hbnd
  · exact Eventually.of_forall fun R => Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨u R, htest R, hj R, rfl⟩)
private theorem zero_flux_data : LiftFluxData (fun _ : Fin d => (0 : LiftFunction d m)) := by
  refine fun i => ⟨⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩, fun _ _ _ _ => rfl, fun r => ?_⟩
  change MemLp (iteratedFDeriv ℝ r (fun _ : CArg d => (0 : Value m))) 2 (cylinderMeasure d)
  rw [iteratedFDeriv_fun_zero]
  exact MemLp.zero' (α := CArg d) (ε := CArg d [×r]→L[ℝ] Value m)
    (p := 2) (μ := cylinderMeasure d)

/-- SZ16 L1057–1061 with the finite-energy condition and normalized face mean. -/
public theorem LiftForcedUnique.of_inputs (solve : LiftEnergySolve.Stmt) : LiftForcedUnique.Stmt := by
  intro d m A ℓ hA hℓ bc n hn hgood g G u v hu hv
  let w := u - v
  have hw := class_sub hu.2.1 hv.2.1
  have htr (hbc : bc = .dirichlet) (θ : Point d) : w (θ,0) = 0 := by
    subst bc
    exact sub_eq_zero.mpr ((hu.2.2.2 θ).trans (hv.2.2.2 θ).symm)
  obtain ⟨hf, hspace⟩ := LiftEnergyMembership.proof d m bc n hn w hw htr
  let F := fun i => liftDeriv n i w
  have hfdata := gradient_data hw
  have hfsub i (z : CArg d) (hz : 0 ≤ z.2) :
      liftFlux A n w i z = (liftFlux A n u i - G i) z - (liftFlux A n v i - G i) z := by
    refine PiLp.ext fun α => ?_
    simp only [liftFlux, vec, WithLp.ofLp_toLp, w, liftDeriv_sub hu.2.1.1 hv.2.1.1 n _ hz, Pi.sub_apply, PiLp.sub_apply,
      mul_sub, Finset.sum_sub_distrib]
    abel
  have hg0 : MemLp (liftStack (fun _ : Fin d => (0 : LiftFunction d m))) 2 (cylinderMeasure d) :=
    stack_memLp (fun _ => MemLp.zero)
  have hflux : (fun i z => vec fun α => liftAct A n (liftStack F) z (i,α) -
      (0 : LiftFunction d m) z α) = liftFlux A n w := by
    funext i z
    exact PiLp.ext fun α => sub_zero _
  have hst := (LiftEnergyStrong.proof d m bc A n hA hn _ F zero_flux_data hfdata hg0 hf hspace).2
  have hmatch : LiftEnergyEq bc A n (hg0.toLp _) (hf.toLp _) := by
    apply hst
    rw [hflux]
    constructor
    · intro θ t ht
      have hd i : liftDeriv n i (liftFlux A n w i) (θ,t) =
          liftDeriv n i (liftFlux A n u i - G i) (θ,t) -
            liftDeriv n i (liftFlux A n v i - G i) (θ,t) := by
        have he : liftFlux A n w i =ᶠ[𝓝 (θ,t)]
            (liftFlux A n u i - G i) - (liftFlux A n v i - G i) := by
          filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds ht] with z hz
          exact hfsub i z hz.le
        have hs (x) (hx : LiftClass n x) :
            SmoothNear (cylinder d) (liftFlux A n x i - G i) :=
          smooth_sub (smooth_applied hA (fun j => (gradient_data hx j).1) n i) (hu.1 i).1
        unfold liftDeriv
        rw [he.fderiv_eq, fderiv_sub ((smoothAt (hs u hu.2.1) (z := (θ,t)) ht.le).differentiableAt (by simp))
          ((smoothAt (hs v hv.2.1) (z := (θ,t)) ht.le).differentiableAt (by simp))]
        rfl
      change (∑ i, liftDeriv n i (liftFlux A n w i) (θ,t)) = 0
      simp only [hd, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr ((hu.2.2.1 θ t ht).trans (hv.2.2.1 θ t ht).symm)
    · intro hbc θ
      subst bc
      simp only [hfsub _ (θ,0) le_rfl, smul_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr ((hu.2.2.2.2.2 θ).trans (hv.2.2.2.2.2 θ).symm)
  have hgzero : hg0.toLp _ = 0 := MemLp.toLp_zero _
  rw [hgzero] at hmatch
  obtain ⟨W, _, hnorm, huniq⟩ := solve d m bc A ℓ hA hℓ n 0
  have hz : hf.toLp _ = 0 := (huniq _ hmatch).trans (norm_eq_zero.mp (le_antisymm
    (by simpa using hnorm) (norm_nonneg _)))
  have hgrad (i : Fin d) : ∀ θ t, 0 ≤ t → liftDeriv n i w (θ,t) = 0 := by
    refine periodic_cylinder_zero_of_ae (fun z hz => (smoothAt (hfdata i).1 hz).continuousAt.continuousWithinAt)
      (hfdata i).2.1 ?_
    filter_upwards [hf.coeFn_toLp, Lp.coeFn_zero (E := Vec (Fin d × Fin m))
      (p := 2) (μ := cylinderMeasure d)] with z he hzero
    rw [hz, hzero] at he
    exact PiLp.ext fun α => congrArg (fun y : Vec (Fin d × Fin m) => y (i, α)) he.symm
  rintro ⟨θ,t⟩ ht
  apply sub_eq_zero.mp
  have ht' : 0 ≤ t := ht
  change w (θ,t) = 0
  rw [slice_eq_of_zero_gradient (v := w) hn hw.1 hgrad θ ht']
  cases bc with
  | dirichlet => exact htr rfl θ
  | conormal =>
    obtain ⟨hui, hua, _⟩ := hu.2.2.2
    obtain ⟨hvi, hva, _⟩ := hv.2.2.2
    exact normalized_trace_zero (hgood rfl) hw hgrad (hui.sub hvi) (by
      unfold average at *
      exact (integral_sub hui hvi).trans (by rw [hua, hva, sub_zero])) θ
end BoundaryLayers
