/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.Decay.Split
public import BoundaryLayers.Proofs.Expansion.HalfBasics.Transport
import BoundaryLayers.Proofs.Expansion.JetCalculus.Conversion
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The limit along the lines `θ - tν`: if the phase derivatives of the depth derivative of the lift are integrable
in the depth, uniformly in the phase, then the limit is smooth, free, and the remainder is controlled by the tail.
Expansion paper, Lemmas 6.2 and 6.3. -/

open MeasureTheory Set Filter intervalIntegral
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.Decay

open BoundaryLayers.HalfSpace

variable {d m : ℕ}

/-- The derivative in the depth of the lift, expressed by the derivatives `D` of the moving phase. -/
public theorem dirD_depth_lift (ν : Point d) (hν : ‖ν‖ = 1) (W : LiftFunction d m) (z : Point d × ℝ) :
    dirD (0, 1) (W ∘ shear ν) z = -∑ i, ν i • phaseD ν i W (shear ν z) := by
  have h1 : (shear ν : (Point d × ℝ) ≃L[ℝ] (Point d × ℝ)) (0, 1) = (-ν, 1) := by
    rw [shear_apply]
    simp
  have h2 : ∑ i, ν i • ((basis i, -ν i) : Point d × ℝ) = (ν, -1) := by
    have ha : ∑ i, ν i • basis i = ν := by
      have := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr ν
      simpa [basis] using this
    have hb : ∑ i, ν i * ν i = 1 := by
      have := EuclideanSpace.real_norm_sq_eq ν
      rw [hν, one_pow] at this
      rw [this]
      simp only [pow_two]
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum, ha]
    · simp [Prod.snd_sum, hb]
  unfold dirD phaseD
  rw [(shear ν).comp_right_fderiv]
  change fderiv ℝ W (shear ν z) (shear ν (0, 1)) = _
  rw [h1]
  have h3 : ((-ν, 1) : Point d × ℝ) = -∑ i, ν i • ((basis i, -ν i) : Point d × ℝ) := by
    rw [h2]
    simp
  rw [h3, map_neg, map_sum]
  simp only [map_smul]

/-- The `n`-th phase derivative at depth `t`. -/
private def phaseJet (F : Point d × ℝ → Value m) (n : ℕ) (θ : Point d) (t : ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => Point d) (Value m) :=
  iteratedFDeriv ℝ n (fun x => F (x, t)) θ

private theorem norm_phaseJet_le {F : Point d × ℝ → Value m} {O : Set (Point d × ℝ)} (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F O) (n : ℕ) {θ : Point d} {t : ℝ} (hz : (θ, t) ∈ O) :
    ‖phaseJet F n θ t‖ ≤ ‖iteratedFDeriv ℝ n F (θ, t)‖ := by
  unfold phaseJet
  rw [iteratedFDeriv_slice hO hF n hz]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) ?_)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => ContinuousLinearMap.norm_inl_le_one ..

/-- The depth derivative of the phase derivatives. -/
private theorem hasDerivAt_phaseJet {F : Point d × ℝ → Value m} {O : Set (Point d × ℝ)} (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F O) (n : ℕ) {θ : Point d} {t : ℝ} (hz : (θ, t) ∈ O) :
    HasDerivAt (phaseJet F n θ) (phaseJet (dirD (0, 1) F) n θ t) t := by
  set ι := ContinuousLinearMap.inl ℝ (Point d) ℝ with hι
  set R : ContinuousMultilinearMap ℝ (fun _ : Fin n => Point d × ℝ) (Value m) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin n => Point d) (Value m) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin n => ι) with hR
  have hev : ∀ᶠ s in 𝓝 t, (θ, s) ∈ O :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hO.mem_nhds hz)
  have h1 : phaseJet F n θ =ᶠ[𝓝 t] fun s => R (iteratedFDeriv ℝ n F (θ, s)) := by
    filter_upwards [hev] with s hs
    exact iteratedFDeriv_slice hO hF n hs
  have hc : ContDiffAt ℝ ∞ F (θ, t) := hF.contDiffAt (hO.mem_nhds hz)
  have h2 : DifferentiableAt ℝ (iteratedFDeriv ℝ n F) (θ, t) :=
    (hc.iteratedFDeriv_right (m := 1) (i := n) (by exact_mod_cast le_top)).differentiableAt one_ne_zero
  have h3 : HasDerivAt (fun s => iteratedFDeriv ℝ n F (θ, s))
      (fderiv ℝ (iteratedFDeriv ℝ n F) (θ, t) (0, 1)) t :=
    h2.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t θ).prodMk (hasDerivAt_id t))
  have h4 := R.hasFDerivAt.comp_hasDerivAt t h3
  refine (h4.congr_of_eventuallyEq h1).congr_deriv ?_
  change _ = iteratedFDeriv ℝ n (fun x => dirD (0, 1) F (x, t)) θ
  rw [iteratedFDeriv_slice hO (contDiffOn_dirD hO hF _) n hz]
  refine ContinuousMultilinearMap.ext fun w => ?_
  change fderiv ℝ (iteratedFDeriv ℝ n F) (θ, t) (0, 1) (fun k => ι (w k)) =
    iteratedFDeriv ℝ n (dirD (0, 1) F) (θ, t) (fun k => ι (w k))
  rw [iteratedFDeriv_dirD hO hF _ hz, iteratedFDeriv_succ_apply_left]
  rfl

private theorem hasFDerivAt_phaseJet {F : Point d × ℝ → Value m} {O : Set (Point d × ℝ)} (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F O) (n : ℕ) {θ : Point d} {t : ℝ} (hz : (θ, t) ∈ O) :
    HasFDerivAt (fun x => phaseJet F n x t) (phaseJet F (n + 1) θ t).curryLeft θ := by
  have hsm : ContDiffAt ℝ ∞ (fun x => F (x, t)) θ :=
    (hF.contDiffAt (hO.mem_nhds hz)).comp θ (contDiffAt_id.prodMk contDiffAt_const)
  have h : DifferentiableAt ℝ (iteratedFDeriv ℝ n fun x => F (x, t)) θ :=
    (hsm.iteratedFDeriv_right (m := 1) (i := n) (by exact_mod_cast le_top)).differentiableAt one_ne_zero
  have he : (phaseJet F (n + 1) θ t).curryLeft = fderiv ℝ (iteratedFDeriv ℝ n fun x => F (x, t)) θ := by
    refine ContinuousLinearMap.ext fun v => ContinuousMultilinearMap.ext fun w => ?_
    rw [ContinuousMultilinearMap.curryLeft_apply]
    unfold phaseJet
    rw [iteratedFDeriv_succ_apply_left]
    simp
  rw [he]
  exact h.hasFDerivAt

/-- The limit of the lift and its derivatives. `g n` is an integrable bound, uniform in the phase, for the phase
derivatives of order `n` of the depth derivative. -/
public theorem exists_limit {U : Point d × ℝ → Value m} (hU : SmoothNear (cylinder d) U)
    (g : ℕ → ℝ → ℝ) (hg : ∀ n, IntegrableOn (g n) (Ioi 0))
    (hb : ∀ n θ s, 0 ≤ s → ‖iteratedFDeriv ℝ n (fun x => dirD (0, 1) U (x, s)) θ‖ ≤ g n s) :
    ∃ b : Point d → Value m, ContDiff ℝ ∞ b ∧
      (∀ θ, Tendsto (fun t => U (θ, t)) atTop (𝓝 (b θ))) ∧
      ∀ n θ t, 0 ≤ t → ‖iteratedFDeriv ℝ n b θ - iteratedFDeriv ℝ n (fun x => U (x, t)) θ‖ ≤
        ∫ s in Ioi t, g n s := by
  obtain ⟨O, hO, hsub, hUs⟩ := hU
  have hz (θ : Point d) {t : ℝ} (ht : 0 ≤ t) : (θ, t) ∈ O := hsub (show 0 ≤ t from ht)
  set V := dirD (0, 1) U with hV
  have hVs : ContDiffOn ℝ ∞ V O := contDiffOn_dirD hO hUs _
  have hg0 (n : ℕ) (s : ℝ) (hs : 0 ≤ s) : 0 ≤ g n s := (norm_nonneg _).trans (hb n 0 s hs)
  have hcont (n : ℕ) (θ : Point d) : ContinuousOn (phaseJet V n θ) (Ici 0) := fun s hs =>
    (hasDerivAt_phaseJet hO hVs n (hz θ hs)).continuousAt.continuousWithinAt
  have hint (n : ℕ) (θ : Point d) : IntegrableOn (phaseJet V n θ) (Ioi 0) := by
    refine Integrable.mono' (hg n) (((hcont n θ).mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    exact hb n θ s hs.le
  set L : ∀ n, Point d → ContinuousMultilinearMap ℝ (fun _ : Fin n => Point d) (Value m) :=
    fun n θ => phaseJet U n θ 0 + ∫ s in Ioi (0 : ℝ), phaseJet V n θ s with hL
  have htail (n : ℕ) (θ : Point d) (t : ℝ) (ht : 0 ≤ t) :
      L n θ - phaseJet U n θ t = ∫ s in Ioi t, phaseJet V n θ s := by
    have h1 : (∫ s in (0 : ℝ)..t, phaseJet V n θ s) = phaseJet U n θ t - phaseJet U n θ 0 := by
      refine integral_eq_sub_of_hasDerivAt (fun s hs => ?_) ?_
      · rw [uIcc_of_le ht] at hs
        exact hasDerivAt_phaseJet hO hUs n (hz θ hs.1)
      · refine ContinuousOn.intervalIntegrable ((hcont n θ).mono ?_)
        rw [uIcc_of_le ht]
        exact Icc_subset_Ici_self
    have h2 := integral_interval_add_Ioi (hint n θ) ((hint n θ).mono_set (Ioi_subset_Ioi ht))
    simp only [hL]
    rw [← h2, h1]
    abel
  have hbound (n : ℕ) (θ : Point d) (t : ℝ) (ht : 0 ≤ t) :
      ‖L n θ - phaseJet U n θ t‖ ≤ ∫ s in Ioi t, g n s := by
    rw [htail n θ t ht]
    refine norm_integral_le_of_norm_le ((hg n).mono_set (Ioi_subset_Ioi ht)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : t < s)
    exact hb n θ s (ht.trans hs.le)
  have hgt (n : ℕ) : Tendsto (fun t => ∫ s in Ioi t, g n s) atTop (𝓝 0) := by
    have h := intervalIntegral_tendsto_integral_Ioi 0 (hg n) tendsto_id
    have h' : Tendsto (fun t => (∫ s in Ioi (0 : ℝ), g n s) - ∫ s in (0 : ℝ)..t, g n s) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ∫ s in Ioi (0 : ℝ), g n s)).sub h
    refine h'.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [← integral_interval_add_Ioi (hg n) ((hg n).mono_set (Ioi_subset_Ioi ht))]
    ring
  have hunif (n : ℕ) : TendstoUniformly (fun t θ => phaseJet U n θ t) (L n) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(hgt n).eventually (gt_mem_nhds hε), eventually_ge_atTop 0] with t ht ht0 θ
    rw [dist_eq_norm]
    exact (hbound n θ t ht0).trans_lt ht
  have hptw (n : ℕ) (θ : Point d) : Tendsto (fun t => phaseJet U n θ t) atTop (𝓝 (L n θ)) :=
    (hunif n).tendsto_at θ
  have hderiv (n : ℕ) (θ : Point d) : HasFDerivAt (L n) (L (n + 1) θ).curryLeft θ := by
    set c := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Point d) (Value m)) with hc
    have hu : TendstoUniformly (fun t θ => (phaseJet U (n + 1) θ t).curryLeft)
        (fun θ => (L (n + 1) θ).curryLeft) atTop :=
      c.isometry.uniformContinuous.comp_tendstoUniformly (hunif (n + 1))
    set u : ℝ → ℝ := fun t => max t 0 with hu'
    have humax : Tendsto u atTop atTop := tendsto_atTop_mono (fun t => le_max_left t 0) tendsto_id
    refine hasFDerivAt_of_tendstoUniformly (l := atTop) (f := fun t θ => phaseJet U n θ (u t))
      (f' := fun t θ => (phaseJet U (n + 1) θ (u t)).curryLeft) (g := L n)
      (g' := fun θ => (L (n + 1) θ).curryLeft) ?_
      (fun t x => ?_) (fun x => (hptw n x).comp humax) θ
    · intro s hs
      exact humax.eventually (hu s hs)
    · exact hasFDerivAt_phaseJet hO hUs n (hz x (le_max_right _ _))
  set b : Point d → Value m := fun θ => L 0 θ 0 with hbdef
  have hiter (n : ℕ) : iteratedFDeriv ℝ n b = L n := by
    induction n with
    | zero =>
      funext θ
      refine ContinuousMultilinearMap.ext fun w => ?_
      rw [iteratedFDeriv_zero_apply]
      exact congrArg (L 0 θ) (Subsingleton.elim _ _)
    | succ n ih =>
      funext θ
      refine ContinuousMultilinearMap.ext fun w => ?_
      rw [iteratedFDeriv_succ_apply_left, ih, (hderiv n θ).fderiv, ContinuousMultilinearMap.curryLeft_apply,
        Fin.cons_self_tail]
  refine ⟨b, ?_, fun θ => ?_, fun n θ t ht => ?_⟩
  · refine contDiff_of_differentiable_iteratedFDeriv fun n _ => ?_
    rw [hiter]
    exact fun θ => (hderiv n θ).differentiableAt
  · have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Point d) (Value m) 0).continuous.tendsto
      (L 0 θ) |>.comp (hptw 0 θ)
    refine h.congr fun t => ?_
    change iteratedFDeriv ℝ 0 (fun x => U (x, t)) θ 0 = U (θ, t)
    rw [iteratedFDeriv_zero_apply]
  · rw [hiter]
    exact hbound n θ t ht

/-- The limit for a function on the half cylinder in the moving phase. Expansion paper, Lemmas 6.2 and 6.3. -/
public theorem exists_free_limit (ν : Point d) (hν : ‖ν‖ = 1) {W : LiftFunction d m}
    (hW : SmoothNear (cylinder d) W) (hp : ∀ t ≥ 0, Periodic fun y => W (y, t))
    (g : ℕ → ℝ → ℝ) (hg : ∀ n, IntegrableOn (g n) (Ioi 0))
    (hb : ∀ n i y s, 0 ≤ s → ‖iteratedFDeriv ℝ n (phaseD ν i W) (y, s)‖ ≤ g n s)
    (e : ℝ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hbe : ∀ i y s, 0 ≤ s → ‖phaseD ν i W (y, s)‖ ≤ e s) :
    ∃ b : Field d m, TorusSmooth b ∧ IsFree ν b ∧
      (∀ θ, Tendsto (fun t : ℝ => W (θ - t • ν, t)) atTop (𝓝 (b θ))) ∧
      ∀ n θ t, 0 ≤ t →
        ‖iteratedFDeriv ℝ n b θ - iteratedFDeriv ℝ n (fun x => (W ∘ shear ν) (x, t)) θ‖ ≤
          ∫ s in Ioi t, 2 ^ n * d * g n s := by
  have hU := smoothNear_comp_shear ν hW
  set U := W ∘ shear ν with hUdef
  have hE (i : Fin d) : SmoothNear (cylinder d) (phaseD ν i W) := by
    obtain ⟨O, hO, hsub, hs⟩ := hW
    exact ⟨O, hO, hsub, contDiffOn_dirD hO hs (basis i, -ν i)⟩
  have hνi (i : Fin d) : |ν i| ≤ 1 := by
    have h := PiLp.norm_apply_le ν i
    rwa [hν, Real.norm_eq_abs] at h
  set V' : Point d × ℝ → Value m := fun z => -∑ i, ν i • phaseD ν i W z with hV'
  have hV : dirD (0, 1) U = V' ∘ shear ν := funext fun z => dirD_depth_lift ν hν W z
  have hVb (n : ℕ) (θ : Point d) (s : ℝ) (hs : 0 ≤ s) :
      ‖iteratedFDeriv ℝ n (fun x => dirD (0, 1) U (x, s)) θ‖ ≤ 2 ^ n * d * g n s := by
    obtain ⟨O, hO, hsub, hUs⟩ := hU
    have hz : (θ, s) ∈ O := hsub (show (0 : ℝ) ≤ s from hs)
    refine (norm_phaseJet_le hO (contDiffOn_dirD hO hUs _) n hz).trans ?_
    rw [hV]
    refine (norm_iteratedFDeriv_comp_shear_le ν hν.le V' n (θ, s)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hat (i : Fin d) : ContDiffAt ℝ n (phaseD ν i W) (shear ν (θ, s)) :=
      ((hE i).contDiffAt_infty (show (0 : ℝ) ≤ s from hs)).of_le (by exact_mod_cast le_top)
    have h1 : V' = -∑ i, ν i • phaseD ν i W := by
      funext z
      simp [hV']
    have h2 : (∑ i, ν i • phaseD ν i W) = fun z => ∑ i, (ν i • phaseD ν i W) z := by
      funext z
      simp
    rw [h1, iteratedFDeriv_neg_apply, norm_neg, h2,
      iteratedFDeriv_fun_sum_apply (f := fun i => ν i • phaseD ν i W) (u := Finset.univ) fun i _ =>
        (hat i).const_smul (ν i)]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => g n s) fun i _ => ?_).trans_eq (by simp)
    rw [iteratedFDeriv_const_smul_apply (hat i), norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hνi i)).trans ?_
    exact hb n i (θ - s • ν) s hs
  obtain ⟨b, hbs, hlim, hbd⟩ := exists_limit hU (fun n s => 2 ^ n * d * g n s)
    (fun n => (hg n).const_mul _) hVb
  have hUp (t : ℝ) (ht : 0 ≤ t) : Periodic fun θ => U (θ, t) := periodic_comp_shear ν (hp t ht)
  have hbp : Periodic b := by
    intro θ k
    refine tendsto_nhds_unique (hlim (θ + lattice k)) ((hlim θ).congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hUp t ht θ k).symm
  refine ⟨b, ⟨hbs, hbp⟩, ?_, hlim, hbd⟩
  intro θ v hv
  have hdiff (t : ℝ) (ht : 0 ≤ t) : ‖U (θ + v, t) - U (θ, t)‖ ≤ (∑ i, |v i|) * e t := by
    have he0 (i : Fin d) : 0 ≤ e t := (norm_nonneg _).trans (hbe i 0 t ht)
    have hd (x : Point d) : HasFDerivAt (fun x => U (x, t))
        ((fderiv ℝ U (x, t)).comp (ContinuousLinearMap.inl ℝ (Point d) ℝ)) x := by
      obtain ⟨O, hO, hsub, hUs⟩ := hU
      have h1 : DifferentiableAt ℝ U (x, t) :=
        (hUs.contDiffAt (hO.mem_nhds (hsub (show (0 : ℝ) ≤ t from ht)))).differentiableAt (by simp)
      have h2 := HasFDerivAt.comp x (g := U) h1.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
      exact h2
    have hval (x : Point d) : fderiv ℝ U (x, t) (v, 0) = ∑ i, v i • phaseD ν i W (shear ν (x, t)) := by
      have h1 : (shear ν : (Point d × ℝ) ≃L[ℝ] (Point d × ℝ)) (v, 0) = (v, 0) := by
        rw [shear_apply]
        simp
      have h2 : ∑ i, v i • ((basis i, -ν i) : Point d × ℝ) = (v, 0) := by
        have ha : ∑ i, v i • basis i = v := by
          have := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
          simpa [basis] using this
        have hb' : ∑ i, v i * ν i = 0 := by
          rw [PiLp.inner_apply] at hv
          simpa using hv
        refine Prod.ext ?_ ?_
        · simp [Prod.fst_sum, ha]
        · simp [Prod.snd_sum, hb']
      rw [hUdef, (shear ν).comp_right_fderiv]
      change fderiv ℝ W (shear ν (x, t)) (shear ν (v, 0)) = _
      rw [h1, ← h2, map_sum]
      simp only [map_smul]
      rfl
    have hl : ∀ a ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun a : ℝ => U (θ + a • v, t))
        (fderiv ℝ U (θ + a • v, t) (v, 0)) (Icc 0 1) a := by
      intro a _
      have h1 : HasDerivAt (fun a : ℝ => θ + a • v) v a := by
        simpa using ((hasDerivAt_id a).smul_const v).const_add θ
      exact ((hd (θ + a • v)).comp_hasDerivAt a h1).hasDerivWithinAt
    have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hl (C := (∑ i, |v i|) * e t) fun a _ => by
      rw [hval, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hbe i _ t ht) (abs_nonneg _)
    simpa using h
  have h0 : Tendsto (fun t => U (θ + v, t) - U (θ, t)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => (∑ i, |v i|) * e t) ?_ (by simpa using he.const_mul (∑ i, |v i|))
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact hdiff t ht
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hlim (θ + v)).sub (hlim θ)) h0)

/-- The bounds for the remainder, in the moving phase. It is enough to bound the difference of the phase
derivatives of the lift and of the limit, and the derivatives of `D W` of one order less. -/
public theorem remainder_bound (ν : Point d) (hν : ‖ν‖ = 1) {W : LiftFunction d m}
    (hW : SmoothNear (cylinder d) W) {b : Field d m} (hb : ContDiff ℝ ∞ b) (j : ℕ) (z : Point d × ℝ)
    (hz : z ∈ cylinder d) (Q : ℝ) (hQ : 0 ≤ Q)
    (h0 : ‖iteratedFDeriv ℝ j b (z.1 + z.2 • ν) -
      iteratedFDeriv ℝ j (fun x => (W ∘ shear ν) (x, z.2)) (z.1 + z.2 • ν)‖ ≤ Q)
    (h1 : ∀ n, n + 1 = j → ∀ i, 2 ^ n * d * ‖iteratedFDeriv ℝ n (phaseD ν i W) z‖ ≤ Q) :
    ‖iteratedFDeriv ℝ j (fun z => W z - b (z.1 + z.2 • ν)) z‖ ≤ 4 ^ j * Q := by
  have hU := smoothNear_comp_shear ν hW
  set U := W ∘ shear ν with hUdef
  obtain ⟨O, hO, hsub, hUs⟩ := hU
  set Z : Point d × ℝ → Value m := fun w => U w - b w.1 with hZ
  have hbs : ContDiff ℝ ∞ fun w : Point d × ℝ => b w.1 := hb.comp contDiff_fst
  have hZs : ContDiffOn ℝ ∞ Z O := hUs.sub hbs.contDiffOn
  set w : Point d × ℝ := shear (-ν) z with hw
  have hw1 : w = (z.1 + z.2 • ν, z.2) := by
    rw [hw, shear_apply]
    simp
  have hwO : w ∈ O := hsub (show (0 : ℝ) ≤ w.2 by rw [hw1]; exact hz)
  have hsw : shear ν w = z := by rw [hw, shear_shear_neg]
  have heq : (fun z => W z - b (z.1 + z.2 • ν)) = Z ∘ shear (-ν) := by
    funext x
    change W x - b (x.1 + x.2 • ν) = U (shear (-ν) x) - b (shear (-ν) x).1
    have h2 : (shear (-ν) x).1 = x.1 + x.2 • ν := by
      rw [shear_apply]
      simp
    rw [h2, hUdef]
    change _ = W (shear ν (shear (-ν) x)) - _
    rw [shear_shear_neg]
  rw [heq]
  refine (norm_iteratedFDeriv_comp_shear_le (-ν) (by rw [norm_neg, hν]) Z j z).trans ?_
  rw [← hw]
  have h4 : (4 : ℝ) ^ j * Q = 2 ^ j * (2 ^ j * Q) := by
    rw [← mul_assoc, ← mul_pow]
    norm_num
  rw [h4]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set ι := ContinuousLinearMap.inl ℝ (Point d) ℝ
  have hsplit (h : Point d × ℝ) : h = ι ((ContinuousLinearMap.fst ℝ (Point d) ℝ) h) +
      (ContinuousLinearMap.snd ℝ (Point d) ℝ) h • ((0 : Point d), (1 : ℝ)) := by
    refine Prod.ext ?_ ?_ <;> simp [ι]
  have hmain := norm_iteratedFDeriv_le_of_split hO hwO ((0 : Point d), (1 : ℝ)) ι
    (ContinuousLinearMap.fst ℝ (Point d) ℝ) (ContinuousLinearMap.snd ℝ (Point d) ℝ) hsplit j Z hZs Q hQ ?_
  · refine hmain.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ j) hQ)
    have h1 : ‖ContinuousLinearMap.fst ℝ (Point d) ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        rw [one_mul]
        exact norm_fst_le x
    have h2 : ‖ContinuousLinearMap.snd ℝ (Point d) ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        rw [one_mul]
        exact norm_snd_le x
    linarith
  intro k hk
  rcases k with _ | k
  · rw [Nat.sub_zero, Function.iterate_zero, id_eq, ← iteratedFDeriv_slice hO hZs j (θ := w.1) (t := w.2) hwO]
    have h2 : (fun x => Z (x, w.2)) = (fun x => U (x, w.2)) - b := rfl
    have h3 : ContDiffAt ℝ j (fun x => U (x, w.2)) w.1 :=
      ((hUs.contDiffAt (hO.mem_nhds hwO)).comp w.1 (contDiffAt_id.prodMk contDiffAt_const)).of_le
        (by exact_mod_cast le_top)
    rw [h2, iteratedFDeriv_sub_apply h3 (hb.of_le (by exact_mod_cast le_top)).contDiffAt, norm_sub_rev]
    rw [hw1]
    exact h0
  · have hV : EqOn (dirD ((0 : Point d), (1 : ℝ)) Z) (dirD (0, 1) U) O := by
      intro x hx
      have h2 : DifferentiableAt ℝ U x := (hUs.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
      have h3 : DifferentiableAt ℝ (fun w : Point d × ℝ => b w.1) x := hbs.differentiable (by simp) x
      have h4 : fderiv ℝ (fun w : Point d × ℝ => b w.1) x (0, 1) = 0 := by
        have h5 : HasFDerivAt (fun w : Point d × ℝ => b w.1)
            ((fderiv ℝ b x.1).comp (ContinuousLinearMap.fst ℝ (Point d) ℝ)) x :=
          (hb.differentiable (by simp) x.1).hasFDerivAt.comp x hasFDerivAt_fst
        rw [h5.fderiv]
        simp
      unfold dirD
      rw [show Z = U - fun w => b w.1 from rfl, fderiv_sub h2 h3]
      simp [h4]
    set V := dirD ((0 : Point d), (1 : ℝ)) U with hVdef
    have hVs : ContDiffOn ℝ ∞ V O := contDiffOn_dirD hO hUs _
    have hit : EqOn ((dirD ((0 : Point d), (1 : ℝ)))^[k + 1] Z) ((dirD (0, 1))^[k] V) O := by
      rw [Function.iterate_succ_apply]
      clear hk
      induction k with
      | zero => exact hV
      | succ k ih =>
        intro x hx
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        unfold dirD at ih ⊢
        rw [(ih.eventuallyEq_of_mem (hO.mem_nhds hx)).fderiv_eq]
    rw [((hit.eventuallyEq_of_mem (hO.mem_nhds hwO)).iteratedFDeriv ℝ (j - (k + 1))).eq_of_nhds]
    -- the derivatives of the depth derivatives are bounded by the derivatives of `V`
    have hle : ∀ (l n : ℕ), ‖iteratedFDeriv ℝ n ((dirD ((0 : Point d), (1 : ℝ)))^[l] V) w‖ ≤
        ‖iteratedFDeriv ℝ (n + l) V w‖ := by
      intro l
      induction l with
      | zero => exact fun n => le_rfl
      | succ l ih =>
        intro n
        rw [Function.iterate_succ_apply']
        have hs := contDiffOn_iterate_dirD hO hVs ((0 : Point d), (1 : ℝ)) l
        have h2 : ‖iteratedFDeriv ℝ n (dirD (0, 1) ((dirD ((0 : Point d), (1 : ℝ)))^[l] V)) w‖ ≤
            ‖iteratedFDeriv ℝ (n + 1) ((dirD (0, 1))^[l] V) w‖ := by
          refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun q => ?_
          rw [iteratedFDeriv_dirD hO hs _ hwO]
          refine (ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_
          rw [Fin.prod_univ_succ]
          simp [Prod.norm_def]
        refine h2.trans ?_
        have h3 := ih (n + 1)
        rwa [show n + 1 + l = n + (l + 1) by omega] at h3
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine le_trans (mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => ContinuousLinearMap.norm_inl_le_one ..)) ?_
    refine (hle k (j - (k + 1))).trans ?_
    have hjn : (j - (k + 1) + k) + 1 = j := by omega
    set n := j - (k + 1) + k with hn
    have hV2 : V = (fun z => -∑ i, ν i • phaseD ν i W z) ∘ shear ν :=
      funext fun x => dirD_depth_lift ν hν W x
    rw [hV2]
    refine (norm_iteratedFDeriv_comp_shear_le ν hν.le _ n w).trans ?_
    rw [hsw]
    have hE (i : Fin d) : ContDiffAt ℝ n (phaseD ν i W) z := by
      obtain ⟨O', hO', hsub', hs⟩ := hW
      exact ((contDiffOn_dirD hO' hs (basis i, -ν i)).contDiffAt (hO'.mem_nhds (hsub' hz))).of_le
        (by exact_mod_cast le_top)
    have hνi (i : Fin d) : |ν i| ≤ 1 := by
      have h := PiLp.norm_apply_le ν i
      rwa [hν, Real.norm_eq_abs] at h
    have h5 : (fun z => -∑ i, ν i • phaseD ν i W z) = -fun z => ∑ i, (ν i • phaseD ν i W) z := by
      funext x
      simp
    rw [h5, iteratedFDeriv_neg_apply, norm_neg,
      iteratedFDeriv_fun_sum_apply (f := fun i => ν i • phaseD ν i W) (u := Finset.univ) fun i _ =>
        (hE i).const_smul (ν i)]
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      simpa using hQ
    have hsum : ‖∑ i, iteratedFDeriv ℝ n (ν i • phaseD ν i W) z‖ ≤
        ∑ i, ‖iteratedFDeriv ℝ n (phaseD ν i W) z‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [iteratedFDeriv_const_smul_apply (hE i), norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hνi i)
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have h6 : ∑ i, ‖iteratedFDeriv ℝ n (phaseD ν i W) z‖ ≤ ∑ _i : Fin d, Q / (2 ^ n * d) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact h1 n hjn i
    refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

end BoundaryLayers.Decay
