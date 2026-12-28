/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.RationalLimit.DirichletTail
import BoundaryLayers.Proofs.Regularity.RationalLimit.Conormal
import all BoundaryLayers.Proofs.Regularity.RationalLayer.Decay
import BoundaryLayers.Proofs.Regularity.RationalLayer.Unique
import all BoundaryLayers.Proofs.Lift.MainFamilies.MainFamilies
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval
import all BoundaryLayers.Proofs.Lift.Reconstruction.Main
import all BoundaryLayers.Proofs.Lift.ForcedProfiles.ForcedProfiles
import BoundaryLayers.Proofs.Lift.TailEnergy.TailAux
import BoundaryLayers.Proofs.Regularity.RationalLimit.Geometry
import BoundaryLayers.Proofs.Cell.FourierNorms.Main

/-! The normalized rational Neumann solution. -/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.RationalLimit

variable {d m : ℕ}

private theorem vertical_bound {A : Coeff d m} {ell : ℝ} (hA : SmoothCoefficients A) (he : Elliptic ell A)
    {k : PhaseMode d} (hk : k ≠ 0) {v : LiftFunction d m}
    (hv : LiftClass (direction k) v) (heq : LiftEquation A (direction k) v) :
    let F := fun z => fderiv ℝ v z (0,1)
    ∃ B c : ℝ, 0 ≤ B ∧ 0 < c ∧ ∀ θ t, 0 ≤ t →
      ‖F (θ,t)‖ ≤ B * Real.exp (-(c * t)) ∧
      ‖fderiv ℝ F (θ,t)‖ ≤ B * Real.exp (-(c * t)) := by
  intro F
  let n := direction k
  have hn := direction_norm hk
  obtain ⟨C₀, c₀, hc₀, h₀⟩ := RationalLayer.jet_decay hA he hk hn hv heq 0
  obtain ⟨C₁, c₁, hc₁, h₁⟩ := RationalLayer.jet_decay hA he hk hn hv heq 1
  let C := max 0 (max C₀ C₁)
  let c := min c₀ c₁
  have hC : 0 ≤ C := le_max_left _ _
  refine ⟨(∑ i, |n i|) * C, c, by positivity, lt_min hc₀ hc₁, fun θ t ht => ?_⟩
  have hF : F = fun z => -∑ i, n i • liftDeriv n i v z :=
    funext (vertical_fderiv n hn v)
  have hi (i : Fin d) : DifferentiableAt ℝ (liftDeriv n i v) (θ,t) :=
    (RationalLayer.smoothAt (RationalLayer.direction_smooth hv.1 _) ht).differentiableAt (by simp)
  have hD : fderiv ℝ F (θ,t) = -∑ i, n i • fderiv ℝ (liftDeriv n i v) (θ,t) := by
    rw [hF]
    exact ((HasFDerivAt.fun_sum fun i _ => (hi i).hasFDerivAt.const_smul (n i)).neg).fderiv
  have bound (i : Fin d) :
      ‖liftDeriv n i v (θ,t)‖ ≤ C * Real.exp (-(c * t)) ∧
      ‖fderiv ℝ (liftDeriv n i v) (θ,t)‖ ≤ C * Real.exp (-(c * t)) := by
    have e₀ : Real.exp (-(c₀ * t)) ≤ Real.exp (-(c * t)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left c₀ c₁) ht))
    have e₁ : Real.exp (-(c₁ * t)) ≤ Real.exp (-(c * t)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right c₀ c₁) ht))
    refine ⟨?_, ?_⟩
    · have hh : ‖liftDeriv n i v (θ,t)‖ ≤ C₀ * Real.exp (-(c₀ * t)) := by
        simpa only [norm_iteratedFDeriv_zero] using h₀ i θ t ht
      exact hh.trans
        (mul_le_mul ((le_max_left C₀ C₁).trans (le_max_right 0 _)) e₀ (Real.exp_pos _).le hC)
    · have hh : ‖fderiv ℝ (liftDeriv n i v) (θ,t)‖ ≤ C₁ * Real.exp (-(c₁ * t)) := by
        simpa only [norm_iteratedFDeriv_one] using h₁ i θ t ht
      exact hh.trans
        (mul_le_mul ((le_max_right C₀ C₁).trans (le_max_right 0 _)) e₁ (Real.exp_pos _).le hC)
  have hsum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Fin d → E)
      (hg : ∀ i, ‖g i‖ ≤ C * Real.exp (-(c * t))) :
      ‖-∑ i, n i • g i‖ ≤ (∑ i, |n i|) * C * Real.exp (-(c * t)) := by
    rw [norm_neg, mul_assoc, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hg i) (abs_nonneg _)
  exact ⟨by rw [hF]; exact hsum (fun i => liftDeriv n i v (θ,t)) (fun i => (bound i).1), by
      rw [hD]; exact hsum (fun i => fderiv ℝ (liftDeriv n i v) (θ,t)) (fun i => (bound i).2)⟩

private theorem tail_difference {v : LiftFunction d m} {φ : Field d m}
    (hv : SmoothNear (cylinder d) v) (hlim : ∀ θ, Tendsto (fun t => v (θ,t)) atTop (𝓝 (φ θ)))
    {B c : ℝ} (hc : 0 < c)
    (hb : ∀ θ t, 0 ≤ t → ‖fderiv ℝ v (θ,t) (0,1)‖ ≤ B * Real.exp (-(c * t)))
    (s : ℝ) (hs : 0 ≤ s) :
    ∀ θ, φ θ - v (θ,s) = ∫ t in Ioi s, fderiv ℝ v (θ,t) (0,1) := by
  intro θ
  have hsmooth : SmoothNear (cylinder d) (fun z => fderiv ℝ v z (0,1)) :=
    RationalLayer.direction_smooth hv _
  have hdiff (t : ℝ) (ht : t ∈ Ici s) :
      HasDerivAt (fun t => v (θ,t)) (fderiv ℝ v (θ,t) (0,1)) t :=
    ((RationalLayer.smoothAt hv (z := (θ,t)) (hs.trans ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t θ).prodMk (hasDerivAt_id t))
  have hcont : ContinuousOn (fun t => fderiv ℝ v (θ,t) (0,1)) (Ioi s) := by
    intro t ht
    exact (((RationalLayer.smoothAt hsmooth (hs.trans ht.le)).continuousAt).comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hi : IntegrableOn (fun t => fderiv ℝ v (θ,t) (0,1)) (Ioi s) :=
    (((exp_neg_integrableOn_Ioi s hc).const_mul B).mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
        simpa only [neg_mul] using hb θ t (hs.trans ht.le)))
  exact (integral_Ioi_of_hasDerivAt_of_tendsto' hdiff hi (hlim θ)).symm

private theorem tail_integral_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {B c s : ℝ} (hc : 0 < c)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi s)))
    (hb : ∀ t > s, ‖f t‖ ≤ B * Real.exp (-(c * t))) :
    ‖∫ t in Ioi s, f t‖ ≤ B / c * Real.exp (-(c * s)) := by
  have hExp := (exp_neg_integrableOn_Ioi s hc).const_mul B
  have hb' : ∀ᵐ t ∂volume.restrict (Ioi s), ‖f t‖ ≤ B * Real.exp (-c * t) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => by simpa only [neg_mul] using hb t ht
  have hi := hExp.mono' hf hb'
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hi.norm hExp hb').trans_eq ?_)
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hc)]
  rw [neg_mul]
  ring

private theorem tail_parameter_derivative {F : LiftFunction d m} (hF : SmoothNear (cylinder d) F)
    {B c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    (hB : ∀ θ t, 0 ≤ t → ‖F (θ,t)‖ ≤ B * Real.exp (-(c * t)) ∧
        ‖fderiv ℝ F (θ,t)‖ ≤ B * Real.exp (-(c * t))) (θ : Point d) :
    let g := fun θ => ∫ t in Ioi s, F (θ,t)
    HasFDerivAt g (∫ t in Ioi s, fderiv ℝ (fun y => F (y,t)) θ) θ ∧
      ‖g θ‖ ≤ B / c * Real.exp (-(c * s)) ∧
      ‖fderiv ℝ g θ‖ ≤ B / c * Real.exp (-(c * s)) := by
  intro g
  let μ := (volume : Measure ℝ).restrict (Ioi s)
  have hCont (y : Point d) : ContinuousOn (fun t => F (y,t)) (Ioi s) := by
    intro t ht
    exact ((RationalLayer.smoothAt hF (hs.trans ht.le)).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hnear : SmoothNear (cylinder d) (fderiv ℝ F) := by
    obtain ⟨O, hO, hsub, hd⟩ := hF
    exact ⟨O, hO, hsub, hd.fderiv_of_isOpen hO (by simp)⟩
  have hDf (y : Point d) (t : ℝ) (ht : 0 ≤ t) :
      fderiv ℝ (fun x => F (x,t)) y =
        (fderiv ℝ F (y,t)).comp (ContinuousLinearMap.inl ℝ (Point d) ℝ) := by
    apply ContinuousLinearMap.ext
    intro a
    exact RationalLayer.slice_fderiv hF y a ht
  have hDcont (y : Point d) : ContinuousOn (fun t => fderiv ℝ (fun x => F (x,t)) y) (Ioi s) := by
    refine ContinuousOn.congr ?_ (fun t ht => hDf y t (hs.trans ht.le))
    have haux : ContinuousOn (fun t => fderiv ℝ F (y,t)) (Ioi s) := by
      intro t ht
      exact ((RationalLayer.smoothAt hnear (hs.trans ht.le)).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    exact haux.clm_comp continuousOn_const
  have hbound (y : Point d) (t : ℝ) (ht : t ∈ Ioi s) :
      ‖fderiv ℝ (fun x => F (x,t)) y‖ ≤ B * Real.exp (-(c * t)) := by
    rw [hDf y t (hs.trans ht.le)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ (Point d) ℝ) (norm_nonneg _)).trans
        (by rw [mul_one]; exact (hB y t (hs.trans ht.le)).2))
  have he : Integrable (fun t => B * Real.exp (-(c * t))) μ := by
    simpa only [neg_mul] using (exp_neg_integrableOn_Ioi s hc).const_mul B
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun t => B * Real.exp (-(c * t)))
    (s := univ) (F := fun y t => F (y,t)) (F' := fun y t => fderiv ℝ (fun x => F (x,t)) y) (x₀ := θ)
    univ_mem (Eventually.of_forall fun y => (hCont y).aestronglyMeasurable measurableSet_Ioi)
    (he.mono' ((hCont θ).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => (hB θ t (hs.trans ht.le)).1))
    ((hDcont θ).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht y _ => hbound y t ht)
    he ((ae_restrict_mem measurableSet_Ioi).mono fun t ht y _ => by
      rw [hDf y t (hs.trans ht.le)]
      exact ((RationalLayer.smoothAt hF (z := (y,t)) (hs.trans ht.le)).differentiableAt (by simp)).hasFDerivAt.comp y
        (hasFDerivAt_prodMk_left y t))
  refine ⟨hd, tail_integral_norm hc ((hCont θ).aestronglyMeasurable measurableSet_Ioi)
    (fun t ht => (hB θ t (hs.trans ht.le)).1), ?_⟩
  rw [hd.fderiv]
  exact tail_integral_norm hc ((hDcont θ).aestronglyMeasurable measurableSet_Ioi) (hbound θ)

/-- Normalize the free potentials by their limits, then impose zero mean at the face. -/
public theorem neumann_exists {D m : ℕ} (hD : 1 ≤ D) {ell : ℝ} {A : Coeff (D + 1) m}
    (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
    (hA : SmoothCoefficients A) (he : Elliptic ell A) (hL : PhaseKernelRep A 1 0 L)
    {k : PhaseMode (D + 1)} (hk : PrimitiveVector k)
    {w : Fin (D + 1) → Fin (D + 1) → Field (D + 1) m} (hw : ∀ i j, TorusSmooth (w i j)) :
    ∃ v, NeumannLift A (direction k) (liftTangentDatum (direction k) w) v := by
  let n := direction k
  have hn : ‖n‖ = 1 := direction_norm hk.1
  obtain ⟨u, hu, hEq, hInt, hmean, hbc⟩ := conormal_exists (by omega : 2 ≤ D + 1) hA he hk.1 hw
  let f := fun θ => u (θ,0)
  have hf := RationalLayer.slice_smooth hu.1 hu.2.1 le_rfl
  obtain ⟨x, hx, _⟩ := (PhaseSpectrumParseval.proof f hf).2.2 1 0 one_pos
  obtain ⟨v, φ, hv, hφ, ht, hpar, _⟩ := dirichlet_limit hD L hA he hL hk f hf x
    (fun j => by simpa only [phaseWeight, zpow_zero, one_smul] using hx j)
  have huv := dirichletLift_unique hA he hn (show DirichletLift A n f u from ⟨hu, hEq, fun _ => rfl⟩) hv
  have hul (θ : Point (D + 1)) : Tendsto (fun t => u (θ,t)) atTop (𝓝 (φ θ)) :=
    (ht θ).congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (huv ht).symm)
  obtain ⟨B, c, hB, hc, hdec⟩ := vertical_bound hA he hk.1 hu hEq
  let F := fun z => fderiv ℝ u z (0,1)
  have hFn : SmoothNear (cylinder (D + 1)) F := RationalLayer.direction_smooth hu.1 _
  have hdiff (s : ℝ) (hs : 0 ≤ s) : (fun θ => φ θ - u (θ,s)) = fun θ => ∫ t in Ioi s, F (θ,t) :=
    funext (tail_difference hu.1 hul hc (fun θ t ht => (hdec θ t ht).1) s hs)
  let ψ : LiftFunction (D + 1) m := fun z => u z - φ z.1 + average φ
  have hψs : SmoothNear (cylinder (D + 1)) ψ := by
    obtain ⟨O, hO, hsub, hu⟩ := hu.1
    exact ⟨O, hO, hsub, (hu.sub (hφ.1.comp contDiff_fst).contDiffOn).add contDiffOn_const⟩
  have hper (t : ℝ) (ht : 0 ≤ t) : Periodic (fun θ => ψ (θ,t)) := fun θ j => by
    simp only [ψ, hu.2.1 t ht θ j, hφ.2 θ j]
  have hgrad (i : Fin (D + 1)) : EqOn (liftDeriv n i ψ) (liftDeriv n i u) (cylinder (D + 1)) := by
    intro z hz
    let a := project n (basis i)
    have ha : inner ℝ n a = 0 := by
      rw [show a = project n (basis i) from rfl, project, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hn]
      ring
    have hconst : (fun r : ℝ => φ (z.1 + r • a)) = fun _ => φ z.1 := by
      funext r
      apply hpar
      rw [inner_add_right, real_inner_smul_right, ha, mul_zero, add_zero]
    have hline : HasDerivAt (fun r : ℝ => z.1 + r • a) a 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add z.1
    have hdφ : HasFDerivAt φ (fderiv ℝ φ z.1) (z.1 + (0 : ℝ) • a) := by
      simpa only [zero_smul, add_zero] using ((hφ.1.differentiable (by simp)) z.1).hasFDerivAt
    have hl : HasDerivAt (fun r : ℝ => φ (z.1 + r • a)) (fderiv ℝ φ z.1 a) 0 :=
      hdφ.comp_hasDerivAt (0 : ℝ) hline
    rw [hconst] at hl
    have hzφ : fderiv ℝ φ z.1 a = 0 := by
      exact hl.unique (hasDerivAt_const (0 : ℝ) (φ z.1))
    have huD := ((RationalLayer.smoothAt hu.1 hz).differentiableAt (by simp)).hasFDerivAt
    have hφD := ((hφ.1.differentiable (by simp)) z.1).hasFDerivAt.comp z
      (ContinuousLinearMap.fst ℝ (Point (D + 1)) ℝ).hasFDerivAt
    have hd := (huD.sub hφD).add_const (average φ)
    change HasFDerivAt ψ _ z at hd
    rw [liftDeriv, hd.fderiv]
    change fderiv ℝ u z _ - fderiv ℝ φ z.1 a = _
    rw [hzφ, sub_zero]
    rfl
  have hFD : LiftFluxData (fun i => liftDeriv n i u) := fun i =>
    ⟨RationalLayer.direction_smooth hu.1 _, TailAux.directionPeriodic hu.1 hu.2.1 _, hu.2.2 i⟩
  have hClass : LiftClass n ψ := ⟨hψs, hper, gradient_jets hψs hFD hgrad⟩
  have hflux (i : Fin (D + 1)) : EqOn (liftFlux A n ψ i) (liftFlux A n u i) (cylinder (D + 1)) := by
    intro z hz
    simp only [liftFlux, fun j => hgrad j hz]
  have hEq' : LiftEquation A n ψ := by
    intro θ t ht
    have heq (i : Fin (D + 1)) : liftDeriv n i (liftFlux A n ψ i) (θ,t) =
        liftDeriv n i (liftFlux A n u i) (θ,t) := by
      unfold liftDeriv
      rw [(openEq (hflux i) (z := (θ,t)) ht).fderiv_eq]
    rw [Finset.sum_congr rfl (fun i _ => heq i)]
    exact hEq θ t ht
  have hae : ∀ᵐ z ∂cylinderMeasure (D + 1), 0 ≤ z.2 :=
    Measure.quasiMeasurePreserving_snd.ae ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono
      fun _ ht => ht.le)
  have hbnd : MemLp ψ ⊤ (cylinderMeasure (D + 1)) := by
    refine memLp_top_of_bound (measurable_near hψs) (‖average φ‖ + B / c) ?_
    filter_upwards [hae] with z hz
    have hh := (tail_parameter_derivative hFn hc hz hdec z.1).2.1
    rw [← hdiff z.2 hz] at hh
    have hexp : Real.exp (-(c * z.2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le hz))
    have hh' : ‖φ z.1 - u z‖ ≤ B / c * Real.exp (-(c * z.2)) := hh
    have hnorm : ‖u z - φ z.1‖ ≤ B / c := by
      rw [norm_sub_rev]
      exact hh'.trans ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (mul_one _))
    change ‖u z - φ z.1 + average φ‖ ≤ _
    exact (norm_add_le (u z - φ z.1) (average φ)).trans (by linarith)
  have hp (i : Fin (D + 1)) :
      MemLp (fun z => fderiv ℝ ψ z (basis i,0)) 2 (cylinderMeasure (D + 1)) := by
    let g := fun z : Point (D + 1) × ℝ => fderiv ℝ ψ z (basis i,0)
    have hm := measurable_near (RationalLayer.direction_smooth hψs (basis i,0))
    apply (memLp_two_iff_integrable_sq_norm hm).2
    have htExp : IntegrableOn (fun t : ℝ => (B / c) ^ 2 * Real.exp (-(2 * c) * t)) (Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < 2 * c)).const_mul _
    let : IsFiniteMeasure (torus (D + 1)) := ⟨by rw [(TorusQuotientMeasure.proof (D + 1)).2]; simp⟩
    have hg : Integrable (fun z : Point (D + 1) × ℝ => (B / c) ^ 2 * Real.exp (-(2 * c) * z.2))
        (cylinderMeasure (D + 1)) := by
      simpa only [one_mul, cylinderMeasure] using (integrable_const (1 : ℝ) (μ := torus (D + 1))).mul_prod htExp
    refine hg.mono' (hm.norm.pow 2) ?_
    filter_upwards [hae] with z hz
    have he : (fun y => ψ (y,z.2)) = fun y => -(∫ t in Ioi z.2, F (y,t)) + average φ := by
      funext y
      change u (y,z.2) - φ y + average φ = _
      rw [← congrFun (hdiff z.2 hz) y, neg_sub]
    have hI := tail_parameter_derivative hFn hc hz hdec z.1
    have hD := (hI.1.neg.add_const (average φ)).fderiv
    change fderiv ℝ (fun y => -(∫ t in Ioi z.2, F (y,t)) + average φ) z.1 = _ at hD
    have h := hI.2.2
    rw [hI.1.fderiv] at h
    have hb : ‖g z‖ ≤ B / c * Real.exp (-(c * z.2)) := by
      rw [show g z = fderiv ℝ (fun y => ψ (y,z.2)) z.1 (basis i) from
        (RationalLayer.slice_fderiv hψs z.1 (basis i) hz).symm, he, hD, neg_apply, norm_neg]
      exact ((ContinuousLinearMap.le_opNorm _ _).trans_eq (by simp [basis])).trans h
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by rw [mul_pow, ← Real.exp_nat_mul]; congr 1; ring_nf)
  have hIφ : Integrable φ (torus (D + 1)) := ((TorusSmoothData.proof _ φ hφ).1 []).2
  have hInt' : Integrable (fun θ => ψ (θ,0)) (torus (D + 1)) :=
    (hInt.sub hIφ).add (integrable_const _)
  have hmean' : average (fun θ => ψ (θ,0)) = 0 := by
    change (∫ θ, (u (θ,0) - φ θ) + average φ ∂torus (D + 1)) = 0
    have hh : (∫ θ, u (θ,0) ∂torus (D + 1)) = 0 := hmean
    change (∫ θ, (((fun y => u (y,0)) - φ) θ + average φ) ∂torus (D + 1)) = 0
    rw [integral_add (hInt.sub hIφ) (integrable_const (average φ))]
    simp only [Pi.sub_apply]
    rw [integral_sub hInt hIφ, integral_const, measureReal_def, (TorusQuotientMeasure.proof (D + 1)).2,
      ENNReal.toReal_one, one_smul, hh]
    change 0 - average φ + average φ = 0
    abel
  refine ⟨ψ, hClass, hEq', hbnd, hp, hInt', hmean', fun θ => ?_⟩
  exact (Finset.sum_congr rfl (fun i _ => congrArg (n i • ·)
    (hflux i (show (θ, (0 : ℝ)) ∈ cylinder (D + 1) from (le_rfl : (0 : ℝ) ≤ 0))))).trans (hbc θ)

end BoundaryLayers.RationalLimit
