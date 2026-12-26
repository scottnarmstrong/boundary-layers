/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.SmallMode
import BoundaryLayers.Proofs.Lift.TailEnergy.TailAux
import BoundaryLayers.Proofs.Lift.Reconstruction.Reconstruction
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.PeriodicParts.Main
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import BoundaryLayers.Proofs.Cell.Fourier.Main
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Skew-potential testing for NOTE §4.
The lifted derivative is SZ17 L570–585 and the skew sign is SZ16 L736–746. -/

open MeasureTheory Set Filter
open scoped ContDiff BigOperators ENNReal Topology
noncomputable section

namespace BoundaryLayers

private abbrev Cyl (d : ℕ) := Point d × ℝ
variable {d m : ℕ}

private theorem lift_curl (n : Point d) {v : LiftFunction d m}
    (hv : SmoothNear (cylinder d) v) (i j : Fin d) {z : Cyl d}
    (hz : 0 ≤ z.2) :
    liftDeriv n i (liftDeriv n j v) z = liftDeriv n j (liftDeriv n i v) z := by
  have hs := TailAux.nearAt hv hz
  have hd (a : Cyl d) : HasFDerivAt (fun y => fderiv ℝ v y a)
      ((ContinuousLinearMap.apply ℝ (Value m) a).comp (fderiv ℝ (fderiv ℝ v) z)) z :=
    (ContinuousLinearMap.apply ℝ (Value m) a).hasFDerivAt.comp z
      ((hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  unfold liftDeriv
  rw [(hd _).fderiv, (hd _).fderiv]
  exact hs.isSymmSndFDerivAt (by simp) _ _

private theorem skew_sum {ι : Type*} [Fintype ι] (S T : ι → ι → ℂ)
    (hs : ∀ i j, S i j = S j i) (ht : ∀ i j, T i j = -T j i) :
    ∑ i, ∑ j, S i j * T i j = 0 := by
  have h : (∑ i, ∑ j, S i j * T i j) = -(∑ i, ∑ j, S i j * T i j) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib, ← neg_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hs j i, ht j i]
    ring
  linear_combination h / 2

private theorem phi_skew {A : Coeff d m} {H : Tensor d m} {χ : Corrector d m}
    {Φ : FluxPotential d m} (hΦ : HasFluxPotential A H χ Φ)
    (i j : Fin d) (y : Point d) (e : PhaseGrad d m) (α : Fin m) :
    phasePhiAct Φ i j y e α = -phasePhiAct Φ j i y e α := by
  change (∑ k, ∑ β, (Φ i j k β y α : ℂ) * e (k, β)) =
    -(∑ k, ∑ β, (Φ j i k β y α : ℂ) * e (k, β))
  simp_rw [(fun k β => (hΦ.1 i j k β).2.2.2.2), Pi.neg_apply,
    PiLp.neg_apply, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib]

private theorem face_normal_zero {A : Coeff d m} {H : Tensor d m} {χ : Corrector d m}
    {Φ : FluxPotential d m} (hΦ : HasFluxPotential A H χ Φ)
    (n y : Point d) (e : PhaseGrad d m) :
    phaseContract n (phaseProbeFace Φ n y e) = 0 := by
  apply PiLp.ext
  intro α
  change (∑ i, (n i : ℂ) * ∑ j, (n j : ℂ) * phasePhiAct Φ j i y e α) = 0
  simp only [Finset.mul_sum, ← mul_assoc]
  exact skew_sum (fun i j => (n i : ℂ) * (n j : ℂ))
    (fun i j => phasePhiAct Φ j i y e α) (fun _ _ => mul_comm _ _)
    (fun i j => phi_skew hΦ j i y e α)

private instance : IsFiniteMeasure (torus d) := ⟨by rw [(TorusQuotientMeasure.proof d).2]; simp⟩

private theorem depth_ae : ∀ᵐ z : Cyl d ∂cylinderMeasure d, 0 < z.2 := by
  rw [cylinderMeasure, Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)]
  exact ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioi

private def SmoothCyl (f : Cyl d → ℂ) : Prop :=
  SmoothNear (cylinder d) f ∧ ∀ t ≥ 0, Periodic (fun y => f (y, t))

private theorem SmoothCyl.mul {f g : Cyl d → ℂ} (hf : SmoothCyl f) (hg : SmoothCyl g) :
    SmoothCyl (fun z => f z * g z) := by
  obtain ⟨⟨U, hU, hsU, hdU⟩, hpU⟩ := hf
  obtain ⟨⟨V, hV, hsV, hdV⟩, hpV⟩ := hg
  exact ⟨⟨U ∩ V, hU.inter hV, subset_inter hsU hsV,
    (hdU.mono inter_subset_left).mul (hdV.mono inter_subset_right)⟩,
    fun t ht y k => by simp only [hpU t ht y k, hpV t ht y k]⟩

private theorem SmoothCyl.add {f g : Cyl d → ℂ} (hf : SmoothCyl f) (hg : SmoothCyl g) :
    SmoothCyl (fun z => f z + g z) := by
  obtain ⟨⟨U, hU, hsU, hdU⟩, hpU⟩ := hf
  obtain ⟨⟨V, hV, hsV, hdV⟩, hpV⟩ := hg
  exact ⟨⟨U ∩ V, hU.inter hV, subset_inter hsU hsV,
    (hdU.mono inter_subset_left).add (hdV.mono inter_subset_right)⟩,
    fun t ht y k => by simp only [hpU t ht y k, hpV t ht y k]⟩

private theorem SmoothCyl.const (c : ℂ) : SmoothCyl (fun _ : Cyl d => c) :=
  ⟨⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩, fun _ _ _ _ => rfl⟩

private theorem SmoothCyl.sum {ι : Type*} (s : Finset ι) (f : ι → Cyl d → ℂ)
    (hf : ∀ i ∈ s, SmoothCyl (f i)) : SmoothCyl (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (SmoothCyl.const (d := d) 0)
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self _ _)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem SmoothCyl.direction {f : Cyl d → ℂ} (hf : SmoothCyl f) (a : Cyl d) :
    SmoothCyl (fun z => fderiv ℝ f z a) :=
  ⟨TailAux.nearDirection hf.1 a, TailAux.directionPeriodic hf.1 hf.2 a⟩

private theorem SmoothCyl.diff {f : Cyl d → ℂ} (hf : SmoothCyl f) {z : Cyl d} (hz : 0 ≤ z.2) :
    DifferentiableAt ℝ f z := (TailAux.nearAt hf.1 hz).differentiableAt (by simp)

private theorem SmoothCyl.face_integrable {f : Cyl d → ℂ} (hf : SmoothCyl f) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun y => f (y, t)) (torus d) :=
  (TorusSmoothData.proof d _ (TailAux.sliceSmooth hf.1 hf.2 ht)).1 [] |>.2

private theorem SmoothCyl.meas {f : Cyl d → ℂ} (hf : SmoothCyl f) :
    AEStronglyMeasurable f (cylinderMeasure d) := by
  have hset : MeasurableSet (cylinder d) := measurableSet_le measurable_const measurable_snd
  have hc : ContinuousOn f (cylinder d) := fun z hz =>
    (TailAux.nearAt hf.1 hz).continuousAt.continuousWithinAt
  have hr := hc.aestronglyMeasurable (μ := cylinderMeasure d) hset
  have ha : ∀ᵐ z ∂cylinderMeasure d, z ∈ cylinder d := depth_ae.mono fun _ h => h.le
  rwa [Measure.restrict_eq_self_of_ae_mem ha] at hr

private theorem deriv_mul_cyl {f g : Cyl d → ℂ} (hf : SmoothCyl f) (hg : SmoothCyl g)
    (a : Cyl d) {z : Cyl d} (hz : 0 ≤ z.2) :
    fderiv ℝ (fun x => f x * g x) z a = fderiv ℝ f z a * g z + f z * fderiv ℝ g z a := by
  rw [fderiv_fun_mul (hf.diff hz) (hg.diff hz)]
  simp [smul_eq_mul, mul_comm, add_comm]

private theorem deriv_sum_cyl {ι : Type*} (f : ι → Cyl d → ℂ) (s : Finset ι)
    (hf : ∀ i ∈ s, SmoothCyl (f i)) (a : Cyl d) {z : Cyl d} (hz : 0 ≤ z.2) :
    fderiv ℝ (fun x => ∑ i ∈ s, f i x) z a = ∑ i ∈ s, fderiv ℝ (f i) z a := by
  rw [fderiv_fun_sum fun i hi => (hf i hi).diff hz]
  simp

private def EnergyCyl (f : Cyl d → ℂ) : Prop :=
  SmoothCyl f ∧ MemLp f 2 (cylinderMeasure d) ∧
    ∀ a : Cyl d, MemLp (fun z => fderiv ℝ f z a) 2 (cylinderMeasure d)

private def BoundedCyl (f : Cyl d → ℂ) : Prop :=
  SmoothCyl f ∧ (∃ C, ∀ z, 0 ≤ z.2 → ‖f z‖ ≤ C) ∧
    ∀ a : Cyl d, ∃ C, ∀ z, 0 ≤ z.2 → ‖fderiv ℝ f z a‖ ≤ C

private theorem bounded_mul_mem {f g : Cyl d → ℂ} (hf : SmoothCyl f) (hg : SmoothCyl g)
    (hb : ∃ C, ∀ z, 0 ≤ z.2 → ‖f z‖ ≤ C) (hm : MemLp g 2 (cylinderMeasure d)) :
    MemLp (fun z => f z * g z) 2 (cylinderMeasure d) := by
  obtain ⟨C, hC⟩ := hb
  apply hm.of_le_mul (hf.mul hg).meas
  filter_upwards [depth_ae (d := d)] with z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC z hz.le) (norm_nonneg _)

private theorem BoundedCyl.mul_energy {f g : Cyl d → ℂ} (hf : BoundedCyl f) (hg : EnergyCyl g) :
    EnergyCyl (fun z => f z * g z) := by
  refine ⟨hf.1.mul hg.1, bounded_mul_mem hf.1 hg.1 hf.2.1 hg.2.1, fun a => ?_⟩
  have h₁ := bounded_mul_mem (hf.1.direction a) hg.1 (hf.2.2 a) hg.2.1
  have h₂ := bounded_mul_mem hf.1 (hg.1.direction a) hf.2.1 (hg.2.2 a)
  apply MemLp.ae_eq _ (h₁.add h₂)
  filter_upwards [depth_ae (d := d)] with z hz
  exact (deriv_mul_cyl hf.1 hg.1 a hz.le).symm

private theorem EnergyCyl.add {f g : Cyl d → ℂ} (hf : EnergyCyl f) (hg : EnergyCyl g) :
    EnergyCyl (fun z => f z + g z) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, fun a => ?_⟩
  apply MemLp.ae_eq _ ((hf.2.2 a).add (hg.2.2 a))
  filter_upwards [depth_ae (d := d)] with z hz
  simp [fderiv_fun_add (hf.1.diff hz.le) (hg.1.diff hz.le)]

private theorem EnergyCyl.sum {ι : Type*} (s : Finset ι) (f : ι → Cyl d → ℂ)
    (hf : ∀ i ∈ s, EnergyCyl (f i)) : EnergyCyl (fun z => ∑ i ∈ s, f i z) := by
  refine ⟨SmoothCyl.sum s f (fun i hi => (hf i hi).1),
    memLp_finsetSum s (fun i hi => (hf i hi).2.1), fun a => ?_⟩
  apply MemLp.ae_eq _ (memLp_finsetSum s (fun i hi => (hf i hi).2.2 a))
  filter_upwards [depth_ae (d := d)] with z hz
  exact (deriv_sum_cyl f s (fun i hi => (hf i hi).1) a hz.le).symm

private theorem integrable_mul_l2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun z => f z * g z) μ := by
  have h : MemLp (f * g) 1 μ := hf.mul hg
  exact memLp_one_iff_integrable.mp h

private def closedCell (d : ℕ) : Set (Point d) :=
  (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)) ⁻¹' (univ.pi fun _ => Icc (0 : ℝ) 1)

private theorem compactCell : IsCompact (closedCell d) :=
  (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)

private theorem cellSubset : cell d ⊆ closedCell d :=
  fun _ hx => mem_univ_pi.mpr fun i => Ico_subset_Icc_self (hx i)

private theorem measurableCell : MeasurableSet (cell d) := by
  rw [show cell d = ⋂ i : Fin d, {x : Point d | x i ∈ Ico (0 : ℝ) 1} by ext x; simp [cell]]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage
    (PiLp.continuous_apply 2 _ i).measurable

private theorem average_deriv {f : Cyl d → ℂ} (hf : SmoothCyl f) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => average (fun y => f (y, s)))
      (average (fun y => fderiv ℝ f (y, t) (0, 1))) t := by
  obtain ⟨V, hV, hsub, hd⟩ := hf.1
  let L := (LinearIsometryEquiv.prodComm ℝ ℝ (Point d)).toContinuousLinearEquiv
  let U : Set ℝ := {s | ∀ y ∈ closedCell d, (y, s) ∈ V}
  let g : ℝ × Point d → ℂ := fun z => f z.swap
  have hU : IsOpen U := isOpen_segmentDomain compactCell (hV.preimage L.continuous)
  have hUt : t ∈ U := fun y _ => hsub ht
  have hnear : SmoothNear (U ×ˢ closedCell d) g := by
    refine ⟨L ⁻¹' V, hV.preimage L.continuous, ?_, ?_⟩
    · rintro ⟨s, y⟩ h
      exact h.1 y h.2
    · exact hd.comp L.contDiff.contDiffOn fun _ h => h
  have h := hasFDerivAt_compactIntegral (μ := volume) compactCell measurableCell cellSubset hU hnear hUt
  have hpartial : Integrable (fun y => partialFirst g (t, y)) (torus d) := by
    have hh : ContinuousOn (fun y => partialFirst g (t,y)) (closedCell d) := by
      have hg : ContDiffOn ℝ ∞ g (L ⁻¹' V) := hd.comp L.contDiff.contDiffOn fun _ h => h
      have hp : ContinuousOn (partialFirst g) (L ⁻¹' V) :=
        ((hg.fderiv_of_isOpen (m := ∞) (hV.preimage L.continuous) (by simp)).clm_comp contDiffOn_const).continuousOn
      exact hp.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => hUt y hy
    exact (hh.integrableOn_compact compactCell).mono_set cellSubset
  have hp (y : Point d) (hy : y ∈ cell d) : partialFirst g (t, y) 1 =
      fderiv ℝ f (y, t) (0, 1) := by
    have hfd := (hd.differentiableOn (by simp) (y,t) (hUt y (cellSubset hy))).differentiableAt
      (hV.mem_nhds (hUt y (cellSubset hy)))
    change fderiv ℝ (f ∘ L) (t,y) (1,0) = _
    rw [fderiv_comp (f := ⇑L) (g := f) (t,y) hfd L.differentiableAt, L.fderiv]
    rfl
  have he : average (fun y => fderiv ℝ f (y,t) (0,1)) =
      (∫ y, partialFirst g (t,y) ∂torus d) 1 := by
    rw [ContinuousLinearMap.integral_apply hpartial]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableCell] with y hy
    exact (hp y hy).symm
  rw [he]
  exact h.hasDerivAt

private theorem average_horizontal_zero {f : Cyl d → ℂ} (hf : SmoothCyl f)
    (a : Point d) {t : ℝ} (ht : 0 ≤ t) :
    average (fun y => fderiv ℝ f (y, t) (a, 0)) = 0 := by
  let u := fun y => f (y,t)
  have hu := TailAux.sliceSmooth hf.1 hf.2 ht
  have hh (y : Point d) : fderiv ℝ f (y,t) (a,0) = fderiv ℝ u y a := by
    let L := ContinuousLinearMap.inl ℝ (Point d) ℝ
    have he : HasFDerivAt (fun x : Point d => (x,t)) L y := (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
    exact (congrArg (fun D : Point d →L[ℝ] ℂ => D a)
      ((hf.diff (z := (y,t)) ht).hasFDerivAt.comp y he).fderiv).symm
  have hh' (y : Point d) : fderiv ℝ u y a = ∑ i, a i • derivCoord i u y := by
    conv_lhs => rw [← sum_basis a]
    simp [derivCoord]
  simp_rw [hh, hh']
  unfold average
  have hi := TorusAverageDeriv.proof d u hu
  rw [integral_finsetSum _ (fun i _ => show Integrable (fun y => a i • derivCoord i u y) (torus d) from (hi i).1.smul (a i))]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_smul, ← average, (hi i).2, smul_zero]

private theorem average_lift_deriv {f : Cyl d → ℂ} (hf : SmoothCyl f)
    (n : Point d) (i : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    average (fun y => liftDeriv n i f (y,t)) =
      -n i • average (fun y => fderiv ℝ f (y,t) (0,1)) := by
  have h (y : Point d) : liftDeriv n i f (y,t) =
      fderiv ℝ f (y,t) (project n (basis i),0) + (-n i) • fderiv ℝ f (y,t) (0,1) := by
    unfold liftDeriv
    rw [show ((project n (basis i), -n i) : Cyl d) =
      (project n (basis i),0) + (-n i) • ((0,1) : Cyl d) by ext <;> simp, map_add, map_smul]
  simp_rw [h]
  unfold average
  rw [integral_add ((hf.direction (project n (basis i),0)).face_integrable ht)
    (show Integrable (fun y => (-n i) • fderiv ℝ f (y,t) (0,1)) (torus d) from
      ((hf.direction (0,1)).face_integrable ht).smul (-n i)), integral_smul,
    ← average, average_horizontal_zero hf _ ht, zero_add]

private theorem integral_divergence {F : Fin d → Cyl d → ℂ} (hF : ∀ i, SmoothCyl (F i))
    (n : Point d) (hdiv : Integrable (fun z => ∑ i, liftDeriv n i (F i) z) (cylinderMeasure d))
    (hface : Integrable (fun t => ∑ i, n i • average (fun y => F i (y,t)))
      (volume.restrict (Ioi (0 : ℝ)))) :
    (∫ z, ∑ i, liftDeriv n i (F i) z ∂cylinderMeasure d) =
      ∑ i, n i • average (fun y => F i (y,0)) := by
  let g := fun t => ∑ i, n i • average (fun y => F i (y,t))
  let D := fun z => ∑ i, liftDeriv n i (F i) z
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt g (-(average fun y => D (y,t))) t := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (average_deriv (hF i) ht).const_smul (n i)
    convert h using 1
    change -(∫ y, ∑ i, liftDeriv n i (F i) (y,t) ∂torus d) = _
    rw [integral_finsetSum _ (fun i _ => show Integrable (fun y => liftDeriv n i (F i) (y,t)) (torus d) from ((hF i).direction _).face_integrable ht)]
    change -(∑ i, average (fun y => liftDeriv n i (F i) (y,t))) = _
    simp_rw [average_lift_deriv (hF _) n _ ht, neg_smul, Finset.sum_neg_distrib, neg_neg]
  have hi : Integrable (fun t => -(average fun y => D (y,t))) (volume.restrict (Ioi (0 : ℝ))) :=
    hdiv.integral_prod_right.neg
  have hl := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun t ht => hd t ht.le) hi hface
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t ht => hd t ht) hi hl
  rw [integral_neg, zero_sub, neg_inj] at h
  exact (integral_prod_symm _ hdiv).trans h

private theorem real_coord_smooth {v : LiftFunction d m} (hv : SmoothNear (cylinder d) v)
    (hp : ∀ t ≥ 0, Periodic (fun y => v (y,t))) (α : Fin m) :
    SmoothCyl (fun z => (v z α : ℂ)) := by
  obtain ⟨U,hU,hs,hd⟩ := hv
  let L : Value m →L[ℝ] ℂ := Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin m => ℝ) α)
  exact ⟨⟨U,hU,hs,L.contDiff.comp_contDiffOn hd⟩, fun t ht y k => congrArg (fun x : Value m => (x α : ℂ)) (hp t ht y k)⟩

private theorem real_coord_deriv {v : LiftFunction d m} (hv : SmoothNear (cylinder d) v)
    (α : Fin m) {z : Cyl d} (hz : 0 ≤ z.2) (a : Cyl d) :
    fderiv ℝ (fun x => (v x α : ℂ)) z a = ((fderiv ℝ v z a) α : ℂ) := by
  let L : Value m →L[ℝ] ℂ := Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin m => ℝ) α)
  change fderiv ℝ (L ∘ v) z a = _
  rw [fderiv_comp z L.differentiableAt ((TailAux.nearAt hv hz).differentiableAt (by simp)), L.fderiv]
  rfl

private theorem grad_energy {n : Point d} {v : LiftFunction d m} (hv : LiftClass n v)
    (i : Fin d) (α : Fin m) : EnergyCyl (fun z => (liftDeriv n i v z α : ℂ)) := by
  let w := liftDeriv n i v
  have hw : SmoothNear (cylinder d) w := TailAux.nearDirection hv.1 _
  have hp := TailAux.directionPeriodic hv.1 hv.2.1 (project n (basis i), -n i)
  have hs := real_coord_smooth hw hp α
  let L : Value m →L[ℝ] ℂ := Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin m => ℝ) α)
  refine ⟨hs, ?_, fun a => ?_⟩
  · let M := (continuousMultilinearCurryFin0 ℝ (Cyl d) (Value m)).toContinuousLinearEquiv
    have h := (L.comp M.toContinuousLinearMap).comp_memLp' (hv.2.2 i 0)
    simpa [M,L,Function.comp_def, w] using h
  · let M := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Cyl d) (Value m) (fun _ => a)
    have h := (L.comp M).comp_memLp' (hv.2.2 i 1)
    apply MemLp.ae_eq _ h
    filter_upwards [depth_ae (d := d)] with z hz
    rw [real_coord_deriv hw α hz.le]
    simp [L,M, iteratedFDeriv_one_apply, w]

private def shiftCLM (n : Point d) : Cyl d →L[ℝ] Point d :=
  ContinuousLinearMap.fst ℝ _ _ - (ContinuousLinearMap.snd ℝ (Point d) ℝ).smulRight n

private theorem shift_apply (n : Point d) (z : Cyl d) : shiftCLM n z = z.1 - z.2 • n := rfl

private theorem shifted_bounded {f : Point d → ℂ} (hf : TorusSmooth f) (n : Point d) :
    BoundedCyl (fun z => f (z.1 - z.2 • n)) := by
  let L := shiftCLM n
  have hs : SmoothCyl (f ∘ L) := ⟨⟨univ,isOpen_univ,subset_univ _,
    (hf.1.comp L.contDiff).contDiffOn⟩, fun t ht y k => by
    change f (y + lattice k - t • n) = f (y - t • n)
    rw [show y + lattice k - t • n = (y - t • n) + lattice k by abel, hf.2]⟩
  obtain ⟨C, _, hC⟩ := (TorusSmoothData.proof d f hf).2 0
  refine ⟨hs, ⟨C, fun z _ => hC [] (by simp) _⟩, fun a => ?_⟩
  let g := fun y => fderiv ℝ f y (L a)
  have hg : TorusSmooth g := by
    have he (k : Fin d → ℤ) : (fun y => f (y + lattice k)) = f := funext fun y => hf.2 y k
    refine ⟨(hf.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, fun y k => ?_⟩
    exact congrArg (fun P : Point d →L[ℝ] ℂ => P (L a))
      ((fderiv_comp_add_right (f := f) (x := y) (lattice k)).symm.trans (congrArg (fun w => fderiv ℝ w y) (he k)))
  obtain ⟨B, _, hB⟩ := (TorusSmoothData.proof d g hg).2 0
  refine ⟨B, fun z _ => ?_⟩
  change ‖fderiv ℝ (f ∘ L) z a‖ ≤ B
  rw [fderiv_comp z (hf.1.differentiable (by simp) _) L.differentiableAt, L.fderiv]
  exact hB [] (by simp) (L z)

private theorem scalar_torus {f : Point d → Value m} (hf : TorusSmooth f) (α : Fin m) :
    TorusSmooth (fun y => (f y α : ℂ)) := by
  let L : Value m →L[ℝ] ℂ := Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin m => ℝ) α)
  exact ⟨L.contDiff.comp hf.1, fun y k => congrArg (fun x : Value m => (x α : ℂ)) (hf.2 y k)⟩

private theorem depth_energy {f : ℝ → ℂ} (hs : SmoothNear (Ici (0 : ℝ)) f)
    (hm : MemLp f 2 (volume.restrict (Ioi (0 : ℝ))))
    (hd : MemLp (deriv f) 2 (volume.restrict (Ioi (0 : ℝ)))) :
    EnergyCyl (fun z : Cyl d => f z.2) := by
  obtain ⟨U,hU,hsU,hdf⟩ := hs
  let L := ContinuousLinearMap.snd ℝ (Point d) ℝ
  refine ⟨⟨⟨L ⁻¹' U,hU.preimage L.continuous,fun z hz => hsU hz,
    hdf.comp L.contDiff.contDiffOn fun _ h => h⟩,fun _ _ _ _ => rfl⟩,
    hm.comp_snd (torus d), fun a => ?_⟩
  apply MemLp.ae_eq _ ((hd.comp_snd (torus d)).const_smul a.2)
  filter_upwards [depth_ae (d := d)] with z hz
  have hdiff := (hdf.differentiableOn (by simp) z.2 (hsU hz.le)).differentiableAt (hU.mem_nhds (hsU hz.le))
  change a.2 • deriv f z.2 = fderiv ℝ (f ∘ L) z a
  rw [fderiv_comp (f := ⇑L) z hdiff L.differentiableAt, L.fderiv]
  exact (fderiv_eq_smul_deriv a.2).symm

private theorem complex_coord_deriv {ι : Type} [Fintype ι] {f : Cyl d → PhaseVec ι}
    (hf : ∀ α, SmoothCyl (fun x => f x α)) (a : Cyl d) {z : Cyl d} (hz : 0 ≤ z.2) (α : ι) :
    fderiv ℝ (fun x => f x α) z a = fderiv ℝ f z a α := by
  let L : PhaseVec ι →L[ℝ] ℂ := PiLp.proj 2 (fun _ : ι => ℂ) α
  have hd : DifferentiableAt ℝ f z := (differentiableAt_piLp 2).2 fun j => (hf j).diff hz
  change fderiv ℝ (L ∘ f) z a = _
  rw [fderiv_comp z L.differentiableAt hd, L.fderiv]
  rfl

private theorem depth_coord {ι : Type} [Fintype ι] {f : ℝ → PhaseVec ι}
    (hs : SmoothNear (Ici (0 : ℝ)) f) (hm : MemLp f 2 (volume.restrict (Ioi (0 : ℝ))))
    (hd : MemLp (deriv f) 2 (volume.restrict (Ioi (0 : ℝ)))) (α : ι) :
    EnergyCyl (fun z : Cyl d => f z.2 α) := by
  let L : PhaseVec ι →L[ℝ] ℂ := PiLp.proj 2 (fun _ : ι => ℂ) α
  obtain ⟨U,hU,hsub,hU'⟩ := hs
  apply depth_energy ⟨U,hU,hsub,L.contDiff.comp_contDiffOn hU'⟩ (L.comp_memLp' hm)
  apply MemLp.ae_eq _ (L.comp_memLp' hd)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have h : DifferentiableAt ℝ f t := (hU'.differentiableOn (by simp) t (hsub ht.le)).differentiableAt
    (hU.mem_nhds (hsub ht.le))
  exact (L.hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).deriv.symm

private theorem probeE_smooth {n : Point d} {k : PhaseMode d} {u : ℝ → PhaseVec (Fin m)}
    (hu : SmoothNear (Ici (0 : ℝ)) u) : SmoothNear (Ici (0 : ℝ)) (phaseProbeE n k u) := by
  obtain ⟨U,hU,hsub,hd⟩ := hu
  refine ⟨U,hU,hsub,(contDiffOn_piLp 2).2 fun a => ?_⟩
  have hh := hd.deriv_of_isOpen hU (m := ∞) (by simp)
  change ContDiffOn ℝ ∞ (fun t => Complex.I * ((project n (phaseFreq k) a.1 : ℂ) * u t a.2) -
    (n a.1 : ℂ) * deriv u t a.2) U
  exact (contDiffOn_const.mul (contDiffOn_const.mul ((contDiffOn_piLp 2).1 hd a.2))).sub
    (contDiffOn_const.mul ((contDiffOn_piLp 2).1 hh a.2))

private theorem probe_deriv_mem {H : Tensor d m} {n : Point d} {k : PhaseMode d}
    {u : ℝ → PhaseVec (Fin m)} (hn : ‖n‖ = 1) (hu : PhaseProbe H n k u) :
    MemLp (deriv u) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have hn0 : n ≠ 0 := by intro h; simp [h] at hn
  obtain ⟨i, hi⟩ : ∃ i : Fin d, n i ≠ 0 := by
    by_contra! h
    exact hn0 (PiLp.ext fun i => h i)
  apply MemLp.of_eval_piLp
  intro α
  have h₁ := (hu.2.1.eval_piLp α).const_mul (Complex.I * (project n (phaseFreq k) i : ℂ))
  have h₂ := hu.2.2.1.eval_piLp (i,α)
  apply MemLp.ae_eq _ ((h₁.sub h₂).const_mul ((n i : ℂ)⁻¹))
  apply ae_of_all
  intro t
  change (n i : ℂ)⁻¹ * (Complex.I * (project n (phaseFreq k) i : ℂ) * u t α -
    phaseProbeE n k u t (i,α)) = deriv u t α
  simp only [phaseProbeE, PiLp.sub_apply, PiLp.smul_apply, phaseNormal, smul_eq_mul]
  have hn' : (n i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi
  field_simp
  ring

private theorem character_bounded (k : PhaseMode d) : BoundedCyl (fun z : Cyl d => cellCharacter k z.1) := by
  simpa using shifted_bounded (TorusCharacterCalc.proof d k).1 (0 : Point d)

private theorem probe_field_energy {H : Tensor d m} {n : Point d} {k : PhaseMode d}
    {u : ℝ → PhaseVec (Fin m)} (hn : ‖n‖ = 1) (hu : PhaseProbe H n k u) (α : Fin m) :
    EnergyCyl (fun z => phaseProbeField k u z α) := by
  exact (character_bounded k).mul_energy (depth_coord hu.1 hu.2.1 (probe_deriv_mem hn hu) α)

private theorem probe_gradient_energy {H : Tensor d m} {n : Point d} {k : PhaseMode d}
    {u : ℝ → PhaseVec (Fin m)} (hu : PhaseProbe H n k u) (a : Fin d × Fin m) :
    EnergyCyl (fun z => phaseProbeGradient n k u z a) :=
  (character_bounded k).mul_energy (depth_coord (probeE_smooth hu.1) hu.2.2.1 hu.2.2.2.1 a)

private theorem coeff_bounded {A : Coeff d m} (hA : SmoothCoefficients A) (n : Point d)
    (i j : Fin d) (α β : Fin m) : BoundedCyl (fun z => (A (z.1 - z.2 • n) i j α β : ℂ)) :=
  shifted_bounded ⟨Complex.ofRealCLM.contDiff.comp (hA.2 i j α β),
    fun y k => congrArg (fun B : Tensor d m => (B i j α β : ℂ)) (hA.1 y k)⟩ n

private theorem flux_energy {A : Coeff d m} (hA : SmoothCoefficients A) {n : Point d}
    {v : LiftFunction d m} (hv : LiftClass n v) (i : Fin d) (α : Fin m) :
    EnergyCyl (fun z => (liftFlux A n v i z α : ℂ)) := by
  simp only [liftFlux, vec, PiLp.toLp_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  exact EnergyCyl.sum Finset.univ _ fun j _ => EnergyCyl.sum Finset.univ _ fun β _ =>
    (coeff_bounded hA n i j α β).mul_energy (grad_energy hv j β)

private theorem chi_energy {A : Coeff d m} {χ : Corrector d m} (hχ : IsCorrector A χ)
    {n : Point d} {e : Cyl d → PhaseGrad d m} (he : ∀ a, EnergyCyl (fun z => e z a)) (α : Fin m) :
    EnergyCyl (fun z => phaseChiAct χ (z.1 - z.2 • n) (e z) α) := by
  unfold phaseChiAct
  exact EnergyCyl.sum Finset.univ _ fun j _ => EnergyCyl.sum Finset.univ _ fun β _ =>
    (shifted_bounded (scalar_torus ⟨(hχ j β).1,(hχ j β).2.1⟩ α) n).mul_energy (he (j,β))

private theorem phi_energy {A : Coeff d m} {H : Tensor d m} {χ : Corrector d m}
    {Φ : FluxPotential d m} (hΦ : HasFluxPotential A H χ Φ)
    {n : Point d} {e : Cyl d → PhaseGrad d m} (he : ∀ a, EnergyCyl (fun z => e z a))
    (i j : Fin d) (α : Fin m) :
    EnergyCyl (fun z => phasePhiAct Φ i j (z.1 - z.2 • n) (e z) α) := by
  unfold phasePhiAct
  exact EnergyCyl.sum Finset.univ _ fun k _ => EnergyCyl.sum Finset.univ _ fun β _ =>
    (shifted_bounded (scalar_torus ⟨(hΦ.1 i j k β).1,(hΦ.1 i j k β).2.1⟩ α) n).mul_energy (he (k,β))

private theorem tensor_energy (H : Tensor d m) {e : Cyl d → PhaseGrad d m}
    (he : ∀ a, EnergyCyl (fun z => e z a)) (a : Fin d × Fin m) :
    EnergyCyl (fun z => phaseTensor H (e z) a) := by
  unfold phaseTensor
  exact EnergyCyl.sum Finset.univ _ fun j _ => EnergyCyl.sum Finset.univ _ fun β _ =>
    (shifted_bounded ⟨contDiff_const, fun _ _ => rfl⟩ (0 : Point d)
      (f := fun _ => (H a.1 j a.2 β : ℂ))).mul_energy (he (j,β))

private theorem integral_products {ι : Type} [Fintype ι] (n : Point d)
    {f g : Fin d → ι → Cyl d → ℂ} (hf : ∀ i a, EnergyCyl (f i a)) (hg : ∀ i a, EnergyCyl (g i a)) :
    (∫ z, ∑ i, ∑ a, (liftDeriv n i (f i a) z * g i a z + f i a z * liftDeriv n i (g i a) z)
        ∂cylinderMeasure d) =
      average (fun y => ∑ i, ∑ a, (n i : ℂ) * f i a (y,0) * g i a (y,0)) := by
  let F : Fin d → Cyl d → ℂ := fun i z => ∑ a, f i a z * g i a z
  have hF (i : Fin d) : SmoothCyl (F i) := SmoothCyl.sum _ _ fun a _ => (hf i a).1.mul (hg i a).1
  have hD (z : Cyl d) (hz : 0 ≤ z.2) : (∑ i, liftDeriv n i (F i) z) =
      ∑ i, ∑ a, (liftDeriv n i (f i a) z * g i a z + f i a z * liftDeriv n i (g i a) z) := by
    apply Finset.sum_congr rfl
    intro i _
    unfold liftDeriv F
    rw [deriv_sum_cyl _ _ (fun a _ => (hf i a).1.mul (hg i a).1) _ hz]
    exact Finset.sum_congr rfl fun a _ => deriv_mul_cyl (hf i a).1 (hg i a).1 _ hz
  have hI (i : Fin d) : Integrable (F i) (cylinderMeasure d) :=
    integrable_finsetSum _ fun a _ => integrable_mul_l2 (hf i a).2.1 (hg i a).2.1
  have hdiv : Integrable (fun z => ∑ i, liftDeriv n i (F i) z) (cylinderMeasure d) := by
    apply (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ =>
      (integrable_mul_l2 ((hf i a).2.2 (project n (basis i),-n i)) (hg i a).2.1).add
        (integrable_mul_l2 (hf i a).2.1 ((hg i a).2.2 (project n (basis i),-n i)))).congr
    filter_upwards [depth_ae (d := d)] with z hz
    exact (hD z hz.le).symm
  have hface : Integrable (fun t => ∑ i, n i • average (fun y => F i (y,t)))
      (volume.restrict (Ioi (0 : ℝ))) :=
    integrable_finsetSum _ fun i _ => show Integrable (fun t => n i • average (fun y => F i (y,t))) _ from
      (hI i).integral_prod_right.smul (n i)
  have h := integral_divergence hF n hdiv hface
  rw [integral_congr_ae (depth_ae.mono fun z hz => hD z hz.le)] at h
  rw [h]
  unfold average
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => show Integrable (fun y => (n i : ℂ) * F i (y,0)) (torus d) from
    ((hF i).face_integrable le_rfl).const_mul _)]
  simp [integral_const_mul, Complex.real_smul]

private theorem adjoint_smooth {A : Coeff d m} (hA : SmoothCoefficients A) : SmoothCoefficients (adjoint A) :=
  ⟨fun y k => congrArg (fun B : Tensor d m => fun i j => (B j i).transpose) (hA.1 y k), fun i j α β => hA.2 j i β α⟩

private theorem actual_green {A : Coeff d m} (hA : SmoothCoefficients A) {n : Point d}
    {v : LiftFunction d m} (hv : LiftClass n v) (he : LiftEquation A n v)
    {W : Cyl d → PhaseVec (Fin m)} (hW : ∀ α, EnergyCyl (fun z => W z α)) :
    (∫ z, inner ℂ (phaseLiftE n v z) (phaseTensor (adjoint A (z.1 - z.2 • n))
      (WithLp.toLp 2 (fun a : Fin d × Fin m => liftDeriv n a.1 W z a.2))) ∂cylinderMeasure d) =
      average (fun y => inner ℂ (phaseComplex (traceFlux A n v y)) (W (y,0))) := by
  let Q := fun i α z => (liftFlux A n v i z α : ℂ)
  have h := integral_products n (f := Q) (g := fun _ α z => W z α)
    (flux_energy hA hv) (fun _ α => hW α)
  have hdiv (z : Cyl d) (hz : 0 < z.2) (α : Fin m) : ∑ i, liftDeriv n i (Q i α) z = 0 := by
    have hh (i : Fin d) : liftDeriv n i (Q i α) z = (liftDeriv n i (liftFlux A n v i) z α : ℂ) :=
      real_coord_deriv (TailAux.fluxNear hA hv i) α hz.le _
    simp_rw [hh, ← Complex.ofReal_sum]
    obtain ⟨y,t⟩ := z
    have h := congrArg (PiLp.proj 2 (fun _ : Fin m => ℝ) α : Value m →L[ℝ] ℝ) (he y t hz)
    simpa only [map_sum, map_zero, PiLp.proj_apply, Complex.ofReal_zero] using congrArg Complex.ofReal h
  have hp (z : Cyl d) (hz : 0 < z.2) :
      (∑ i, ∑ α, (liftDeriv n i (Q i α) z * W z α + Q i α z * liftDeriv n i (fun x => W x α) z)) =
      inner ℂ (phaseLiftE n v z) (phaseTensor (adjoint A (z.1-z.2 • n))
        (WithLp.toLp 2 (fun a : Fin d × Fin m => liftDeriv n a.1 W z a.2))) := by
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i α => liftDeriv n i (Q i α) z * W z α)]
    simp_rw [← Finset.sum_mul, hdiv z hz, zero_mul, Finset.sum_const_zero, zero_add]
    simp_rw [liftDeriv, complex_coord_deriv (fun α => (hW α).1) _ hz.le]
    let D := fun (a : Fin d × Fin m) => fderiv ℝ W z (project n (basis a.1), -n a.1) a.2
    let E := fun (a : Fin d × Fin m) => (liftDeriv n a.1 v z a.2 : ℂ)
    let T := fun (a b : Fin d × Fin m) => (A (z.1-z.2 • n) a.1 b.1 a.2 b.2 : ℂ)
    change (∑ i, ∑ α, Q i α z * D (i,α)) = _
    have hQ (i : Fin d) (α : Fin m) : Q i α z = ∑ b : Fin d × Fin m, T (i,α) b * E b := by
      change (↑(∑ j, ∑ β, A (z.1-z.2 • n) i j α β * liftDeriv n j v z β) : ℂ) = _
      simp [T,E,Fintype.sum_prod_type]
    simp_rw [hQ]
    rw [← Fintype.sum_prod_type (f := fun a : Fin d × Fin m => (∑ b, T a b * E b) * D a)]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    change (∑ b, ∑ a, T a b * E b * D a) = inner ℂ _ _
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro b _
    change (∑ a, T a b * E b * D a) = (∑ i, ∑ α, T (i,α) b * D (i,α)) * (starRingEnd ℂ) (E b)
    rw [show (starRingEnd ℂ) (E b) = E b from Complex.conj_ofReal _, ← Fintype.sum_prod_type (f := fun a : Fin d × Fin m => T a b * D a), Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [integral_congr_ae (depth_ae.mono fun z hz => hp z hz)] at h
  rw [h]
  congr 1
  funext y
  rw [PiLp.inner_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  have hh : (traceFlux A n v y α : ℂ) = ∑ i, (n i : ℂ) * Q i α (y,0) := by
    change (↑((∑ i, n i • liftFlux A n v i (y,0)) α) : ℂ) = _
    let L : Value m →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m => ℝ) α
    change (↑(L (∑ i, n i • liftFlux A n v i (y,0))) : ℂ) = _
    simp [L,Q]
  change (∑ i, (n i : ℂ) * Q i α (y,0) * W (y,0) α) = W (y,0) α * (starRingEnd ℂ) (traceFlux A n v y α : ℂ)
  rw [Complex.conj_ofReal, hh, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem skew_green {A : Coeff d m} {H : Tensor d m} {χ : Corrector d m}
    {Φ : FluxPotential d m} (hΦ : HasFluxPotential A H χ Φ) {n : Point d}
    {v : LiftFunction d m} (hv : LiftClass n v) {e : Cyl d → PhaseGrad d m}
    (he : ∀ a, EnergyCyl (fun z => e z a)) :
    (∫ z, inner ℂ (phaseLiftE n v z) (WithLp.toLp 2 (fun a : Fin d × Fin m =>
      ∑ l, liftDeriv n l (fun x => phasePhiAct Φ l a.1 (x.1 - x.2 • n) (e x)) z a.2))
      ∂cylinderMeasure d) =
      average (fun y => inner ℂ (phaseLiftE n v (y,0) - phaseNormal n (phaseContract n (phaseLiftE n v (y,0))))
        (phaseProbeFace Φ n y (e (y,0)))) := by
  let E := fun (a : Fin d × Fin m) z => (liftDeriv n a.1 v z a.2 : ℂ)
  let P := fun l (a : Fin d × Fin m) z => phasePhiAct Φ l a.1 (z.1-z.2 • n) (e z) a.2
  have hP (l : Fin d) (a : Fin d × Fin m) : EnergyCyl (P l a) := phi_energy hΦ he l a.1 a.2
  have h := integral_products n (f := fun _ a => E a) (g := P)
    (fun _ a => grad_energy hv a.1 a.2) hP
  have hc (z : Cyl d) (hz : 0 ≤ z.2) : ∑ l, ∑ a, liftDeriv n l (E a) z * P l a z = 0 := by
    have he' (l i : Fin d) (α : Fin m) : liftDeriv n l (E (i,α)) z =
        liftDeriv n i (E (l,α)) z := by
      change liftDeriv n l (fun z => (liftDeriv n i v z α : ℂ)) z = _
      rw [show liftDeriv n l (fun z => (liftDeriv n i v z α : ℂ)) z =
        (liftDeriv n l (liftDeriv n i v) z α : ℂ) from real_coord_deriv (TailAux.nearDirection hv.1 _) α hz _,
        show liftDeriv n i (E (l,α)) z = (liftDeriv n i (liftDeriv n l v) z α : ℂ) from
          real_coord_deriv (TailAux.nearDirection hv.1 _) α hz _, lift_curl n hv.1 l i hz]
    simp only [Fintype.sum_prod_type]
    calc
      _ = ∑ l, ∑ α, ∑ i, liftDeriv n l (E (i,α)) z * P l (i,α) z :=
        Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = ∑ α, ∑ l, ∑ i, liftDeriv n l (E (i,α)) z * P l (i,α) z := Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero fun α _ => skew_sum (fun l i => liftDeriv n l (E (i,α)) z)
        (fun l i => P l (i,α) z) (fun l i => he' l i α) fun l i => phi_skew hΦ l i _ _ α
  have hp (z : Cyl d) (hz : 0 < z.2) :
      (∑ l, ∑ a, (liftDeriv n l (E a) z * P l a z + E a z * liftDeriv n l (P l a) z)) =
      inner ℂ (phaseLiftE n v z) (WithLp.toLp 2 (fun a : Fin d × Fin m =>
      ∑ l, liftDeriv n l (fun x => phasePhiAct Φ l a.1 (x.1-x.2 • n) (e x)) z a.2)) := by
    simp_rw [Finset.sum_add_distrib, hc z hz.le, zero_add]
    rw [Finset.sum_comm]
    simp only [PiLp.inner_apply, RCLike.inner_apply, phaseLiftE, Complex.conj_ofReal, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_congr rfl fun l _ => by
      unfold liftDeriv P E
      rw [complex_coord_deriv (fun α => (hP l (a.1,α)).1) _ hz.le]
      simp only [liftDeriv]
      ring
  rw [integral_congr_ae (depth_ae.mono fun z hz => hp z hz)] at h
  rw [h]
  congr 1
  funext y
  have hnorm := face_normal_zero hΦ n y (e (y,0))
  have horth (q : PhaseVec (Fin m)) : inner ℂ (phaseNormal n q) (phaseProbeFace Φ n y (e (y,0))) = 0 := by
    have hh : inner ℂ (phaseNormal n q) (phaseProbeFace Φ n y (e (y,0))) =
        inner ℂ q (phaseContract n (phaseProbeFace Φ n y (e (y,0)))) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, phaseNormal, phaseContract,
        map_mul, Complex.conj_ofReal, Fintype.sum_prod_type, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hh, hnorm, inner_zero_right]
  rw [inner_sub_left, horth, sub_zero]
  simp only [PiLp.inner_apply, RCLike.inner_apply, phaseLiftE, phaseProbeFace,
    Complex.conj_ofReal, Finset.sum_mul, zero_smul, sub_zero, P, E]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem tensor_mode (H : Tensor d m) (n : Point d) (k : PhaseMode d)
    (u : ℝ → PhaseVec (Fin m)) (z : Cyl d) (a : Fin d × Fin m) :
    phaseTensor H (phaseProbeGradient n k u z) a =
      cellCharacter k z.1 * phaseTensor H (phaseProbeE n k u z.2) a := by
  change (∑ j, ∑ β, (H a.1 j a.2 β : ℂ) * (cellCharacter k z.1 * phaseProbeE n k u z.2 (j,β))) = _
  simp only [phaseTensor, PiLp.toLp_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem tensor_near (H : Tensor d m) {n : Point d} {k : PhaseMode d}
    {u : ℝ → PhaseVec (Fin m)} (hu : SmoothNear (Ici (0 : ℝ)) u) :
    SmoothNear (Ici (0 : ℝ)) (fun t => phaseTensor H (phaseProbeE n k u t)) := by
  obtain ⟨U,hU,hsub,hd⟩ := probeE_smooth (n := n) (k := k) hu
  refine ⟨U,hU,hsub,(contDiffOn_piLp 2).2 fun a => ?_⟩
  change ContDiffOn ℝ ∞ (fun t => ∑ j, ∑ β, (H a.1 j a.2 β : ℂ) * phaseProbeE n k u t (j,β)) U
  exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ =>
    contDiffOn_const.mul ((contDiffOn_piLp 2).1 hd (j,β))

private theorem mode_deriv {F : ℝ → PhaseGrad d m} (hF : SmoothNear (Ici (0 : ℝ)) F)
    (n : Point d) (k : PhaseMode d) (i : Fin d) (a : Fin d × Fin m) {z : Cyl d} (hz : 0 ≤ z.2) :
    liftDeriv n i (fun x => cellCharacter k x.1 * F x.2 a) z =
      cellCharacter k z.1 * (Complex.I * (project n (phaseFreq k) i : ℂ) * F z.2 a -
        (n i : ℂ) * deriv F z.2 a) := by
  obtain ⟨U,hU,hsub,hd⟩ := hF
  let L := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin d × Fin m => ℂ) a
  let P := ContinuousLinearMap.fst ℝ (Point d) ℝ
  let R := ContinuousLinearMap.snd ℝ (Point d) ℝ
  have hfd := (hd.differentiableOn (by simp) z.2 (hsub hz)).differentiableAt (hU.mem_nhds (hsub hz))
  have hC := ((TorusCharacterCalc.proof d k).1.1.differentiable (by simp) z.1).hasFDerivAt.comp z P.hasFDerivAt
  have hD := (L.hasFDerivAt.comp z.2 hfd.hasFDerivAt).comp z R.hasFDerivAt
  unfold liftDeriv
  change fderiv ℝ ((cellCharacter k ∘ Prod.fst) * ((L ∘ F) ∘ Prod.snd)) z _ = _
  rw [(hC.mul hD).fderiv]
  change cellCharacter k z.1 * fderiv ℝ F z.2 (-n i) a +
    F z.2 a * fderiv ℝ (cellCharacter k) z.1 (project n (basis i)) = _
  rw [(TorusCharacterCalc.proof d k).2.2, fderiv_eq_smul_deriv]
  have hb : cellSymbol k (project n (basis i)) = Complex.I * (project n (phaseFreq k) i : ℂ) := by
    unfold cellSymbol phaseFreq
    have hh : inner ℝ (lattice k) (project n (basis i)) = project n (lattice k) i :=
      (project_symmetric n (lattice k) (basis i)).trans ((real_inner_comm _ _).trans (inner_basis_left _ _))
    rw [hh]
    have he : project n ((2 * Real.pi) • lattice k) = (2 * Real.pi) • project n (lattice k) := by
      simp [project, inner_smul_right, smul_sub, smul_smul, mul_comm]
    rw [he]
    simp [mul_comm]
  rw [hb]
  simp [Complex.real_smul]
  ring

private theorem tensor_div {H : Tensor d m} {n : Point d} {k : PhaseMode d}
    {u : ℝ → PhaseVec (Fin m)} (hu : PhaseProbe H n k u) {z : Cyl d} (hz : 0 < z.2) (α : Fin m) :
    ∑ i, liftDeriv n i (fun x => phaseTensor H (phaseProbeGradient n k u x) (i,α)) z = 0 := by
  let F := fun t => phaseTensor H (phaseProbeE n k u t)
  simp_rw [tensor_mode, mode_deriv (tensor_near H hu.1) n k _ _ hz.le, ← Finset.mul_sum]
  have hh := congrArg (fun w : PhaseVec (Fin m) => w α) (hu.2.2.2.2 z.2 hz)
  change Complex.I * (∑ i, (project n (phaseFreq k) i : ℂ) * F z.2 (i,α)) =
    ∑ i, (n i : ℂ) * deriv F z.2 (i,α) at hh
  simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_sub_distrib]
  change cellCharacter k z.1 * (Complex.I * (∑ i, (project n (phaseFreq k) i : ℂ) * F z.2 (i,α)) - ∑ i, (n i : ℂ) * deriv F z.2 (i,α)) = 0
  rw [hh, sub_self, mul_zero]

private theorem tangential_symbol_ne {n : Point d} (hn : Diophantine n) {k : PhaseMode d} (hk : k ≠ 0) :
    cellSymbol (-k) (project n (phaseFreq k)) ≠ 0 := by
  have hl : lattice k ≠ 0 := by
    intro h
    apply hk
    funext i
    have hi : (k i : ℝ) = 0 := congrArg (fun x : Point d => x i) h
    exact_mod_cast hi
  obtain ⟨κ,hκ,hκ'⟩ := hn.2
  have hp : 0 < ‖project n (lattice k)‖ :=
    (mul_pos hκ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hl) _)).trans_le (hκ' k hk)
  have he : project n (phaseFreq k) = (2 * Real.pi) • project n (lattice k) := by
    simp [phaseFreq, project, inner_smul_right, smul_sub, smul_smul, mul_comm]
  have hneg : lattice (-k) = - lattice k := by ext i; simp [lattice,vec]
  have hh : inner ℝ (lattice k) (project n (lattice k)) = ‖project n (lattice k)‖ ^ 2 := by
    have h := project_symmetric n (lattice k) (project n (lattice k))
    rw [(project_unit n (lattice k) hn.1).2, real_inner_self_eq_norm_sq] at h
    exact h
  rw [cellSymbol, he, hneg, real_inner_smul_right, inner_neg_left, hh]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by positivity)
    (mul_ne_zero (by positivity) (neg_ne_zero.mpr (pow_ne_zero 2 hp.ne'))))) Complex.I_ne_zero

private theorem average_mode_gradient {n : Point d} (hn : Diophantine n) {v : LiftFunction d m}
    (hv : LiftClass n v) {k : PhaseMode d} (hk : k ≠ 0) (α : Fin m) {t : ℝ} (ht : 0 ≤ t) :
    let b := project n (phaseFreq k)
    average (fun y => (v (y,t) α : ℂ) * cellCharacter k y) =
      (cellSymbol (-k) b)⁻¹ * ∑ i, (b i : ℂ) *
        average (fun y => (liftDeriv n i v (y,t) α : ℂ) * cellCharacter k y) := by
  let b := project n (phaseFreq k)
  let V := fun y : Point d => (v (y,t) α : ℂ)
  have hV := real_coord_smooth hv.1 hv.2.1 α
  have hV' := TailAux.sliceSmooth hV.1 hV.2 ht
  have hh (y : Point d) : fderiv ℝ V y b = ∑ i, (b i : ℂ) * (liftDeriv n i v (y,t) α : ℂ) := by
    let L := ContinuousLinearMap.inl ℝ (Point d) ℝ
    have hd : HasFDerivAt (fun x : Point d => (x,t)) L y :=
      (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
    have h := ((hV.diff (z := (y,t)) ht).hasFDerivAt.comp y hd).fderiv
    change fderiv ℝ ((fun z => (v z α : ℂ)) ∘ fun x => (x,t)) y b = _
    rw [h]
    change fderiv ℝ (fun z => (v z α : ℂ)) (y,t) (b,0) = _
    have he : (∑ i, b i • liftDirection n (basis i)) = (b,0) := by
      rw [sum_liftDirection]
      simp [b,liftDirection,(project_unit n _ hn.1).1,(project_unit n _ hn.1).2]
    rw [← he, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, liftDirection_basis, real_coord_deriv hv.1 α ht]
      rfl
  have h := TorusFourierDerivative.proof d V hV' b (-k)
  simp only [cellCoeff, neg_neg] at h
  simp_rw [hh, Finset.mul_sum] at h
  have he (i : Fin d) (y : Point d) : cellCharacter k y * ((b i : ℂ) * (liftDeriv n i v (y,t) α : ℂ)) =
      (b i : ℂ) * ((liftDeriv n i v (y,t) α : ℂ) * cellCharacter k y) := by ring
  simp_rw [he] at h
  have hI (i : Fin d) : Integrable (fun y => (b i : ℂ) * ((liftDeriv n i v (y,t) α : ℂ) * cellCharacter k y)) (torus d) :=
    (((grad_energy hv i α).1.mul (character_bounded k).1).face_integrable ht).const_mul _
  unfold average at h ⊢
  rw [integral_finsetSum _ (fun i _ => hI i)] at h
  simp_rw [integral_const_mul] at h
  have hc := tangential_symbol_ne hn hk
  change _ = (cellSymbol (-k) b)⁻¹ * _
  rw [h, inv_mul_cancel_left₀ hc]
  congr 1
  funext y
  ring

private theorem mode_product_integrable {n : Point d} (hn : Diophantine n) {v : LiftFunction d m}
    (hv : LiftClass n v) {k : PhaseMode d} (hk : k ≠ 0) (α : Fin m) (F : ℝ → ℂ)
    (hF : MemLp (fun z : Cyl d => cellCharacter k z.1 * F z.2) 2 (cylinderMeasure d)) :
    Integrable (fun t => average (fun y => (v (y,t) α : ℂ) * (cellCharacter k y * F t)))
      (volume.restrict (Ioi (0 : ℝ))) := by
  let b := project n (phaseFreq k)
  let c := (cellSymbol (-k) b)⁻¹
  have hI (i : Fin d) := (integrable_mul_l2 (grad_energy hv i α).2.1 hF).integral_prod_right.const_mul (c * (b i : ℂ))
  apply (integrable_finsetSum _ fun i _ => hI i).congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have hh := average_mode_gradient hn hv hk α ht.le
  change (∑ i, (c * (b i : ℂ)) * average (fun y => (liftDeriv n i v (y,t) α : ℂ) * (cellCharacter k y * F t))) = _
  simp_rw [← mul_assoc, show ∀ (i : Fin d), average (fun y => (liftDeriv n i v (y,t) α : ℂ) * cellCharacter k y * F t) =
      average (fun y => (liftDeriv n i v (y,t) α : ℂ) * cellCharacter k y) * F t from
        fun i => integral_mul_const _ _]
  rw [show average (fun y => (v (y,t) α : ℂ) * cellCharacter k y * F t) =
      average (fun y => (v (y,t) α : ℂ) * cellCharacter k y) * F t from integral_mul_const _ _, hh]
  change _ = (c * ∑ i, (b i : ℂ) * average (fun y => (liftDeriv n i v (y,t) α : ℂ) * cellCharacter k y)) * F t
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem pair_mem {n : Point d} {v : LiftFunction d m} (hv : LiftClass n v)
    {G : Cyl d → PhaseGrad d m} (hG : ∀ a, MemLp (fun z => G z a) 2 (cylinderMeasure d)) :
    Integrable (fun z => inner ℂ (phaseLiftE n v z) (G z)) (cylinderMeasure d) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, phaseLiftE, Complex.conj_ofReal]
  exact integrable_finsetSum _ fun a _ => integrable_mul_l2 (hG a) (grad_energy hv a.1 a.2).2.1

private theorem slice_character_pair {f : Field d m} (hf : TorusSmooth f) (k : PhaseMode d)
    (q : PhaseVec (Fin m)) :
    average (fun y => inner ℂ (phaseComplex (f y)) (cellCharacter k y • q)) =
      inner ℂ (phaseSlice f k) q := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, phaseComplex, PiLp.smul_apply, Complex.conj_ofReal, smul_eq_mul]
  unfold average
  have hI (α : Fin m) : Integrable (fun y => (cellCharacter k y * q α) * (f y α : ℂ)) (torus d) :=
    (TorusSmoothData.proof d _ ⟨((TorusCharacterCalc.proof d k).1.1.mul contDiff_const).mul (scalar_torus hf α).1,
      fun y l => by simp only [(TorusCharacterCalc.proof d k).1.2 y l, hf.2 y l]⟩).1 [] |>.2
  rw [integral_finsetSum _ fun α _ => hI α]
  apply Finset.sum_congr rfl
  intro α _
  change (∫ y, (cellCharacter k y * q α) * (f y α : ℂ) ∂torus d) = q α * (starRingEnd ℂ) (cellCoeff (fun y => (f y α : ℂ)) k)
  rw [cellCoeff, average, ← integral_conj, ← integral_const_mul]
  congr 1
  funext y
  simp [cellCharacter, UnitAddTorus.mFourier_neg, mul_comm, mul_left_comm]

private theorem homogeneous_green {H : Tensor d m} {n : Point d} (hn : Diophantine n)
    {v : LiftFunction d m} (hv : LiftClass n v) {k : PhaseMode d} (hk : k ≠ 0)
    {u : ℝ → PhaseVec (Fin m)} (hu : PhaseProbe H n k u) :
    (∫ z, inner ℂ (phaseLiftE n v z) (phaseTensor H (phaseProbeGradient n k u z)) ∂cylinderMeasure d) =
      inner ℂ (phaseU n v 0 k) (phaseContract n (phaseTensor H (phaseProbeE n k u 0))) := by
  let V := fun α z => (v z α : ℂ)
  let G := fun i α z => phaseTensor H (phaseProbeGradient n k u z) (i,α)
  let F := fun i z => ∑ α, V α z * G i α z
  have hV (α : Fin m) := real_coord_smooth hv.1 hv.2.1 α
  have hG (i : Fin d) (α : Fin m) : EnergyCyl (G i α) := tensor_energy H (probe_gradient_energy hu) (i,α)
  have hF (i : Fin d) : SmoothCyl (F i) := SmoothCyl.sum _ _ fun α _ => (hV α).mul (hG i α).1
  have hD (z : Cyl d) (hz : 0 < z.2) : (∑ i, liftDeriv n i (F i) z) =
      inner ℂ (phaseLiftE n v z) (phaseTensor H (phaseProbeGradient n k u z)) := by
    have hh (i : Fin d) : liftDeriv n i (F i) z = ∑ α, ((liftDeriv n i v z α : ℂ) * G i α z + V α z * liftDeriv n i (G i α) z) := by
      unfold liftDeriv F
      rw [deriv_sum_cyl _ _ (fun α _ => (hV α).mul (hG i α).1) _ hz.le]
      exact Finset.sum_congr rfl fun α _ => by
        rw [deriv_mul_cyl (hV α) (hG i α).1 _ hz.le, real_coord_deriv hv.1 α hz.le]
    simp_rw [hh, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i α => V α z * liftDeriv n i (G i α) z)]
    have hg (α : Fin m) : ∑ i, liftDeriv n i (G i α) z = 0 := tensor_div hu hz α
    simp_rw [← Finset.mul_sum, hg, mul_zero, Finset.sum_const_zero, add_zero]
    simp only [PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type, phaseLiftE, Complex.conj_ofReal]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => by
      change (liftDeriv n i v z α : ℂ) * G i α z = G i α z * (liftDeriv n i v z α : ℂ)
      ring
  have hdiv : Integrable (fun z => ∑ i, liftDeriv n i (F i) z) (cylinderMeasure d) :=
    (pair_mem hv (fun a => (hG a.1 a.2).2.1)).congr (depth_ae.mono fun z hz => (hD z hz).symm)
  have hI (i : Fin d) (α : Fin m) : Integrable (fun t => average (fun y => V α (y,t) * G i α (y,t))) (volume.restrict (Ioi (0 : ℝ))) := by
    simp_rw [G, tensor_mode]
    exact mode_product_integrable hn hv hk α _ (by simpa only [G, tensor_mode] using (hG i α).2.1)
  have hface : Integrable (fun t => ∑ i, n i • average (fun y => F i (y,t))) (volume.restrict (Ioi (0 : ℝ))) := by
    apply (integrable_finsetSum _ fun i _ => (integrable_finsetSum _ fun α _ => hI i α).smul (n i)).congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    apply Finset.sum_congr rfl
    intro i _
    change n i • (∑ α, average (fun y => V α (y,t) * G i α (y,t))) = n i • average (fun y => F i (y,t))
    congr 1
    exact (integral_finsetSum _ fun α _ => ((hV α).mul (hG i α).1).face_integrable ht.le).symm
  have h := integral_divergence hF n hdiv hface
  rw [integral_congr_ae (depth_ae.mono fun z hz => hD z hz)] at h
  rw [h, show phaseU n v 0 k = phaseSlice (fun y => v (y,0)) k by simp [phaseU,phaseMoving],
    ← slice_character_pair (TailAux.sliceSmooth hv.1 hv.2.1 (t := 0) le_rfl)]
  · unfold average
    simp_rw [← integral_smul]
    rw [← integral_finsetSum _ (fun i _ => show Integrable (fun y => n i • F i (y,0)) (torus d) from ((hF i).face_integrable le_rfl).smul (n i))]
    congr 1
    funext y
    rw [PiLp.inner_apply]
    change (∑ i, (n i : ℂ) * ∑ α, V α (y,0) * G i α (y,0)) =
      ∑ α, (cellCharacter k y * ∑ i, (n i : ℂ) * phaseTensor H (phaseProbeE n k u 0) (i,α)) * (starRingEnd ℂ) (v (y,0) α : ℂ)
    simp only [Complex.conj_ofReal, G, tensor_mode, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem slice_cont {f : Cyl d → ℂ} (hf : SmoothCyl f) : Continuous (fun y => f (y,0)) :=
  (TailAux.sliceSmooth hf.1 hf.2 (t := 0) le_rfl).1.continuous

private theorem vec_cont {ι : Type} [Fintype ι] {f : Point d → PhaseVec ι}
    (hf : ∀ i, Continuous (fun y => f y i)) : Continuous f :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi hf)

private theorem face_cont_integrable {f : Point d → ℂ} (hf : Continuous f) : Integrable f (torus d) :=
  (hf.continuousOn.integrableOn_compact compactCell).mono_set cellSubset

/-- NOTE §4, using the flux expansion of the corrected test function. -/
public theorem PhaseProbeIdentity.of_inputs (hFlux : PhaseProbeFlux.Stmt) : PhaseProbeIdentity.Stmt := by
  unfold PhaseProbeIdentity.Stmt
  intro d m A χ Φ hA hχ hΦ n v hn hv hEq k u hk hu
  let H := effective (adjoint A) χ
  let e := phaseProbeGradient n k u
  let E := phaseLiftE n v
  let h := traceFlux A n v
  let C := fun z : Cyl d => phaseChiAct χ (z.1-z.2 • n) (e z)
  let W := fun z : Cyl d => phaseProbeField k u z + C z
  let D := fun z => WithLp.toLp 2 (fun a : Fin d × Fin m => liftDeriv n a.1 W z a.2)
  let S := fun z => WithLp.toLp 2 (fun a : Fin d × Fin m => ∑ l,
    liftDeriv n l (fun x => phasePhiAct Φ l a.1 (x.1-x.2 • n) (e x)) z a.2)
  let R := phaseProbeR (adjoint A) χ Φ n e
  let B := fun y => E (y,0) - phaseNormal n (phaseContract n (E (y,0)))
  let face := fun y => inner ℂ (B y) (phaseProbeFace Φ n y (e (y,0)))
  let corr := fun y => inner ℂ (phaseComplex (h y)) (phaseChiAct χ y (e (y,0)))
  let rem := fun z => inner ℂ (E z) (R z)
  change Integrable face (torus d) ∧ Integrable corr (torus d) ∧ Integrable rem (cylinderMeasure d) ∧ _
  have hE (a : Fin d × Fin m) : EnergyCyl (fun z => E z a) := grad_energy hv a.1 a.2
  have he (a : Fin d × Fin m) : EnergyCyl (fun z => e z a) := probe_gradient_energy hu a
  have hC (α : Fin m) : EnergyCyl (fun z => C z α) := chi_energy hχ he α
  have hW (α : Fin m) : EnergyCyl (fun z => W z α) := (probe_field_energy hn.1 hu α).add (hC α)
  have hP (l i : Fin d) (α : Fin m) : EnergyCyl (fun z => phasePhiAct Φ l i (z.1-z.2 • n) (e z) α) := phi_energy hΦ he l i α
  have hD (a : Fin d × Fin m) : SmoothCyl (fun z => D z a) ∧ MemLp (fun z => D z a) 2 (cylinderMeasure d) := by
    have hm := (hW a.2).2.2 (project n (basis a.1),-n a.1)
    -- Component evaluation commutes with the Fréchet derivative at every cylinder point.
    have hd (z : Cyl d) (hz : 0 ≤ z.2) := complex_coord_deriv (fun α => (hW α).1) (project n (basis a.1),-n a.1) hz a.2
    -- Use smoothness of W on the open neighborhoods of its finitely many components.
    have hnear : SmoothNear (cylinder d) W := by
      choose U hU hsub hdiff using fun α => (hW α).1.1
      exact ⟨⋂ α, U α, isOpen_iInter_of_finite hU, fun z hz => mem_iInter.mpr fun α => hsub α hz,
        (contDiffOn_piLp 2).2 fun α => (hdiff α).mono (iInter_subset U α)⟩
    refine ⟨?_, MemLp.ae_eq (depth_ae.mono fun z hz => hd z hz.le) hm⟩
    obtain ⟨U,hU,hsub,hsW⟩ := TailAux.nearDirection hnear (project n (basis a.1),-n a.1)
    exact ⟨⟨U,hU,hsub,(contDiffOn_piLp 2).1 hsW a.2⟩,
      fun t ht y l => congrArg (fun w : PhaseVec (Fin m) => w a.2)
        (TailAux.directionPeriodic hnear (fun t ht y l => PiLp.ext fun α => (hW α).1.2 t ht y l) _ t ht y l)⟩
  have hbulk : Integrable (fun z => inner ℂ (E z) (phaseTensor (adjoint A (z.1-z.2 • n)) (D z))) (cylinderMeasure d) := by
    apply pair_mem hv
    intro a
    unfold phaseTensor
    exact memLp_finsetSum Finset.univ fun j _ => memLp_finsetSum Finset.univ fun β _ =>
      bounded_mul_mem (coeff_bounded (adjoint_smooth hA) n a.1 j a.2 β).1 (hD (j,β)).1
        (coeff_bounded (adjoint_smooth hA) n a.1 j a.2 β).2.1 (hD (j,β)).2
  have hhom := pair_mem hv (G := fun z => phaseTensor H (e z)) (fun a => (tensor_energy H he a).2.1)
  have hskew : Integrable (fun z => inner ℂ (E z) (S z)) (cylinderMeasure d) := by
    apply pair_mem hv
    intro a
    apply MemLp.ae_eq _ (memLp_finsetSum Finset.univ fun l _ => (hP l a.1 a.2).2.2 (project n (basis l),-n l))
    filter_upwards [depth_ae (d := d)] with z hz
    exact Finset.sum_congr rfl fun l _ => complex_coord_deriv (fun α => (hP l a.1 α).1) _ hz.le _
  have hsplit (z : Cyl d) (hz : 0 ≤ z.2) : phaseTensor (adjoint A (z.1-z.2 • n)) (D z) = phaseTensor H (e z) + S z + R z :=
    hFlux (adjoint A) χ Φ (adjoint_smooth hA) hχ hΦ n k u hn.1 hu.1 z hz
  have hr : Integrable rem (cylinderMeasure d) := by
    apply ((hbulk.sub hhom).sub hskew).congr
    filter_upwards [depth_ae (d := d)] with z hz
    simp [hsplit z hz.le, inner_add_right, rem, E]
    abel
  have hEcont : ∀ a, Continuous (fun y => E (y,0) a) := fun a => slice_cont (hE a).1
  have hB : Continuous B := by
    apply vec_cont
    intro a
    change Continuous (fun y => E (y,0) a - (n a.1 : ℂ) * ∑ i, (n i : ℂ) * E (y,0) (i,a.2))
    exact (hEcont a).sub (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_const.mul (hEcont (i,a.2))))
  have hFcont : Continuous (fun y => phaseProbeFace Φ n y (e (y,0))) := by
    apply vec_cont
    intro a
    change Continuous (fun y => ∑ l, (n l : ℂ) * phasePhiAct Φ l a.1 y (e (y,0)) a.2)
    exact continuous_finsetSum _ fun l _ => continuous_const.mul (by simpa using slice_cont (hP l a.1 a.2).1)
  have hh : TorusSmooth h := by
    refine ⟨ContDiff.sum fun i _ => (TailAux.sliceSmooth (TailAux.fluxNear hA hv i) (TailAux.fluxPeriodic hA hv i) (t := 0) le_rfl).1.const_smul (n i), fun y l => ?_⟩
    change (∑ i, n i • liftFlux A n v i (y+lattice l,0)) = _
    simp_rw [TailAux.fluxPeriodic hA hv _ 0 le_rfl y l]
    rfl
  have hhc : Continuous (fun y => phaseComplex (h y)) := vec_cont fun α => (scalar_torus hh α).1.continuous
  have hCc : Continuous (fun y => phaseChiAct χ y (e (y,0))) := vec_cont fun α => by simpa [C] using slice_cont (hC α).1
  have hfi : Integrable face (torus d) := face_cont_integrable (hB.inner hFcont)
  have hci : Integrable corr (torus d) := face_cont_integrable (hhc.inner hCc)
  refine ⟨hfi,hci,hr,?_⟩
  have hbulkEq := actual_green hA hv hEq hW
  have hSplitEq : (∫ z, inner ℂ (E z) (phaseTensor (adjoint A (z.1-z.2 • n)) (D z)) ∂cylinderMeasure d) =
      (∫ z, inner ℂ (E z) (phaseTensor H (e z)) ∂cylinderMeasure d) + (∫ z, inner ℂ (E z) (S z) ∂cylinderMeasure d) + ∫ z, rem z ∂cylinderMeasure d := by
    have hsum : Integrable (fun z => inner ℂ (E z) (phaseTensor H (e z)) + inner ℂ (E z) (S z)) (cylinderMeasure d) := hhom.add hskew
    rw [← integral_add hhom hskew, ← integral_add hsum hr]
    exact integral_congr_ae (depth_ae.mono fun z hz => by simp only [hsplit z hz.le, inner_add_right, rem])
  have hfaceEq : average (fun y => inner ℂ (phaseComplex (h y)) (W (y,0))) = inner ℂ (phaseSlice h k) (u 0) + average corr := by
    have hi := face_cont_integrable (hhc.inner (vec_cont fun α => slice_cont (probe_field_energy hn.1 hu α).1))
    unfold average
    simp only [W, inner_add_right]
    rw [integral_add hi (by simpa [C,corr] using hci)]
    change average (fun y => inner ℂ (phaseComplex (h y)) (cellCharacter k y • u 0)) + _ = _
    rw [slice_character_pair hh k (u 0)]
    simp [C,corr]
  rw [hSplitEq, homogeneous_green hn hv hk hu, skew_green hΦ hv he, hfaceEq] at hbulkEq
  change inner ℂ (phaseSlice h k) (u 0) - inner ℂ (phaseU n v 0 k) (phaseContract n (phaseTensor H (phaseProbeE n k u 0))) = average face - average corr + ∫ z, rem z ∂cylinderMeasure d
  linear_combination -hbulkEq

end BoundaryLayers
