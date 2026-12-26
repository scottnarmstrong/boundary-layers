/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lip.Microscopic.Trace
public import BoundaryLayers.Statements.Lip.Dual
public import BoundaryLayers.Statements.Found.Solvability
import BoundaryLayers.Proofs.Found.LocalizedScalarAndFluxLoads.Main
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import BoundaryLayers.Proofs.Found.SurfaceIntegrationByParts.SurfaceGreen
import BoundaryLayers.Proofs.Found.SmoothAndCompactEnergyDensity.Main
import BoundaryLayers.Proofs.Found.CoerciveGradientSpaceSolve.EnergySolve
import BoundaryLayers.Proofs.Found.MultiplicativeTraces.Main
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main
import BoundaryLayers.Proofs.Found.ConvexPoincareAndHardy.PoincareHardy
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import BoundaryLayers.Proofs.Lip.Cutoff.Coefficient
import BoundaryLayers.Proofs.Rate.WeakNeumann.RateSmoothHOneDense
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Microscopic adjoints, PROOF §3.3. Mean-zero cap sources implement the
Neumann differences of SZ16 L478–483 and L2095–2113. -/

noncomputable section

open MeasureTheory Filter Set Metric
open scoped ContDiff ENNReal Topology BigOperators

namespace BoundaryLayers.Microscopic

open MicroscopicAdjointAux

open WeakNeumannAux (integrableInner integralInnerBound exponentTwo)

variable {d m : ℕ}

private theorem off_gradient_eq (Ω : Domain d) {q : Point d} {a : ℝ}
    {u v : Field d m}
    (hu : SmoothNear (closure Ω.interior \ closedBall q a) u)
    (hv : SmoothNear (closure Ω.interior \ closedBall q a) v)
    (he : gradVec u =ᵐ[volume.restrict (Ω.interior \ closedBall q a)] gradVec v) :
    EqOn (gradVec u) (gradVec v) (closure Ω.interior \ closedBall q a) := by
  let S := closure Ω.interior \ closedBall q a
  let U := Ω.interior \ closedBall q a
  have hU : IsOpen U := (Microscopic.referenceOpen Ω).sdiff isClosed_closedBall
  have hUS : U ⊆ S := sdiff_subset_sdiff_left subset_closure
  have hSU : S ⊆ closure U := by
    intro x hx
    exact mem_closure_iff_nhds.mpr fun V hV =>
      (mem_closure_iff_nhds.mp hx.1 (V ∩ (closedBall q a)ᶜ)
        (inter_mem hV (isClosed_closedBall.isOpen_compl.mem_nhds hx.2))).mono
        (fun y hy => ⟨hy.1.1, hy.2, hy.1.2⟩)
  have hgu := continuous_on (smooth_gradient hu)
  have hgv := continuous_on (smooth_gradient hv)
  exact (Measure.eqOn_open_of_ae_eq he hU (hgu.mono hUS) (hgv.mono hUS)).of_subset_closure
    hgu hgv hUS hSU

private theorem coefficient_setup (hJet : RateCoefficientFinite.Stmt)
    (Ω : Domain d) (ell : ℝ) (A : Coeff d m) (hA : Elliptic ell A) (hAs : SmoothCoefficients A) :
    ∃ M > 0, CoefficientBound (2*d+6) M A ∧
      ∀ ε > 0, Elliptic ell (adjoint (oscillating A ε)) ∧
        SmoothCoeffNear (closure Ω.interior) (adjoint (oscillating A ε)) ∧
        ScaledCoeffBound 0 1 Ω.interior M (adjoint (oscillating A ε)) := by
  obtain ⟨M, hM, hB⟩ := hJet A (2*d+6) hAs
  obtain ⟨hAe, hAs', hAb⟩ := CellAdjointCoefficients.proof d m ell A
  refine ⟨M, hM, hB, fun ε hε => ?_⟩
  have hE := hAe hA
  refine ⟨⟨hE.1, fun x => hE.2 (ε⁻¹ • x)⟩, ?_, ?_⟩
  · intro i j α β
    exact smooth_global (((hAs' hAs).2 i j α β).comp (contDiff_id.const_smul ε⁻¹))
  · have h := LipCoefficientRescale.proof 0 M (adjoint A) hM.le (hAs' hAs)
      (fun j hj => hAb (2*d+6) M hB j (hj.trans (Nat.zero_le _))) ε 1 hε one_pos
    simp only [pow_zero, one_mul] at h
    exact fun i j α β k hk x _ => h i j α β k hk x (mem_univ _)

private theorem flux_L1 (Ω : Domain d) (hd : 2 ≤ d) :
    ∃ C > 0, ∀ q ∈ closure Ω.interior, ∀ a : ℝ, 0 < a → a ≤ 2 →
      ∀ G : FluxField d m, MemLp G 2 (bulk Ω) → EqOn G 0 (Ω.interior \ ball q a) →
      MemLp G 1 (bulk Ω) ∧ normLp 1 (bulk Ω) G ≤ C * a ^ ((d : ℝ) / 2) * normLp 2 (bulk Ω) G := by
  obtain ⟨c, hc, C, hC, hvol⟩ := DomainCapVolume.proof Ω hd
  refine ⟨Real.sqrt C, Real.sqrt_pos.2 hC, ?_⟩
  intro q hq a ha ha₂ G hG hGs
  let U := Ω.interior ∩ ball q a
  have hU : MeasurableSet U := ((Microscopic.referenceOpen Ω).inter isOpen_ball).measurableSet
  have hUD : U ⊆ Ω.interior := inter_subset_left
  have hμ : bulk Ω = volume.restrict U + volume.restrict (Ω.interior \ U) := by
    unfold bulk
    rw [← Measure.restrict_inter_add_sdiff Ω.interior hU, inter_eq_right.mpr hUD]
  have hzero : U.indicator G =ᵐ[bulk Ω] G := by
    rw [hμ, Filter.EventuallyEq, ae_add_measure_iff]
    refine ⟨(ae_restrict_mem hU).mono (fun x hx => indicator_of_mem hx _), ?_⟩
    have hm := (Microscopic.referenceOpen Ω).measurableSet.diff hU
    filter_upwards [ae_restrict_mem hm] with x hx
    have hx' : x ∈ Ω.interior \ ball q a := ⟨hx.1, fun h => hx.2 ⟨hx.1, h⟩⟩
    simp [indicator_of_notMem hx.2, hGs hx']
  have hnorm (p : ℝ) : normLp p (bulk Ω) G = normLp p (volume.restrict U) G := by
    simp only [normLp, ← toReal_eLpNorm]
    rw [← eLpNorm_congr_ae hzero, eLpNorm_indicator_eq_eLpNorm_restrict hU,
      bulk, Measure.restrict_restrict_of_subset hUD]
  have hfin := WeakNeumannAux.bulkFinite Ω
  have hcapfin : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr (Ω.bounded.subset hUD).measure_lt_top.ne
  have hcapG := hG.mono_measure (Measure.restrict_mono hUD le_rfl)
  refine ⟨hG.mono_exponent (by norm_num), ?_⟩
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
    (by norm_num) hcapG.aestronglyMeasurable
  have hvol' := (hvol Ω.interior Ω.normal (Microscopic.referenceClass Ω) q hq a ha (Or.inl ha₂)).2
  have hbound : (volume.restrict U) univ ≤ ENNReal.ofReal (C * a ^ d) := by simpa [U] using hvol'
  have hpow : Real.sqrt (C * a ^ d) = Real.sqrt C * a ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_mul hC.le, Real.sqrt_eq_rpow (a ^ d), ← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    congr 2
    ring
  have hh : eLpNorm G 1 (volume.restrict U) ≤
      eLpNorm G 2 (volume.restrict U) * (ENNReal.ofReal (C * a ^ d)) ^ (1/2 : ℝ) := by
    refine h.trans ?_
    norm_num
    gcongr
  rw [hnorm 1, hnorm 2]
  simp only [normLp, exponentTwo, show exponent 1 = 1 by norm_num [exponent], ← toReal_eLpNorm]
  have hfinite := ENNReal.mul_ne_top hcapG.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (show 0 ≤ (1/2 : ℝ) by norm_num) (x := ENNReal.ofReal (C * a ^ d)) ENNReal.ofReal_ne_top)
  have ht := ENNReal.toReal_mono hfinite hh
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity),
    ← Real.sqrt_eq_rpow, hpow] at ht
  simpa [mul_comm, mul_left_comm, mul_assoc] using ht

private theorem transfer_flux_equation {D : Set (Point d)} {A : Coeff d m}
    {F : Field d m} {G W : FluxField d m}
    (hW : EnergyEquation .conormal D A (volumeLoad D 0 G) W)
    (hG : ∀ φ : Field d m, EnergyTest .conormal D φ →
      Integrable (fun x => inner ℝ (F x) (φ x)) (volume.restrict D) ∧
      Integrable (fun x => inner ℝ (G x) (gradVec φ x)) (volume.restrict D) ∧
      (∫ x in D, inner ℝ (F x) (φ x)) = ∫ x in D, inner ℝ (G x) (gradVec φ x)) :
    EnergyEquation .conormal D A (volumeLoad D F 0) W := by
  refine ⟨hW.1, fun φ hφ => ⟨(hW.2 φ hφ).1, ?_⟩⟩
  rw [(hW.2 φ hφ).2]
  simp [volumeLoad]
  exact (hG φ hφ).2.2.symm

private theorem replace_gradient {D : Set (Point d)} {A : Coeff d m}
    {ℓ : Field d m → ℝ} {W V : FluxField d m}
    (h : EnergyEquation .conormal D A ℓ W) (he : V =ᵐ[volume.restrict D] W) :
    EnergyEquation .conormal D A ℓ V := by
  refine ⟨(EnergyGradientLinear.proof (m := m) D .conormal).2.2.2 W V h.1 he, ?_⟩
  intro φ hφ
  have hpair : gradientPair A V (gradVec φ) =ᵐ[volume.restrict D] gradientPair A W (gradVec φ) :=
    he.mono fun x hx => by simp [gradientPair, actOnGradient, hx]
  exact ⟨(h.2 φ hφ).1.congr hpair.symm,
    (integral_congr_ae hpair).trans (h.2 φ hφ).2⟩

private theorem source_energy (Ω : Domain d) (hd : 2 ≤ d) :
    ∃ C > 0, ∀ (ell M : ℝ) (A : Coeff d m), Elliptic ell A →
      SmoothCoeffNear (closure Ω.interior) A → ScaledCoeffBound 0 1 Ω.interior M A →
      ∀ q ∈ closure Ω.interior, ∀ a > 0, ∀ (F : Field d m) (W : FluxField d m),
      MemLp F 2 (bulk Ω) → EqOn F 0 (Ω.interior \ ball q a) →
      (∫ x, F x ∂bulk Ω) = 0 →
      EnergyEquation .conormal Ω.interior A (volumeLoad Ω.interior F 0) W →
      normLp 2 (bulk Ω) W ≤ C * a * normLp 2 (bulk Ω) F / ell := by
  obtain ⟨C, hC, hcap⟩ := CapFluxRepresentation.proof hd
  obtain ⟨L, hL, hload⟩ := LocalizedVolumeLoad.proof hd
  refine ⟨C, hC, ?_⟩
  intro ell M A hAe hAs hAb q hq a ha F W hF hFs hmean he
  have hFs' : F =ᵐ[volume.restrict (Ω.interior \ ball q a)] 0 :=
    (ae_restrict_mem ((Microscopic.referenceOpen Ω).measurableSet.diff isOpen_ball.measurableSet)).mono hFs
  obtain ⟨G, hGs, _, hGb, hG⟩ := hcap Ω Ω.interior Ω.normal (Microscopic.referenceClass Ω) q hq a ha
    F hF hFs' hmean
  have hG₂ : MemLp G 2 (bulk Ω) := by simpa only [exponentTwo, bulk] using hGb.1
  have hload' := (hload Ω Ω.interior Ω.normal (Microscopic.referenceClass Ω) .conormal q a
    hq (by simp) ha (0 : Field d m) G (smooth_global contDiff_const)
    (fun x _ => rfl) (by simp) hG₂).2.2
  have hB : BoundedEnergyLoad .conormal Ω.interior (volumeLoad Ω.interior 0 G)
      (normLp 2 (bulk Ω) G) := by simpa [normLp, exponentTwo, bulk] using hload'
  obtain ⟨Z, hZ, hz, huniq⟩ := EnergySolve.proof Ω.interior .conormal A ell M
    (normLp 2 (bulk Ω) G) (Microscopic.referenceOpen Ω) hAe lpNorm_nonneg hAs hAb _ hB
  have hW : EnergyEquation .conormal Ω.interior A (volumeLoad Ω.interior 0 G) W := by
    refine ⟨he.1, fun φ hφ => ⟨(he.2 φ hφ).1, ?_⟩⟩
    rw [(he.2 φ hφ).2]
    simp [volumeLoad]
    exact (hG φ hφ).2.2
  have hEq := huniq W hW
  rw [show normLp 2 (bulk Ω) W = normLp 2 (bulk Ω) Z from by
    unfold normLp; exact lpNorm_congr_ae hEq]
  exact hz.trans (div_le_div_of_nonneg_right hGb.2 hAe.1.le)

private theorem energy_sub {D : Set (Point d)} {A : Coeff d m}
    {F H : Field d m} {W V : FluxField d m}
    (hF : ∀ φ, EnergyTest .conormal D φ → Integrable (fun x => inner ℝ (F x) (φ x)) (volume.restrict D))
    (hH : ∀ φ, EnergyTest .conormal D φ → Integrable (fun x => inner ℝ (H x) (φ x)) (volume.restrict D))
    (hW : EnergyEquation .conormal D A (volumeLoad D F 0) W)
    (hV : EnergyEquation .conormal D A (volumeLoad D H 0) V) :
    EnergyEquation .conormal D A (volumeLoad D (F-H) 0) (W-V) := by
  obtain ⟨_, hadd, hsmul, _⟩ := EnergyGradientLinear.proof (m := m) D .conormal
  have hgrad : EnergyGradient .conormal D (W - V) := by
    simpa only [sub_eq_add_neg, neg_one_smul] using hadd W ((-1 : ℝ) • V) hW.1 (hsmul (-1) V hV.1)
  refine ⟨hgrad, fun φ hφ => ?_⟩
  have hp : gradientPair A (W-V) (gradVec φ) =
      gradientPair A W (gradVec φ) - gradientPair A V (gradVec φ) := by
    funext x
    have ha : actOnGradient A (W-V) x = actOnGradient A W x - actOnGradient A V x := by
      apply WithLp.ofLp_injective 2
      funext ⟨i, α⟩
      simp [actOnGradient, vec, mul_sub, Finset.sum_sub_distrib]
    simp [gradientPair, ha, inner_sub_left]
  rw [hp]
  refine ⟨(hW.2 φ hφ).1.sub (hV.2 φ hφ).1, ?_⟩
  simp only [Pi.sub_apply]
  rw [integral_sub (hW.2 φ hφ).1 (hV.2 φ hφ).1, (hW.2 φ hφ).2, (hV.2 φ hφ).2]
  simp only [volumeLoad, Pi.zero_apply, inner_zero_left, integral_zero, add_zero, Pi.sub_apply, inner_sub_left]
  rw [integral_sub (hF φ hφ) (hH φ hφ)]

private theorem grad_sub_at {u v : Field d m} {x : Point d}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    gradVec (u-v) x = gradVec u x - gradVec v x := by
  apply WithLp.ofLp_injective 2
  funext ⟨i, α⟩
  simp [gradVec, vec, derivCoord, fderiv_sub hu hv]

private theorem grad_shift (u : Field d m) (c : Value m) :
    gradVec (u - fun _ => c) = gradVec u := by
  funext x
  have he : fderiv ℝ (u - fun _ => c) x = fderiv ℝ u x := fderiv_sub_const _
  simp only [gradVec, derivCoord, he]

private theorem flux_sub_at {A : Coeff d m} {u v : Field d m} {x : Point d}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin d) :
    flux A (u-v) i x = flux A u i x - flux A v i x := by
  apply WithLp.ofLp_injective 2
  funext α
  simp [flux, vec, derivCoord, fderiv_sub hu hv, mul_sub, Finset.sum_sub_distrib]

private theorem flux_smooth {S : Set (Point d)} {A : Coeff d m} {u : Field d m}
    (hA : SmoothCoeffNear S A) (hu : SmoothNear S u) (i : Fin d) :
    SmoothNear S (flux A u i) := by
  classical
  have hg := smooth_gradient hu
  choose O hO hSO hC using hA
  obtain ⟨U, hU, hSU, hgu⟩ := hg
  let V := U ∩ ⋂ j, ⋂ α, ⋂ β, O i j α β
  have hV : IsOpen V := hU.inter (isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun α => isOpen_iInter_of_finite fun β => hO i j α β)
  refine ⟨V, hV, fun x hx => ⟨hSU hx, by simpa using fun j α β => hSO i j α β hx⟩, ?_⟩
  apply ContDiffOn.comp (g := fun v : Fin m → ℝ => vec v) (f := fun x α =>
    ∑ j, ∑ β, A x i j α β * gradVec u x (j, β))
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.contDiff.contDiffOn)
    ?_ (mapsTo_univ _ _)
  apply contDiffOn_pi.mpr
  intro α
  apply ContDiffOn.sum
  intro j _
  apply ContDiffOn.sum
  intro β _
  apply (hC i j α β |>.mono ?_).mul
  · exact (PiLp.proj 2 (fun _ : Fin d × Fin m => ℝ) (j, β)).contDiff.comp_contDiffOn
      (hgu.mono inter_subset_left)
  · intro x hx
    exact mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hx.2 j) α) β

private theorem elliptic_sub_at {S : Set (Point d)} {A : Coeff d m} {u v : Field d m}
    (hA : SmoothCoeffNear S A) (hu : SmoothNear S u) (hv : SmoothNear S v)
    {x : Point d} (hx : x ∈ S) :
    ellipticOp A (u-v) x = ellipticOp A u x - ellipticOp A v x := by
  obtain ⟨U,hU,hSU,hUu⟩ := hu
  obtain ⟨V,hV,hSV,hVv⟩ := hv
  have hder (i : Fin d) : derivCoord i (flux A (u-v) i) x =
      derivCoord i (flux A u i) x - derivCoord i (flux A v i) x := by
    have he : flux A (u-v) i =ᶠ[𝓝 x] flux A u i - flux A v i := by
      filter_upwards [hU.mem_nhds (hSU hx), hV.mem_nhds (hSV hx)] with y hy hz
      exact flux_sub_at ((hUu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
        ((hVv.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)) i
    unfold derivCoord
    rw [he.fderiv_eq, fderiv_sub
      ((smooth_point (flux_smooth hA ⟨U,hU,hSU,hUu⟩ i) hx).differentiableAt (by simp))
      ((smooth_point (flux_smooth hA ⟨V,hV,hSV,hVv⟩ i) hx).differentiableAt (by simp))]
    rfl
  simp only [ellipticOp, hder, Finset.sum_sub_distrib]
  abel

private theorem conormal_sub_at {A : Coeff d m} {u v : Field d m} {x n : Point d}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    conormal A n (u-v) x = conormal A n u x - conormal A n v x := by
  simp only [conormal, flux_sub_at hu hv, smul_sub, Finset.sum_sub_distrib]

private theorem flux_shift (A : Coeff d m) (u : Field d m) (c : Value m) (i : Fin d) :
    flux A (u-fun _ => c) i = flux A u i := by
  funext x
  have he : fderiv ℝ (u - fun _ => c) x = fderiv ℝ u x := fderiv_sub_const _
  simp only [flux, derivCoord, he]

private theorem elliptic_shift (A : Coeff d m) (u : Field d m) (c : Value m) :
    ellipticOp A (u-fun _ => c) = ellipticOp A u := by
  funext x
  simp only [ellipticOp, flux_shift]

private theorem conormal_shift (A : Coeff d m) (u : Field d m) (c : Value m) (x n : Point d) :
    conormal A n (u-fun _ => c) x = conormal A n u x := by
  simp only [conormal, flux_shift]

private theorem normalize_weak {D : Set (Point d)} {u : Field d m} {W : FluxField d m}
    (h : LocalEnergyRepresentative .conormal D u W) (Ω : Domain d)
    (hd : 2 ≤ d) (hD : D = Ω.interior) (c : Value m) :
    LocalEnergyRepresentative .conormal D (u - fun _ => c) W := by
  subst D
  have hc : LocalEnergyRepresentative .conormal Ω.interior (fun _ => c) 0 := by
    have h := SmoothLocalEnergy.proof Ω Ω.interior Ω.normal hd (Microscopic.referenceClass Ω)
      .conormal (fun _ => c) (smooth_global contDiff_const) (by simp)
    have he : gradVec (fun _ : Point d => c) = 0 := by
      funext x
      apply WithLp.ofLp_injective 2
      funext i
      simp [gradVec, vec, derivCoord]
    rwa [he] at h
  intro p r hr
  exact ⟨by simpa only [sub_zero] using weak_sub (h p r hr).1 (hc p r hr).1, by simp⟩

private theorem local_eval (hLocal : LocalSmoothEstimate.Stmt) (Ω : Domain d) (hd : 2 ≤ d)
    (ell : ℝ) (A : Coeff d m) (hAe : Elliptic ell A)
    (hAs : SmoothCoeffNear (closure Ω.interior) A)
    {M : ℝ} (hM : 0 ≤ M) (hAb₁ : ScaledCoeffBound (1+d+5) 1 (closure Ω.interior) M A)
    {q : Point d} {a : ℝ} {y : Point d}
    (hy : y ∈ closure Ω.interior \ closedBall q a) :
    ∃ C > 0, ∀ w : Field d m, SmoothNear (closure Ω.interior \ closedBall q a) w →
      MemLp w 2 (bulk Ω) → EqOn (ellipticOp A w) 0 (Ω.interior \ closedBall q a) →
      HasBoundaryCondition .conormal (boundary Ω \ closedBall q a) Ω.normal A w 0 →
      ‖w y‖ + ‖gradVec w y‖ ≤ C * normLp 2 (bulk Ω) w := by
  let S := closure Ω.interior \ closedBall q a
  have hy' : a < dist y q := lt_of_not_ge hy.2
  let r := min 1 ((dist y q - a) / 2)
  have hr : 0 < r := lt_min one_pos (by linarith)
  have hr₁ : r ≤ 1 := min_le_left _ _
  have hfar : closure Ω.interior ∩ closedBall y r ⊆ S := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    have hxy := mem_closedBall.mp hx.2
    have hr' := min_le_right (1 : ℝ) ((dist y q - a) / 2)
    exact fun h => by linarith [dist_triangle y x q, dist_comm x y, mem_closedBall.mp h]
  have hcap : closure (Ω.interior ∩ ball y r) ⊆ S :=
    (closure_minimal (inter_subset_inter subset_closure ball_subset_closedBall)
      (isClosed_closure.inter isClosed_closedBall)).trans hfar
  have hAb : ScaledCoeffBound (1+d+5) r (closure Ω.interior ∩ ball y r) M A := by
    intro i j α β k hk x hx
    have h := hAb₁ i j α β k hk x hx.1
    simp only [one_pow, one_mul] at h
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.le hr₁)).trans h
  obtain ⟨C,hC,hest⟩ := hLocal (m := m) Ω 1 hd ell M hAe.1 hM
  let L := C * r ^ (-(d : ℝ)/2)
  let N := Real.sqrt (Fintype.card (Fin d × Fin m) : ℝ)
  refine ⟨(1 + N / r) * L, by dsimp [L,N]; positivity, ?_⟩
  intro w hw hwLp he hb
  have hsub : closure Ω.interior ∩ ball y r ⊆ S :=
    (inter_subset_inter_right _ ball_subset_closedBall).trans hfar
  have h0 : SmoothPatch Ω.interior y r (0 : Field d m) := smooth_global contDiff_const
  have h0b : ScaledDerivBound (1+d+5) r (closure Ω.interior ∩ ball y r) 0 (0 : Field d m) := by
    intro k hk x hx
    simp
  have hbc : HasBoundaryCondition .conormal (frontier Ω.interior ∩ ball y r) Ω.normal A w 0 :=
    fun x hx => hb x ⟨hx.1, (hsub ⟨frontier_subset_closure hx.1, hx.2⟩).2⟩
  have he' : EqOn (ellipticOp A w) 0 (Ω.interior ∩ ball y r) :=
    he.mono (show Ω.interior ∩ ball y r ⊆ Ω.interior \ closedBall q a from
      fun x hx => ⟨hx.1, (hsub ⟨subset_closure hx.1, hx.2⟩).2⟩)
  have h := (hest Ω.interior Ω.normal (Microscopic.referenceClass Ω) .conormal y r A 0 0 w 0 0
    hy.1 hr (Or.inl (hr₁.trans (by norm_num))) hAe le_rfl le_rfl
    (fun i j α β => smooth_subset (hAs i j α β) inter_subset_left)
    hAb (smooth_subset hw hcap) h0 h0 h0b h0b
    he' hbc).2
  have hyy : y ∈ closure Ω.interior ∩ ball y (r/2) := ⟨hy.1, mem_ball_self (by positivity)⟩
  have hn : normLp 2 (volume.restrict (Ω.interior ∩ ball y r)) w ≤ normLp 2 (bulk Ω) w := by
    simp only [normLp, exponentTwo, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono hwLp.eLpNorm_ne_top (eLpNorm_mono_measure w (Measure.restrict_mono inter_subset_left le_rfl))
  have hval := h 0 (by norm_num) y hyy
  have hgrad := h 1 (by norm_num) y hyy
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, mul_zero, add_zero] at hval
  simp only [pow_one, norm_iteratedFDeriv_one, mul_zero, add_zero] at hgrad
  have hv := hval.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (by positivity)) hC.le)
  have hg := hgrad.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (by positivity)) hC.le)
  have hpack : ‖gradVec w y‖ ≤ N * ‖fderiv ℝ w y‖ := by
    dsimp [N]
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg (fderiv ℝ w y)),
      ← Real.sqrt_mul (Nat.cast_nonneg _)]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ ∑ _ : Fin d × Fin m, ‖fderiv ℝ w y‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        apply pow_le_pow_left₀ (norm_nonneg _)
        change ‖derivCoord i.1 w y i.2‖ ≤ _
        calc
          _ ≤ ‖derivCoord i.1 w y‖ := PiLp.norm_apply_le _ _
          _ ≤ ‖fderiv ℝ w y‖ * ‖basis i.1‖ := (fderiv ℝ w y).le_opNorm _
          _ = _ := by simp [basis]
      _ = _ := by simp [nsmul_eq_mul]
  have hg' : ‖fderiv ℝ w y‖ ≤ C * (r ^ (-(d : ℝ)/2) * normLp 2 (bulk Ω) w) / r :=
    (le_div_iff₀ hr).2 (by rwa [mul_comm])
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  calc
    _ ≤ C * (r ^ (-(d : ℝ)/2) * normLp 2 (bulk Ω) w) +
        N * (C * (r ^ (-(d : ℝ)/2) * normLp 2 (bulk Ω) w) / r) :=
      add_le_add hv (hpack.trans (mul_le_mul_of_nonneg_left hg' hN))
    _ = _ := by dsimp [L]; ring

private theorem source_pair {Ω : Domain d} {F : Field d m}
    (hF : MemLp F 2 (bulk Ω)) (φ : Field d m) (hφ : EnergyTest .conormal Ω.interior φ) :
    Integrable (fun x => inner ℝ (F x) (φ x)) (bulk Ω) := by
  have := WeakNeumannAux.bulkFinite Ω
  exact integrableInner hF (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1)

private theorem normalized_solve (hJet : RateCoefficientFinite.Stmt) (hDip : LipDipoleGradient.Stmt)
    (hOff : LipOffRepresentative.Stmt) (hTail : LipDecayToConstant.Stmt) (hSmooth : SmoothEnergySolution.Stmt)
    (Ω : Domain d) (hd : 2 ≤ d) (ell : ℝ) (A : Coeff d m)
    (hA : Elliptic ell A) (hAs : SmoothCoefficients A) (K : ℝ) (hK : 1 ≤ K) :
    ∃ δ R C₀ C₁ : ℝ, 0 < δ ∧ 2*K ≤ R ∧ 0 < C₀ ∧ 0 < C₁ ∧
    ∀ q ∈ boundary Ω, ∀ ε > 0, ε ≤ δ →
      ∃ z ∈ Ω.interior \ closedBall q (K*ε),
      ∀ F : Field d m, MemLp F 2 (bulk Ω) → EqOn F 0 (Ω.interior \ ball q (K*ε)) →
        (∫ x, F x ∂bulk Ω) = 0 →
        ∃ u : Field d m, ∃ W : FluxField d m,
          LipOffEnergy .conormal Ω.interior q (K*ε) (adjoint (oscillating A ε))
            (volumeLoad Ω.interior F 0) u W ∧
          LpBound 2 (bulk Ω) W (C₀*ε*normLp 2 (bulk Ω) F) ∧ u z = 0 ∧
          EqOn (ellipticOp (adjoint (oscillating A ε)) u) 0 (Ω.interior \ closedBall q (K*ε)) ∧
          HasBoundaryCondition .conormal (boundary Ω \ closedBall q (K*ε)) Ω.normal
            (adjoint (oscillating A ε)) u 0 ∧
          (∀ y ∈ closure Ω.interior, R*ε ≤ dist q y →
            ‖u y‖ ≤ C₁*ε^(1+(d:ℝ)/2)*(dist q y)^(1-(d:ℝ))*normLp 2 (bulk Ω) F ∧
            ‖gradVec u y‖ ≤ C₁*ε^(1+(d:ℝ)/2)*(dist q y)^(-(d:ℝ))*normLp 2 (bulk Ω) F) ∧
          (SmoothNear (closure Ω.interior) F → SmoothNear (closure Ω.interior) u ∧
            EqOn (ellipticOp (adjoint (oscillating A ε)) u) F Ω.interior ∧
            HasBoundaryCondition .conormal (boundary Ω) Ω.normal (adjoint (oscillating A ε)) u 0 ∧
            gradVec u =ᵐ[bulk Ω] W) := by
  obtain ⟨M,hM,hAM,hsetup⟩ := coefficient_setup hJet Ω ell A hA hAs
  obtain ⟨D,hD,hDip⟩ := hDip Ω hd m ell M hA.1 hM.le
  obtain ⟨P,hP,hflux⟩ := CapFluxRepresentation.proof hd
  obtain ⟨L,hL,hL₁⟩ := flux_L1 (m := m) Ω hd
  obtain ⟨ρ,T,H,hρ,hT,hH,hTail⟩ := hTail Ω hd
  have hK' : 0 < K := zero_lt_one.trans_le hK
  let R := T*K
  let δ := min ρ 2 / K
  let N := D*L*P*K^(1+(d:ℝ)/2)
  refine ⟨δ,R,D*P*K,(1+H)*N,by dsimp [δ]; positivity,by dsimp [R]; nlinarith,
    by positivity,by dsimp [N]; positivity,?_⟩
  intro q hq ε hε hεδ
  let a := K*ε
  have ha : 0 < a := by dsimp [a]; positivity
  have haρ : a ≤ ρ := by
    have h := (le_div_iff₀ hK').mp hεδ
    dsimp [a]
    linarith [h.trans (min_le_left ρ 2), mul_comm ε K]
  have ha₂ : a ≤ 2 := by
    have h := (le_div_iff₀ hK').mp hεδ
    dsimp [a]
    linarith [h.trans (min_le_right ρ 2), mul_comm ε K]
  have hq' := frontier_subset_closure hq
  obtain ⟨z,hz,hdecay⟩ := hTail Ω.interior Ω.normal (Microscopic.referenceClass Ω) (Or.inl rfl) q hq'
  obtain ⟨hzD,hzd⟩ := hz rfl
  have hz' : z ∈ Ω.interior \ closedBall q a := ⟨hzD,fun hz => by
    have hdist := mem_closedBall.mp hz
    rw [dist_comm] at hdist
    nlinarith [mul_le_mul_of_nonneg_right hT hρ.le]⟩
  refine ⟨z,hz',?_⟩
  intro F hF hFs hFmean
  let B := normLp 2 (bulk Ω) F
  have hB : 0 ≤ B := lpNorm_nonneg
  let Q := adjoint (oscillating A ε)
  obtain ⟨hQe,hQs,hQb⟩ := hsetup ε hε
  have hFs' : F =ᵐ[volume.restrict (Ω.interior \ ball q a)] 0 :=
    (ae_restrict_mem ((Microscopic.referenceOpen Ω).measurableSet.diff isOpen_ball.measurableSet)).mono hFs
  obtain ⟨G,hGs,_,hGb,hG⟩ := hflux Ω Ω.interior Ω.normal (Microscopic.referenceClass Ω) q hq' a ha F hF hFs' hFmean
  have hG₂ : MemLp G 2 (bulk Ω) := by simpa only [exponentTwo,bulk] using hGb.1
  obtain ⟨v,W,hv,hW,_,hfar⟩ := hDip A hA hAs hAM Ω.interior Ω.normal (Microscopic.referenceClass Ω)
    q a ε G hq' ha hε hG₂ hGs
  have henergy := transfer_flux_equation hv.2.1 hG
  have hsource : ∀ φ, EnergyTest .conormal Ω.interior φ →
      Integrable (fun x => inner ℝ (F x) (φ x)) (bulk Ω) ∧
      Integrable (fun x => inner ℝ ((0 : FluxField d m) x) (gradVec φ x)) (bulk Ω) :=
    fun φ hφ => ⟨source_pair hF φ hφ, by simp⟩
  obtain ⟨w,hw,hwe,hwb,hsmooth⟩ : ∃ w : Field d m,
      LocalEnergyRepresentative .conormal Ω.interior w W ∧
      SmoothNear (closure Ω.interior \ closedBall q a) w ∧
      gradVec w =ᵐ[volume.restrict (Ω.interior \ closedBall q a)] W ∧
      (SmoothNear (closure Ω.interior) F → SmoothNear (closure Ω.interior) w ∧
        EqOn (ellipticOp Q w) F Ω.interior ∧ HasBoundaryCondition .conormal (boundary Ω) Ω.normal Q w 0 ∧
        gradVec w =ᵐ[bulk Ω] W) ∧
      EqOn (ellipticOp Q w) 0 (Ω.interior \ closedBall q a) ∧
      HasBoundaryCondition .conormal (boundary Ω \ closedBall q a) Ω.normal Q w 0 := by
    by_cases hFsm : SmoothNear (closure Ω.interior) F
    · obtain ⟨w,hws,hwr,hwg,hwe,hwb,_⟩ := hSmooth Ω Ω.interior Ω.normal hd (Microscopic.referenceClass Ω)
        .conormal q a ell Q F 0 W hq' (by simp) ha hQe hQs hFsm hFs
        (smooth_global contDiff_const) (fun _ => hFmean) henergy
      have hz (i : Fin d) : fluxRow (0 : FluxField d m) i = fun _ => 0 := by
        funext x
        apply WithLp.ofLp_injective 2; rfl
      have he : EqOn (ellipticOp Q w) F Ω.interior := by
        simpa [fluxDiv, hz, derivCoord, fderiv_const] using hwe
      have hb : HasBoundaryCondition .conormal (boundary Ω) Ω.normal Q w 0 := by
        intro x hx
        simpa [normalFlux,hz] using hwb x hx
      refine ⟨w,hwr,smooth_subset hws sdiff_subset,ae_restrict_of_ae_restrict_of_subset sdiff_subset hwg,
        fun _ => ⟨hws,he,hb,hwg⟩,?_,fun x hx => hb x hx.1⟩
      intro x hx
      exact (he hx.1).trans (hFs ⟨hx.1,fun h => hx.2 (ball_subset_closedBall h)⟩)
    · obtain ⟨w,hw,he,hb⟩ := hOff Ω Ω.interior Ω.normal q a ell Q F 0 W 0 hd
        (Microscopic.referenceClass Ω) ha hQe hQs hFs (fun x _ => rfl) hsource henergy
      exact ⟨w,hw.1,hw.2.2.1,hw.2.2.2,fun h => (hFsm h).elim,he,hb⟩
  have heq := off_gradient_eq Ω hwe hv.2.2.1 (hwb.trans hv.2.2.2.symm)
  have hG₁ := (hL₁ q hq' a ha ha₂ G hG₂ hGs).2
  have hmass : D*normLp 1 (bulk Ω) G ≤ N*ε^(1+(d:ℝ)/2)*B := by
    calc
      _ ≤ D*(L*a^((d:ℝ)/2)*normLp 2 (bulk Ω) G) := mul_le_mul_of_nonneg_left hG₁ hD.le
      _ ≤ D*(L*a^((d:ℝ)/2)*(P*a*B)) := by gcongr; exact hGb.2
      _ = _ := by
        dsimp [N,a]
        rw [Real.mul_rpow hK'.le hε.le, Real.rpow_add hK', Real.rpow_add hε,
          Real.rpow_one, Real.rpow_one]
        ring
  have hgrad (y : Point d) (hy : y ∈ closure Ω.interior) (hr : 4*a ≤ dist q y) :
      ‖gradVec w y‖ ≤ (N*ε^(1+(d:ℝ)/2)*B)*(dist q y)^(-(d:ℝ)) := by
    have hs : y ∈ closure Ω.interior \ closedBall q a := ⟨hy,fun hyb => by
      have hh := mem_closedBall.mp hyb
      rw [dist_comm] at hh
      linarith⟩
    rw [heq hs]
    have hh := hfar y hy hr (Or.inr rfl)
    calc
      _ ≤ D*dist q y^(-(d:ℝ))*normLp 1 (bulk Ω) G := hh
      _ = D*normLp 1 (bulk Ω) G * dist q y^(-(d:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hmass (by positivity)
  obtain ⟨c,hcz,hvalue⟩ := hdecay a (N*ε^(1+(d:ℝ)/2)*B) w ha (fun _ => haρ)
    (by positivity) hwe hgrad
  have hc := hcz rfl
  let u := w - fun _ => c
  have hgu : gradVec u = gradVec w := grad_shift w c
  have hu : LipOffEnergy .conormal Ω.interior q a Q (volumeLoad Ω.interior F 0) u W :=
    ⟨normalize_weak hw Ω hd rfl c,henergy,smooth_sub hwe (smooth_global contDiff_const),hgu ▸ hwb⟩
  refine ⟨u,W,hu,⟨hW.1,?_⟩,by simp [u,hc],?_,?_,?_,?_⟩
  · exact hW.2.trans (by
      calc D*normLp 2 (bulk Ω) G ≤ D*(P*a*B) := by gcongr; exact hGb.2
           _ = _ := by dsimp [a];ring)
  · rw [show ellipticOp Q u = ellipticOp Q w from elliptic_shift Q w c]
    exact hsmooth.2.1
  · intro x hx
    exact (conormal_shift Q w c x (Ω.normal x)).trans (hsmooth.2.2 x hx)
  · intro y hy hr
    have hr' : T*a ≤ dist q y := by simpa only [a,R,mul_assoc] using hr
    have hr₄ : 4*a ≤ dist q y := (mul_le_mul_of_nonneg_right hT ha.le).trans hr'
    refine ⟨(hvalue y hy hr').trans ?_,(show ‖gradVec u y‖ ≤ _ from hgu ▸ hgrad y hy hr₄).trans ?_⟩
    · calc
        _ = H*N*ε^(1+(d:ℝ)/2)*(dist q y)^(1-(d:ℝ))*B := by ring
        _ ≤ _ := by gcongr; linarith
    · have hN : 0 ≤ N := by dsimp [N]; positivity
      calc
        _ = N*ε^(1+(d:ℝ)/2)*(dist q y)^(-(d:ℝ))*B := by ring
        _ ≤ _ := by gcongr; nlinarith [mul_nonneg hH.le hN]
  · intro h
    obtain ⟨hws,hwe,hwb,hwg⟩ := hsmooth.1 h
    refine ⟨smooth_sub hws (smooth_global contDiff_const), ?_, ?_, hgu ▸ hwg⟩
    · rw [show ellipticOp Q u = ellipticOp Q w from elliptic_shift Q w c]; exact hwe
    · intro x hx
      exact (conormal_shift Q w c x (Ω.normal x)).trans (hwb x hx)

private theorem green_limit (Ω : Domain d) (hd : 2 ≤ d) (A : Coeff d m)
    (hA : SmoothCoeffNear (closure Ω.interior) A) (hA' : SmoothCoeffNear (closure Ω.interior) (adjoint A))
    {v : ℕ → Field d m} {f : ℕ → Field d m} {t F : Field d m}
    (hv : ∀ j, SmoothNear (closure Ω.interior) (v j))
    (hEq : ∀ j, EqOn (ellipticOp (adjoint A) (v j)) (f j) Ω.interior)
    (hbc : ∀ j, HasBoundaryCondition .conormal (boundary Ω) Ω.normal (adjoint A) (v j) 0)
    (hf : ∀ j, MemLp (f j) 2 (bulk Ω)) (hF : MemLp F 2 (bulk Ω)) (ht : MemLp t 2 (surface Ω))
    (hfLim : Tendsto (fun j => normLp 2 (bulk Ω) (f j-F)) atTop (𝓝 0))
    (htLim : Tendsto (fun j => normLp 2 (surface Ω) (v j-t)) atTop (𝓝 0))
    (w : Field d m) (hw : SmoothNear (closure Ω.interior) w)
    (hwEq : EqOn (ellipticOp A w) 0 Ω.interior) :
    Integrable (fun x => inner ℝ (w x) (F x)) (bulk Ω) ∧
    Integrable (fun y => inner ℝ (t y) (conormal A (Ω.normal y) w y)) (surface Ω) ∧
    (∫ x, inner ℝ (w x) (F x) ∂bulk Ω) =
      ∫ y, inner ℝ (t y) (conormal A (Ω.normal y) w y) ∂surface Ω := by
  obtain ⟨_,_,htrace⟩ := DomainTrace.proof Ω hd
  have hwLp := (htrace w hw).1
  let g := fun y => conormal A (Ω.normal y) w y
  have hg : MemLp g 2 (surface Ω) := by
    apply surface_mem Ω hd
    unfold g conormal
    exact continuousOn_finsetSum _ fun i _ =>
      ((PiLp.continuous_apply 2 _ i).comp_continuousOn (continuous_on Ω.smoothNormal)).smul
      (continuous_on (smooth_subset (flux_smooth hA hw i) frontier_subset_closure))
  have hid (j : ℕ) : (∫ x, inner ℝ (f j x) (w x) ∂bulk Ω) =
      ∫ y, inner ℝ (v j y) (g y) ∂surface Ω := by
    have h₁ := DomainGreen.proof Ω Ω.interior Ω.normal hd (Microscopic.referenceClass Ω)
      (adjoint A) (v j) w hA' (hv j) hw (Or.inl Ω.bounded)
    have h₂ := DomainGreen.proof Ω Ω.interior Ω.normal hd (Microscopic.referenceClass Ω)
      A w (v j) hA hw (hv j) (Or.inl Ω.bounded)
    have hfEq : (fun x => inner ℝ (ellipticOp (adjoint A) (v j) x) (w x)) =ᵐ[bulk Ω]
        fun x => inner ℝ (f j x) (w x) := by
      filter_upwards [ae_restrict_mem (μ := volume) (Microscopic.referenceOpen Ω).measurableSet] with x hx
      rw [hEq j hx]
    have hgEq : (fun x => inner ℝ (conormal (adjoint A) (Ω.normal x) (v j) x) (w x)) =ᵐ[surface Ω] 0 := by
      filter_upwards [ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d-1))
        (isClosed_frontier.measurableSet : MeasurableSet (boundary Ω))] with x hx
      simp [hbc j x hx]
    have hw0 : (fun x => inner ℝ (ellipticOp A w x) (v j x)) =ᵐ[bulk Ω] 0 := by
      filter_upwards [ae_restrict_mem (μ := volume) (Microscopic.referenceOpen Ω).measurableSet] with x hx
      simp [hwEq hx]
    have he₁ := h₁.2.2.2
    have he₂ := h₂.2.2.2
    change _ = (∫ x, _ ∂bulk Ω) + (∫ x, _ ∂surface Ω) at he₁ he₂
    rw [integral_congr_ae hfEq, integral_congr_ae hgEq] at he₁
    rw [integral_congr_ae hw0] at he₂
    simp only [Pi.zero_apply,integral_zero,zero_add,add_zero] at he₁ he₂
    simp_rw [pair_transpose] at he₁
    rw [← he₁, he₂]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => real_inner_comm _ _
  have hleft := pair_limit hf hF hwLp hfLim
  have hright := pair_limit (fun j => (htrace (v j) (hv j)).2.2.1) ht hg htLim
  refine ⟨integrableInner hwLp hF, integrableInner ht hg, ?_⟩
  rw [show (fun x => inner ℝ (w x) (F x)) = (fun x => inner ℝ (F x) (w x)) from funext fun x => real_inner_comm _ _]
  exact tendsto_nhds_unique hleft (hright.congr fun j => (hid j).symm)

private theorem anchored_convergence (hLocal : LocalSmoothEstimate.Stmt)
    (Ω : Domain d) (hd : 2 ≤ d) (ell : ℝ) (Q : Coeff d m)
    (hQe : Elliptic ell Q) (hQs : SmoothCoeffNear (closure Ω.interior) Q)
    {M' : ℝ} (hM' : 0 ≤ M') (hQb' : ScaledCoeffBound (1+d+5) 1 (closure Ω.interior) M' Q)
    {q z : Point d} {a : ℝ} (hz : z ∈ Ω.interior \ closedBall q a)
    {u : Field d m} {W : FluxField d m} {v : ℕ → Field d m} {V : ℕ → FluxField d m}
    (hus : SmoothNear (closure Ω.interior \ closedBall q a) u)
    (hWu : HasWeakGradientOn Ω.interior u W) (hWv : ∀ j, HasWeakGradientOn Ω.interior (v j) (V j))
    (hvsm : ∀ j, SmoothNear (closure Ω.interior) (v j)) (huz : u z = 0) (hvz : ∀ j, v j z = 0)
    (hue : EqOn (ellipticOp Q u) 0 (Ω.interior \ closedBall q a))
    (hub : HasBoundaryCondition .conormal (boundary Ω \ closedBall q a) Ω.normal Q u 0)
    (hve : ∀ j, EqOn (ellipticOp Q (v j)) 0 (Ω.interior \ closedBall q a))
    (hvb : ∀ j, HasBoundaryCondition .conormal (boundary Ω \ closedBall q a) Ω.normal Q (v j) 0)
    (hVlim : Tendsto (fun j => normLp 2 (bulk Ω) (V j-W)) atTop (𝓝 0)) :
    Tendsto (fun j => normLp 2 (bulk Ω) (v j-u)) atTop (𝓝 0) ∧
      (∀ y ∈ closure Ω.interior \ closedBall q a, Tendsto (fun j => v j y) atTop (𝓝 (u y))) ∧
      (∀ y ∈ closure Ω.interior \ closedBall q a, Tendsto (fun j => gradVec (v j) y) atTop (𝓝 (gradVec u y))) := by
  let S := closure Ω.interior \ closedBall q a
  have := WeakNeumannAux.bulkFinite Ω
  have : IsFiniteMeasure (volume.restrict Ω.interior) := WeakNeumannAux.bulkFinite Ω
  obtain ⟨P',hP',hpoincare⟩ := weak_poincare (m := m) Ω hd
  let c (j : ℕ) := volumeMean Ω.interior (v j-u)
  let w (j : ℕ) := (v j-u) - fun _ => c j
  have hwLp (j : ℕ) : MemLp (w j) 2 (bulk Ω) := ((hWv j).1.sub hWu.1).sub (memLp_const _)
  have hwLim : Tendsto (fun j => normLp 2 (bulk Ω) (w j)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => lpNorm_nonneg) (fun j => hpoincare _ _ (weak_sub (hWv j) hWu))
      (by simpa only [mul_zero] using hVlim.const_mul P')
  have hwsm (j : ℕ) : SmoothNear S (w j) :=
    smooth_sub (smooth_sub (smooth_subset (hvsm j) sdiff_subset) hus) (smooth_global contDiff_const)
  have hwe (j : ℕ) : EqOn (ellipticOp Q (w j)) 0 (Ω.interior \ closedBall q a) := by
    intro x hx
    have hx' : x ∈ S := ⟨subset_closure hx.1,hx.2⟩
    rw [elliptic_shift Q (v j-u) (c j),
      elliptic_sub_at (fun i k α β => smooth_subset (hQs i k α β) sdiff_subset)
        (smooth_subset (hvsm j) sdiff_subset) hus hx', hve j hx, hue hx]
    simp
  have hwb (j : ℕ) : HasBoundaryCondition .conormal (boundary Ω \ closedBall q a) Ω.normal Q (w j) 0 := by
    intro x hx
    have hx' : x ∈ S := ⟨frontier_subset_closure hx.1,hx.2⟩
    rw [conormal_shift, conormal_sub_at ((smooth_point (hvsm j) hx'.1).differentiableAt (by simp))
      ((smooth_point hus hx').differentiableAt (by simp)), hvb j x hx, hub x hx]
    simp
  have hwPoint (y : Point d) (hy : y ∈ S) :
      Tendsto (fun j => ‖w j y‖ + ‖gradVec (w j) y‖) atTop (𝓝 0) := by
    obtain ⟨J,hJ,hJb⟩ := local_eval hLocal Ω hd ell Q hQe hQs hM' hQb' hy
    exact squeeze_zero (fun _ => by positivity) (fun j => hJb _ (hwsm j) (hwLp j) (hwe j) (hwb j))
      (by simpa only [mul_zero] using hwLim.const_mul J)
  have hcLim : Tendsto c atTop (𝓝 0) := by
    have hz' : z ∈ S := ⟨subset_closure hz.1,hz.2⟩
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun j => by
      have he : w j z = -c j := by simp [w,hvz j,huz]
      rw [he,norm_neg]
      exact le_add_of_nonneg_right (norm_nonneg _)) (hwPoint z hz')
  have hvLp (j : ℕ) := (hWv j).1
  have hvLim : Tendsto (fun j => normLp 2 (bulk Ω) (v j-u)) atTop (𝓝 0) := by
    have hcNorm := hcLim.norm
    have hconst (j : ℕ) : normLp 2 (bulk Ω) (fun _ : Point d => c j) =
        ‖c j‖ * (bulk Ω).real univ ^ (1/2 : ℝ) := by
      rw [normLp,WeakNeumannAux.exponentTwo,lpNorm_const' (by norm_num) (by norm_num)]
      norm_num
    refine squeeze_zero (fun _ => lpNorm_nonneg) (fun j => ?_) (by
      simpa only [hconst,norm_zero,zero_mul,add_zero] using hwLim.add (hcNorm.mul_const ((bulk Ω).real univ ^ (1/2:ℝ))))
    have he : v j-u = w j + fun _ => c j := by dsimp [w]; abel
    rw [he]
    rw [← hconst j]
    simpa only [normLp, WeakNeumannAux.exponentTwo] using
      lpNorm_add_le (hwLp j) (g := fun _ => c j) (by norm_num)
  have hpoint (y : Point d) (hy : y ∈ S) : Tendsto (fun j => v j y) atTop (𝓝 (u y)) := by
    have h := squeeze_zero (fun j => norm_nonneg (w j y)) (fun j => le_add_of_nonneg_right (norm_nonneg _)) (hwPoint y hy)
    have h' : Tendsto (fun j => w j y) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [sub_zero] using h)
    have ht := h'.add hcLim
    have ht' : Tendsto (fun j => v j y-u y) atTop (𝓝 0) := by simpa [w,Pi.sub_apply] using ht
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using ht'.norm)
  have hpointG (y : Point d) (hy : y ∈ S) : Tendsto (fun j => gradVec (v j) y) atTop (𝓝 (gradVec u y)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) (hwPoint y hy)
    have he : gradVec (w j) y = gradVec (v j) y-gradVec u y :=
      congrFun (grad_shift (v j-u) (c j)) y |>.trans
        (grad_sub_at ((smooth_point (hvsm j) hy.1).differentiableAt (by simp))
          ((smooth_point hus hy).differentiableAt (by simp)))
    rw [← he]
    exact le_add_of_nonneg_left (norm_nonneg _)
  exact ⟨hvLim,hpoint,hpointG⟩

private theorem gradient_derivative_bound (hGlobal : GlobalSmoothH2.Stmt)
    (Ω : Domain d) (hd : 2 ≤ d) (ell : ℝ) (Q : Coeff d m)
    (hQe : Elliptic ell Q) (hQs : SmoothCoeffNear (closure Ω.interior) Q)
    {M' : ℝ} (hM' : 0 ≤ M') (hQb1 : ScaledCoeffBound 1 1 (closure Ω.interior) M' Q)
    {v f : ℕ → Field d m} (hF₂ : ∀ j, MemLp (f j) 2 (bulk Ω))
    (hGlp : ∀ j, MemLp (gradVec (v j)) 2 (bulk Ω))
    (hvsm : ∀ j, SmoothNear (closure Ω.interior) (v j)) (hfs : ∀ j, SmoothNear (closure Ω.interior) (f j))
    (hvEq : ∀ j, EqOn (ellipticOp Q (v j)) (f j) Ω.interior)
    (hvbc : ∀ j, HasBoundaryCondition .conormal (boundary Ω) Ω.normal Q (v j) 0) :
    ∃ L ≥ 0, ∀ i j, normLp 2 (bulk Ω) (fderiv ℝ (gradVec (v i))-fderiv ℝ (gradVec (v j))) ≤
      L*(normLp 2 (bulk Ω) (f i-f j)+normLp 2 (bulk Ω) (gradVec (v i)-gradVec (v j))) := by
  obtain ⟨_,_,hDom⟩ := DomainTrace.proof Ω hd
  obtain ⟨H,hH,hH2'⟩ := hGlobal (m := m) Ω ell M' hd hQe.1 hM'
  refine ⟨‖pack d m‖*H, by positivity, fun i j => ?_⟩

  let w' := v i-v j
  have hws := smooth_sub (hvsm i) (hvsm j)
  have hgs := smooth_gradient hws
  have hgradEq : gradVec w' =ᵐ[bulk Ω] gradVec (v i)-gradVec (v j) := by
    filter_upwards [ae_restrict_mem (μ := volume) (Microscopic.referenceOpen Ω).measurableSet] with x hx
    exact grad_sub_at ((smooth_point (hvsm i) (subset_closure hx)).differentiableAt (by simp))
      ((smooth_point (hvsm j) (subset_closure hx)).differentiableAt (by simp))
  have he : EqOn (ellipticOp Q w') (f i-f j) Ω.interior := fun x hx => by
    exact (elliptic_sub_at hQs (hvsm i) (hvsm j) (subset_closure hx)).trans (by rw [hvEq i hx,hvEq j hx];rfl)
  have hb : HasBoundaryCondition .conormal (boundary Ω) Ω.normal Q w' 0 := fun x hx => by
    rw [conormal_sub_at ((smooth_point (hvsm i) (frontier_subset_closure hx)).differentiableAt (by simp))
      ((smooth_point (hvsm j) (frontier_subset_closure hx)).differentiableAt (by simp)), hvbc i x hx,hvbc j x hx]
    simp
  have hz : normalFlux Ω.normal (0 : FluxField d m) = 0 := by
    funext x
    have h (i : Fin d) : fluxRow (0 : FluxField d m) i x = 0 := by apply WithLp.ofLp_injective 2; rfl
    simp [normalFlux,h]
  have hzero : MemLp (0 : FluxField d m) 2 (volume.restrict Ω.interior) := MemLp.zero
  have hzero' : MemLp (fun x : Point d => fderiv ℝ (0 : FluxField d m) x) 2 (volume.restrict Ω.interior) := by
    exact (hDom (0 : FluxField d m) (smooth_global contDiff_const)).2.1
  have hbc : HasBoundaryCondition .conormal (frontier Ω.interior) Ω.normal Q w' (normalFlux Ω.normal (0 : FluxField d m)) := by
    rw [hz]; exact hb
  have hfLp : MemLp (f i-f j) 2 (volume.restrict Ω.interior) := (hF₂ i).sub (hF₂ j)
  have hgLp : MemLp (gradVec w') 2 (volume.restrict Ω.interior) :=
    ((hGlp i).sub (hGlp j)).ae_eq hgradEq.symm
  have hh := hH2' Ω.interior Ω.normal (Microscopic.referenceClass Ω) .conormal 1 Q (f i-f j) w' 0
    one_pos le_rfl hQe hQs hQb1 hws (smooth_sub (hfs i) (hfs j)) (smooth_global contDiff_const)
    he hbc hfLp hzero hzero' hgLp
  have hhe : MemLp (hessian w') 2 (bulk Ω) := by simpa only [WeakNeumannAux.exponentTwo,bulk] using hh.1
  have hdEq : fderiv ℝ (gradVec w') =ᵐ[bulk Ω] fderiv ℝ (gradVec (v i))-fderiv ℝ (gradVec (v j)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (Microscopic.referenceOpen Ω).measurableSet] with x hx
    have hloc : gradVec w' =ᶠ[𝓝 x] gradVec (v i)-gradVec (v j) := by
      filter_upwards [(Microscopic.referenceOpen Ω).mem_nhds hx] with y hy
      exact grad_sub_at ((smooth_point (hvsm i) (subset_closure hy)).differentiableAt (by simp))
        ((smooth_point (hvsm j) (subset_closure hy)).differentiableAt (by simp))
    rw [hloc.fderiv_eq, fderiv_sub ((smooth_point (smooth_gradient (hvsm i)) (subset_closure hx)).differentiableAt (by simp))
      ((smooth_point (smooth_gradient (hvsm j)) (subset_closure hx)).differentiableAt (by simp))]
    rfl
  rw [← norm_congr hdEq]
  have hc := norm_compare (norm_nonneg (pack d m)) (hDom (gradVec w') hgs).2.1.aestronglyMeasurable hhe
    (by filter_upwards [ae_restrict_mem (μ := volume) (Microscopic.referenceOpen Ω).measurableSet] with x hx
        using derivative_gradient (smooth_point hws (subset_closure hx)))
  have hh' := hh.2
  simp only [fderiv_zero, normLp, lpNorm_zero, add_zero, zero_add, inv_one, one_mul] at hh'
  change normLp 2 (bulk Ω) (hessian w') ≤ (H:ℝ)*(normLp 2 (bulk Ω) (f i-f j)+normLp 2 (bulk Ω) (gradVec w')) at hh'
  rw [norm_congr hgradEq] at hh'
  exact hc.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh' (norm_nonneg _))

private theorem paired_traces (hGlobal : GlobalSmoothH2.Stmt)
    (Ω : Domain d) (hd : 2 ≤ d) (ell : ℝ) (Q : Coeff d m)
    (hQe : Elliptic ell Q) (hQs : SmoothCoeffNear (closure Ω.interior) Q)
    {M' : ℝ} (hM' : 0 ≤ M') (hQb1 : ScaledCoeffBound 1 1 (closure Ω.interior) M' Q)
    {u F : Field d m} {W : FluxField d m} {v f : ℕ → Field d m}
    (hu : MemLp u 2 (bulk Ω)) (hW : MemLp W 2 (bulk Ω)) (hF : MemLp F 2 (bulk Ω))
    (hF₂ : ∀ j, MemLp (f j) 2 (bulk Ω)) (hGlp : ∀ j, MemLp (gradVec (v j)) 2 (bulk Ω))
    (hvsm : ∀ j, SmoothNear (closure Ω.interior) (v j)) (hfs : ∀ j, SmoothNear (closure Ω.interior) (f j))
    (hvEq : ∀ j, EqOn (ellipticOp Q (v j)) (f j) Ω.interior)
    (hvbc : ∀ j, HasBoundaryCondition .conormal (boundary Ω) Ω.normal Q (v j) 0)
    (hvLim : Tendsto (fun j => normLp 2 (bulk Ω) (v j-u)) atTop (𝓝 0))
    (hfLim : Tendsto (fun j => normLp 2 (bulk Ω) (f j-F)) atTop (𝓝 0))
    (hGlim : Tendsto (fun j => normLp 2 (bulk Ω) (gradVec (v j)-W)) atTop (𝓝 0)) :
    ∃ t Z, LipTrace (closure Ω.interior) Ω.interior (surface Ω) u t ∧
      LipTrace (closure Ω.interior) Ω.interior (surface Ω) W Z ∧
      Tendsto (fun j => normLp 2 (surface Ω) (v j-t)) atTop (𝓝 0) ∧
      Tendsto (fun j => normLp 2 (surface Ω) (gradVec (v j)-Z)) atTop (𝓝 0) := by
  have hGc := norm_cauchy hGlp hW hGlim
  have hFc := norm_cauchy hF₂ hF hfLim
  obtain ⟨_,_,hDom⟩ := DomainTrace.proof Ω hd
  have hdv (i j : ℕ) : normLp 2 (bulk Ω) (fderiv ℝ (v i)-fderiv ℝ (v j)) ≤
      normLp 2 (bulk Ω) (gradVec (v i)-gradVec (v j)) := by
    have he : fderiv ℝ (v i-v j) =ᵐ[bulk Ω] fderiv ℝ (v i)-fderiv ℝ (v j) := by
      filter_upwards [ae_restrict_mem (μ := volume) (Microscopic.referenceOpen Ω).measurableSet] with x hx
      exact fderiv_sub ((smooth_point (hvsm i) (subset_closure hx)).differentiableAt (by simp))
        ((smooth_point (hvsm j) (subset_closure hx)).differentiableAt (by simp))
    rw [← norm_congr he]
    have hh := norm_compare (K := 1) zero_le_one (hDom (v i-v j) (smooth_sub (hvsm i) (hvsm j))).2.1.aestronglyMeasurable
      ((hGlp i).sub (hGlp j)) (by
        filter_upwards [ae_restrict_mem (μ := volume) (Microscopic.referenceOpen Ω).measurableSet] with x hx
        simp only [one_mul, Pi.sub_apply]
        rw [← grad_sub_at ((smooth_point (hvsm i) (subset_closure hx)).differentiableAt (by simp))
          ((smooth_point (hvsm j) (subset_closure hx)).differentiableAt (by simp))]
        exact derivative_le_gradient _ _)
    simpa only [one_mul] using hh
  have hder : ∀ b > (0:ℝ), ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j →
      normLp 2 (bulk Ω) (fderiv ℝ (v i)-fderiv ℝ (v j)) < b := by
    intro b hb
    obtain ⟨N,hN⟩ := hGc b hb
    exact ⟨N,fun i j hi hj => (hdv i j).trans_lt (hN i j hi hj)⟩
  obtain ⟨t,ht,htLim⟩ := trace_limit Ω hd hvsm hu hvLim hder
  obtain ⟨H,hH,hderG⟩ := gradient_derivative_bound hGlobal Ω hd ell Q hQe hQs hM' hQb1
    hF₂ hGlp hvsm hfs hvEq hvbc
  have hder' : ∀ b > (0:ℝ), ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j →
      normLp 2 (bulk Ω) (fderiv ℝ (gradVec (v i))-fderiv ℝ (gradVec (v j))) < b := by
    intro b hb
    let L := 1+H
    have hL : 0 < L := by dsimp [L]; positivity
    let η := b/(4*L)
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨N,hN⟩ := hGc η hη
    obtain ⟨M,hM⟩ := hFc η hη
    refine ⟨max N M,fun i j hi hj => (hderG i j).trans_lt ?_⟩
    calc
      _ ≤ L*(η+η) := by
        have hn := hN i j ((le_max_left _ _).trans hi) ((le_max_left _ _).trans hj)
        have hm := hM i j ((le_max_right _ _).trans hi) ((le_max_right _ _).trans hj)
        gcongr <;> first | exact add_nonneg lpNorm_nonneg lpNorm_nonneg | linarith
      _ < b := by dsimp [η]; field_simp; linarith
  obtain ⟨Z,hZ,hZLim⟩ := trace_limit Ω hd (fun j => smooth_gradient (hvsm j)) hW hGlim hder'
  exact ⟨t,Z,ht,hZ,htLim,hZLim⟩

private theorem traces_of_solutions (hLocal : LocalSmoothEstimate.Stmt) (hGlobal : GlobalSmoothH2.Stmt)
    (Ω : Domain d) (hd : 2 ≤ d) (ell : ℝ) (Q : Coeff d m)
    (hQe : Elliptic ell Q) (hQs : SmoothCoeffNear (closure Ω.interior) Q)
    {M' : ℝ} (hM' : 0 ≤ M') (hQb' : ScaledCoeffBound (1+d+5) 1 (closure Ω.interior) M' Q)
    {q z : Point d} {a : ℝ} (hz : z ∈ Ω.interior \ closedBall q a)
    {u F : Field d m} {W : FluxField d m} {v f : ℕ → Field d m} {V : ℕ → FluxField d m}
    (hus : SmoothNear (closure Ω.interior \ closedBall q a) u)
    (hWu : HasWeakGradientOn Ω.interior u W) (hWv : ∀ j, HasWeakGradientOn Ω.interior (v j) (V j))
    (hvsm : ∀ j, SmoothNear (closure Ω.interior) (v j)) (huz : u z = 0) (hvz : ∀ j, v j z = 0)
    (hue : EqOn (ellipticOp Q u) 0 (Ω.interior \ closedBall q a))
    (hub : HasBoundaryCondition .conormal (boundary Ω \ closedBall q a) Ω.normal Q u 0)
    (hve : ∀ j, EqOn (ellipticOp Q (v j)) 0 (Ω.interior \ closedBall q a))
    (hvb : ∀ j, HasBoundaryCondition .conormal (boundary Ω \ closedBall q a) Ω.normal Q (v j) 0)
    (hF : MemLp F 2 (bulk Ω)) (hF₂ : ∀ j, MemLp (f j) 2 (bulk Ω))
    (hGlp : ∀ j, MemLp (gradVec (v j)) 2 (bulk Ω)) (hfs : ∀ j, SmoothNear (closure Ω.interior) (f j))
    (hvEq : ∀ j, EqOn (ellipticOp Q (v j)) (f j) Ω.interior)
    (hvbc : ∀ j, HasBoundaryCondition .conormal (boundary Ω) Ω.normal Q (v j) 0)
    (hVlim : Tendsto (fun j => normLp 2 (bulk Ω) (V j-W)) atTop (𝓝 0))
    (hfLim : Tendsto (fun j => normLp 2 (bulk Ω) (f j-F)) atTop (𝓝 0))
    (hGlim : Tendsto (fun j => normLp 2 (bulk Ω) (gradVec (v j)-W)) atTop (𝓝 0)) :
    ∃ t Z, LipTrace (closure Ω.interior) Ω.interior (surface Ω) u t ∧
      LipTrace (closure Ω.interior) Ω.interior (surface Ω) W Z ∧
      Tendsto (fun j => normLp 2 (surface Ω) (v j-t)) atTop (𝓝 0) ∧
      Tendsto (fun j => normLp 2 (surface Ω) (gradVec (v j)-Z)) atTop (𝓝 0) ∧
      t =ᵐ[(surface Ω).restrict (boundary Ω \ closedBall q a)] u ∧
      Z =ᵐ[(surface Ω).restrict (boundary Ω \ closedBall q a)] gradVec u := by
  obtain ⟨hvLim,hpoint,hpointG⟩ := anchored_convergence hLocal Ω hd ell Q hQe hQs hM' hQb' hz
    hus hWu hWv hvsm huz hvz hue hub hve hvb hVlim
  let S := closure Ω.interior \ closedBall q a
  have hQb1 : ScaledCoeffBound 1 1 (closure Ω.interior) M' Q :=
    fun i j α β l hl x hx => hQb' i j α β l (hl.trans (by omega)) x hx
  obtain ⟨t,Z,ht,hZ,htLim,hZLim⟩ := paired_traces hGlobal Ω hd ell Q hQe hQs hM' hQb1
    hWu.1 hWu.2.1 hF hF₂ hGlp hvsm hfs hvEq hvbc hvLim hfLim hGlim
  obtain ⟨_,_,hDom⟩ := DomainTrace.proof Ω hd
  have hSb : boundary Ω \ closedBall q a ⊆ S := sdiff_subset_sdiff_left frontier_subset_closure
  have hSm : MeasurableSet (boundary Ω \ closedBall q a) := isClosed_frontier.measurableSet.diff isClosed_closedBall.measurableSet
  have htfar := ae_limit_on hSm (fun j => (hDom (v j) (hvsm j)).2.2.1) ht.2.2.1 htLim
    (fun y hy => hpoint y (hSb hy))
  have hZfar := ae_limit_on hSm (fun j => (hDom (gradVec (v j)) (smooth_gradient (hvsm j))).2.2.1) hZ.2.2.1 hZLim
    (fun y hy => hpointG y (hSb hy))
  exact ⟨t,Z,ht,hZ,htLim,hZLim,htfar,hZfar⟩

end BoundaryLayers.Microscopic

namespace BoundaryLayers

open Microscopic MicroscopicAdjointAux

public theorem LipMicroscopicAdjoint.of_inputs (hJet : RateCoefficientFinite.Stmt)
    (hDip : LipDipoleGradient.Stmt) (hOff : LipOffRepresentative.Stmt)
    (hTail : LipDecayToConstant.Stmt) (hSmooth : SmoothEnergySolution.Stmt)
    (hH2 : LocalSmoothH2.Stmt) (hGlobal : GlobalSmoothH2.Stmt)
    (hLocal : LocalSmoothEstimate.Stmt) : LipMicroscopicAdjoint.Stmt := by
  classical
  intro d m Ω ell A K hd hA hAs hK
  obtain ⟨δ,R,C₀,C₁,hδ,hR,hC₀,hC₁,hsolve⟩ :=
    normalized_solve hJet hDip hOff hTail hSmooth Ω hd ell A hA hAs K hK
  have hR₁ : 1 ≤ R := by linarith
  obtain ⟨δ',T,hδ',hT,htrace⟩ := LipMicroscopicTraces.of_inputs hH2 hJet Ω ell A R hd hA hAs hR₁
  let D := 1+C₀+C₁
  let C := D + T*D
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have h₀D : C₀ ≤ D := by dsimp [D]; linarith
  have h₁D : C₁ ≤ D := by dsimp [D]; linarith
  have hDC : D ≤ C := by dsimp [C]; nlinarith
  have hTC : T*D ≤ C := by dsimp [C]; linarith
  refine ⟨min δ δ',R,C,lt_min hδ hδ',hR,hC,?_⟩
  intro q hq ε hε hε₀ F hF hFs hmean
  let a := K*ε
  have ha : 0 < a := by dsimp [a]; positivity
  let Q := adjoint (oscillating A ε)
  let B := normLp 2 (bulk Ω) F
  let σ := (surface Ω).restrict (ball q (R*ε))
  obtain ⟨z,hz,hsolve⟩ := hsolve q hq ε hε (hε₀.trans (min_le_left _ _))
  obtain ⟨u,W,hu,hW,huz,hue,hub,hfar,_⟩ := hsolve F hF hFs hmean
  obtain ⟨f,hf,hfLim⟩ := cap_approximants Ω (frontier_subset_closure hq) ha hF hFs hmean
  have hF₂ (j : ℕ) : MemLp (f j) 2 (bulk Ω) := (hf j).2.2.1
  have hfs (j : ℕ) := smooth_global (S := closure Ω.interior) (hf j).1.1
  choose v V hv hV hvz hve hvb hvfar hvs using fun j => hsolve (f j) (hF₂ j) (hf j).2.1 (hf j).2.2.2
  have hvs' (j : ℕ) := hvs j (hfs j)
  have hvsm (j : ℕ) := (hvs' j).1
  have hvEq (j : ℕ) := (hvs' j).2.1
  have hvbc (j : ℕ) := (hvs' j).2.2.1
  have hvgrad (j : ℕ) := (hvs' j).2.2.2
  have hWu := full_weak Ω hu.1
  have hWv (j : ℕ) := full_weak Ω (hv j).1
  obtain ⟨M,hM,hAM,hsetup⟩ := coefficient_setup hJet Ω ell A hA hAs
  obtain ⟨hQe,hQs,hQb⟩ := hsetup ε hε
  obtain ⟨P,hP,henergy⟩ := source_energy (m := m) Ω hd
  have := WeakNeumannAux.bulkFinite Ω
  have : IsFiniteMeasure (volume.restrict Ω.interior) := WeakNeumannAux.bulkFinite Ω
  have hgradbound (j : ℕ) : normLp 2 (bulk Ω) (V j - W) ≤
      (P*a/ell)*normLp 2 (bulk Ω) (f j-F) := by
    have he := energy_sub (source_pair (hF₂ j)) (source_pair hF) (hv j).2.1 hu.2.1
    have hFs' : EqOn (f j-F) 0 (Ω.interior \ ball q a) := fun x hx => by
      simp [(hf j).2.1 hx,hFs hx]
    have hmean' : (∫ x, (f j-F) x ∂bulk Ω) = 0 := by
      simp only [Pi.sub_apply,integral_sub ((hF₂ j).integrable (by norm_num))
        (hF.integrable (by norm_num)),(hf j).2.2.2,hmean,sub_zero]
    have hn := henergy ell M Q hQe hQs hQb q (frontier_subset_closure hq) a ha
      (f j-F) (V j-W) ((hF₂ j).sub hF) hFs' hmean' he
    exact hn.trans_eq (by ring)
  have hVlim : Tendsto (fun j => normLp 2 (bulk Ω) (V j-W)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => lpNorm_nonneg) hgradbound (by simpa only [mul_zero] using hfLim.const_mul (P*a/ell))
  have hGlp (j : ℕ) : MemLp (gradVec (v j)) 2 (bulk Ω) :=
    (hWv j).2.1.ae_eq (hvgrad j).symm
  have hGlim : Tendsto (fun j => normLp 2 (bulk Ω) (gradVec (v j)-W)) atTop (𝓝 0) := by
    have he (j : ℕ) : normLp 2 (bulk Ω) (gradVec (v j)-W) = normLp 2 (bulk Ω) (V j-W) :=
      lpNorm_congr_ae ((hvgrad j).sub EventuallyEq.rfl)
    simpa only [he] using hVlim
  obtain ⟨hAdjE,hAdjS,hAdjB⟩ := CellAdjointCoefficients.proof d m ell A
  let k := 1+d+5
  let M' := (max 1 (1/ε))^k*M
  have hM' : 0 ≤ M' := by dsimp [M']; positivity
  have hQb' : ScaledCoeffBound k 1 (closure Ω.interior) M' Q := by
    have h := LipCoefficientRescale.proof k M (adjoint A) hM.le (hAdjS hAs)
      (fun j hj => hAdjB (2*d+6) M hAM j (hj.trans (by dsimp [k]; omega))) ε 1 hε one_pos
    exact fun i j α β l hl x _ => h i j α β l hl x (mem_univ _)
  obtain ⟨t,Z,ht,hZ,htLim,hZLim,htfar,hZfar⟩ := traces_of_solutions hLocal hGlobal Ω hd ell Q hQe hQs hM' hQb'
    hz hu.2.2.1 hWu hWv hvsm huz hvz hue hub hve hvb hF hF₂ hGlp hfs hvEq hvbc hVlim hfLim hGlim
  obtain ⟨_,_,hDom⟩ := DomainTrace.proof Ω hd
  have hnear (j : ℕ) : LpBound 2 σ (v j) (T*D*ε^(3/2:ℝ)*normLp 2 (bulk Ω) (f j)) ∧
      LpBound 2 σ (gradVec (v j)) (T*D*Real.sqrt ε*normLp 2 (bulk Ω) (f j)) := by
    let Bj := normLp 2 (bulk Ω) (f j)
    have hBj : 0 ≤ Bj := lpNorm_nonneg
    have hFj : LpBound 2 (bulk Ω) (f j) (D*Bj) :=
      ⟨by simpa only [WeakNeumannAux.exponentTwo] using hF₂ j, by dsimp [D]; nlinarith⟩
    have hGj : LpBound 2 (bulk Ω) (gradVec (v j)) (ε*(D*Bj)) := by
      refine ⟨by simpa only [WeakNeumannAux.exponentTwo] using hGlp j, ?_⟩
      rw [norm_congr (hvgrad j)]
      exact (hV j).2.trans (by
        change C₀*ε*Bj ≤ ε*(D*Bj)
        calc
          _ = C₀*(ε*Bj) := by ring
          _ ≤ D*(ε*Bj) := mul_le_mul_of_nonneg_right h₀D (by positivity)
          _ = _ := by ring)
    have hAnn (y : Point d) (hy : y ∈ Ω.interior) (hr : R*ε ≤ dist q y) (_ : dist q y ≤ 2*R*ε) :
        ‖v j y‖ ≤ ε^(2-(d:ℝ)/2)*(D*Bj) := by
      have hεr : ε ≤ dist q y := (le_mul_of_one_le_left hε.le hR₁).trans hr
      have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
      have hp := Real.rpow_le_rpow_of_nonpos hε hεr (show 1-(d:ℝ)≤0 by linarith)
      calc
        _ ≤ C₁*ε^(1+(d:ℝ)/2)*(dist q y)^(1-(d:ℝ))*Bj := (hvfar j y (subset_closure hy) hr).1
        _ ≤ C₁*ε^(1+(d:ℝ)/2)*ε^(1-(d:ℝ))*Bj := by gcongr
        _ = C₁*ε^(2-(d:ℝ)/2)*Bj := by rw [mul_assoc C₁, ← Real.rpow_add hε]; ring_nf
        _ ≤ _ := by
          calc
            _ = C₁*(ε^(2-(d:ℝ)/2)*Bj) := by ring
            _ ≤ D*(ε^(2-(d:ℝ)/2)*Bj) := mul_le_mul_of_nonneg_right h₁D (by positivity)
            _ = _ := by ring
    simpa only [mul_assoc, mul_left_comm] using htrace q hq ε hε (hε₀.trans (min_le_right _ _))
      (v j) (f j) (D*Bj) (by positivity) (hvsm j) (hfs j) (hvEq j) (hvbc j) hFj hGj hAnn
  have htt := pass_bound Ω Measure.restrict_le_self hF₂ hF hfLim (fun j => (hDom (v j) (hvsm j)).2.2.1) ht.2.2.1 htLim
    (T*D*ε^(3/2:ℝ)) (fun j => (hnear j).1)
  have hZZ := pass_bound Ω Measure.restrict_le_self hF₂ hF hfLim (fun j => (hDom (gradVec (v j)) (smooth_gradient (hvsm j))).2.2.1) hZ.2.2.1 hZLim
    (T*D*Real.sqrt ε) (fun j => (hnear j).2)
  refine ⟨u,t,W,Z,hu,⟨hW.1,hW.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h₀D.trans hDC) hε.le) lpNorm_nonneg)⟩,ht,hZ,htfar,hZfar,
    surface_identity Ω hd hvsm ht.2.2.1 hZ.2.2.1 htLim hZLim,
    ⟨htt.1,htt.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTC (by positivity)) lpNorm_nonneg)⟩,
    ⟨hZZ.1,hZZ.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTC (by positivity)) lpNorm_nonneg)⟩,?_,?_⟩
  · intro y hy; dsimp; intro hr
    exact ⟨(hfar y hy hr).1.trans (by gcongr <;> first | exact h₁D.trans hDC | exact lpNorm_nonneg),
      (hfar y hy hr).2.trans (by gcongr <;> first | exact h₁D.trans hDC | exact lpNorm_nonneg)⟩
  · exact green_limit Ω hd (oscillating A ε)
      (fun i j α β => smooth_global ((hAs.2 i j α β).comp (contDiff_id.const_smul ε⁻¹)))
      hQs hvsm hvEq hvbc hF₂ hF ht.2.2.1 hfLim htLim

end BoundaryLayers
