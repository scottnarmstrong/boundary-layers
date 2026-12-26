/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lip.Rate
public import BoundaryLayers.Statements.Lip.UniformInputs
public import BoundaryLayers.Statements.Cell.Correctors
public import BoundaryLayers.Statements.Found.Estimates
public import BoundaryLayers.Statements.Found.Solvability
public import BoundaryLayers.Statements.Found.Trace
import BoundaryLayers.Proofs.Cell.CellColumns.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.CoerciveGradientSpaceSolve.EnergySolve
import BoundaryLayers.Proofs.Found.ConvexPoincareAndHardy.PoincareHardy
import BoundaryLayers.Proofs.Found.LocalizedScalarAndFluxLoads.Main
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Common-load cap estimate, PROOF §2.1. The corrected energy estimate is the
square-root scale in SLN L3547–3557. SLN L3692–3710 refers to the Dirichlet
argument for the nonsymmetric Neumann estimate. Here cap Poincaré is applied
after the correction, at the square-root scale. -/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem exponentTwo : exponent 2 = 2 := by norm_num [exponent]

private theorem boundByNorm {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {D : Set (Point d)} {f : Point d → E} {g : Point d → F}
    (hf : AEStronglyMeasurable f (volume.restrict D))
    (hg : MemLp g 2 (volume.restrict D))
    (h : ∀ᵐ x ∂volume.restrict D, ‖f x‖ ≤ ‖g x‖) :
    LpBound 2 (volume.restrict D) f (normLp 2 (volume.restrict D) g) := by
  have he := eLpNorm_mono_ae (p := (2 : ℝ≥0∞)) hf h
  unfold LpBound normLp
  rw [exponentTwo]
  exact ⟨memLp_iff.mpr (he.trans_lt hg.eLpNorm_lt_top), ENNReal.toReal_mono hg.eLpNorm_ne_top he⟩

private def packGradient (d m : ℕ) :
    (Point d →L[ℝ] Value m) →L[ℝ] Vec (Fin d × Fin m) where
  toFun L := vec fun i => L (basis i.1) i.2
  map_add' _ _ := WithLp.ofLp_injective 2 rfl
  map_smul' _ _ := WithLp.ofLp_injective 2 rfl
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (PiLp.continuous_apply 2 _ i.2).comp
      (continuous_id.clm_apply continuous_const))

private theorem nearDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {f : Point d → E} (hf : SmoothNear S f) :
    SmoothNear S (fderiv ℝ f) := by
  obtain ⟨U, hU, hSU, hfU⟩ := hf
  exact ⟨U, hU, hSU, hfU.fderiv_of_isOpen hU (by simp)⟩

private theorem nearDifferentiable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {f : Point d → E} (hf : SmoothNear S f) {x : Point d} (hx : x ∈ S) :
    DifferentiableAt ℝ f x := by
  obtain ⟨U, hU, hSU, hfU⟩ := hf
  exact (hfU.contDiffAt (hU.mem_nhds (hSU hx))).differentiableAt (by simp)

private theorem nearMeasurable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set (Point d)} {f : Point d → E} (hD : IsOpen D) (hf : SmoothNear (closure D) f) :
    AEStronglyMeasurable f (volume.restrict D) := by
  obtain ⟨U, _, hDU, hfU⟩ := hf
  exact (hfU.continuousOn.mono (subset_closure.trans hDU)).aestronglyMeasurable hD.measurableSet

private theorem packedGradient {D : Set (Point d)} (hD : IsOpen D)
    {v : Field d m} (hv : SmoothNear (closure D) v)
    (hh : MemLp (hessian v) 2 (volume.restrict D)) :
    SmoothNear (closure D) (gradVec v) ∧
    LpBound 2 (volume.restrict D) (fderiv ℝ (gradVec v))
      (‖packGradient d m‖ * normLp 2 (volume.restrict D) (hessian v)) := by
  obtain ⟨U, hU, hDU, hvU⟩ := hv
  have hv' : ContDiffOn ℝ ∞ (gradVec v) U := by
    exact (packGradient d m).contDiff.comp_contDiffOn (hvU.fderiv_of_isOpen hU (by simp))
  have hv'near : SmoothNear (closure D) (gradVec v) := ⟨U, hU, hDU, hv'⟩
  have hmeas := nearMeasurable hD (nearDerivative hv'near)
  have hle : ∀ᵐ x ∂volume.restrict D,
      ‖fderiv ℝ (gradVec v) x‖ ≤ ‖packGradient d m‖ * ‖hessian v x‖ := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have hfU : ContDiffOn ℝ ∞ (fderiv ℝ v) U := hvU.fderiv_of_isOpen hU (by simp)
    have hvAt := nearDifferentiable ⟨U, hU, hDU, hfU⟩ (subset_closure hx)
    change ‖fderiv ℝ ((packGradient d m) ∘ fderiv ℝ v) x‖ ≤ _
    rw [((packGradient d m).hasFDerivAt.comp x hvAt.hasFDerivAt).fderiv]
    have he : ‖fderiv ℝ (fderiv ℝ v) x‖ = ‖hessian v x‖ := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      rfl
    simpa only [he] using ContinuousLinearMap.opNorm_comp_le
      (packGradient d m) (fderiv ℝ (fderiv ℝ v) x)
  have hle' : ∀ᵐ x ∂volume.restrict D,
      ‖fderiv ℝ (gradVec v) x‖ ≤ ‖(‖packGradient d m‖ • hessian v) x‖ := by
    simpa only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (packGradient d m))]
      using hle
  refine ⟨hv'near, ?_⟩
  simpa [normLp, lpNorm_const_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (packGradient d m))]
    using boundByNorm hmeas (hh.const_smul ‖packGradient d m‖) hle'

private theorem cutoffProduct
    {D : Set (Point d)} (hD : IsOpen D)
    {S κ ε K : ℝ} (hSpos : 0 < S) (hκ : 0 < κ) (hκone : κ ≤ 1) (hε : 0 < ε)
    (hεone : ε ≤ 1) (hK : 0 < K) {ζ : Point d → ℝ} {w : FluxField d m}
    (hζ : SmoothNear (closure D) ζ)
    (hζone : EqOn ζ 1 (D \ boundaryStrip D (2 * κ * ε)))
    (hζbd : ∀ x ∈ closure D, 0 ≤ ζ x ∧ ζ x ≤ 1 ∧ ε * ‖fderiv ℝ ζ x‖ ≤ K)
    (hw : SmoothNear (closure D) w) (hw2 : MemLp w 2 (volume.restrict D))
    (hdw : MemLp (fderiv ℝ w) 2 (volume.restrict D))
    (hstrip : LpBound 2 (volume.restrict (boundaryStrip D (4 * κ * ε))) w
      (S * Real.sqrt (4 * κ * ε) *
        (normLp 2 (volume.restrict D) w + normLp 2 (volume.restrict D) (fderiv ℝ w)))) :
    LpBound 2 (volume.restrict D) (fun x => ε • fderiv ℝ (fun y => ζ y • w y) x)
      ((1 + 2 * K * S) * Real.sqrt ε *
        (normLp 2 (volume.restrict D) w + normLp 2 (volume.restrict D) (fderiv ℝ w))) := by
  let μ := volume.restrict D
  let strip := boundaryStrip D (4 * κ * ε)
  have hsD : strip ⊆ D := fun _ hx => hx.1
  have hs : MeasurableSet strip :=
    (hD.inter (isOpen_lt Metric.continuous_infEDist continuous_const)).measurableSet
  have hsμ : μ.restrict strip = volume.restrict strip := by
    rw [Measure.restrict_restrict hs, inter_eq_left.mpr hsD]
  have hsmall : ε ≤ Real.sqrt ε := by
    nlinarith [Real.sq_sqrt hε.le, Real.sqrt_nonneg ε]
  have hsqrt : Real.sqrt (4 * κ * ε) ≤ 2 * Real.sqrt ε := by
    calc
      _ ≤ Real.sqrt (4 * ε) := Real.sqrt_le_sqrt (by nlinarith)
      _ = _ := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  let a := ε • (fun x => ‖fderiv ℝ w x‖)
  let b := K • (fun x => ‖strip.indicator w x‖)
  have hwi := hw2.indicator hs
  have ha : MemLp a 2 μ := hdw.norm.const_smul ε
  have hb : MemLp b 2 μ := hwi.norm.const_smul K
  have hnorm : ∀ᵐ x ∂μ, ‖ε • fderiv ℝ (fun y => ζ y • w y) x‖ ≤ ‖(a + b) x‖ := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    obtain ⟨h0, h1, hbd⟩ := hζbd x (subset_closure hx)
    have hdζ : ε * ‖fderiv ℝ ζ x‖ * ‖w x‖ ≤ K * ‖strip.indicator w x‖ := by
      by_cases hxs : x ∈ strip
      · rw [indicator_of_mem hxs]
        exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
      · have hgt : ENNReal.ofReal (2 * κ * ε) < Metric.infEDist x (frontier D) :=
          ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith [mul_pos hκ hε])).trans_le
            (le_of_not_gt (fun hl => hxs ⟨hx, hl⟩))
        have hloc : ζ =ᶠ[𝓝 x] (1 : Point d → ℝ) := by
          filter_upwards [hD.mem_nhds hx,
            (isOpen_lt continuous_const Metric.continuous_infEDist).mem_nhds hgt] with y hy hyt
          exact hζone ⟨hy, fun ht => (not_lt_of_ge (le_of_lt hyt)) ht.2⟩
        rw [hloc.fderiv_eq, show fderiv ℝ (1 : Point d → ℝ) x = 0 by
          exact fderiv_const_apply (𝕜 := ℝ) (x := x) (1 : ℝ), indicator_of_notMem hxs]
        simp
    rw [fderiv_fun_smul (nearDifferentiable hζ (subset_closure hx))
      (nearDifferentiable hw (subset_closure hx))]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    change _ ≤ ‖ε * ‖fderiv ℝ w x‖ + K * ‖strip.indicator w x‖‖
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ ε * (‖ζ x • fderiv ℝ w x‖ + ‖(fderiv ℝ ζ x).smulRight (w x)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hε.le
      _ ≤ ε * ‖fderiv ℝ w x‖ + K * ‖strip.indicator w x‖ := by
        rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg h0, mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (norm_nonneg _) h1) hε.le) (by simpa only [mul_assoc] using hdζ)
  obtain ⟨U, hU, hDU, hζU⟩ := hζ
  obtain ⟨V, hV, hDV, hwV⟩ := hw
  have hprod : SmoothNear (closure D) (fun y => ζ y • w y) :=
    ⟨U ∩ V, hU.inter hV, fun _ hx => ⟨hDU hx, hDV hx⟩,
      (hζU.mono inter_subset_left).smul (hwV.mono inter_subset_right)⟩
  have hmain := boundByNorm ((nearMeasurable hD (nearDerivative hprod)).const_smul ε)
    (ha.add hb) hnorm
  have hab : normLp 2 μ (a + b) ≤
      ε * normLp 2 μ (fderiv ℝ w) + K * normLp 2 (volume.restrict strip) w := by
    have haNorm : lpNorm a 2 μ = ε * lpNorm (fderiv ℝ w) 2 μ := by
      rw [show a = ε • (fun x => ‖fderiv ℝ w x‖) by rfl, lpNorm_const_smul,
        lpNorm_norm hdw.aestronglyMeasurable]
      rw [coe_nnnorm, Real.norm_eq_abs, abs_of_pos hε]
    have hbNorm : lpNorm b 2 μ = K * lpNorm w 2 (volume.restrict strip) := by
      rw [show b = K • (fun x => ‖strip.indicator w x‖) by rfl, lpNorm_const_smul,
        lpNorm_norm hwi.aestronglyMeasurable]
      unfold lpNorm
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hs, hsμ]
      simp [Real.norm_eq_abs, abs_of_pos hK]
    simpa only [normLp, exponentTwo, haNorm, hbNorm] using
      (lpNorm_add_le ha (by norm_num : 1 ≤ (2 : ℝ≥0∞)) (g := b))
  refine ⟨hmain.1, hmain.2.trans (hab.trans ?_)⟩
  have hsum : 0 ≤ normLp 2 μ w + normLp 2 μ (fderiv ℝ w) :=
    add_nonneg lpNorm_nonneg lpNorm_nonneg
  calc
    _ ≤ Real.sqrt ε * (normLp 2 μ w + normLp 2 μ (fderiv ℝ w)) +
        K * (S * (2 * Real.sqrt ε) * (normLp 2 μ w + normLp 2 μ (fderiv ℝ w))) := by
      apply add_le_add
      · exact (mul_le_mul_of_nonneg_right hsmall lpNorm_nonneg).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left lpNorm_nonneg) (Real.sqrt_nonneg _))
      · exact mul_le_mul_of_nonneg_left (hstrip.2.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt hSpos.le) hsum)) hK.le
    _ = _ := by ring

private theorem constantCoeffBound {H : Tensor d m} {M : ℝ} (hM : 0 ≤ M)
    (hH : ∀ i j α β, ‖H i j α β‖ ≤ M) (k : ℕ) (D : Set (Point d)) :
    ScaledCoeffBound k 1 D M (fun _ => H) := by
  intro i j α β l _ x _
  cases l with
  | zero => simpa using hH i j α β
  | succ l => simpa [iteratedFDeriv_succ_const] using hM

private theorem effectiveEntries {A : Coeff d m} {χ : Corrector d m} {M J : ℝ}
    (hM : 0 ≤ M) (hA : CoefficientBound 0 M A)
    (hχ : IsCorrector A χ) (hjet : ∀ j β, CellJetBound 1 J (χ j β)) :
    ∀ i k α β, ‖effective A χ i k α β‖ ≤ (d : ℝ) * (m : ℝ) * (M * (1 + J)) := by
  intro i k α β
  let L : Point d →L[ℝ] Value m := (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight (basis β)
  have haff (j : Fin d) (y : Point d) : ‖derivCoord j (affine k β) y‖ ≤ 1 := by
    change ‖fderiv ℝ L y (basis j)‖ ≤ 1
    rw [L.fderiv]
    change ‖basis j k • basis β‖ ≤ 1
    have hcoord : ‖basis j k‖ ≤ 1 := (PiLp.norm_apply_le (p := 2) (basis j) k).trans
      (by simp [basis, PiLp.norm_single])
    have hb : ‖basis β‖ = 1 := by simp [basis, PiLp.norm_single]
    rw [norm_smul, hb, mul_one]
    exact hcoord
  have mass := (TorusQuotientMeasure.proof d).2
  let : IsFiniteMeasure (torus d) := ⟨by rw [mass]; exact ENNReal.one_lt_top⟩
  have hcell : MeasurableSet (cell d) := by
    have heq : cell d = ⋂ j : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) j) ⁻¹' Ico 0 1 := by
      ext x
      simp [cell]
    rw [heq]
    exact MeasurableSet.iInter fun j =>
      measurableSet_Ico.preimage (EuclideanSpace.proj j).continuous.measurable
  change ‖∫ y, flux A (fun z => affine k β z + χ k β z) i y α ∂torus d‖ ≤ _
  have hreal : (torus d).real univ = 1 := by simp [Measure.real, mass]
  have hb : (d : ℝ) * (m : ℝ) * (M * (1 + J)) * (torus d).real univ =
      (d : ℝ) * (m : ℝ) * (M * (1 + J)) := by rw [hreal, mul_one]
  rw [← hb]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Point d))) hcell] with y hy
  change ‖∑ j, ∑ γ, A y i j α γ * derivCoord j (fun z => affine k β z + χ k β z) y γ‖ ≤ _
  have hgrad (j : Fin d) (γ : Fin m) :
      ‖derivCoord j (fun z => affine k β z + χ k β z) y γ‖ ≤ 1 + J := by
    refine (PiLp.norm_apply_le (p := 2) _ _).trans ?_
    have h := (hjet k β [j] (by simp) y)
    change ‖derivCoord j (χ k β) y‖ ≤ J at h
    unfold derivCoord at *
    change ‖fderiv ℝ (fun z => L z + χ k β z) y (basis j)‖ ≤ _
    rw [fderiv_fun_add (L.differentiable y) ((hχ k β).1.differentiable (by simp) y),
      add_apply]
    exact (norm_add_le _ _).trans (add_le_add (haff j y) h)
  calc
    _ ≤ ∑ j : Fin d, ∑ γ : Fin m, ‖A y i j α γ * derivCoord j
        (fun z => affine k β z + χ k β z) y γ‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
    _ ≤ ∑ _j : Fin d, ∑ _γ : Fin m, M * (1 + J) := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun γ _ => ?_
      rw [norm_mul]
      exact mul_le_mul (by simpa using hA 0 le_rfl y hy i j α γ) (hgrad j γ)
        (norm_nonneg _) hM
    _ = _ := by simp; ring

private theorem localGradientCongr {U : Set (Point d)} {u : Field d m} {W V : FluxField d m}
    (h : HasWeakGradientOn U u W) (he : V =ᵐ[volume.restrict U] W) :
    HasWeakGradientOn U u V := by
  refine ⟨h.1, h.2.1.ae_eq he.symm, ?_⟩
  intro i φ hφ
  have hp : (fun x => inner ℝ (fluxRow V i x) (φ x)) =ᵐ[volume.restrict U]
      (fun x => inner ℝ (fluxRow W i x) (φ x)) :=
    he.mono fun x hx => by simp [fluxRow, hx]
  obtain ⟨hi, hj, heq⟩ := h.2.2 i φ hφ
  exact ⟨hi, hj.congr hp.symm, by rw [integral_congr_ae hp, heq]⟩

private theorem fluxRowZero (i : Fin d) :
    fluxRow (0 : FluxField d m) i = 0 := by
  funext x
  exact WithLp.ofLp_injective 2 rfl

private theorem normalFluxZero (n : Point d → Point d) :
    normalFlux n (0 : FluxField d m) = 0 := by
  funext x
  simp [normalFlux, fluxRowZero]

private theorem solveCap (hsmooth : SmoothEnergySolution.Stmt)
    {Ω : Domain d} {D : Set (Point d)} {n : Point d → Point d} (hd : 2 ≤ d)
    (hclass : InDomainClass Ω D n) (hD : IsOpen D) {bc : BoundaryCondition}
    {p : Point d} (hp : p ∈ closure D) (hpD : bc = .dirichlet → p ∈ frontier D)
    {F : Field d m} (hF : SmoothNear (closure D) F)
    (hsupp : EqOn F 0 (D \ Metric.ball p 1))
    (hmean : bc = .conormal → (∫ x in D, F x) = 0)
    (hF2 : MemLp F 2 (volume.restrict D))
    {A : Coeff d m} {ell M K : ℝ} (hA : Elliptic ell A)
    (hsA : SmoothCoeffNear (closure D) A) (hbA : ScaledCoeffBound 0 1 D M A)
    (hK : 0 ≤ K) (hload : BoundedEnergyLoad bc D (volumeLoad D F 0) K) :
    ∃ u : Field d m, LipEnergy bc D A F 0 u ∧
      LpBound 2 (volume.restrict D) (gradVec u) (K / ell) ∧
      EqOn (ellipticOp A u) F D ∧
      HasBoundaryCondition bc (frontier D) n A u 0 := by
  obtain ⟨W, hW, hEn, _⟩ :=
    EnergySolve.proof D bc A ell M K hD hA hK hsA hbA _ hload
  have hzero : SmoothNear (closure D) (0 : FluxField d m) :=
    ⟨univ, isOpen_univ, subset_univ _, contDiff_const.contDiffOn⟩
  obtain ⟨u, hu, huLocal, hue, hPDE, hBC, _⟩ :=
    hsmooth Ω D n hd hclass bc p 1 ell A F 0 W hp hpD one_pos hA hsA hF hsupp hzero hmean hW
  have hLocal : LocalEnergyRepresentative bc D u (gradVec u) := by
    intro q R hR
    obtain ⟨hcap, hzero⟩ := huLocal q R hR
    refine ⟨localGradientCongr hcap (ae_restrict_of_ae_restrict_of_subset inter_subset_left hue), ?_⟩
    intro hb
    have he : D.indicator (gradVec u) =ᵐ[volume] D.indicator W :=
      (ae_eq_restrict_iff_indicator_ae_eq hD.measurableSet).mp hue
    exact localGradientCongr (hzero hb) (ae_restrict_of_ae he)
  have hEquation : EnergyEquation bc D A (volumeLoad D F 0) (gradVec u) := by
    refine ⟨(EnergyGradientLinear.proof D bc).2.2.2 W (gradVec u) hW.1 hue, ?_⟩
    intro φ hφ
    have he : gradientPair A (gradVec u) (gradVec φ) =ᵐ[volume.restrict D]
        gradientPair A W (gradVec φ) :=
      hue.mono fun x hx => by simp [gradientPair, actOnGradient, hx]
    obtain ⟨hi, heq⟩ := hW.2 φ hφ
    exact ⟨hi.congr he.symm, (integral_congr_ae he).trans heq⟩
  refine ⟨u, ⟨hu, hLocal, ?_, hEquation⟩, ?_, ?_, ?_⟩
  · intro φ hφ
    obtain ⟨Kφ, hKφ⟩ := hφ.2.1.isCompact.exists_bound_of_continuousOn hφ.1.continuous.continuousOn
    have hφ2 : MemLp φ 2 (volume.restrict D) :=
      hφ.2.1.memLp_of_bound hφ.1.continuous.aestronglyMeasurable (max Kφ 0) (ae_of_all _ fun x => by
        by_cases hx : x ∈ tsupport φ
        · exact (hKφ x hx).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
          exact le_max_right _ _)
    refine ⟨(L2.integrable_inner (hF2.toLp F) (hφ2.toLp φ)).congr
      (hF2.coeFn_toLp.comp₂ (inner ℝ) hφ2.coeFn_toLp), ?_⟩
    simp
  · refine ⟨?_, ?_⟩
    · simpa only [exponentTwo] using (Classical.choose hW.1).ae_eq hue.symm
    · unfold normLp at *
      simp only [lpNorm, eLpNorm_congr_ae hue]
      exact hEn
  · intro x hx
    simpa [fluxDiv, fluxRowZero, derivCoord] using hPDE hx
  · cases bc
    · exact hBC
    · simpa only [normalFluxZero] using hBC

private theorem correctedSmooth {D : Set (Point d)} {u v : Field d m}
    {A : Coeff d m} {χ : Corrector d m} {ε : ℝ} {ζ : Point d → ℝ}
    (hχ : IsCorrector A χ) (hu : SmoothNear (closure D) u)
    (hv : SmoothNear (closure D) v) (hζ : SmoothNear (closure D) ζ)
    (hw : SmoothNear (closure D) (gradVec v)) :
    SmoothNear (closure D) (u - v - lipCellTerm χ ε ζ (gradVec v)) := by
  obtain ⟨U, hU, hDU, huU⟩ := hu
  obtain ⟨V, hV, hDV, hvV⟩ := hv
  obtain ⟨Z, hZ, hDZ, hζZ⟩ := hζ
  obtain ⟨W, hW, hDW, hwW⟩ := hw
  let O := (U ∩ V) ∩ (Z ∩ W)
  have hOU : O ⊆ U := inter_subset_left.trans inter_subset_left
  have hOV : O ⊆ V := inter_subset_left.trans inter_subset_right
  have hOZ : O ⊆ Z := inter_subset_right.trans inter_subset_left
  have hOW : O ⊆ W := inter_subset_right.trans inter_subset_right
  refine ⟨O, (hU.inter hV).inter (hZ.inter hW), fun _ hx => ⟨⟨hDU hx, hDV hx⟩, hDZ hx, hDW hx⟩, ?_⟩
  have hc (k : Fin d) (β : Fin m) :
      ContDiffOn ℝ ∞ (fun x => gradVec v x (k, β) • χ k β (ε⁻¹ • x)) O :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (k, β)).contDiff).comp_contDiffOn (hwW.mono hOW)).smul
      (((hχ k β).1.comp (contDiff_id.const_smul _)).contDiffOn)
  have hsum : ContDiffOn ℝ ∞
      (fun x => ∑ k, ∑ β, gradVec v x (k, β) • χ k β (ε⁻¹ • x)) O :=
    ContDiffOn.sum fun k _ => ContDiffOn.sum fun β _ => hc k β
  exact ((huU.mono hOU).sub (hvV.mono hOV)).sub (((hζZ.mono hOZ).smul hsum).const_smul ε)

private theorem restrictBound {E : Type*} [NormedAddCommGroup E]
    {U D : Set (Point d)} {f : Point d → E} {B : ℝ} (hUD : U ⊆ D)
    (hf : LpBound 2 (volume.restrict D) f B) :
    LpBound 2 (volume.restrict U) f B := by
  have hm := Measure.restrict_mono (μ := (volume : Measure (Point d))) hUD le_rfl
  exact ⟨hf.1.mono_measure hm, (ENNReal.toReal_mono hf.1.eLpNorm_ne_top
    (eLpNorm_mono_measure f hm)).trans hf.2⟩

private theorem capAddCorrection {D : Set (Point d)} {p : Point d} {u v z : Field d m}
    {c : Value m} {E R : ℝ}
    (hw : LpBound 2 (volume.restrict (lipCap D p 1))
      (fun x => (u - v - z) x - c) E)
    (hz : LpBound 2 (volume.restrict D) z R) :
    LpBound 2 (volume.restrict (lipCap D p 1)) (fun x => u x - v x - c) (E + R) := by
  have hz' := restrictBound (U := lipCap D p 1) inter_subset_left hz
  have he : (fun x => u x - v x - c) = (fun x => (u - v - z) x - c) + z := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  rw [he]
  exact ⟨hw.1.add hz'.1, (lpNorm_add_le hw.1 (by rw [exponentTwo]; norm_num)).trans
    (add_le_add hw.2 hz'.2)⟩

private theorem capCenter (Ω : Domain d) (hd : 2 ≤ d) :
    ∃ P : ℝ, 0 < P ∧ ∀ (D : Set (Point d)) (n : Point d → Point d),
      InDomainClass Ω D n → ∀ (bc : BoundaryCondition) (p : Point d),
      p ∈ closure D → (bc = .dirichlet → p ∈ frontier D) →
      ∀ u v z : Field d m,
      SmoothNear (closure D) (u - v - z) →
      (bc = .dirichlet → EqOn (u - v - z) 0 (frontier D ∩ Metric.ball p 1)) →
      ∀ B : ℝ, LpBound 2 (volume.restrict D) (gradVec (u - v - z)) B →
      LpBound 2 (volume.restrict D) z B →
      ∃ c : Value m, (bc = .dirichlet → c = 0) ∧
        LpBound 2 (volume.restrict (lipCap D p 1)) (fun x => u x - v x - c) (P * B) := by
  obtain ⟨N, hN, meanP⟩ := ConvexMeanPoincare.proof hd
  obtain ⟨P, hP, zeroP⟩ := CapZeroPoincare.proof hd
  refine ⟨1 + P + 2 * N, by positivity, ?_⟩
  intro D n hclass bc p hp hpD u v z hwNear hwZero B hwB hzB
  let U := lipCap D p 1
  let w := u - v - z
  have hUD : U ⊆ D := inter_subset_left
  have hwCap := restrictBound hUD hwB
  have hcapNear : SmoothNear (closure U) w := by
    obtain ⟨O, hO, hDO, hwO⟩ := hwNear
    exact ⟨O, hO, (closure_mono hUD).trans hDO, hwO⟩
  have hB : 0 ≤ B := lpNorm_nonneg.trans hzB.2
  cases bc with
  | dirichlet =>
      have hPC := (zeroP Ω D n hclass p (hpD rfl) 1 one_pos w hcapNear (hwZero rfl)).2
      have hcenter : LpBound 2 (volume.restrict U) (fun x => w x - 0) (P * B) := by
        have hpc : LpBound 2 (volume.restrict U) w
            (P * 1 * normLp 2 (volume.restrict U) (gradVec w)) := hPC
        simpa only [sub_zero, mul_one] using
          (show LpBound 2 (volume.restrict U) w (P * B) from
            ⟨hpc.1, hpc.2.trans (by rw [mul_one]; exact mul_le_mul_of_nonneg_left hwCap.2 hP.le)⟩)
      have hvalue := capAddCorrection hcenter hzB
      exact ⟨0, fun _ => rfl, ⟨hvalue.1, hvalue.2.trans (by nlinarith)⟩⟩
  | conormal =>
      obtain ⟨hD, _, hConv, _, _, _⟩ := DomainClassBasic.proof Ω D n hd hclass
      have hUn : U.Nonempty := by
        obtain ⟨x, hx, hxp⟩ := Metric.mem_closure_iff.mp hp 1 one_pos
        exact ⟨x, hx, Metric.mem_ball.mpr (by simpa only [dist_comm] using hxp)⟩
      have hdiam : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ 2 := by
        intro x hx y hy
        exact (dist_triangle_right x y p).trans (by
          linarith [Metric.mem_ball.mp hx.2, Metric.mem_ball.mp hy.2])
      have hPC := (meanP U 2 (hD.inter Metric.isOpen_ball) hUn
        (hConv.inter (convex_ball _ _)) (by norm_num) hdiam w hcapNear).2.2
      have hcenter : LpBound 2 (volume.restrict U) (fun x => w x - volumeMean U w)
          (2 * N * B) :=
        ⟨hPC.1, hPC.2.trans (by simpa only [mul_comm N 2] using
          mul_le_mul_of_nonneg_left hwCap.2 (by positivity : 0 ≤ N * 2))⟩
      have hvalue := capAddCorrection hcenter hzB
      refine ⟨volumeMean U w, ?_, ⟨hvalue.1, hvalue.2.trans (by nlinarith)⟩⟩
      intro h
      cases h

private theorem dirichletValue {bc : BoundaryCondition} {D : Set (Point d)}
    {n : Point d → Point d} {A : Coeff d m} {u : Field d m}
    (h : HasBoundaryCondition bc (frontier D) n A u 0) (hb : bc = .dirichlet) :
    EqOn u 0 (frontier D) := by
  subst bc
  exact h

private theorem zeroBoundaryLoad (bc : BoundaryCondition) (n : Point d → Point d) :
    (match bc with | .dirichlet => (0 : Field d m) | .conormal => normalFlux n 0) = 0 := by
  cases bc
  · rfl
  · exact normalFluxZero n

private theorem constantCapHessian (hH2 : GlobalSmoothH2.Stmt)
    (Ω : Domain d) (ell M : ℝ) (hd : 2 ≤ d) (hell : 0 < ell) (hM : 0 ≤ M) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ (D : Set (Point d)) (n : Point d → Point d), InDomainClass Ω D n →
      ∀ (bc : BoundaryCondition) (H : Tensor d m), Elliptic ell (fun _ => H) →
      (∀ i j α β, ‖H i j α β‖ ≤ M) →
      ∀ F v : Field d m, SmoothNear (closure D) v → SmoothNear (closure D) F →
      EqOn (ellipticOp (fun _ => H) v) F D →
      HasBoundaryCondition bc (frontier D) n (fun _ => H) v 0 →
      MemLp F 2 (volume.restrict D) → MemLp (gradVec v) 2 (volume.restrict D) →
      LpBound 2 (volume.restrict D) (hessian v)
        (Q * (normLp 2 (volume.restrict D) F + normLp 2 (volume.restrict D) (gradVec v))) := by
  obtain ⟨Q, hQ, Hess⟩ := hH2 (m := m) Ω ell M hd hell hM
  refine ⟨(Q : ℝ), Nat.cast_pos.mpr hQ, ?_⟩
  intro D n hclass bc H hHe hHentry F v hv hF hvEq hvBC hF₂ hv₂
  have hHs : SmoothCoeffNear (closure D) (fun _ => H) := fun _ _ _ _ =>
    ⟨univ, isOpen_univ, subset_univ _, contDiff_const.contDiffOn⟩
  have hzeroSmooth : SmoothNear (closure D) (0 : FluxField d m) :=
    ⟨univ, isOpen_univ, subset_univ _, contDiff_const.contDiffOn⟩
  have hzderiv : fderiv ℝ (0 : FluxField d m) = 0 := by
    funext x
    exact fderiv_const_apply 0
  have hzero : MemLp (0 : FluxField d m) 2 (volume.restrict D) := MemLp.zero
  have hzd : MemLp (fderiv ℝ (0 : FluxField d m)) 2 (volume.restrict D) := by
    rw [hzderiv]
    exact MemLp.zero (α := Point d) (ε := Point d →L[ℝ] Vec (Fin d × Fin m))
  have h := Hess D n hclass bc 1 (fun _ => H) F v 0 one_pos le_rfl hHe hHs
    (constantCoeffBound hM hHentry 1 (closure D)) hv hF hzeroSmooth hvEq
    ((congrArg (HasBoundaryCondition bc (frontier D) n (fun _ => H) v)
      (zeroBoundaryLoad (m := m) bc n)).mpr hvBC) hF₂ hzero hzd hv₂
  have hzNorm {E : Type} [NormedAddCommGroup E] :
      normLp 2 (volume.restrict D) (0 : Point d → E) = 0 := lpNorm_zero _ _
  refine ⟨h.1, ?_⟩
  simpa only [hzderiv, hzNorm, add_zero, inv_one, zero_add, one_mul] using h.2

/-- Cap comparison from the energy, cutoff and regularity inputs. -/
public theorem LipLocalizedRate.of_inputs (hrescale : LipCoefficientRescale.Stmt)
    (hcutoff : LipCutoffRate.Stmt)
    (hsmooth : SmoothEnergySolution.Stmt) (hH2 : GlobalSmoothH2.Stmt)
    (hcell : CellHomogenizedEnergy.Stmt)
    (hstrip : DomainStripL2.Stmt) : LipLocalizedRate.Stmt := by
  intro d Ω hd m ell M hell hM
  obtain ⟨κ, K, hκ, hκone, hK, cutoff⟩ := hcutoff Ω hd m ell M hell hM
  obtain ⟨L, hL, load⟩ := LocalizedVolumeLoad.proof hd
  obtain ⟨P, hP, center⟩ := capCenter (m := m) Ω hd
  obtain ⟨S, hS, strip⟩ := hstrip Ω hd
  obtain ⟨K₀, hK₀, energy⟩ := hcell d m ell M hell hM
  obtain ⟨J, hJ, jet⟩ := CellCorrectorBounds.proof d m 1 ell M hell hM
  let ell₀ := min ell (1 + K₀)⁻¹
  have hell₀ : 0 < ell₀ := lt_min hell (inv_pos.mpr (by positivity))
  let M₀ := (d : ℝ) * (m : ℝ) * (M * (1 + J))
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  obtain ⟨Q, hQ, Hess⟩ := constantCapHessian (m := m) hH2 Ω ell₀ M₀ hd hell₀ hM₀
  let E := 1 + L / ell + L / ell₀
  let B₂ := Q * (1 + E)
  let R := K * (E + B₂)
  let T := (1 + 2 * K * S) * (E + ‖packGradient d m‖ * B₂)
  let C := E + B₂ + T + (1 + P) * R
  have hE : 0 < E := by dsimp [E]; positivity
  have hB₂ : 0 < B₂ := by dsimp [B₂]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨κ, C, hκ, hκone, hC, ?_⟩
  intro A hAe hAs hAb χ H hχ hH D n hclass ε hε hεone
  obtain ⟨hD, _, _, _, _, _⟩ := DomainClassBasic.proof Ω D n hd hclass
  obtain ⟨ζ, hζ, hζzero, hζone, hζbd, expand⟩ :=
    cutoff A hAe hAs hAb χ H hχ hH D n hclass ε hε hεone
  refine ⟨ζ, hζ, hζzero, fun x hx => ⟨(hζbd x hx).1, (hζbd x hx).2.1⟩, ?_⟩
  intro bc p F hp hpD hF hsupp hFmean
  let μ := volume.restrict D
  let B := normLp 2 μ F
  have hB : 0 ≤ B := lpNorm_nonneg
  have hAb₀ : CoefficientBound 0 M A := fun l hl => hAb l (by omega)
  have hHe : Elliptic ell₀ (fun _ => H) := by
    refine ⟨hell₀, fun y ξ => ?_⟩
    have hξ : 0 ≤ gradientNormSq ξ := Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    obtain ⟨hl, hu⟩ := energy A χ hAe hAs hAb₀ hχ y ξ
    have hinv : K₀ ≤ ell₀⁻¹ := by
      refine (le_add_of_nonneg_left zero_le_one).trans ?_
      have h := inv_anti₀ hell₀ (min_le_right ell (1 + K₀)⁻¹)
      simpa only [inv_inv] using h
    rw [hH]
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hξ).trans hl,
      hu.trans (mul_le_mul_of_nonneg_right hinv hξ)⟩
  have hHentry : ∀ i j α β, ‖H i j α β‖ ≤ M₀ := by
    rw [hH]
    exact effectiveEntries hM hAb₀ hχ (jet A χ hAe hAs (fun l hl => hAb l (by omega)) hχ)
  have hAsε : SmoothCoeffNear (closure D) (oscillating A ε) := by
    intro i j α β
    exact ⟨univ, isOpen_univ, subset_univ _,
      ((hAs.2 i j α β).comp (contDiff_id.const_smul ε⁻¹)).contDiffOn⟩
  have hHs : SmoothCoeffNear (closure D) (fun _ => H) := fun _ _ _ _ =>
    ⟨univ, isOpen_univ, subset_univ _, contDiff_const.contDiffOn⟩
  have hAbε : ScaledCoeffBound 0 1 D M (oscillating A ε) := by
    intro i j α β l hl x _
    simpa only [pow_zero, one_mul] using
      hrescale 0 M A hM hAs hAb₀ ε 1 hε one_pos i j α β l hl x (mem_univ x)
  have hzero₂ : MemLp (0 : FluxField d m) 2 μ := MemLp.zero
  obtain ⟨_, hF₂, hloadF⟩ := load Ω D n hclass bc p 1 hp hpD one_pos F 0
    hF hsupp hFmean hzero₂
  have hloadB : BoundedEnergyLoad bc D (volumeLoad D F 0) (L * B) := by
    simpa [B, μ, normLp, lpNorm_zero] using hloadF
  have hloadNN : 0 ≤ L * B := mul_nonneg hL.le hB
  obtain ⟨u, hu, huEn, _, huBC⟩ := solveCap hsmooth hd hclass hD hp hpD hF hsupp hFmean hF₂
    (show Elliptic ell (oscillating A ε) from ⟨hell, fun x => hAe.2 (ε⁻¹ • x)⟩)
    hAsε hAbε hloadNN hloadB
  obtain ⟨v, hv, hvEn, hvEq, hvBC⟩ := solveCap hsmooth hd hclass hD hp hpD hF hsupp hFmean hF₂
    hHe hHs (constantCoeffBound hM₀ hHentry 0 D) hloadNN hloadB
  have huNorm : normLp 2 μ (gradVec u) ≤ E * B := huEn.2.trans (by
    calc
      L * B / ell = (L / ell) * B := by ring
      _ ≤ E * B := mul_le_mul_of_nonneg_right (by dsimp [E]; linarith [div_nonneg hL.le hell₀.le]) hB)
  have hvNorm : normLp 2 μ (gradVec v) ≤ E * B := hvEn.2.trans (by
    calc
      L * B / ell₀ = (L / ell₀) * B := by ring
      _ ≤ E * B := mul_le_mul_of_nonneg_right (by dsimp [E]; linarith [div_nonneg hL.le hell.le]) hB)
  have hsmoothV : MemLp (gradVec v) 2 μ := by simpa only [exponentTwo] using hvEn.1
  have hvH := Hess D n hclass bc H hHe hHentry F v hv.1 hF hvEq hvBC hF₂ hsmoothV
  have hvHN : normLp 2 μ (hessian v) ≤ B₂ * B := by
    refine hvH.2.trans ?_
    calc
      _ ≤ Q * (B + E * B) := mul_le_mul_of_nonneg_left (add_le_add_right hvNorm B) hQ.le
      _ = _ := by dsimp [B₂]; ring
  have hhessian : MemLp (hessian v) 2 μ := by simpa only [exponentTwo] using hvH.1
  obtain ⟨hgV, hdV⟩ := packedGradient hD hv.1 hhessian
  have hdV₂ : MemLp (fderiv ℝ (gradVec v)) 2 μ := by simpa only [exponentTwo] using hdV.1
  have hprod := cutoffProduct hD hS hκ hκone hε hεone hK hζ hζone hζbd hgV hsmoothV hdV₂
    (strip D n hclass (gradVec v) hgV hsmoothV hdV₂ (4 * κ * ε) (by positivity))
  let z := lipCellTerm χ ε ζ (gradVec v)
  let w := u - v - z
  obtain ⟨hz, hw, hFlux⟩ := expand bc _ u v hu.1 hv.1 hu.2.2.2 hv.2.2.2 hhessian
  have hsum : normLp 2 μ (gradVec v) + normLp 2 μ (hessian v) ≤ (E + B₂) * B := by
    rw [add_mul]
    exact add_le_add hvNorm hvHN
  have hzN : LpBound 2 μ z (R * ε * B) :=
    ⟨hz.1, hz.2.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by dsimp [R]; ring))⟩
  have hwN : LpBound 2 μ (gradVec w) (R * Real.sqrt ε * B) :=
    ⟨hw.1, hw.2.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by dsimp [R]; ring))⟩
  have hsqrt : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg _
  have hRate {a b : ℝ} (hab : a ≤ b) :
      a * Real.sqrt ε * B ≤ b * Real.sqrt ε * B :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hsqrt) hB
  have hPR : 0 ≤ P * R := mul_nonneg hP.le hR.le
  have hE_C : E ≤ C := by dsimp [C]; linarith only [hB₂, hT, hPR, hR]
  have hH_C : B₂ ≤ C := by dsimp [C]; linarith only [hE, hT, hPR, hR]
  have hR_C : R ≤ C := by dsimp [C]; linarith only [hE, hB₂, hT, hPR]
  have hT_C : T ≤ C := by dsimp [C]; linarith only [hE, hB₂, hPR, hR]
  refine ⟨u, v, hu, hv, hF₂, ⟨huEn.1, huNorm.trans (mul_le_mul_of_nonneg_right hE_C hB)⟩,
    ⟨hvEn.1, hvNorm.trans (mul_le_mul_of_nonneg_right hE_C hB)⟩,
    ⟨hvH.1, hvHN.trans (mul_le_mul_of_nonneg_right hH_C hB)⟩, ⟨hFlux.1, ?_⟩,
    ⟨hprod.1, ?_⟩, ?_⟩
  · exact hFlux.2.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans
      ((show K * Real.sqrt ε * ((E + B₂) * B) = R * Real.sqrt ε * B by dsimp [R]; ring).le.trans
        (hRate hR_C)))
  · have hh := add_le_add hvNorm (hdV.2.trans (mul_le_mul_of_nonneg_left hvHN (norm_nonneg (packGradient d m))))
    have he : E * B + ‖packGradient d m‖ * (B₂ * B) = (E + ‖packGradient d m‖ * B₂) * B := by ring
    rw [he] at hh
    exact hprod.2.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans
      ((show (1 + 2 * K * S) * Real.sqrt ε * ((E + ‖packGradient d m‖ * B₂) * B) =
          T * Real.sqrt ε * B by dsimp [T]; ring).le.trans (hRate hT_C)))
  · have hwNear : SmoothNear (closure D) w := correctedSmooth hχ hu.1 hv.1 hζ hgV
    have hwZero (hb : bc = .dirichlet) : EqOn w 0 (frontier D ∩ Metric.ball p 1) := by
      intro x hx
      have hz0 : ζ x = 0 := hζzero (Or.inl hx.1)
      have hu0 : u x = 0 := dirichletValue huBC hb hx.1
      have hv0 : v x = 0 := dirichletValue hvBC hb hx.1
      change u x - v x - z x = 0
      simp [z, lipCellTerm, hz0, hu0, hv0]
    have hεsqrt : ε ≤ Real.sqrt ε := by nlinarith [Real.sq_sqrt hε.le]
    have hzR : LpBound 2 μ z (R * Real.sqrt ε * B) :=
      ⟨hzN.1, hzN.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεsqrt hR.le) hB)⟩
    obtain ⟨c, hc, hvalue⟩ := center D n hclass bc p hp hpD u v z hwNear hwZero _ hwN hzR
    have hvC : P * (R * Real.sqrt ε * B) ≤ C * Real.sqrt ε * B := by
      calc
        _ = (P * R) * Real.sqrt ε * B := by ring
        _ ≤ _ := hRate (by dsimp [C]; linarith only [hE, hB₂, hT, hR])
    exact ⟨c, hc, ⟨hvalue.1, hvalue.2.trans hvC⟩⟩

end BoundaryLayers
