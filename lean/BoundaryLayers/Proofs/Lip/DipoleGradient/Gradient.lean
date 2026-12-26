/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lip.DipoleGradient.Representative
public import BoundaryLayers.Statements.Lip.Iteration
public import BoundaryLayers.Statements.Lip.UniformInputs
import BoundaryLayers.Statements.Found.Loads
import BoundaryLayers.Proofs.Found.EnergyRepresentativesAndTesting.Main
import BoundaryLayers.Proofs.Found.CoerciveGradientSpaceSolve.EnergySolve
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.LocalizedScalarAndFluxLoads.Main
import BoundaryLayers.Proofs.Found.SmoothAndCompactEnergyDensity.Main
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Compact flux tests give the mixed-gradient decay of SZ16 L463–477 by
reciprocity, including in dimension two. The variational identities use
SLN L580–591 and L611–637, with the flux sign of `volumeLoad`. PROOF §3.3. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem exponent_two : exponent 2 = 2 := by norm_num [exponent]
private theorem exponent_one : exponent 1 = 1 := by norm_num [exponent]

private theorem normLp_nonnegative {E : Type*} [NormedAddCommGroup E]
    (p : ℝ) (μ : Measure (Point d)) (v : Point d → E) : 0 ≤ normLp p μ v :=
  lpNorm_nonneg

private theorem normLp_mono_measure_of_mem {E : Type*} [NormedAddCommGroup E]
    {μ ν : Measure (Point d)} {v : Point d → E} {p : ℝ}
    (hv : MemLp v (exponent p) μ) (h : ν ≤ μ) : normLp p ν v ≤ normLp p μ v :=
  ENNReal.toReal_mono hv.eLpNorm_ne_top (eLpNorm_mono_measure v h)

private theorem normLp_eq_of_ae {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (Point d)} {v w : Point d → E} {p : ℝ} (h : v =ᵐ[μ] w) :
    normLp p μ v = normLp p μ w := by
  simp only [normLp, ← toReal_eLpNorm, eLpNorm_congr_ae h]

private theorem l2_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure (Point d)} {v w : Point d → E} (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
    Integrable (fun x => inner ℝ (v x) (w x)) μ ∧
      inner ℝ (hv.toLp v) (hw.toLp w) = ∫ x, inner ℝ (v x) (w x) ∂μ := by
  have h : (fun x => inner ℝ (hv.toLp v x) (hw.toLp w x)) =ᵐ[μ]
      (fun x => inner ℝ (v x) (w x)) := by
    filter_upwards [hv.coeFn_toLp, hw.coeFn_toLp] with x hx hy
    exact congrArg₂ (inner ℝ) hx hy
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr h,
    (L2.inner_def _ _).trans (integral_congr_ae h)⟩

private theorem compact_gradient_mem {D : Set (Point d)} {φ : Field d m}
    (hφ : EnergyTest .conormal D φ) : MemLp (gradVec φ) 2 (volume.restrict D) := by
  have hcont : Continuous (gradVec φ) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin d × Fin m => ℝ)).comp
    exact continuous_pi fun i => (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i.2).comp
      ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hsup : tsupport (gradVec φ) ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra h
    exact hx (by simp [gradVec, derivCoord, fderiv_of_notMem_tsupport ℝ h, vec, Pi.zero_def])
  exact hcont.memLp_of_hasCompactSupport (hφ.2.1.of_isClosed_subset (isClosed_tsupport _) hsup)

private theorem pair_transpose (B : Coeff d m) (W V : FluxField d m) (x : Point d) :
    gradientPair (adjoint B) W V x = gradientPair B V W x := by
  let a (i j : Fin d × Fin m) := V x i * B x j.1 i.1 j.2 i.2 * W x j
  calc
    _ = ∑ i, ∑ j, a i j := by
      simp only [gradientPair, actOnGradient, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        adjoint, Matrix.transpose_apply, Fintype.sum_prod_type, vec, Finset.mul_sum, a, mul_assoc]
    _ = ∑ j, ∑ i, a i j := Finset.sum_comm
    _ = _ := by
      simp only [gradientPair, actOnGradient, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fintype.sum_prod_type, vec, Finset.mul_sum, a]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro β _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro α _
      ring

private theorem flux_energy (hload : LocalizedVolumeLoad.Stmt)
    (hoff : LipOffRepresentative.Stmt) (Ω : Domain d) (D : Set (Point d))
    (n : Point d → Point d) (hd : 2 ≤ d) (hD : IsOpen D) (hc : InDomainClass Ω D n)
    (p : Point d) (hp : p ∈ closure D) (a : ℝ) (ha : 0 < a) (ell M : ℝ)
    (B : Coeff d m) (he : Elliptic ell B) (hs : SmoothCoeffNear (closure D) B)
    (hb : ScaledCoeffBound 0 1 D M B) (G : FluxField d m)
    (hG : MemLp G 2 (volume.restrict D)) (hGs : EqOn G 0 (D \ Metric.ball p a)) :
    ∃ u W, LipOffEnergy .conormal D p a B (volumeLoad D 0 G) u W ∧
      EqOn (ellipticOp B u) 0 (D \ Metric.closedBall p a) ∧
      HasBoundaryCondition .conormal (frontier D \ Metric.closedBall p a) n B u 0 ∧
      normLp 2 (volume.restrict D) W ≤ normLp 2 (volume.restrict D) G / ell := by
  obtain ⟨C, _, hC⟩ := hload hd
  have hzero : SmoothNear (closure D) (0 : Field d m) :=
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  have hl := (hC Ω D n hc .conormal p a hp (fun h => nomatch h) ha 0 G hzero
    (fun _ _ => rfl) (by simp) hG).2.2
  have hl' : BoundedEnergyLoad .conormal D (volumeLoad D 0 G) (normLp 2 (volume.restrict D) G) := by
    simpa [normLp] using hl
  obtain ⟨W, hw, hnorm, _⟩ := EnergySolve.proof D .conormal B ell M _
    hD he (normLp_nonnegative _ _ _) hs hb _ hl'
  obtain ⟨u, hu, hop, hbc⟩ := hoff Ω D n p a ell B 0 G W 0 hd hc ha he hs
    (fun _ _ => rfl) hGs (fun φ hφ => by
      refine ⟨?_, (l2_inner hG (compact_gradient_mem hφ)).1⟩
      simp) hw
  exact ⟨u, W, hu, hop, hbc, hnorm⟩

private theorem reciprocity (htest : EnergyTestVolume.Stmt)
    (Ω : Domain d) (D : Set (Point d)) (n : Point d → Point d) (hd : 2 ≤ d)
    (hc : InDomainClass Ω D n) {B : Coeff d m} {M : ℝ}
    (hBs : SmoothCoeffNear (closure D) B) (hB : ScaledCoeffBound 0 1 D M B)
    (hB's : SmoothCoeffNear (closure D) (adjoint B)) (hB' : ScaledCoeffBound 0 1 D M (adjoint B))
    {p y : Point d} (hp : p ∈ closure D) (hy : y ∈ closure D)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {G J W V : FluxField d m} {u v : Field d m}
    (hG : MemLp G 2 (volume.restrict D)) (hJ : MemLp J 2 (volume.restrict D))
    (hu : LipOffEnergy .conormal D p a (adjoint B) (volumeLoad D 0 G) u W)
    (hv : LipOffEnergy .conormal D y b B (volumeLoad D 0 J) v V) :
    (∫ x in D, inner ℝ (J x) (W x)) = ∫ x in D, inner ℝ (G x) (V x) := by
  have hz : SmoothNear (closure D) (0 : Field d m) :=
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  have hj := (htest Ω D n hd hc .conormal y b M B hy (fun h => nomatch h) hb hBs hB
    0 u J V W hz (fun _ _ => rfl) (by simp) hJ hv.2.1 hu.2.1.1 hu.1).2.2.2
  have hg := (htest Ω D n hd hc .conormal p a M (adjoint B) hp (fun h => nomatch h)
    ha hB's hB' 0 v G W V hz (fun _ _ => rfl) (by simp) hG hu.2.1 hv.2.1.1 hv.1).2.2.2
  rw [show (∫ x in D, inner ℝ (J x) (W x)) = ∫ x in D, gradientPair B V W x by
    simpa using hj.symm]
  simpa only [Pi.zero_apply, inner_zero_left, integral_zero, zero_add, pair_transpose] using hg

private theorem normLp_isometry {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F)
    {μ : Measure (Point d)} {w : Point d → E} (hw : MemLp w 2 μ) :
    normLp 2 μ (fun x => e (w x)) = normLp 2 μ w := by
  have he : MemLp (fun x => e (w x)) 2 μ :=
    hw.continuousLinearMap_comp e.toContinuousLinearEquiv.toContinuousLinearMap
  simpa only [normLp, ← toReal_eLpNorm] using congrArg ENNReal.toReal
    (eLpNorm_congr_norm_ae he.aestronglyMeasurable hw.aestronglyMeasurable
      (Eventually.of_forall fun x => e.norm_map (w x)) (p := exponent 2))

/-- Test the gradient against compact smooth fluxes in the open target cap. -/
private theorem flux_dual_bound (hdensity : CompactTestDensity.Stmt)
    {U : Set (Point d)} (ho : IsOpen U) (hne : U.Nonempty) (hb : Bornology.IsBounded U)
    {W : FluxField d m} (hW : MemLp W 2 (volume.restrict U)) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ J : FluxField d m, ContDiff ℝ ∞ J → HasCompactSupport J → tsupport J ⊆ U →
      MemLp J 2 (volume.restrict U) →
      |∫ x in U, inner ℝ (J x) (W x)| ≤ K * normLp 2 (volume.restrict U) J) :
    normLp 2 (volume.restrict U) W ≤ K := by
  let μ : Measure (Point d) := volume.restrict U
  let e : Vec (Fin d × Fin m) ≃ₗᵢ[ℝ] Value (d * m) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv
  let w₀ : Field d (d * m) := fun x => e (W x)
  have hw₀ : MemLp w₀ 2 μ := hW.continuousLinearMap_comp e.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨φ, hφ, hlim⟩ := hdensity U ho hne hb false w₀ hw₀ (by simp)
  let J (j : ℕ) : FluxField d m := fun x => e.symm (φ j x)
  have hJs (j : ℕ) : ContDiff ℝ ∞ (J j) :=
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp (hφ j).1.1
  have hJsub (j : ℕ) : tsupport (J j) ⊆ tsupport (φ j) := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hs
    exact hx (by simp [J, image_eq_zero_of_notMem_tsupport hs])
  have hJm (j : ℕ) : MemLp (J j) 2 μ :=
    (hφ j).2.1.continuousLinearMap_comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let j₂ (j : ℕ) : Lp (Vec (Fin d × Fin m)) 2 μ := (hJm j).toLp (J j)
  let w₂ : Lp (Vec (Fin d × Fin m)) 2 μ := hW.toLp W
  have hnorm {v : FluxField d m} (hv : MemLp v 2 μ) :
      ‖hv.toLp v‖ = normLp 2 μ v := by rw [Lp.norm_toLp, normLp, exponent_two, toReal_eLpNorm]
  have hconverge : Tendsto j₂ atTop (𝓝 w₂) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have heq (j : ℕ) : ‖j₂ j - w₂‖ = normLp 2 μ (φ j - w₀) := by
      have hcomp : J j - W = fun x => e.symm ((φ j - w₀) x) := by
        funext x
        simp [J, w₀]
      change ‖(hJm j).toLp (J j) - hW.toLp W‖ = _
      rw [← MemLp.toLp_sub, hnorm, hcomp, normLp_isometry e.symm ((hφ j).2.1.sub hw₀)]
    simpa only [heq] using hlim
  have hbound (j : ℕ) : |inner ℝ (j₂ j) w₂| ≤ K * ‖j₂ j‖ := by
    rw [(l2_inner (hJm j) hW).2, hnorm]
    exact h (J j) (hJs j) ((hφ j).1.2.1.of_isClosed_subset (isClosed_tsupport _) (hJsub j))
      ((hJsub j).trans ((hφ j).1.2.2 rfl)) (hJm j)
  have hlim' : |inner ℝ w₂ w₂| ≤ K * ‖w₂‖ :=
    le_of_tendsto_of_tendsto
      ((hconverge.inner (𝕜 := ℝ) tendsto_const_nhds).abs)
      (hconverge.norm.const_mul K) (Eventually.of_forall hbound)
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), hnorm] at hlim'
  by_contra! hlt
  have hp := hK.trans_lt hlt
  nlinarith [mul_pos hp (sub_pos.mpr hlt)]

private theorem source_mem_one {D : Set (Point d)} (hD : IsOpen D) {p : Point d} {a : ℝ}
    {G : FluxField d m} (hG : MemLp G 2 (volume.restrict D))
    (hs : EqOn G 0 (D \ Metric.ball p a)) : MemLp G 1 (volume.restrict D) := by
  let U := Metric.ball p a
  have hm := (hG.indicator (s := U) Metric.isOpen_ball.measurableSet)
  have hfin : (volume.restrict D) U ≠ (⊤ : ℝ≥0∞) :=
    ((Measure.restrict_le_self (μ := (volume : Measure (Point d))) (s := D) U).trans_lt
      (measure_ball_lt_top (μ := volume))).ne
  have h₁ := hm.mono_exponent_of_measure_support_ne_top
    (fun x hx => indicator_of_notMem hx G) hfin (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
  apply h₁.ae_eq
  filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
  by_cases hu : x ∈ U
  · exact indicator_of_mem hu G
  · exact (indicator_of_notMem hu G).trans (hs ⟨hx, hu⟩).symm

private theorem source_pair_bound {D : Set (Point d)} (hD : IsOpen D)
    {p : Point d} {a : ℝ} {G V : FluxField d m}
    (hG : MemLp G 2 (volume.restrict D)) (hG₁ : MemLp G 1 (volume.restrict D))
    (hs : EqOn G 0 (D \ Metric.ball p a)) (hV : MemLp V 2 (volume.restrict D))
    {K : ℝ} (hK : ∀ᵐ z ∂volume.restrict D, z ∈ lipCap D p a → ‖V z‖ ≤ K) :
    |∫ x in D, inner ℝ (G x) (V x)| ≤ K * normLp 1 (volume.restrict D) G := by
  calc
    _ ≤ ∫ x in D, ‖inner ℝ (G x) (V x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in D, K * ‖G x‖ := by
      apply integral_mono_ae (l2_inner hG hV).1.norm
        ((memLp_one_iff_integrable.mp hG₁).norm.const_mul K)
      filter_upwards [ae_restrict_mem hD.measurableSet, hK] with x hx hKx
      by_cases hxp : x ∈ Metric.ball p a
      · rw [Real.norm_eq_abs, mul_comm K]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hKx ⟨hx, hxp⟩) (norm_nonneg _))
      · have hz : G x = 0 := hs ⟨hx, hxp⟩
        simp [hz]
    _ = _ := by
      rw [integral_const_mul, normLp, exponent_one, lpNorm_one_eq_integral_norm hG₁.aestronglyMeasurable]

private theorem test_on_cap {D : Set (Point d)} {y : Point d} {b : ℝ}
    (hD : IsOpen D) {J W : FluxField d m} (hJ : tsupport J ⊆ lipCap D y b) :
    normLp 2 (volume.restrict D) J = normLp 2 (volume.restrict (lipCap D y b)) J ∧
      (∫ x in D, inner ℝ (J x) (W x)) = ∫ x in lipCap D y b, inner ℝ (J x) (W x) := by
  let U := lipCap D y b
  have hU : MeasurableSet U := (hD.inter Metric.isOpen_ball).measurableSet
  have hsub : U ⊆ D := inter_subset_left
  have hμ : (volume.restrict D).restrict U = (volume : Measure (Point d)).restrict U := by
    rw [Measure.restrict_restrict hU, inter_eq_left.mpr hsub]
  have he : U.indicator J = J := indicator_eq_self.mpr ((subset_tsupport _).trans hJ)
  refine ⟨?_, ?_⟩
  · rw [normLp, normLp, ← toReal_eLpNorm, ← toReal_eLpNorm, ← hμ,
      ← eLpNorm_indicator_eq_eLpNorm_restrict hU, he]
  · rw [← hμ, ← integral_indicator hU]
    refine congrArg _ (indicator_eq_self.mpr ?_).symm
    intro x hx
    by_contra hu
    have hz := image_eq_zero_of_notMem_tsupport (fun ht => hu (hJ ht))
    exact hx (by change inner ℝ (J x) (W x) = 0; rw [hz, inner_zero_left])

private theorem cap_off_source {D : Set (Point d)} {z p : Point d} {a b : ℝ}
    {B : Coeff d m} {n : Point d → Point d} {u : Field d m} {W : FluxField d m}
    {ℓ : Field d m → ℝ}
    (hu : LipOffEnergy .conormal D p a B ℓ u W)
    (hop : EqOn (ellipticOp B u) 0 (D \ Metric.closedBall p a))
    (hbc : HasBoundaryCondition .conormal (frontier D \ Metric.closedBall p a) n B u 0)
    (hsep : Metric.closedBall z b ⊆ (Metric.closedBall p a)ᶜ) :
    ConstantPatch .conormal D n z b B 0 u ∧
      gradVec u =ᵐ[volume.restrict (lipCap D z b)] W := by
  have hball : Metric.ball z b ⊆ (Metric.closedBall p a)ᶜ :=
    Metric.ball_subset_closedBall.trans hsep
  have hcap : lipCap D z b ⊆ D \ Metric.closedBall p a :=
    inter_subset_inter_right D hball
  have hcl : closure (lipCap D z b) ⊆ closure D \ Metric.closedBall p a :=
    subset_inter (closure_mono inter_subset_left)
      ((closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall)
        Metric.isClosed_closedBall).trans hsep)
  obtain ⟨U, hU, hcover, hus⟩ := hu.2.2.1
  refine ⟨⟨⟨U, hU, hcl.trans hcover, hus⟩, hop.mono hcap, ?_⟩,
    ae_restrict_of_ae_restrict_of_subset hcap hu.2.2.2⟩
  intro x hx
  exact hbc x ⟨hx.1, hball hx.2⟩

private theorem oscillating_bounds (hscale : LipCoefficientRescale.Stmt)
    {D : Set (Point d)} {A : Coeff d m} {M ell ε : ℝ}
    (hM : 0 ≤ M) (he : Elliptic ell A) (hs : SmoothCoefficients A)
    (hA : CoefficientBound (2 * d + 6) M A) (hε : 0 < ε) :
    Elliptic ell (oscillating A ε) ∧ SmoothCoeffNear (closure D) (oscillating A ε) ∧
      ScaledCoeffBound 0 1 D M (oscillating A ε) := by
  refine ⟨⟨he.1, fun x ξ => he.2 (ε⁻¹ • x) ξ⟩, ?_, ?_⟩
  · intro i j α β
    have hsm : ContDiff ℝ ∞ (fun x : Point d => ε⁻¹ • x) :=
      contDiff_id.const_smul ε⁻¹
    exact ⟨univ, isOpen_univ, subset_univ _, ((hs.2 i j α β).comp hsm).contDiffOn⟩
  · have horder : CoefficientBound 0 M A := fun k hk => hA k (hk.trans (Nat.zero_le _))
    have hb := hscale 0 M A hM hs horder ε 1 hε one_pos
    intro i j α β k hk x _
    simpa using hb i j α β k hk x (mem_univ x)

private theorem working_radius (Ω : Domain d) {D : Set (Point d)} {p y : Point d}
    (hp : p ∈ closure D) (hy : y ∈ closure D) {B : ℝ}
    (hB : 32 * max 1 (Metric.diam (closure Ω.interior)) ≤ B)
    (hr : 0 < dist p y) (hscale : LipRadius D (dist p y) ∨ D = Ω.interior) :
    LipRadius D (dist p y / B) ∧ 32 * (dist p y / B) ≤ dist p y := by
  have h32 : 32 ≤ B := by
    calc
      32 = 32 * (1 : ℝ) := (mul_one _).symm
      _ ≤ 32 * max 1 (Metric.diam (closure Ω.interior)) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
      _ ≤ B := hB
  have hBpos : 0 < B := by linarith
  have hb : 0 < dist p y / B := div_pos hr hBpos
  have hrel : 32 * (dist p y / B) ≤ dist p y := by
    calc
      _ ≤ B * (dist p y / B) := mul_le_mul_of_nonneg_right h32 hb.le
      _ = _ := by field_simp
  refine ⟨⟨hb, ?_⟩, hrel⟩
  rcases hscale with ⟨_, h | h | h⟩ | h
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · subst D
    have hdiam := Metric.dist_le_diam_of_mem Ω.bounded.closure hp hy
    have hmax : Metric.diam (closure Ω.interior) ≤ B := by
      have hh := le_max_right 1 (Metric.diam (closure Ω.interior))
      have hn := le_max_left 1 (Metric.diam (closure Ω.interior))
      linarith
    exact Or.inl ((div_le_one hBpos).2 (hdiam.trans hmax))

/-- Apply the homogeneous patch estimate twice, with reciprocity on the energy space
between the two applications. -/
public theorem LipDipoleGradient.of_inputs
    (hlip : LipPatchLipschitz.Stmt) (hsmooth : WeakPatchSmooth.Stmt)
    (hscale : LipCoefficientRescale.Stmt) : LipDipoleGradient.Stmt := by
  intro d Ω hd m ell M hell hM
  obtain ⟨L, hL, hLpatch⟩ := hlip Ω hd m ell M hell hM
  let B := 32 * max 1 (Metric.diam (closure Ω.interior))
  have hB : 0 < B := mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  let C := max ell⁻¹ (L ^ 2 * B ^ (d : ℝ) / ell)
  refine ⟨C, (inv_pos.mpr hell).trans_le (le_max_left _ _), ?_⟩
  intro A hA hAs hAb D n hc p a ε G hp ha hε hG hGs
  have hD := (DomainClassBasic.proof Ω D n hd hc).1
  let Aε := oscillating A ε
  obtain ⟨hAe, hAsε, hAbε⟩ := oscillating_bounds hscale hM hA hAs hAb hε
    (D := D)
  obtain ⟨hA'e, hA's, hA'b⟩ := CellAdjointCoefficients.proof d m ell A
  have hAdj := hA'e hA
  have hAdjS := hA's hAs
  have hAdjB := hA'b (2 * d + 6) M hAb
  obtain ⟨hAe', hAsε', hAbε'⟩ := oscillating_bounds hscale hM hAdj hAdjS hAdjB hε (D := D)
  let μ : Measure (Point d) := volume.restrict D
  have hG₁ := source_mem_one hD hG hGs
  have hoff : LipOffRepresentative.Stmt := LipOffRepresentative.of_inputs hsmooth
  have hload : LocalizedVolumeLoad.Stmt := LocalizedVolumeLoad.proof
  obtain ⟨u, W, hu, hop, hbc, henergy⟩ := flux_energy hload hoff Ω D n hd hD hc p hp a ha
    ell M (adjoint Aε) hAe' hAsε' hAbε' G hG hGs
  obtain ⟨hW, _⟩ := hu.2.1.1
  refine ⟨u, W, hu, ⟨by simpa only [exponent_two] using hW, ?_⟩, hG₁, ?_⟩
  · exact henergy.trans (by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (normLp_nonnegative _ _ _))
  intro y hy r hsep hrange
  have hr : 0 < r := by linarith
  let b := r / B
  have ⟨hbr, hsmall⟩ := working_radius Ω hp hy (B := B) le_rfl hr hrange
  have hb : 0 < b := hbr.1
  have hbpow : 0 ≤ b ^ (-(d : ℝ) / 2) := Real.rpow_nonneg hb.le _
  have htarget : Metric.closedBall y b ⊆ (Metric.closedBall p a)ᶜ := by
    intro x hx hx'
    have hyx : dist x y ≤ b := hx
    have hpx : dist x p ≤ a := hx'
    rw [dist_comm x p] at hpx
    have htri := dist_triangle p x y
    change r ≤ _ at htri
    linarith
  have hsource (z : Point d) (hz : z ∈ lipCap D p a) :
      Metric.closedBall z b ⊆ (Metric.closedBall y b)ᶜ := by
    intro x hx hx'
    have hzx : dist x z ≤ b := hx
    have hyx : dist x y ≤ b := hx'
    have hpz : dist z p < a := hz.2
    rw [dist_comm x z] at hzx
    rw [dist_comm z p] at hpz
    have htri₁ := dist_triangle p z y
    have htri₂ := dist_triangle z x y
    change r ≤ _ at htri₁
    linarith
  have pointBound (Q : Coeff d m) (heQ : Elliptic ell Q) (hsQ : SmoothCoefficients Q)
      (hbQ : CoefficientBound (2 * d + 6) M Q) {q z : Point d} {s : ℝ}
      {v : Field d m} {V : FluxField d m} {ℓ : Field d m → ℝ} (hz : z ∈ closure D)
      (hv : LipOffEnergy .conormal D q s (oscillating Q ε) ℓ v V)
      (hvop : EqOn (ellipticOp (oscillating Q ε) v) 0 (D \ Metric.closedBall q s))
      (hvbc : HasBoundaryCondition .conormal (frontier D \ Metric.closedBall q s) n
        (oscillating Q ε) v 0) (hdis : Metric.closedBall z b ⊆ (Metric.closedBall q s)ᶜ) :
      ‖gradVec v z‖ ≤ L * (b ^ (-(d : ℝ) / 2) * normLp 2 (volume.restrict (lipCap D z b)) V) := by
    obtain ⟨hpatch, hagree⟩ := cap_off_source hv hvop hvbc hdis
    have hcenter : z ∈ lipCap (closure D) z (b / 2) := ⟨hz, Metric.mem_ball_self (half_pos hb)⟩
    have hgrad := (hLpatch Q heQ hsQ hbQ D n hc .conormal z b ε 0 v hz hbr hε hpatch).2.1 z hcenter
    simpa only [normLp_eq_of_ae hagree, norm_zero, mul_zero, add_zero] using hgrad
  let U := lipCap D y b
  have hU : IsOpen U := hD.inter Metric.isOpen_ball
  have hUn : U.Nonempty := by
    obtain ⟨z, hz, hzdist⟩ := Metric.mem_closure_iff.mp hy b hb
    exact ⟨z, hz, by rwa [Metric.mem_ball, dist_comm]⟩
  have hUW : MemLp W 2 (volume.restrict U) :=
    hW.mono_measure (Measure.restrict_mono_set _ inter_subset_left)
  let K := L * b ^ (-(d : ℝ) / 2) / ell
  have hK : 0 ≤ K := div_nonneg (mul_nonneg hL.le hbpow) hell.le
  have hlocal : normLp 2 (volume.restrict U) W ≤ K * normLp 1 μ G := by
    apply flux_dual_bound CompactTestDensity.proof hU hUn
      (Metric.isBounded_ball.subset inter_subset_right) hUW _
      (mul_nonneg hK (normLp_nonnegative _ _ _))
    intro J hJs hJc hJsub _hJm
    have hJ : MemLp J 2 μ := hJs.continuous.memLp_of_hasCompactSupport hJc
    have hJzero : EqOn J 0 (D \ Metric.ball y b) := fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun hs => hx.2 (hJsub hs).2)
    obtain ⟨v, V, hv, hvop, hvbc, hvnorm⟩ := flux_energy hload hoff Ω D n hd hD hc y hy b hb
      ell M Aε hAe hAsε hAbε J hJ hJzero
    obtain ⟨hV, _⟩ := hv.2.1.1
    have hVbound (z : Point d) (hz : z ∈ lipCap D p a) :
        ‖gradVec v z‖ ≤ K * normLp 2 μ J := by
      have hpt := pointBound A hA hAs hAb (subset_closure hz.1) hv hvop hvbc (hsource z hz)
      have hcap := normLp_mono_measure_of_mem (p := 2) (by simpa only [exponent_two] using hV)
        (Measure.restrict_mono_set _ (show lipCap D z b ⊆ D from inter_subset_left))
      calc
        _ ≤ L * (b ^ (-(d : ℝ) / 2) * normLp 2 (volume.restrict (lipCap D z b)) V) := hpt
        _ ≤ L * (b ^ (-(d : ℝ) / 2) * (normLp 2 μ J / ell)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcap.trans hvnorm) hbpow) hL.le
        _ = _ := by unfold K; ring
    have hsrc : lipCap D p a ⊆ D \ Metric.closedBall y b := by
      intro z hz
      exact ⟨hz.1, hsource z hz (Metric.mem_closedBall_self hb.le)⟩
    have hsrcopen : IsOpen (lipCap D p a) := hD.inter Metric.isOpen_ball
    have hVae := (ae_restrict_iff' hsrcopen.measurableSet).mp
      (ae_restrict_of_ae_restrict_of_subset hsrc hv.2.2.2)
    have hVs : ∀ᵐ z ∂μ, z ∈ lipCap D p a → ‖V z‖ ≤ K * normLp 2 μ J := by
      filter_upwards [ae_mono Measure.restrict_le_self hVae] with z hz hs
      rw [← hz hs]
      exact hVbound z hs
    have hpair := reciprocity EnergyTestVolume.proof Ω D n hd hc hAsε hAbε hAsε' hAbε' hp hy ha hb hG hJ hu hv
    obtain ⟨hJnorm, hJint⟩ := test_on_cap hD (W := W) hJsub
    rw [← hJint, hpair, ← hJnorm]
    exact (source_pair_bound hD hG hG₁ hGs hV hVs).trans_eq (by ring)
  have hpt := pointBound (adjoint A) hAdj hAdjS hAdjB hy hu hop hbc htarget
  have hpow : (b ^ (-(d : ℝ) / 2)) ^ 2 = B ^ (d : ℝ) * r ^ (-(d : ℝ)) := by
    rw [pow_two, ← Real.rpow_add hb, show -(d : ℝ) / 2 + (-(d : ℝ) / 2) = -(d : ℝ) by ring,
      show b = r / B from rfl, Real.div_rpow hr.le hB.le, Real.rpow_neg hB.le]
    rw [div_inv_eq_mul, mul_comm]
  calc
    ‖gradVec u y‖ ≤ L * (b ^ (-(d : ℝ) / 2) * normLp 2 (volume.restrict U) W) := hpt
    _ ≤ L * (b ^ (-(d : ℝ) / 2) * (K * normLp 1 μ G)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlocal hbpow) hL.le
    _ = (L ^ 2 * B ^ (d : ℝ) / ell) * r ^ (-(d : ℝ)) * normLp 1 μ G := by
      unfold K
      rw [show L * (b ^ (-(d : ℝ) / 2) * (L * b ^ (-(d : ℝ) / 2) / ell * normLp 1 μ G)) =
        L ^ 2 / ell * (b ^ (-(d : ℝ) / 2)) ^ 2 * normLp 1 μ G by ring, hpow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hr.le _)) (normLp_nonnegative _ _ _)

end BoundaryLayers
