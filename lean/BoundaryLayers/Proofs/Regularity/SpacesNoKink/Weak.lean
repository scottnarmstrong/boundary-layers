/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Spaces
import BoundaryLayers.Proofs.Regularity.ConeSpaces.Assembly
import all BoundaryLayers.Proofs.Regularity.ConeSpaces.Weak
import all BoundaryLayers.Proofs.Regularity.Cone.Derivatives
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Weak derivatives and the endpoint distribution estimate. -/

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

namespace BoundaryLayers.SpacesNoKink

variable {D : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
private theorem pairing_of_steps (f : Point D → V) (j : ℕ)
    (hint : ∀ m ≤ j, Integrable (iteratedFDeriv ℝ m f) volume)
    (hstep : ∀ m < j, ∀ (φ : Point D → ℝ) (v : Point D), ContDiff ℝ ∞ φ →
      HasCompactSupport φ →
      ∫ x, fderiv ℝ φ x v • iteratedFDeriv ℝ m f x =
        -∫ x, φ x • fderiv ℝ (iteratedFDeriv ℝ m f) x v)
    (φ : Point D → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (v : Fin j → Point D) :
    ∫ x, iteratedFDeriv ℝ j φ x v • f x =
      (-1 : ℝ) ^ j • ∫ x, φ x • iteratedFDeriv ℝ j f x (v ∘ Fin.rev) := by
  induction j generalizing φ with
  | zero => simp
  | succ j ih =>
    let w := v (Fin.last j)
    let ψ : Point D → ℝ := fun x => fderiv ℝ φ x w
    have hψ : ContDiff ℝ ∞ ψ := (hφ.fderiv_right (by simp)).clm_apply contDiff_const
    have hd : ∀ x, iteratedFDeriv ℝ (j + 1) φ x v =
        iteratedFDeriv ℝ j ψ x (Fin.init v) := by
      intro x
      rw [iteratedFDeriv_succ_apply_right]
      exact (iteratedFDeriv_clm_apply_const_apply
        (hφ.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)) (by simp)).symm
    simp_rw [hd]
    rw [ih (fun m hm => hint m (by omega)) (fun m hm => hstep m (by omega)) ψ hψ (hc.fderiv_apply ℝ w) (Fin.init v)]
    let u := Fin.init v ∘ Fin.rev

    have hmul (g : Point D → Point D [×j]→L[ℝ] V) (hg : Integrable g volume)
        (χ : Point D → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ) :
        Integrable (fun x => χ x • g x) volume := by
      obtain ⟨M, hM⟩ := hχc.exists_bound_of_continuous hχ
      exact hg.bdd_smul M hχ.aestronglyMeasurable (Eventually.of_forall hM)
    have hfirst := hmul _ (hint j (by omega)) ψ hψ.continuous (hc.fderiv_apply ℝ w)
    have hv0 : (v ∘ Fin.rev) 0 = w := by simp [w]
    have htail : Fin.tail (v ∘ Fin.rev) = u := by
      funext i
      simp [u, Fin.init, Fin.tail, Fin.rev_succ]
    have hcurry :
        (fun x => fderiv ℝ (iteratedFDeriv ℝ j f) x w) =
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Point D) V
            |>.toContinuousLinearEquiv.toContinuousLinearMap
            |> (ContinuousLinearMap.apply ℝ (Point D [×j]→L[ℝ] V) w).comp) ∘
            iteratedFDeriv ℝ (j + 1) f := rfl
    have hdi : Integrable (fun x => fderiv ℝ (iteratedFDeriv ℝ j f) x w) volume := by
      rw [hcurry]
      exact ContinuousLinearMap.integrable_comp _ (hint (j + 1) le_rfl)
    have hsecond := hmul _ hdi φ hφ.continuous hc
    have he := congrArg (fun m : Point D [×j]→L[ℝ] V => m u) (hstep j (by omega) φ w hφ hc)
    change (∫ x, ψ x • iteratedFDeriv ℝ j f x) u =
      (-(∫ x, φ x • fderiv ℝ (iteratedFDeriv ℝ j f) x w)) u at he
    rw [neg_apply, ContinuousMultilinearMap.integral_apply hfirst,
      ContinuousMultilinearMap.integral_apply hsecond] at he
    simp only [smul_apply] at he
    simp_rw [iteratedFDeriv_succ_apply_left, hv0, htail]
    change (-1 : ℝ) ^ j • (∫ x, ψ x • iteratedFDeriv ℝ j f x u) = _
    rw [he, pow_succ, mul_smul, neg_one_smul, smul_neg]

omit [CompleteSpace V] in
private theorem smooth_steps {f : Point D → V} (hf : ContDiff ℝ ∞ f)
    (m : ℕ) (φ : Point D → ℝ) (v : Point D) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x, fderiv ℝ φ x v • iteratedFDeriv ℝ m f x =
      -∫ x, φ x • fderiv ℝ (iteratedFDeriv ℝ m f) x v := by
  have hg := hf.continuous_iteratedFDeriv (m := m) (by simp)
  have hg' : Continuous (fderiv ℝ (iteratedFDeriv ℝ m f)) := by
    rw [fderiv_iteratedFDeriv]
    exact (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (m + 1) => Point D) V).continuous.comp
      (hf.continuous_iteratedFDeriv (by simp))
  have hφ' := hφ.continuous_fderiv (by simp)
  have h1 : Continuous (fun x => fderiv ℝ φ x v • iteratedFDeriv ℝ m f x) :=
    (hφ'.clm_apply continuous_const).smul hg
  have h2 : Continuous (fun x => φ x • fderiv ℝ (iteratedFDeriv ℝ m f) x v) :=
    hφ.continuous.smul (hg'.clm_apply continuous_const)
  have h3 : Continuous (fun x => φ x • iteratedFDeriv ℝ m f x) :=
    hφ.continuous.smul hg
  have hi₁ : Integrable (fun x => fderiv ℝ φ x v • iteratedFDeriv ℝ m f x) volume :=
    h1.integrable_of_hasCompactSupport ((hφc.fderiv_apply ℝ v).smul_right)
  have hi₂ : Integrable (fun x => φ x • fderiv ℝ (iteratedFDeriv ℝ m f) x v) volume :=
    h2.integrable_of_hasCompactSupport hφc.smul_right
  have hi₃ : Integrable (fun x => φ x • iteratedFDeriv ℝ m f x) volume :=
    h3.integrable_of_hasCompactSupport hφc.smul_right
  have hd := hf.differentiable_iteratedFDeriv (m := m) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))
  have he := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (f := φ) (g := iteratedFDeriv ℝ m f) (v := v) hi₁ hi₂ hi₃
    (fun x _ => hφ.differentiable (by simp) x) (fun x _ => hd x)
  rw [he, neg_neg]

omit [CompleteSpace V] in
private theorem cone_zero_outside (a : Point D) {B : ℝ × Point D → V} {b : ℕ → ℝ}
    (hB : ConeProfile b B) (x : Point D) (hx : 1 ≤ ‖x - a‖) : cone a B x = 0 := by
  have hp := Cone.polar_mem (E := Point D) one_pos
    (norm_pos_iff.mp (one_pos.trans_le hx))
  have hz := hB.2.2 _ hp (by simpa [Cone.polar] using hx)
  simp only [Cone.polar, one_mul] at hz
  simp [cone, hz]

omit [CompleteSpace V] in
private theorem deriv_zero_outside (f : Point D → V) (a : Point D) (R : ℝ)
    (hfar : ∀ x, R ≤ ‖x - a‖ → f x = 0) (j : ℕ) (x : Point D) (hx : R < ‖x - a‖) :
    iteratedFDeriv ℝ j f x = 0 := by
  have hopen : IsOpen {y : Point D | R < ‖y - a‖} :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  have he : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact hfar y (le_of_lt hy)
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
  simp

private theorem cone_integrable (hD : 1 ≤ D) (a : Point D) {B : ℝ × Point D → V} {b : ℕ → ℝ}
    (hB : ConeProfile b B) (j : ℕ) (hj : j ≤ D) :
    Integrable (iteratedFDeriv ℝ j (cone a B)) volume := by
  cases j with
  | zero =>
    have hc : Continuous (cone a B) := by
      obtain ⟨C, _, h⟩ := RegConeDerivatives.proof D 0 hD
      exact (LipschitzWith.of_dist_le' (K := C * (b 0 + b 1)) fun x y => by
        simpa only [dist_eq_norm] using (h V a b B hB).2.2 x y).continuous
    have hs : HasCompactSupport (cone a B) := by
      apply (isCompact_closedBall a 1).of_isClosed_subset (isClosed_tsupport _)
      apply closure_minimal _ isClosed_closedBall
      intro x hx
      by_contra h
      exact hx (cone_zero_outside a hB x (le_of_lt (by simpa [mem_closedBall, dist_eq_norm] using h)))
    exact (continuousMultilinearCurryFin0 ℝ (Point D)
        V).symm.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
      (hc.integrable_of_hasCompactSupport hs)
  | succ j =>
    exact (RegConeWeak.proof D j hD hj V a b B hB).1

private theorem lintegral_tsum_bound {ι W : Type} [Countable ι] [NormedAddCommGroup W]
    {g : ι → Point D → W} (hg : ∀ i, Integrable (g i) volume)
    {N : ι → ℝ} (hN : Summable N) (hN₀ : ∀ i, 0 ≤ N i)
    (hb : ∀ i, ∫ x, ‖g i x‖ ≤ N i) :
    (∑' i, ∫⁻ x, ‖g i x‖ₑ) ≤ ENNReal.ofReal (∑' i, N i) := by
  have he (i : ι) : (∫⁻ x, ‖g i x‖ₑ) = ENNReal.ofReal (∫ x, ‖g i x‖) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hg i).norm (Eventually.of_forall fun x => norm_nonneg _)]
    simp only [ofReal_norm]
  calc
    _ ≤ ∑' i, ENNReal.ofReal (N i) := ENNReal.tsum_le_tsum fun i => by
      rw [he]
      exact ENNReal.ofReal_le_ofReal (hb i)
    _ = _ := (ENNReal.ofReal_tsum_of_nonneg hN₀ hN).symm

private theorem integrable_sum {ι W : Type} [Countable ι] [NormedAddCommGroup W] [CompleteSpace W]
    {g : ι → Point D → W} (hg : ∀ i, AEStronglyMeasurable (g i) volume)
    (hfin : (∑' i, ∫⁻ x, ‖g i x‖ₑ) ≠ ⊤) :
    Integrable (fun x => ∑' i, g i x) volume := by
  refine ⟨?_, hasFiniteIntegral_iff_enorm.2 ?_⟩
  · exact aestronglyMeasurable_of_tendsto_ae atTop (fun s : Finset ι =>
      Finset.aestronglyMeasurable_sum _ fun i _ => hg i) (by
        have ha : ∀ᵐ x ∂volume, ∑' i, ‖g i x‖ₑ < ⊤ := by
          apply ae_lt_top' (AEMeasurable.tsum (fun i => (hg i).enorm))
          rwa [lintegral_tsum fun i => (hg i).enorm]
        filter_upwards [ha] with x hx
        have ht := (Summable.of_enorm hx.ne).hasSum
        exact ht.congr (fun s => (Finset.sum_apply x s g).symm))
  · apply lt_of_le_of_lt (lintegral_mono fun x => enorm_tsum_le_tsum_enorm) ?_
    rw [lintegral_tsum fun i => (hg i).enorm]
    exact hfin.lt_top

private theorem sum_pairing {ι W : Type} [Countable ι] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {g : ι → Point D → W} {G : Point D → W}
    (hg : ∀ i, AEStronglyMeasurable (g i) volume) (hs : ∀ᵐ x ∂volume, HasSum (g · x) (G x))
    (hfin : (∑' i, ∫⁻ x, ‖g i x‖ₑ) ≠ ⊤) {φ : Point D → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∫ x, φ x • G x = ∑' i, ∫ x, φ x • g i x := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hφ
  calc
    _ = ∫ x, ∑' i, φ x • g i x := integral_congr_ae (hs.mono fun x hx => (hx.const_smul (φ x)).tsum_eq.symm)
    _ = _ := by
      apply integral_tsum (fun i => hφ.aestronglyMeasurable.smul (hg i))
      apply ne_of_lt
      calc
        _ ≤ ∑' i, ENNReal.ofReal M * ∫⁻ x, ‖g i x‖ₑ := by
          apply ENNReal.tsum_le_tsum
          intro i
          rw [← lintegral_const_mul'' _ (hg i).enorm]
          apply lintegral_mono
          intro x
          change ‖φ x • g i x‖ₑ ≤ _
          rw [enorm_smul]
          exact mul_le_mul' (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (hM x)) le_rfl
        _ < ⊤ := by rw [ENNReal.tsum_mul_left]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.lt_top

private noncomputable def nearKernel (a : Point D) (k : ℕ) (R : ℝ) : Point D → ℝ :=
  (closedBall a R).indicator fun x => ‖x - a‖ ^ (-(k : ℝ))

private theorem nearKernel_nonneg (a : Point D) (k : ℕ) (R : ℝ) (x : Point D) :
    0 ≤ nearKernel a k R x :=
  indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _

private theorem nearKernel_measurable (a : Point D) (k : ℕ) (R : ℝ) :
    Measurable (nearKernel a k R) :=
  (((continuous_id.sub continuous_const).norm.measurable).pow_const _).indicator measurableSet_closedBall

private theorem nearKernel_scale (a : Point D) (k : ℕ) {R : ℝ} (hR : 0 < R) :
    nearKernel a k R = fun x => R ^ (-(k : ℝ)) * nearKernel 0 k 1 (R⁻¹ • (x - a)) := by
  funext x
  have hn : ‖R⁻¹ • (x - a)‖ = ‖x - a‖ / R := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_eq_div]
  have hball : R⁻¹ • (x - a) ∈ closedBall (0 : Point D) 1 ↔ x ∈ closedBall a R := by
    rw [mem_closedBall_zero_iff, hn, div_le_one hR, mem_closedBall, dist_eq_norm]
  by_cases hx : x ∈ closedBall a R
  · simp only [nearKernel, indicator_of_mem hx, indicator_of_mem (hball.2 hx), sub_zero, hn]
    rw [Real.div_rpow (norm_nonneg _) hR.le]
    have hnz : R ^ (-(k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
    field_simp
  · simp [nearKernel, indicator_of_notMem hx, indicator_of_notMem (hball.not.2 hx)]

private theorem nearKernel_integrable (hD : 1 ≤ D) {k : ℕ} (hk : k < D)
    (a : Point D) {R : ℝ} (hR : 0 < R) : Integrable (nearKernel a k R) volume := by
  have h0 : Integrable (nearKernel (0 : Point D) k 1) volume := by
    apply ConeSpaces.integrable_of_singular hD 0 k hk 1 _ (nearKernel_measurable _ _ _).aestronglyMeasurable
    · intro x _ hx
      rw [Real.norm_of_nonneg (nearKernel_nonneg _ _ _ _), nearKernel]
      rw [indicator_of_mem (by simpa [mem_closedBall, dist_eq_norm] using hx), one_mul]
    · intro x hx
      exact indicator_of_notMem (by simpa [mem_closedBall, dist_eq_norm] using hx) _
  rw [nearKernel_scale a k hR]
  exact ((h0.comp_smul (inv_ne_zero hR.ne')).comp_sub_right a).const_mul _

private theorem nearKernel_integral (a : Point D) (k : ℕ) {R : ℝ} (hR : 0 < R) :
    ∫ x, nearKernel a k R x =
      (∫ x, nearKernel (0 : Point D) k 1 x) * R ^ ((D : ℝ) - k) := by
  rw [nearKernel_scale a k hR, integral_const_mul,
    integral_sub_right_eq_self (fun x => nearKernel (0 : Point D) k 1 (R⁻¹ • x)) a,
    Measure.integral_comp_inv_smul_of_nonneg volume _ hR.le, finrank_euclideanSpace_fin,
    smul_eq_mul, Real.rpow_sub hR, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_neg hR.le,
    Real.rpow_natCast]
  ring

private theorem kernel_le_near_add (a : Point D) (k : ℕ) {R : ℝ} (hR : 0 < R) (x : Point D) :
    ‖x - a‖ ^ (-(k : ℝ)) ≤ nearKernel a k R x + R ^ (-(k : ℝ)) := by
  by_cases hx : x ∈ closedBall a R
  · rw [nearKernel, indicator_of_mem hx]
    exact le_add_of_nonneg_right (Real.rpow_nonneg hR.le _)
  · rw [nearKernel, indicator_of_notMem hx, zero_add]
    have hlt : R < ‖x - a‖ := by simpa [mem_closedBall, dist_eq_norm] using hx
    exact Real.rpow_le_rpow_of_nonpos hR hlt.le (neg_nonpos.mpr (Nat.cast_nonneg k))

private theorem distribution_of_kernel_sum {ι W : Type} [Countable ι] [NormedAddCommGroup W]
    {k : ℕ} (hk : 0 < k) (hkD : k < D) (a : ι → Point D) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : Summable w) (G : Point D → W)
    (hG : ∀ᵐ x ∂volume, ‖G x‖ₑ ≤ ∑' i, ENNReal.ofReal (w i * ‖x - a i‖ ^ (-(k : ℝ)))) :
    ∀ t > 0, volume {x | t < ‖G x‖} ≤
      ENNReal.ofReal ((2 * (1 + ∫ x, nearKernel (0 : Point D) k 1 x) * (∑' i, w i) / t) ^
        ((D : ℝ) / k)) := by
  intro t ht
  let S := ∑' i, w i
  have hS : 0 ≤ S := tsum_nonneg hw
  rcases hS.eq_or_lt with hzero | hpos
  · have hwz (i : ι) : w i = 0 :=
      le_antisymm ((hs.le_tsum i (fun i _ => hw i)).trans_eq hzero.symm) (hw i)
    have he : ∀ᵐ x ∂volume, x ∉ {x | t < ‖G x‖} := by
      filter_upwards [hG] with x hx
      simp only [hwz, zero_mul, ENNReal.ofReal_zero, tsum_zero, le_zero_iff] at hx
      simp [enorm_eq_zero.mp hx, ht.not_gt]
    exact (measure_eq_zero_iff_ae_notMem.mpr he).trans_le bot_le
  let u := 2 * S / t
  have hu : 0 < u := by positivity
  let R := u ^ (1 / (k : ℝ))
  have hR : 0 < R := Real.rpow_pos_of_pos hu _
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hRinv : R ^ (-(k : ℝ)) = u⁻¹ := by
    rw [← Real.rpow_mul hu.le]
    rw [show 1 / (k : ℝ) * -(k : ℝ) = -1 by field_simp, Real.rpow_neg_one]
  have hcut : S * R ^ (-(k : ℝ)) = t / 2 := by
    rw [hRinv]
    dsimp [u]
    field_simp
  let q : ι → Point D → ENNReal := fun i x => ENNReal.ofReal (w i * nearKernel (a i) k R x)
  have hq (i) : Measurable (q i) :=
    ((nearKernel_measurable (a i) k R).const_mul (w i)).ennreal_ofReal
  have hmajor : ∀ᵐ x ∂volume, ‖G x‖ₑ ≤ (∑' i, q i x) + ENNReal.ofReal (t / 2) := by
    filter_upwards [hG] with x hx
    calc
      _ ≤ ∑' i, ENNReal.ofReal (w i * (nearKernel (a i) k R x + R ^ (-(k : ℝ)))) := by
        refine hx.trans (ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_left (kernel_le_near_add (a i) k hR x) (hw i)
      _ = _ := by
        simp_rw [mul_add, ENNReal.ofReal_add (mul_nonneg (hw _) (nearKernel_nonneg _ _ _ _))
          (mul_nonneg (hw _) (Real.rpow_nonneg hR.le _))]
        rw [ENNReal.tsum_add, ← ENNReal.ofReal_tsum_of_nonneg
          (fun i => mul_nonneg (hw i) (Real.rpow_nonneg hR.le _)) (hs.mul_right _),
          tsum_mul_right, hcut]
  have hincl : ∀ᵐ x ∂volume, x ∈ {x | t < ‖G x‖} →
      x ∈ {x | ENNReal.ofReal (t / 2) ≤ ∑' i, q i x} := by
    filter_upwards [hmajor] with x hx hxt
    have hxt' : ENNReal.ofReal t < ‖G x‖ₑ := by
      rw [← ofReal_norm]
      exact (ENNReal.ofReal_lt_ofReal_iff (ht.trans hxt)).2 hxt
    by_contra! h
    have ht' : ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) = ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      ring_nf
    exact ((hxt'.trans_le hx).not_ge) (ht' ▸ add_le_add_left h.le _)
  let A := ∫ x, nearKernel (0 : Point D) k 1 x
  have hA : 0 ≤ A := integral_nonneg (nearKernel_nonneg _ _ _)
  have hd : 1 ≤ (D : ℝ) / k := (le_div_iff₀ (by positivity)).2 (by
      simpa only [one_mul] using (Nat.cast_le.mpr hkD.le : (k : ℝ) ≤ D))
  have hscale : R ^ ((D : ℝ) - k) * u = u ^ ((D : ℝ) / k) := by
    rw [← Real.rpow_mul hu.le, ← Real.rpow_add_one hu.ne']
    congr 1
    field_simp
    ring
  have hqint (i) : ∫⁻ x, q i x = ENNReal.ofReal (w i * (A * R ^ ((D : ℝ) - k))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((nearKernel_integrable (by omega) hkD (a i) hR).const_mul (w i))
      (Eventually.of_forall fun x => mul_nonneg (hw i) (nearKernel_nonneg _ _ _ _)),
      integral_const_mul, nearKernel_integral _ _ hR]
  calc
    _ ≤ volume {x | ENNReal.ofReal (t / 2) ≤ ∑' i, q i x} := measure_mono_ae hincl
    _ ≤ (∫⁻ x, ∑' i, q i x) / ENNReal.ofReal (t / 2) :=
      meas_ge_le_lintegral_div (AEMeasurable.tsum fun i => (hq i).aemeasurable)
        (by simp [ht]) ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (A * u ^ ((D : ℝ) / k)) := by
      rw [lintegral_tsum fun i => (hq i).aemeasurable]
      simp_rw [hqint]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun i => mul_nonneg (hw i) (mul_nonneg hA (Real.rpow_nonneg hR.le _))) (hs.mul_right _),
        tsum_mul_right, ← ENNReal.ofReal_div_of_pos (show 0 < t / 2 by positivity)]
      change ENNReal.ofReal (S * (A * R ^ ((D : ℝ) - k)) / (t / 2)) = _
      congr 1
      calc
        _ = A * (R ^ ((D : ℝ) - k) * u) := by dsimp [u]; ring
        _ = _ := by rw [hscale]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have he : 2 * (1 + A) * S / t = (1 + A) * u := by dsimp [u]; ring
      rw [he, Real.mul_rpow (by positivity) hu.le]
      gcongr
      exact (le_add_of_nonneg_left zero_le_one).trans
        (by simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + A by linarith) hd)

private theorem weak_series {ι : Type} [Countable ι] {j : ℕ} {f : ι → Point D → V} {F : Point D → V}
    {g : ι → Point D → Point D [×j]→L[ℝ] V}
    (hf : ∀ i, Integrable (f i) volume) (hg : ∀ i, Integrable (g i) volume)
    (hF : ∀ x, HasSum (f · x) (F x))
    (hfinF : (∑' i, ∫⁻ x, ‖f i x‖ₑ) ≠ ⊤) (hfinG : (∑' i, ∫⁻ x, ‖g i x‖ₑ) ≠ ⊤)
    (hweak : ∀ i, WeakDeriv j (f i) (g i)) :
    WeakDeriv j F (fun x => ∑' i, g i x) := by
  have hgi := integrable_sum (fun i => (hg i).1) hfinG
  have hFi : Integrable F volume :=
    (integrable_sum (fun i => (hf i).1) hfinF).congr
      (Eventually.of_forall fun x => (hF x).tsum_eq)
  refine ⟨hFi.locallyIntegrable, hgi.locallyIntegrable, ?_⟩
  intro φ hφ hφc v
  let e : (Point D [×j]→L[ℝ] V) →L[ℝ] V := ContinuousMultilinearMap.apply ℝ _ V v
  have hsG : ∀ᵐ x ∂volume, Summable (fun i => g i x) := by
    have ha : ∀ᵐ x ∂volume, ∑' i, ‖g i x‖ₑ < ⊤ := by
      apply ae_lt_top' (AEMeasurable.tsum (fun i => (hg i).1.enorm))
      rw [lintegral_tsum fun i => (hg i).1.enorm]
      exact hfinG
    exact ha.mono fun x hx => Summable.of_enorm hx.ne
  have hefin : (∑' i, ∫⁻ x, ‖e (g i x)‖ₑ) ≠ ⊤ := by
    apply ne_of_lt
    calc
      _ ≤ ∑' i, ‖e‖ₑ * ∫⁻ x, ‖g i x‖ₑ := by
        apply ENNReal.tsum_le_tsum
        intro i
        rw [← lintegral_const_mul'' _ (hg i).1.enorm]
        exact lintegral_mono fun x => e.le_opENorm _
      _ < ⊤ := by
        rw [ENNReal.tsum_mul_left]
        exact ENNReal.mul_lt_top (enorm_lt_top) hfinG.lt_top
  let ψ : Point D → ℝ := fun x => iteratedFDeriv ℝ j φ x v
  have hψ : Continuous ψ :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Point D) ℝ v).continuous.comp
      (hφ.continuous_iteratedFDeriv (by simp))
  have hψc : HasCompactSupport ψ := by
    apply (hφc.iteratedFDeriv (𝕜 := ℝ) j).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    exact subset_closure fun he => hx (by simp [ψ, he])
  rw [sum_pairing (fun i => (hf i).1) (Eventually.of_forall hF) hfinF hψ hψc]
  have heval : ∀ᵐ x ∂volume, HasSum (fun i => e (g i x)) (e (∑' i, g i x)) :=
    hsG.mono fun x hx => e.hasSum hx.hasSum
  rw [show (∫ x, φ x • (∑' i, g i x) v) = (∫ x, φ x • e (∑' i, g i x)) from rfl,
    sum_pairing (fun i => e.continuous.comp_aestronglyMeasurable (hg i).1) heval hefin hφ.continuous hφc]
  rw [← tsum_const_smul'' ((-1 : ℝ) ^ j)]
  apply tsum_congr
  intro i
  exact (hweak i).2.2 φ hφ hφc v

private theorem bound_integral_by_kernel {W : Type} [NormedAddCommGroup W]
    (hD : 1 ≤ D) {k : ℕ} (hk : k < D) (a : Point D) {R : ℝ} (hR : 0 < R)
    {g : Point D → W} (hg : Integrable g volume) {N : ℝ}
    (hb : ∀ᵐ x ∂volume, ‖g x‖ ≤ N * nearKernel a k R x) :
    ∫ x, ‖g x‖ ≤ N * ((∫ x, nearKernel (0 : Point D) k 1 x) * R ^ ((D : ℝ) - k)) := by
  calc
    _ ≤ ∫ x, N * nearKernel a k R x :=
      integral_mono_ae hg.norm ((nearKernel_integrable hD hk a hR).const_mul _) hb
    _ = _ := by rw [integral_const_mul, nearKernel_integral _ _ hR]

private theorem smooth_kernel_bound {W : Type} [NormedAddCommGroup W] {f : Point D → W} {R N : ℝ}
    (hR : 0 < R) (hN : 0 ≤ N) (hb : ∀ x, ‖f x‖ ≤ N)
    (hz : ∀ x, R < ‖x‖ → f x = 0) (k : ℕ) (x : Point D) (hx₀ : x ≠ 0) :
    ‖f x‖ ≤ (R ^ (k : ℝ) * N) * nearKernel 0 k R x := by
  by_cases hx : x ∈ closedBall (0 : Point D) R
  · have hrx : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
    rw [nearKernel, indicator_of_mem hx, sub_zero]
    have hr := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hx₀) hrx
      (neg_nonpos.mpr (Nat.cast_nonneg k))
    refine (hb x).trans ?_
    calc
      N = (R ^ (k : ℝ) * N) * R ^ (-(k : ℝ)) := by
        rw [mul_right_comm, ← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hr (mul_nonneg (Real.rpow_nonneg hR.le _) hN)
  · have hlt : R < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hx
    simp [hz x hlt, nearKernel, indicator_of_notMem hx]

private theorem sum_weights {ι : Type} [Countable ι] {c : ℕ → ℝ} {b : ι → ℕ → ℝ}
    (hs : ∀ m, Summable (b · m)) (hle : ∀ m, ∑' i, b i m ≤ c m)
    (n : ℕ) :
    Summable (fun i => ∑ m ∈ Finset.range n, b i m) ∧
      (∑' i, ∑ m ∈ Finset.range n, b i m) ≤ ∑ m ∈ Finset.range n, c m := by
  have hsum (s : Finset ℕ) : Summable (fun i => ∑ m ∈ s, b i m) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert m s hm ih =>
      simp only [Finset.sum_insert hm]
      exact (hs m).add ih
  refine ⟨hsum _, ?_⟩
  rw [Summable.tsum_finsetSum (fun m _ => hs m)]
  exact Finset.sum_le_sum fun m _ => hle m

private theorem finite_kernel_series {ι W : Type} [Countable ι] [NormedAddCommGroup W]
    (hD : 1 ≤ D) {k : ℕ} (hkD : k < D)
    (a : Sum Unit ι → Point D) (r : Sum Unit ι → ℝ)
    (hr : ∀ i, 0 < r i)
    {g : Sum Unit ι → Point D → W} (hgi : ∀ i, Integrable (g i) volume)
    (w : Sum Unit ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : Summable (fun i : ι => w (.inr i)))
    (hb : ∀ i, ∀ᵐ x ∂volume, ‖g i x‖ ≤ w i * nearKernel (a i) k (r i) x)
    (hr₁ : ∀ i : ι, r (.inr i) = 1) :
    (∑' i, ∫⁻ x, ‖g i x‖ₑ) ≠ ⊤ := by
  let A := ∫ x, nearKernel (0 : Point D) k 1 x
  have hA : 0 ≤ A := integral_nonneg (nearKernel_nonneg _ _ _)
  let M i := w i * (A * (r i) ^ ((D : ℝ) - k))
  have hMs : Summable M := by
    have hM₀ : Summable (fun i : Unit => M (.inl i)) := (hasSum_fintype _).summable
    have hM₁ : Summable (fun i : ι => M (.inr i)) := by simpa [M, hr₁] using hs.mul_right A
    exact (HasSum.sum (f := M) hM₀.hasSum hM₁.hasSum).summable
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (lintegral_tsum_bound hgi hMs
      (fun i => mul_nonneg (hw i) (mul_nonneg hA (Real.rpow_nonneg (hr i).le _)))
      (fun i => bound_integral_by_kernel hD hkD _ (hr i) (hgi i) (hb i)))

omit [CompleteSpace V] in
private theorem finite_function_series {ι : Type} [Countable ι] (hD : 1 ≤ D)
    {R L : ℝ} (hR : 0 < R) (hLR : L ≤ R)
    {c : ℕ → ℝ} {a : ι → Point D} {b : ι → ℕ → ℝ} {F₀ F : Point D → V}
    {B : ι → ℝ × Point D → V} (h : ConeSeries L c a b F₀ B F)
    (hfi : ∀ i : Sum Unit ι, Integrable
      (Sum.elim (fun _ => F₀) (fun i => cone (a i) (B i)) i) volume) :
    (∑' i : Sum Unit ι, ∫⁻ x, ‖Sum.elim (fun _ => F₀) (fun i => cone (a i) (B i)) i x‖ₑ) ≠ ⊤ := by
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  let f : Sum Unit ι → Point D → V := Sum.elim (fun _ => F₀) (fun i => cone (a i) (B i))
  let center : Sum Unit ι → Point D := Sum.elim (fun _ => 0) a
  let r : Sum Unit ι → ℝ := Sum.elim (fun _ => R) (fun _ => 1)
  have hr (i) : 0 < r i := by cases i <;> first | exact hR | exact one_pos
  have hc (m) : 0 ≤ c m := (norm_nonneg _).trans (h.bound m 0)
  have hb (i m) : 0 ≤ b i m := Cone.profile_nonneg_of_dim hD (h.profile i) m
  let w₀ : Sum Unit ι → ℝ := Sum.elim (fun _ => c 0) (fun i => b i 0)
  have hw₀ (i) : 0 ≤ w₀ i := by
    cases i with
    | inl u => exact hc _
    | inr i => exact hb i _
  have hnear (i) : ∀ᵐ x ∂volume, ‖f i x‖ ≤ w₀ i * nearKernel (center i) 0 (r i) x := by
    filter_upwards [Measure.ae_ne volume (center i)] with x hx
    cases i with
    | inl u =>
      have hb₀ (x) : ‖F₀ x‖ ≤ c 0 := by simpa only [norm_iteratedFDeriv_zero] using h.bound 0 x
      have hh := smooth_kernel_bound hR (hc 0) hb₀
        (fun x hx => h.support x (hLR.trans hx.le)) 0 x hx
      change ‖F₀ x‖ ≤ c 0 * nearKernel 0 0 R x
      simpa only [Nat.cast_zero, Real.rpow_zero, one_mul] using hh
    | inr i =>
      by_cases hxB : x ∈ closedBall (a i) 1
      · change ‖cone (a i) (B i) x‖ ≤ b i 0 * nearKernel (a i) 0 1 x
        rw [nearKernel, indicator_of_mem hxB, Nat.cast_zero, neg_zero, Real.rpow_zero]
        exact (Cone.cone_norm_le (a i) x (h.profile i)).trans
          (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall, dist_eq_norm] using hxB) (hb i 0))
      · rw [show f (.inr i) = cone (a i) (B i) from rfl,
          cone_zero_outside _ (h.profile i) x (le_of_lt (by simpa [mem_closedBall, dist_eq_norm] using hxB)),
          norm_zero]
        exact mul_nonneg (hw₀ _) (nearKernel_nonneg _ _ _ _)
  exact finite_kernel_series hD hD center r hr hfi w₀ hw₀ (h.summable 0) hnear (fun _ => rfl)

end BoundaryLayers.SpacesNoKink

namespace BoundaryLayers

open SpacesNoKink in
public theorem RegSpaceWeak.proof : RegSpaceWeak.Stmt := by
  classical
  intro D j L hj hjD
  have hD : 1 ≤ D := by omega
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hk : 0 < k := by omega
  have hkD : k < D := by omega
  let R := max 1 L
  have hR₁ : 1 ≤ R := le_max_left _ _
  have hR : 0 < R := one_pos.trans_le hR₁
  obtain ⟨C, hC, hcd⟩ := RegConeDerivatives.proof D (k + 1) hD
  let K := 1 + R ^ (k : ℝ) + C
  have hK : 0 < K := by dsimp [K]; positivity
  let A := ∫ x, nearKernel (0 : Point D) k 1 x
  have hA : 0 ≤ A := integral_nonneg (nearKernel_nonneg _ _ _)
  refine ⟨4 * (1 + A) * K, by positivity, ?_⟩
  intro ι V _ _ _ _ c a b F₀ B F h
  let f : Sum Unit ι → Point D → V := Sum.elim (fun _ => F₀) (fun i => cone (a i) (B i))
  let center : Sum Unit ι → Point D := Sum.elim (fun _ => 0) a
  let rev := ContinuousMultilinearMap.domDomCongrₗᵢ ℝ (Point D) V
    (@Fin.revPerm (k + 1))
  let g : Sum Unit ι → Point D → Point D [×(k + 1)]→L[ℝ] V :=
    fun i x => rev (iteratedFDeriv ℝ (k + 1) (f i) x)
  have hc (m) : 0 ≤ c m := (norm_nonneg _).trans (h.bound m 0)
  have hb (i m) : 0 ≤ b i m := Cone.profile_nonneg_of_dim hD (h.profile i) m
  have hF₀c : HasCompactSupport F₀ := by
    apply (isCompact_closedBall (0 : Point D) R).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hn
    have ht : R < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hn
    exact hx (h.support x ((le_max_right 1 L).trans ht.le))
  have hF₀Int (m : ℕ) : Integrable (iteratedFDeriv ℝ m F₀) volume :=
    (h.smooth.continuous_iteratedFDeriv (by simp)).integrable_of_hasCompactSupport (hF₀c.iteratedFDeriv m)
  have hfi (i) : Integrable (f i) volume := by
    cases i with
    | inl u =>
      exact h.smooth.continuous.integrable_of_hasCompactSupport hF₀c
    | inr i =>
      have he := cone_integrable hD (a i) (h.profile i) 0 (by omega)
      have hi := (continuousMultilinearCurryFin0 ℝ (Point D)
          V).toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp he
      exact hi
  have hgi (i) : Integrable (g i) volume := by
    apply rev.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
    cases i with
    | inl u => exact hF₀Int _
    | inr i => exact cone_integrable hD (a i) (h.profile i) _ hjD
  have hF (x) : HasSum (f · x) (F x) := by
    have hleft : HasSum (fun u : Unit => f (.inl u) x) (F₀ x) := by simp [f]
    have hright : HasSum (fun i : ι => f (.inr i) x) (F x - F₀ x) := h.hasSum x
    have hall := HasSum.sum (f := fun i : Sum Unit ι => f i x) hleft hright
    rwa [add_comm (F₀ x), sub_add_cancel] at hall
  have hpair (i : Sum Unit ι) : WeakDeriv (k + 1) (f i) (g i) := by
    refine ⟨(hfi i).locallyIntegrable, (hgi i).locallyIntegrable, ?_⟩
    intro φ hφ hφc v
    change _ = (-1 : ℝ) ^ (k + 1) • ∫ x, φ x • iteratedFDeriv ℝ (k + 1) (f i) x (v ∘ Fin.rev)
    cases i with
    | inl u =>
      exact pairing_of_steps F₀ (k + 1) (fun m _ => hF₀Int m)
        (fun m _ => smooth_steps h.smooth m) φ hφ hφc v
    | inr i =>
      exact pairing_of_steps (f (.inr i)) (k + 1)
        (fun m hm => cone_integrable hD (a i) (h.profile i) m (hm.trans hjD))
        (fun m hm φ v hφ hφc =>
          (RegConeWeak.proof D m hD (by omega) V (a i) (b i) (B i) (h.profile i)).2 φ v hφ hφc)
        φ hφ hφc v
  let r : Sum Unit ι → ℝ := Sum.elim (fun _ => R) (fun _ => 1)
  have hr (i) : 0 < r i := by cases i <;> first | exact hR | exact one_pos
  let w : Sum Unit ι → ℝ := Sum.elim (fun _ => K * c (k + 1))
    (fun i => K * ∑ m ∈ Finset.range (k + 2), b i m)
  have hw (i) : 0 ≤ w i := by
    cases i with
    | inl u => exact mul_nonneg hK.le (hc _)
    | inr i => exact mul_nonneg hK.le (Finset.sum_nonneg fun m _ => hb i m)
  obtain ⟨hsb, hleb⟩ := sum_weights h.summable h.sum_le (k + 2)
  have hs₁ : Summable (fun i : ι => w (.inr i)) := hsb.mul_left K
  have hs₀ : Summable (fun i : Unit => w (.inl i)) := (hasSum_fintype _).summable
  have hsw : Summable w := (hs₀.hasSum.sum hs₁.hasSum).summable
  have hgb (i) : ∀ᵐ x ∂volume, ‖g i x‖ ≤ w i * nearKernel (center i) k (r i) x := by
    filter_upwards [Measure.ae_ne volume (center i)] with x hx
    change ‖rev _‖ ≤ _
    rw [rev.norm_map]
    cases i with
    | inl u =>
      have hsmooth := smooth_kernel_bound hR (hc (k + 1)) (h.bound (k + 1))
        (fun x hx => deriv_zero_outside F₀ 0 R
          (fun y hy => h.support y ((le_max_right 1 L).trans (by simpa only [sub_zero] using hy)))
          (k + 1) x (by simpa using hx)) k x hx
      exact hsmooth.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by dsimp [K]; linarith) (hc _)) (nearKernel_nonneg _ _ _ _))
    | inr i =>
      by_cases hxB : x ∈ closedBall (a i) 1
      · change _ ≤ (K * ∑ m ∈ Finset.range (k + 2), b i m) * nearKernel (a i) k 1 x
        rw [nearKernel, indicator_of_mem hxB]
        have hd := (hcd V (a i) (b i) (B i) (h.profile i)).2.1 x hx
        have he : (1 : ℤ) - ((k + 1 : ℕ) : ℤ) = -(k : ℤ) := by push_cast; ring
        rw [he, ← Real.rpow_intCast] at hd
        push_cast at hd
        exact hd.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith [Real.rpow_nonneg hR.le (k : ℝ)])
            (Finset.sum_nonneg fun m _ => hb i m)) (Real.rpow_nonneg (norm_nonneg _) _))
      · have hlt : 1 < ‖x - a i‖ := by simpa [mem_closedBall, dist_eq_norm] using hxB
        rw [show f (.inr i) = cone (a i) (B i) from rfl,
          deriv_zero_outside _ _ _ (cone_zero_outside _ (h.profile i)) _ _ hlt, norm_zero]
        exact mul_nonneg (hw _) (nearKernel_nonneg _ _ _ _)
  have hfinG := finite_kernel_series hD hkD center r hr hgi w hw hs₁ hgb (fun _ => rfl)
  have hfinF := finite_function_series hD hR (le_max_right _ _) h hfi
  let G : Point D → Point D [×(k + 1)]→L[ℝ] V := fun x => ∑' i, g i x
  refine ⟨G, weak_series hfi hgi hF hfinF hfinG hpair, ?_⟩
  have hkernel : ∀ᵐ x ∂volume, ‖G x‖ₑ ≤
      ∑' i, ENNReal.ofReal (w i * ‖x - center i‖ ^ (-(k : ℝ))) := by
    filter_upwards [ae_all_iff.2 hgb] with x hx
    change ‖∑' i, g i x‖ₑ ≤ _
    refine (enorm_tsum_le_tsum_enorm (f := fun i => g i x)).trans (ENNReal.tsum_le_tsum fun i => ?_)
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    refine (hx i).trans (mul_le_mul_of_nonneg_left ?_ (hw i))
    exact indicator_le_self' (fun y _ => Real.rpow_nonneg (norm_nonneg _) _) x
  have hW : ∑' i, w i ≤ 2 * K * ∑ m ∈ Finset.range (k + 2), c m := by
    rw [(HasSum.sum (f := w) hs₀.hasSum hs₁.hasSum).tsum_eq]
    simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, w, Sum.elim_inl, Sum.elim_inr,
      tsum_mul_left]
    have hcl := Finset.single_le_sum (s := Finset.range (k + 2)) (fun m _ => hc m)
      (Finset.mem_range.mpr (Nat.lt_succ_self (k + 1)))
    linarith [mul_le_mul_of_nonneg_left hcl hK.le, mul_le_mul_of_nonneg_left hleb hK.le]
  intro t ht
  refine (distribution_of_kernel_sum hk hkD center w hw hsw G hkernel t ht).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [Nat.cast_succ, add_sub_cancel_right]
  have hws : 0 ≤ ∑' i, w i := tsum_nonneg hw
  change (2 * (1 + A) * (∑' i, w i) / t) ^ ((D : ℝ) / k) ≤ _
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  apply (div_le_div_iff_of_pos_right ht).2
  calc
    _ ≤ 2 * (1 + A) * (2 * K * ∑ m ∈ Finset.range (k + 2), c m) :=
      mul_le_mul_of_nonneg_left hW (by positivity)
    _ = _ := by ring

end BoundaryLayers
