/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Bdry.ExtensionOfTheHomogenizedGradientAndMollification.BdryWholeH1Approx
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The segment estimate for weak gradients, SLN L2162–2172. -/

open MeasureTheory Set Function ContinuousLinearMap
open scoped ContDiff ENNReal

noncomputable section

namespace BoundaryLayers.BdrySmoothing

variable {d m : ℕ}

public def gradUnpack : Vec (Fin d × Fin m) →L[ℝ] Point d →L[ℝ] Value m :=
  ∑ i, (smulRightL ℝ (Point d) (Value m) (EuclideanSpace.proj i)).comp (rowMap i)

public theorem unpack_gradient (u : Field d m) (x : Point d) :
    gradUnpack (gradVec u x) = fderiv ℝ u x := by
  ext y : 1
  have hsum : ∑ i : Fin d, y i • basis i = y := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr y
  have hr (i : Fin d) : rowMap i (gradVec u x) = fderiv ℝ u x (basis i) := by
    ext α
    rfl
  calc
    _ = ∑ i : Fin d, y i • fderiv ℝ u x (basis i) := by
      simp only [gradUnpack, _root_.sum_apply, ContinuousLinearMap.comp_apply,
        hr, smulRightL_apply_apply]
      rfl
    _ = fderiv ℝ u x (∑ i : Fin d, y i • basis i) := by rw [map_sum]; simp only [map_smul]
    _ = _ := by rw [hsum]

public theorem lpBound_of_norm_le {X F G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedAddCommGroup G] {μ : Measure X} {f : X → F} {g : X → G}
    (hf : AEStronglyMeasurable f μ) (hg : MemLp g 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * ‖g x‖) :
    LpBound 2 μ f (C * normLp 2 μ g) := by
  have hn := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf h 2
  have hfin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C)) hg.eLpNorm_lt_top.ne
  have hm : MemLp f 2 μ := hn.trans_lt hfin.lt_top
  have hle := ENNReal.toReal_mono hfin hn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hle
  exact ⟨by simpa [exponent] using hm, by simpa [normLp, exponent, toReal_eLpNorm] using hle⟩

public theorem lpBound_comp {X F G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure X} (L : F →L[ℝ] G) {f : X → F} {B : ℝ} (hf : LpBound 2 μ f B) :
    LpBound 2 μ (L ∘ f) (‖L‖ * B) := by
  have hm : MemLp f 2 μ := by simpa [exponent] using hf.1
  have h := lpBound_of_norm_le (L.continuous.comp_aestronglyMeasurable hm.aestronglyMeasurable)
    hm (norm_nonneg L) (ae_of_all _ fun x => L.le_opNorm (f x))
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left hf.2 (norm_nonneg L))⟩

private theorem segment_lp {v : Field d m} (hv : ContDiff ℝ ∞ v)
    (hm : MemLp (fderiv ℝ v) 2 volume) (y : Point d) :
    normLp 2 volume (fun x => v (x - y) - v x) ≤
      ‖y‖ * normLp 2 volume (fderiv ℝ v) := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  have : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  let g : Point d × ℝ → Value m := fun p => fderiv ℝ v (p.1 - p.2 • y) (-y)
  have hgc : Continuous g := by
    dsimp [g]
    exact ((hv.continuous_fderiv (by simp)).comp
      (continuous_fst.sub (continuous_snd.smul continuous_const))).clm_apply continuous_const
  have he : (fun x => v (x - y) - v x) = fun x => ∫ t, g (x, t) ∂ν := by
    funext x
    have hd (t : ℝ) : HasDerivAt (fun t : ℝ => v (x - t • y)) (g (x, t)) t := by
      have hl : HasDerivAt (fun t : ℝ => x - t • y) (-y) t := by
        simpa only [Pi.sub_def, id_eq, one_smul, zero_sub] using
          (hasDerivAt_const t x).sub ((hasDerivAt_id t).smul_const y)
      exact ((hv.differentiable (by simp) (x - t • y)).hasFDerivAt.comp_hasDerivAt t hl)
    have hcont : Continuous (fun t => g (x, t)) := hgc.comp (continuous_const.prodMk continuous_id)
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => v (x - t • y))
      (fun t _ => hd t) (hcont.intervalIntegrable 0 1)
    simpa [ν, intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hi.symm
  have hsect (t : ℝ) :
      eLpNorm (fun x => g (x, t)) 2 volume ≤
        ENNReal.ofReal ‖y‖ * eLpNorm (fderiv ℝ v) 2 volume := by
    rw [← eLpNorm_translate (fderiv ℝ v) hm (t • y)]
    have ht : Continuous (fun x => g (x, t)) := hgc.comp (continuous_id.prodMk continuous_const)
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul ht.aestronglyMeasurable _ 2
    exact ae_of_all _ fun x => by
      simpa [g, norm_neg, mul_comm] using (fderiv ℝ v (x - t • y)).le_opNorm (-y)
  have hfin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := ‖y‖)) hm.eLpNorm_lt_top.ne
  have hb := (average_L2 (μ := volume) (ν := ν) (g := g) hgc.aestronglyMeasurable hfin (ae_of_all _ hsect)).2
  rw [← he] at hb
  have hn := ENNReal.toReal_mono hfin hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)] at hn
  simpa [normLp, exponent, toReal_eLpNorm] using hn

private theorem smooth_translate_bound {v : Field d m} (hv : ContDiff ℝ ∞ v)
    (hm : MemLp (gradVec v) 2 volume) (y : Point d) :
    normLp 2 volume (fun x => v (x - y) - v x) ≤
      (‖y‖ * ‖gradUnpack (d := d) (m := m)‖) * normLp 2 volume (gradVec v) := by
  have he : fderiv ℝ v = gradUnpack ∘ gradVec v :=
    funext fun x => (unpack_gradient v x).symm
  have hb : LpBound 2 volume (gradVec v) (normLp 2 volume (gradVec v)) :=
    ⟨by simpa [exponent] using hm, le_rfl⟩
  have hi := lpBound_comp gradUnpack hb
  rw [← he] at hi
  have hM : MemLp (fderiv ℝ v) 2 volume := by simpa [exponent] using hi.1
  exact (segment_lp hv hM y).trans
    ((mul_le_mul_of_nonneg_left hi.2 (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)

private theorem weak_translate_bound {v : Field d m} {W : FluxField d m}
    (hv : HasWeakGradientOn univ v W) (y : Point d) :
    normLp 2 volume (fun x => v (x - y) - v x) ≤
      (‖y‖ * ‖gradUnpack (d := d) (m := m)‖) * normLp 2 volume W := by
  let C := ‖y‖ * ‖gradUnpack (d := d) (m := m)‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hvL : MemLp v 2 volume := by simpa only [Measure.restrict_univ] using hv.1
  have hWL : MemLp W 2 volume := by simpa only [Measure.restrict_univ] using hv.2.1
  have h2 : (1 : ℝ≥0∞) ≤ exponent 2 := by norm_num [exponent]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let t := δ / (2 + C)
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨φ, hφ, hφL, hφG, herr⟩ := BdryWholeH1Approx.proof v W hv t ht
  let T := fun x : Point d => x - y
  have hT := measurePreserving_sub_right (volume : Measure (Point d)) y
  have hφT : MemLp (φ ∘ T) 2 volume := hφL.comp_measurePreserving hT
  have hvT : MemLp (v ∘ T) 2 volume := hvL.comp_measurePreserving hT
  have htrans : normLp 2 volume (v ∘ T - φ ∘ T) = normLp 2 volume (φ - v) := by
    unfold normLp
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, show exponent 2 = 2 by norm_num [exponent],
      show v ∘ T - φ ∘ T = (fun x => (v - φ) (x - y)) from rfl,
      eLpNorm_translate (v - φ) (hvL.sub hφL) y, ← neg_sub, eLpNorm_neg]
  have hvg : normLp 2 volume (gradVec φ) ≤
      normLp 2 volume W + normLp 2 volume (gradVec φ - W) :=
    lpNorm_le_lpNorm_add_lpNorm_sub'
      (by simpa [exponent] using hWL) h2
  have hvn : normLp 2 volume (φ - v) < t :=
    lt_of_le_of_lt (le_add_of_nonneg_right lpNorm_nonneg) herr
  have hgn : normLp 2 volume (gradVec φ - W) < t :=
    lt_of_le_of_lt (le_add_of_nonneg_left lpNorm_nonneg) herr
  have hres : normLp 2 volume (v ∘ T - v) ≤
      normLp 2 volume (v ∘ T - φ ∘ T) +
      normLp 2 volume (φ ∘ T - φ) + normLp 2 volume (φ - v) := by
    have hm (g h : Field d m) (hg : MemLp g 2 volume) :
        normLp 2 volume (g + h) ≤ normLp 2 volume g + normLp 2 volume h :=
      lpNorm_add_le (by simpa [exponent] using hg) h2
    have he : v ∘ T - v = (v ∘ T - φ ∘ T) + (φ ∘ T - φ) + (φ - v) := by abel
    rw [he]
    exact (hm _ _ ((hvT.sub hφT).add (hφT.sub hφL))).trans
      (add_le_add (hm _ _ (hvT.sub hφT)) le_rfl)
  change normLp 2 volume (v ∘ T - v) ≤ C * normLp 2 volume W + δ
  rw [htrans] at hres
  have hb := (smooth_translate_bound hφ.1 hφG y).trans (mul_le_mul_of_nonneg_left hvg hC)
  change normLp 2 volume (φ ∘ T - φ) ≤
    C * (normLp 2 volume W + normLp 2 volume (gradVec φ - W)) at hb
  have he : (2 + C) * t = δ := by
    dsimp [t]
    field_simp
  nlinarith only [hres, hb, hvn, hgn, he, mul_le_mul_of_nonneg_left hgn.le hC]

public theorem convolve_weak_error {a : ℝ} (ha : 0 < a)
    {v : Field d m} {W : FluxField d m} (hv : HasWeakGradientOn univ v W) :
    LpBound 2 volume (convolve (bump d a ha) v - v)
      (a * ‖gradUnpack (d := d) (m := m)‖ * normLp 2 volume W) := by
  have hvL : MemLp v 2 volume := by simpa only [Measure.restrict_univ] using hv.1
  let B := a * ‖gradUnpack (d := d) (m := m)‖ * normLp 2 volume W
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg ha.le (norm_nonneg (gradUnpack (d := d) (m := m)))) lpNorm_nonneg
  have he := convolve_error_bound (bump d a ha) hvL (B := ENNReal.ofReal B) ENNReal.ofReal_ne_top
    (fun y hy => by
      have hm : MemLp (fun x => v (x - y) - v x) 2 volume :=
        (hvL.comp_measurePreserving (measurePreserving_sub_right volume y)).sub hvL
      rw [← ofReal_lpNorm hm]
      apply ENNReal.ofReal_le_ofReal
      have hy' := (mem_ball_zero_iff.mp hy).le
      have h := (weak_translate_bound hv y).trans (show _ ≤ B from
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hy'
          (norm_nonneg (gradUnpack (d := d) (m := m)))) lpNorm_nonneg)
      simpa only [normLp, exponent, ENNReal.ofReal_ofNat] using h)
  exact ⟨by simpa [exponent] using (convolve_bound (bump d a ha) hvL).1.sub hvL,
    normLp_le_of_eLpNorm_le hB he⟩

end BoundaryLayers.BdrySmoothing
