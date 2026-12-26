/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Expansion
public import BoundaryLayers.Proofs.Bdry.ExtensionOfTheHomogenizedGradientAndMollification.MollifyL2
import all BoundaryLayers.Proofs.Found.FlatWeakTestApproximation.Mollify
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Smooth compact approximation of a whole-space weak gradient.
The normalized bump and translation argument are those of SLN L2100–2109
and L2146–2179. After convolution, cut off the smooth field in both norms. -/

open MeasureTheory Set Function Metric ContinuousLinearMap
open scoped ContDiff Convolution ENNReal

noncomputable section

namespace BoundaryLayers

namespace BdrySmoothing

variable {d m : ℕ}

@[expose] public def rowMap (i : Fin d) : Vec (Fin d × Fin m) →L[ℝ] Value m :=
  (EuclideanSpace.equiv (ι := Fin m) (𝕜 := ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun α => EuclideanSpace.proj (𝕜 := ℝ) (i, α))

@[expose] public def gradPack : (Point d →L[ℝ] Value m) →L[ℝ] Vec (Fin d × Fin m) :=
  (EuclideanSpace.equiv (ι := Fin d × Fin m) (𝕜 := ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun (i, α) => (EuclideanSpace.proj (𝕜 := ℝ) α).comp
      (ContinuousLinearMap.apply ℝ (Value m) (basis i)))

public theorem convolve_weak_gradient {u : Field d m} {W : FluxField d m}
    (h : HasWeakGradientOn univ u W) (b : ContDiffBump (0 : Point d)) :
    gradVec (convolve b u) = convolve b W := by
  exact FlatWeakTestApproximation.grad_mollify h b

public theorem normLp_le_of_eLpNorm_le {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] {μ : Measure X} {f : X → F} {r : ℝ}
    (hr : 0 ≤ r) (h : eLpNorm f 2 μ ≤ ENNReal.ofReal r) : normLp 2 μ f ≤ r := by
  rw [normLp, show exponent 2 = 2 by norm_num [exponent], ← toReal_eLpNorm,
    ← ENNReal.toReal_ofReal hr]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h

private theorem compact_grad {u : Field d m} (hu : HasCompactSupport u) :
    HasCompactSupport (gradVec u) := by
  apply hu.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  have hd := image_eq_zero_of_notMem_tsupport (f := fderiv ℝ u)
    (fun h => hn (tsupport_fderiv_subset ℝ h))
  apply hx
  change gradPack (fderiv ℝ u x) = 0
  rw [hd, map_zero]

private theorem continuous_grad {u : Field d m} (hu : ContDiff ℝ ∞ u) :
    Continuous (gradVec u) :=
  gradPack.continuous.comp (hu.continuous_fderiv (by simp))

private theorem compact_tail {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Point d → F} (hu : MemLp u 2 volume) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, ∀ r ≥ R,
      eLpNorm ((ball (0 : Point d) r)ᶜ.indicator u) 2 volume ≤ ENNReal.ofReal η := by
  obtain ⟨g, hgc, hg, _, _⟩ := hu.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ENNReal.ofReal_ne_zero_iff.mpr hη)
  obtain ⟨R, hR⟩ := hgc.isBounded.subset_ball (0 : Point d)
  refine ⟨R, fun r hr => ?_⟩
  have hEq : (ball (0 : Point d) r)ᶜ.indicator u =
      (ball (0 : Point d) r)ᶜ.indicator (u - g) := by
    funext x
    by_cases hx : x ∈ (ball (0 : Point d) r)ᶜ
    · have hzero : g x = 0 := by
        by_contra hgx
        exact hx (ball_subset_ball hr (hR (subset_tsupport _ hgx)))
      simp [indicator_of_mem hx, hzero]
    · simp [indicator_of_notMem hx]
  rw [hEq, eLpNorm_indicator_eq_eLpNorm_restrict isOpen_ball.measurableSet.compl]
  exact (eLpNorm_mono_measure _ (Measure.restrict_le_self)).trans hg

private theorem smooth_cutoff :
    ∃ M ≥ (0 : ℝ), ∀ R ≥ (1 : ℝ), ∃ γ : Point d → ℝ,
      ContDiff ℝ ∞ γ ∧ HasCompactSupport γ ∧ (∀ x, 0 ≤ γ x ∧ γ x ≤ 1) ∧
      (∀ x ∈ ball (0 : Point d) R, γ x = 1) ∧
      (∀ x ∈ ball (0 : Point d) R, fderiv ℝ γ x = 0) ∧ (∀ x, ‖fderiv ℝ γ x‖ ≤ M) := by
  let b : ContDiffBump (0 : Point d) := ⟨1, 2, one_pos, by norm_num⟩
  have hbs : ContDiff ℝ ∞ b := b.contDiff
  obtain ⟨M₀, hM₀⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hbs.continuous_fderiv (by simp))
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  refine ⟨M, hM, fun R hR => ?_⟩
  have hRp : 0 < R := zero_lt_one.trans_le hR
  let γ : Point d → ℝ := fun x => b (R⁻¹ • x)
  have hγ : ContDiff ℝ ∞ γ := b.contDiff.comp (contDiff_id.const_smul _)
  have hγc : HasCompactSupport γ := by
    apply (isCompact_closedBall (0 : Point d) (R * 2)).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    have hi : R⁻¹ • x ∈ support b := hx
    rw [b.support_eq, mem_ball_zero_iff, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hRp.le), inv_mul_lt_iff₀ hRp] at hi
    exact mem_closedBall_zero_iff.mpr hi.le
  have hγ_lt (x : Point d) (hx : x ∈ ball (0 : Point d) R) : γ x = 1 := by
    apply b.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRp.le)]
    exact (inv_mul_le_iff₀ hRp).mpr (by simpa [b] using (mem_ball_zero_iff.mp hx).le)
  have hdγ_zero (x : Point d) (hx : x ∈ ball (0 : Point d) R) : fderiv ℝ γ x = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq (show γ =ᶠ[nhds x] (fun _ => 1) from
      (Filter.Eventually.mono (isOpen_ball.mem_nhds hx) hγ_lt)), fderiv_const_apply]
  have hγd (x : Point d) : ‖fderiv ℝ γ x‖ ≤ M := by
    change ‖fderiv ℝ (fun x => b (R⁻¹ • x)) x‖ ≤ M
    rw [fderiv_comp_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRp.le)]
    exact (mul_le_mul (inv_le_one_of_one_le₀ hR) ((hM₀ _).trans (le_max_left _ _))
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact ⟨γ, hγ, hγc, fun x => ⟨b.nonneg' _, b.le_one⟩, hγ_lt, hdγ_zero, hγd⟩

private theorem cutoff_pointwise {u : Field d m} {γ : Point d → ℝ} {R M : ℝ}
    (hs : ContDiff ℝ ∞ u) (hγ : ContDiff ℝ ∞ γ)
    (hγr : ∀ x, 0 ≤ γ x ∧ γ x ≤ 1) (hγ_lt : ∀ x ∈ ball (0 : Point d) R, γ x = 1)
    (hdγ_zero : ∀ x ∈ ball (0 : Point d) R, fderiv ℝ γ x = 0)
    (hγd : ∀ x, ‖fderiv ℝ γ x‖ ≤ M) :
    let S := (ball (0 : Point d) R)ᶜ
    let v : Field d m := fun x => γ x • u x
    (∀ x, ‖(v - u) x‖ ≤ ‖S.indicator u x‖) ∧
      (∀ x, ‖(gradVec v - gradVec u) x‖ ≤ ‖S.indicator (gradVec u) x‖ +
        (‖gradPack (d := d) (m := m)‖ * M) * ‖S.indicator u x‖) := by
  intro S v
  let C := ‖gradPack (d := d) (m := m)‖ * M
  have hval (x : Point d) : ‖(v - u) x‖ ≤ ‖S.indicator u x‖ := by
    by_cases hx : x ∈ ball (0 : Point d) R
    · simp [v, S, hx, hγ_lt x hx]
    · rw [indicator_of_mem (show x ∈ S from hx)]
      change ‖γ x • u x - u x‖ ≤ _
      rw [show γ x • u x - u x = (γ x - 1) • u x by rw [sub_smul, one_smul], norm_smul]
      have h1 : ‖γ x - 1‖ ≤ 1 := by
        exact abs_le.mpr ⟨by linarith [(hγr x).1], by linarith [(hγr x).2]⟩
      exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (one_mul _)
  have hp (x : Point d) : gradVec v x - gradVec u x =
      (γ x - 1) • gradVec u x + gradPack ((fderiv ℝ γ x).smulRight (u x)) := by
    change gradPack (fderiv ℝ v x) - gradPack (fderiv ℝ u x) = _
    rw [show fderiv ℝ v x = γ x • fderiv ℝ u x + (fderiv ℝ γ x).smulRight (u x) from
      fderiv_fun_smul (hγ.differentiable (by simp) x) (hs.differentiable (by simp) x),
      map_add, map_smul, sub_smul, one_smul]
    change _ = γ x • gradPack (fderiv ℝ u x) - _ + _
    abel
  have hgrad (x : Point d) : ‖(gradVec v - gradVec u) x‖ ≤
      ‖S.indicator (gradVec u) x‖ + C * ‖S.indicator u x‖ := by
    change ‖gradVec v x - gradVec u x‖ ≤ _
    rw [hp]
    by_cases hx : x ∈ ball (0 : Point d) R
    · simp [S, hx, hγ_lt x hx, hdγ_zero x hx]
    · rw [indicator_of_mem (show x ∈ S from hx), indicator_of_mem (show x ∈ S from hx)]
      apply (norm_add_le _ _).trans
      apply add_le_add
      · rw [norm_smul]
        have h1 : ‖γ x - 1‖ ≤ 1 := by
          exact abs_le.mpr ⟨by linarith [(hγr x).1], by linarith [(hγr x).2]⟩
        exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (one_mul _)
      · calc
          _ ≤ ‖(gradPack (d := d) (m := m))‖ * ‖(fderiv ℝ γ x).smulRight (u x)‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ C * ‖u x‖ := by
            change _ ≤ (‖gradPack (d := d) (m := m)‖ * M) * ‖u x‖
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              ((ContinuousLinearMap.norm_smulRight_apply _ _).le.trans
                (mul_le_mul_of_nonneg_right (hγd x) (norm_nonneg _)))
                (norm_nonneg (gradPack (d := d) (m := m)))
  exact ⟨hval, hgrad⟩

private theorem tail_norm_bound {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    {u : Point d → F} {w : Point d → G} {C t : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hu : AEStronglyMeasurable u volume) (hw : AEStronglyMeasurable w volume)
    (huB : eLpNorm u 2 volume ≤ ENNReal.ofReal t)
    (hwB : eLpNorm w 2 volume ≤ ENNReal.ofReal t) :
    eLpNorm (fun x => ‖w x‖ + C * ‖u x‖) 2 volume ≤ ENNReal.ofReal ((1 + C) * t) := by
  let U : Point d → ℝ := fun x => ‖u x‖
  let W : Point d → ℝ := fun x => ‖w x‖
  change eLpNorm (W + C • U) 2 volume ≤ _
  calc
    _ ≤ eLpNorm W 2 volume + eLpNorm (C • U) 2 volume := eLpNorm_add_le (by norm_num)
    _ = eLpNorm w 2 volume + ENNReal.ofReal C * eLpNorm u 2 volume := by
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hC]
      change eLpNorm (fun x => ‖w x‖) 2 volume + ENNReal.ofReal C *
        eLpNorm (fun x => ‖u x‖) 2 volume = _
      rw [eLpNorm_norm _ hw, eLpNorm_norm _ hu]
    _ ≤ ENNReal.ofReal t + ENNReal.ofReal C * ENNReal.ofReal t :=
      add_le_add hwB (by gcongr)
    _ = _ := by
      rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add ht (mul_nonneg hC ht)]
      congr 1
      ring

private theorem cutoff_bounds {u : Field d m} {γ : Point d → ℝ} {R M t : ℝ}
    (hs : ContDiff ℝ ∞ u) (hu : MemLp u 2 volume) (hg : MemLp (gradVec u) 2 volume)
    (hγ : ContDiff ℝ ∞ γ) (hγc : HasCompactSupport γ)
    (hγr : ∀ x, 0 ≤ γ x ∧ γ x ≤ 1) (hγ_lt : ∀ x ∈ ball (0 : Point d) R, γ x = 1)
    (hdγ_zero : ∀ x ∈ ball (0 : Point d) R, fderiv ℝ γ x = 0)
    (hγd : ∀ x, ‖fderiv ℝ γ x‖ ≤ M) (hM : 0 ≤ M) (ht : 0 ≤ t)
    (hSu : eLpNorm ((ball (0 : Point d) R)ᶜ.indicator u) 2 volume ≤ ENNReal.ofReal t)
    (hSg : eLpNorm ((ball (0 : Point d) R)ᶜ.indicator (gradVec u)) 2 volume ≤ ENNReal.ofReal t) :
    ∃ v : Field d m, EnergyTest .conormal univ v ∧ MemLp v 2 volume ∧ MemLp (gradVec v) 2 volume ∧
      normLp 2 volume (v - u) + normLp 2 volume (gradVec v - gradVec u) ≤
        t + (1 + ‖gradPack (d := d) (m := m)‖ * M) * t := by
  let S := (ball (0 : Point d) R)ᶜ
  let C := ‖gradPack (d := d) (m := m)‖ * M
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg (gradPack (d := d) (m := m))) hM
  let v : Field d m := fun x => γ x • u x
  have hv := hγ.smul hs
  have hvc : HasCompactSupport v := by
    apply hγc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hγx
    have hz : γ x = 0 := image_eq_zero_of_notMem_tsupport hγx
    exact hx (by simp [v, hz])
  have hvm : MemLp v 2 volume := hv.continuous.memLp_of_hasCompactSupport hvc
  have hvg : MemLp (gradVec v) 2 volume :=
    (continuous_grad hv).memLp_of_hasCompactSupport (compact_grad hvc)
  have hsmeas : MeasurableSet S := isOpen_ball.measurableSet.compl
  obtain ⟨hval, hgrad⟩ := cutoff_pointwise hs hγ hγr hγ_lt hdγ_zero hγd
  have hvbound : eLpNorm (v - u) 2 volume ≤ ENNReal.ofReal t := (eLpNorm_mono (hvm.sub hu).aestronglyMeasurable hval).trans hSu
  have hdom := tail_norm_bound hC ht
    ((hu.indicator hsmeas).aestronglyMeasurable) ((hg.indicator hsmeas).aestronglyMeasurable)
    hSu hSg
  have hgBound : eLpNorm (gradVec v - gradVec u) 2 volume ≤ ENNReal.ofReal ((1 + C) * t) :=
    (eLpNorm_mono_ae_real (g := fun x => ‖S.indicator (gradVec u) x‖ + C * ‖S.indicator u x‖)
      (hvg.sub hg).aestronglyMeasurable (ae_of_all _ hgrad)).trans hdom
  refine ⟨v, ⟨hv, hvc, fun _ => subset_univ _⟩, hvm, hvg, ?_⟩
  exact add_le_add (normLp_le_of_eLpNorm_le ht hvbound)
    (normLp_le_of_eLpNorm_le (mul_nonneg (add_nonneg zero_le_one hC) ht) hgBound)

private theorem cutoff_approx {u : Field d m} (hs : ContDiff ℝ ∞ u) (hu : MemLp u 2 volume)
    (hg : MemLp (gradVec u) 2 volume) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : Field d m, EnergyTest .conormal univ v ∧ MemLp v 2 volume ∧
      MemLp (gradVec v) 2 volume ∧
      normLp 2 volume (v - u) + normLp 2 volume (gradVec v - gradVec u) < δ := by
  obtain ⟨M, hM, hcutoff⟩ := smooth_cutoff (d := d)
  let C := ‖(gradPack (d := d) (m := m))‖ * M
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have h2C : 0 < 2 + C := by positivity
  let t := δ / (2 * (2 + C))
  have ht : 0 < t := div_pos hδ (mul_pos (by norm_num) h2C)
  obtain ⟨Ru, hRu⟩ := compact_tail hu ht
  obtain ⟨Rg, hRg⟩ := compact_tail hg ht
  let R := max 1 (max Ru Rg)
  have hR : 1 ≤ R := le_max_left _ _
  let S := (ball (0 : Point d) R)ᶜ
  have hSu : eLpNorm (S.indicator u) 2 volume ≤ ENNReal.ofReal t :=
    hRu R ((le_max_left _ _).trans (le_max_right _ _))
  have hSg : eLpNorm (S.indicator (gradVec u)) 2 volume ≤ ENNReal.ofReal t :=
    hRg R ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨γ, hγ, hγc, hγr, hγ_lt, hdγ_zero, hγd⟩ := hcutoff R hR
  obtain ⟨v, hv, hvm, hvg, hbound⟩ := cutoff_bounds hs hu hg hγ hγc hγr hγ_lt hdγ_zero hγd
    hM ht.le hSu hSg
  refine ⟨v, hv, hvm, hvg, hbound.trans_lt ?_⟩
  change t + (1 + C) * t < δ
  have htEq : t + (1 + C) * t = δ / 2 := by
    calc
      _ = (2 + C) * t := by ring
      _ = δ / 2 := by
        change (2 + C) * (δ / (2 * (2 + C))) = _
        rw [← mul_div_assoc, mul_comm 2, mul_div_mul_left _ _ h2C.ne']
  rw [htEq]
  linarith

end BdrySmoothing

open BdrySmoothing

/-- Joint (L^2) approximation of a field and its supplied whole-space weak gradient. -/
public theorem BdryWholeH1Approx.proof : BdryWholeH1Approx.Stmt := by
  intro d m V W h δ hδ
  have hV : MemLp V 2 volume := by simpa only [Measure.restrict_univ] using h.1
  have hW : MemLp W 2 volume := by simpa only [Measure.restrict_univ] using h.2.1
  let e := δ / 4
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨rV, hrV, hsmallV⟩ := translation_small hV he
  obtain ⟨rW, hrW, hsmallW⟩ := translation_small hW he
  let a := min rV rW
  have ha : 0 < a := lt_min hrV hrW
  let b := bump d a ha
  let U := convolve b V
  have hgrad : gradVec U = convolve b W := convolve_weak_gradient h b
  have hVerr := convolve_error_bound b hV ENNReal.ofReal_ne_top
    (fun y hy => hsmallV y (ball_subset_ball (min_le_left _ _) hy))
  have hWerr := convolve_error_bound b hW ENNReal.ofReal_ne_top
    (fun y hy => hsmallW y (ball_subset_ball (min_le_right _ _) hy))
  have hU := (convolve_bound b hV).1
  have hUW : MemLp (gradVec U) 2 volume := hgrad ▸ (convolve_bound b hW).1
  obtain ⟨v, hv, hvm, hvg, herr⟩ := cutoff_approx (convolve_smooth b hV) hU hUW
    (show 0 < δ / 2 by positivity)
  refine ⟨v, hv, hvm, hvg, ?_⟩
  have hfirst := lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (f := v) (g := U) (h := V) hvm hU
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hsecond := lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (f := gradVec v) (g := gradVec U)
    (h := W) hvg hUW
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have h₁ := normLp_le_of_eLpNorm_le he.le hVerr
  have h₂ : normLp 2 volume (gradVec U - W) ≤ e := hgrad ▸ normLp_le_of_eLpNorm_le he.le hWerr
  simp only [normLp, exponent, ENNReal.ofReal_ofNat] at herr h₁ h₂ ⊢
  dsimp [e] at h₁ h₂
  linarith

end BoundaryLayers
