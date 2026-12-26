/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module
public import BoundaryLayers.Statements.Phase.Depth
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

open MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap ContDiff RealInnerProductSpace
noncomputable section
namespace BoundaryLayers

/-- NOTE §5. Classical Fourier integral and Hilbert-valued Plancherel.
 -/
public theorem PhaseFourierL1L2.proof : PhaseFourierL1L2.Stmt := by
  intro H _ _ _ u h₁ h₂
  let U : Lp H 2 volume := h₂.toLp u
  let V : Lp H 2 volume := 𝓕 U
  have hU : (U : ℝ → H) =ᵐ[volume] u := h₂.coeFn_toLp
  have hcont : Continuous (𝓕 u) := by
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ h₁
  have hloc : LocallyIntegrable (𝓕 u) volume := hcont.locallyIntegrable
  have hVloc : LocallyIntegrable (V : ℝ → H) volume :=
    (Lp.memLp V).locallyIntegrable (by norm_num)
  have heq : (𝓕 u) =ᵐ[volume] (V : ℝ → H) := by
    apply ae_eq_of_integral_contDiff_smul_eq hloc hVloc
    intro g hg hs
    let ψ : 𝓢(ℝ, ℂ) := (hs.comp_left (by simp : Complex.ofRealCLM 0 = 0)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hg)
    have hdist := Lp.fourier_toTemperedDistribution_eq U
    have hψ := congrArg (fun (T : 𝓢'(ℝ, H)) => T ψ) hdist
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at hψ
    have hUV : (∫ t, (𝓕 ψ) t • U t) = ∫ t, (𝓕 ψ) t • u t := by
      apply integral_congr_ae
      filter_upwards [hU] with t ht
      rw [ht]
    have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) (μ := volume) (ν := volume) Real.continuous_fourierChar continuous_inner ψ.integrable h₁
    -- Real-valued g becomes the complex Schwartz test ψ.
    have hψg : ∀ t : ℝ, ψ t = (g t : ℂ) := fun _ => rfl
    have htest : (∫ t, ψ t • (𝓕 u) t) = ∫ t, (𝓕 ψ) t • u t := by
      simpa only [flip_innerₗ, SchwartzMap.fourier_coe, Real.fourier_eq,
        VectorFourier.fourierIntegral, innerₗ_apply_apply] using hflip.symm
    have hsmul (r : ℝ) (v : H) : (r : ℂ) • v = r • v :=
      (RCLike.real_smul_eq_coe_smul (K := ℂ) r v).symm
    simpa only [hψg, hsmul] using htest.trans (hUV.symm.trans hψ)
  have hmem := (memLp_congr_ae heq).2 (Lp.memLp V)
  refine ⟨hmem, ?_⟩
  change (eLpNorm (𝓕 u) (exponent 2) volume).toReal =
    (eLpNorm u (exponent 2) volume).toReal
  have hexp : exponent 2 = 2 := by norm_num [exponent]
  rw [hexp, eLpNorm_congr_ae heq, ← Lp.norm_def, show V = 𝓕 U from rfl,
    Lp.norm_fourier_eq, Lp.norm_toLp]


end BoundaryLayers
