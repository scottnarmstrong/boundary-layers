/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.FastColumns.ScaledIntegral
import all BoundaryLayers.Proofs.Regularity.Layer.Family
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Dividing the slow flux by the signed radial coordinate. -/

noncomputable section

open ContinuousLinearMap Set MeasureTheory
open scoped ContDiff

namespace BoundaryLayers.FastColumns

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

@[expose] public def radialExponent (e : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (j + 2), e i

private def stretch (a : ℝ) : (ℝ × E) →L[ℝ] ℝ × E :=
  (a • fst ℝ ℝ E).prod (snd ℝ ℝ E)

public theorem radial_division {r K : ℝ} {Θ : Set E} {e : ℕ → ℕ}
    (_hr : 0 < r) (hK : 2 ≤ K) (hΘ : IsOpen Θ)
    (H : ℝ × E → V) (hH : PowerBound (Ioo (-r) r ×ˢ Θ) K e H)
    (hz : ∀ θ ∈ Θ, H (0, θ) = 0) :
    ∃ Q : ℝ × E → V,
      PowerBound (Ioo (-r) r ×ˢ Θ) K (radialExponent e) Q ∧
      (∀ x ∈ Ioo (-r) r ×ˢ Θ, x.1 • Q x = H x) ∧
      ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] (P : V →L[ℝ] W),
        (∀ x ∈ Ioo (-r) r ×ˢ Θ, P (H x) = 0) → ∀ x ∈ Ioo (-r) r ×ˢ Θ, P (Q x) = 0 := by
  let S := Ioo (-r) r ×ˢ Θ
  have hS : IsOpen S := isOpen_Ioo.prod hΘ
  have hK₁ : 1 ≤ K := by linarith
  have hK₀ : 0 ≤ K := by linarith
  let u : ℝ × E := (1, 0)
  let A := ContinuousLinearMap.apply ℝ V u
  let f := fun x => fderiv ℝ H x u
  have hA : ‖A‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro l
    change ‖l u‖ ≤ _
    simpa [u, Prod.norm_def] using l.le_opNorm u
  have hf : PowerBound S K (radialExponent e) f := by
    apply RegLayer.pb_of_bd
    intro j
    exact RegLayer.bd_clm A hA hS ((RegLayer.pb_bd hH hK₁ (j + 1)).fderiv hS)
  have hstretch : Continuous (stretch (E := E)) := by
    have he : stretch (E := E) = fun a : ℝ =>
        a • (fst ℝ ℝ E).prod (0 : (ℝ × E) →L[ℝ] E) +
          (0 : (ℝ × E) →L[ℝ] ℝ).prod (snd ℝ ℝ E) := by
      funext a
      ext z <;> simp [stretch]
    rw [he]
    fun_prop
  have hn (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) : ‖stretch (E := E) a‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro x
    change max ‖a * x.1‖ ‖x.2‖ ≤ _
    rw [one_mul, max_le_iff, norm_mul, Real.norm_eq_abs, abs_of_nonneg ha.1]
    exact ⟨(mul_le_of_le_one_left (norm_nonneg _) ha.2).trans (_root_.norm_fst_le x), _root_.norm_snd_le x⟩
  have hm (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) : MapsTo (stretch (E := E) a) S S := by
    intro x hx
    refine ⟨?_, hx.2⟩
    change a * x.1 ∈ Ioo (-r) r
    have h : |a * x.1| ≤ |x.1| := by
      rw [abs_mul, abs_of_nonneg ha.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ha.2
    exact abs_lt.mp (h.trans_lt (abs_lt.mpr hx.1))
  let Q := fun x => ∫ a in Icc (0 : ℝ) 1, f (stretch a x)
  refine ⟨Q, scaled_integral hS hf hK₀ stretch hstretch hm hn, ?_, ?_⟩
  · intro x hx
    let path := fun a : ℝ => H (stretch a x)
    have hd (a : ℝ) (ha : a ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt path (x.1 • f (stretch a x)) a := by
      have hlin : HasDerivAt (fun b : ℝ => stretch b x) (x.1 • u) a := by
        have hp : (fun b : ℝ => stretch b x) = fun b => (b * x.1, x.2) := rfl
        rw [hp]
        have hd₁ := ((hasDerivAt_id a).mul_const x.1).hasFDerivAt
        have hd₂ := (hasDerivAt_const a x.2).hasFDerivAt
        simpa [u, Prod.smul_mk, toSpanSingleton_apply] using (hd₁.prodMk hd₂).hasDerivAt
      have hh := (hH.1.contDiffAt (hS.mem_nhds (hm a (by simpa using ha) hx))).differentiableAt
        (by simp)
      simpa only [path, f, map_smul, Function.comp_def] using hh.hasFDerivAt.comp_hasDerivAt a hlin
    have hc : ContinuousOn (fun a => x.1 • f (stretch a x)) (uIcc (0 : ℝ) 1) :=
      (hf.1.continuousOn.comp ((hstretch.clm_apply continuous_const).continuousOn)
        (fun a ha => hm a (by simpa using ha) hx)).const_smul _
    have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc] at ht
    simpa [Q, path, stretch, hz x.2 hx.2] using ht
  · intro W _ _ _ P hP x hx
    have he (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) : P (f (stretch a x)) = 0 := by
      have hy := hm a ha hx
      have ht : (fun y => P (H y)) =ᶠ[nhds (stretch a x)] fun _ => 0 :=
        (show ∀ᶠ y in nhds (stretch a x), y ∈ S from hS.mem_nhds hy).mono hP
      have hd := (hH.1.contDiffAt (hS.mem_nhds hy)).differentiableAt (by simp)
      have hh := (P.hasFDerivAt.comp _ hd.hasFDerivAt).fderiv
      change fderiv ℝ (fun y => P (H y)) (stretch a x) = _ at hh
      rw [Filter.EventuallyEq.fderiv_eq ht] at hh
      have hh' : (0 : (ℝ × E) →L[ℝ] W) = P.comp (fderiv ℝ H (stretch a x)) := by
        simpa using hh
      exact (congrArg (fun L : (ℝ × E) →L[ℝ] W => L u) hh').symm
    have hI : IntegrableOn (fun a => f (stretch a x)) (Icc (0 : ℝ) 1) :=
      ((hf.1.continuousOn.comp ((hstretch.clm_apply continuous_const).continuousOn)
        (fun a ha => hm a ha hx)).integrableOn_compact isCompact_Icc)
    change P (∫ a in Icc (0 : ℝ) 1, f (stretch a x)) = 0
    rw [← P.integral_comp_comm hI, integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono he),
      integral_zero]

end BoundaryLayers.FastColumns
