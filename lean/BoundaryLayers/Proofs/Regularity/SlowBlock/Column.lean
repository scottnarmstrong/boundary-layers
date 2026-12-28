/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Layer.Energy

/-! Cancellation in the slow-column invariance equation. -/

open ContinuousLinearMap

namespace BoundaryLayers.RegSlowBlock

variable {U W G V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

public theorem column_equations
    (o : LayerOps U W G) (s : V →L[ℂ] U)
    (P H : V →L[ℂ] U) (τ : V →L[ℂ] G) (a : ℂ) (ρ : ℝ) (hρ : ρ ≠ 0)
    (hs : ∀ v, ContinuousLinearMap.adjoint s (s v) = v)
    (hP : ∀ v, ContinuousLinearMap.adjoint s (P v) = 0)
    (hphase : ∀ v, o.phase (s v) = a • s v)
    (hphase' : ∀ u, ContinuousLinearMap.adjoint s (o.phase u) = a • ContinuousLinearMap.adjoint s u)
    (hτ : o.tangent.comp s = (ρ : ℂ) • τ)
    (v gv : V) (W₁ : W) (Q₁ : G)
    (hW : o.slope (s v + (ρ : ℂ) • P v, (ρ : ℂ) • H v) = (ρ : ℂ) • W₁)
    (hQ : o.flux (s v + (ρ : ℂ) • P v, (ρ : ℂ) • H v) = (ρ : ℂ) • Q₁)
    (hinv : o.generator (s v + (ρ : ℂ) • P v, (ρ : ℂ) • H v) =
      (s gv + (ρ : ℂ) • P gv, (ρ : ℂ) • H gv)) :
    let w := ContinuousLinearMap.adjoint o.embed W₁
    let d := ContinuousLinearMap.adjoint s w
    o.phase (P v) - a • P v + w = s d + (ρ : ℂ) • P d ∧
    o.phase (H v) - a • H v - ContinuousLinearMap.adjoint o.tangent Q₁ = (ρ : ℂ) • H d ∧
    -(ContinuousLinearMap.adjoint τ Q₁) = ContinuousLinearMap.adjoint s (H d) := by
  let w := ContinuousLinearMap.adjoint o.embed W₁
  let d := ContinuousLinearMap.adjoint s w
  have hr : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  have hi₁ : o.phase (s v + (ρ : ℂ) • P v) + (ρ : ℂ) • w =
      s gv + (ρ : ℂ) • P gv := by
    simpa only [LayerOps.generator, prod_apply, add_apply, comp_apply, coe_fst', hW, map_smul]
      using congrArg Prod.fst hinv
  have hg : gv = a • v + (ρ : ℂ) • d := by
    have h := congrArg (ContinuousLinearMap.adjoint s) hi₁
    simpa only [map_add, map_smul, hphase', hs, hP, smul_zero, add_zero] using h.symm
  have hi₂ : o.phase (H v) - ContinuousLinearMap.adjoint o.tangent Q₁ = H gv := by
    apply smul_right_injective U hr
    simpa only [LayerOps.generator, prod_apply, sub_apply, comp_apply, coe_snd', hQ, map_smul, smul_sub]
      using congrArg Prod.snd hinv
  have hτ' : (ContinuousLinearMap.adjoint s).comp (ContinuousLinearMap.adjoint o.tangent) =
      (ρ : ℂ) • ContinuousLinearMap.adjoint τ := by
    rw [← adjoint_comp, hτ, map_smulₛₗ, Complex.conj_ofReal]
  simp only
  change o.phase (P v) - a • P v + w = s d + (ρ : ℂ) • P d ∧
    o.phase (H v) - a • H v - ContinuousLinearMap.adjoint o.tangent Q₁ = (ρ : ℂ) • H d ∧
    -(ContinuousLinearMap.adjoint τ Q₁) = ContinuousLinearMap.adjoint s (H d)
  refine ⟨?_, ?_, ?_⟩
  · have h : (ρ : ℂ) • (o.phase (P v) + w) =
        (ρ : ℂ) • (s d + a • P v + (ρ : ℂ) • P d) := by
      simp only [hg, map_add, map_smul, hphase] at hi₁
      apply add_left_cancel (a := a • s v)
      calc
        a • s v + (ρ : ℂ) • (o.phase (P v) + w) =
            a • s v + (ρ : ℂ) • o.phase (P v) + (ρ : ℂ) • w := by rw [smul_add, add_assoc]
        _ = _ := hi₁.trans (by simp only [smul_add]; abel)
    have he := smul_right_injective U hr h
    rw [sub_add_eq_add_sub, he]
    abel
  · calc
      _ = (o.phase (H v) - ContinuousLinearMap.adjoint o.tangent Q₁) - a • H v := by abel
      _ = _ := by rw [hi₂, hg, map_add, map_smul, map_smul, add_sub_cancel_left]
  · have h := congrArg (ContinuousLinearMap.adjoint s) hi₂
    rw [hg, map_add, map_smul, map_smul] at h
    simp only [map_sub, map_add, map_smul, hphase'] at h
    have ht := DFunLike.congr_fun hτ' Q₁
    simp only [comp_apply, smul_apply] at ht
    rw [ht, sub_eq_add_neg, ← smul_neg] at h
    exact smul_right_injective V hr (add_left_cancel h)

end BoundaryLayers.RegSlowBlock
