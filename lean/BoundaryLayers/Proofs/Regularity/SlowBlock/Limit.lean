/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowBlock.Column
import all BoundaryLayers.Proofs.Regularity.Layer.Family

/-! The divided slow-column equations at the center. -/

open ContinuousLinearMap Filter Set
open scoped Topology

namespace BoundaryLayers.RegSlowBlock

variable {U W G V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private theorem eq_at_zero {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : ℝ → Y}
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) (h : f =ᶠ[𝓝[>] 0] g) :
    f 0 = g 0 :=
  tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.tendsto.mono_left nhdsWithin_le_nhds) h

public theorem column_limit
    (o : ℝ → LayerOps U W G) (s : V →L[ℂ] U)
    (P H : ℝ → V →L[ℂ] U) (τ : ℝ → V →L[ℂ] G) (a : ℝ → ℂ) (g : ℝ → V →L[ℂ] V)
    (K : ℝ) (hK : 2 ≤ K) (ho : (o 0).IsLayer K)
    (hn : ContinuousAt (fun r => (o r).normal) 0) (ht : ContinuousAt (fun r => (o r).tangent) 0)
    (hp : ContinuousAt (fun r => (o r).phase) 0) (he : ContinuousAt (fun r => (o r).embed) 0)
    (hc : ContinuousAt (fun r => (o r).coeff) 0)
    (hP : ContinuousAt P 0) (hH : ContinuousAt H 0) (hτ : ContinuousAt τ 0) (ha : ContinuousAt a 0)
    (hs : ∀ v, ContinuousLinearMap.adjoint s (s v) = v)
    (hcol : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (∀ v, ContinuousLinearMap.adjoint s (P r v) = 0) ∧
      (∀ v, (o r).phase (s v) = a r • s v) ∧
      (∀ u, ContinuousLinearMap.adjoint s ((o r).phase u) = a r • ContinuousLinearMap.adjoint s u) ∧
      (o r).tangent.comp s = (r : ℂ) • τ r ∧
      ∀ v, (o r).generator (s v + (r : ℂ) • P r v, (r : ℂ) • H r v) =
        (s (g r v) + (r : ℂ) • P r (g r v), (r : ℂ) • H r (g r v))) (v : V) :
    ∃ W₁ : W, let E₁ := τ 0 v + (o 0).tangent (P 0 v) - (o 0).normal W₁
      let Q₁ := (o 0).coeff E₁
      let w := ContinuousLinearMap.adjoint (o 0).embed W₁
      let d := ContinuousLinearMap.adjoint s w
      ContinuousLinearMap.adjoint (o 0).normal Q₁ = (o 0).embed (H 0 v) ∧
      (o 0).phase (P 0 v) - a 0 • P 0 v + w = s d ∧
      (o 0).phase (H 0 v) - a 0 • H 0 v - ContinuousLinearMap.adjoint (o 0).tangent Q₁ = 0 ∧
      -(ContinuousLinearMap.adjoint (τ 0) Q₁) = ContinuousLinearMap.adjoint s (H 0 d) := by
  let B := fun r => (o r).block
  let Δ := fun r => τ r v + (o r).tangent (P r v)
  let W₁ := fun r => inverse (B r) (ContinuousLinearMap.adjoint (o r).normal ((o r).coeff (Δ r)) -
    (o r).embed (H r v))
  let E₁ := fun r => Δ r - (o r).normal (W₁ r)
  let Q₁ := fun r => (o r).coeff (E₁ r)
  let w := fun r => ContinuousLinearMap.adjoint (o r).embed (W₁ r)
  let d := fun r => ContinuousLinearMap.adjoint s (w r)
  have hn' : ContinuousAt (fun r => ContinuousLinearMap.adjoint (o r).normal) 0 :=
    (adjoint.continuous.continuousAt).comp hn
  have ht' : ContinuousAt (fun r => ContinuousLinearMap.adjoint (o r).tangent) 0 :=
    (adjoint.continuous.continuousAt).comp ht
  have he' : ContinuousAt (fun r => ContinuousLinearMap.adjoint (o r).embed) 0 :=
    (adjoint.continuous.continuousAt).comp he
  have hτ' : ContinuousAt (fun r => ContinuousLinearMap.adjoint (τ r)) 0 :=
    (adjoint.continuous.continuousAt).comp hτ
  have hB : ContinuousAt B 0 := by
    change ContinuousAt (fun r => (ContinuousLinearMap.adjoint (o r).normal).comp
      ((o r).coeff.comp (o r).normal)) 0
    fun_prop
  have hBi : ContinuousAt (fun r => inverse (B r)) 0 := by
    obtain ⟨unit, hunit⟩ := RegLayer.isUnit_block ho (by linarith : 0 < K)
    have hi := (hasFDerivAt_ringInverse (𝕜 := ℝ) unit).continuousAt
    change (↑unit : W →L[ℂ] W) = B 0 at hunit
    rw [hunit] at hi
    have h := hi.comp hB
    change ContinuousAt (fun r => Ring.inverse (B r)) 0 at h
    rwa [ringInverse_eq_inverse] at h
  have hΔ : ContinuousAt Δ 0 := by dsimp [Δ]; fun_prop
  have hW₁ : ContinuousAt W₁ 0 := by dsimp only [W₁]; fun_prop
  have hE₁ : ContinuousAt E₁ 0 := by dsimp only [E₁]; fun_prop
  have hQ₁ : ContinuousAt Q₁ 0 := by dsimp only [Q₁]; fun_prop
  have hw : ContinuousAt w 0 := by dsimp only [w]; fun_prop
  have hd : ContinuousAt d 0 := by dsimp only [d]; fun_prop
  have hdiv : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (o r).phase (P r v) - a r • P r v + w r = s (d r) + (r : ℂ) • P r (d r) ∧
      (o r).phase (H r v) - a r • H r v - ContinuousLinearMap.adjoint (o r).tangent (Q₁ r) =
        (r : ℂ) • H r (d r) ∧
      -(ContinuousLinearMap.adjoint (τ r) (Q₁ r)) = ContinuousLinearMap.adjoint s (H r (d r)) := by
    filter_upwards [hcol, self_mem_nhdsWithin] with r hr hrp
    obtain ⟨hPr, hph, hph', hτr, hinv⟩ := hr
    have htan : (o r).tangent (s v + (r : ℂ) • P r v) = (r : ℂ) • Δ r := by
      have h := DFunLike.congr_fun hτr v
      simp only [comp_apply, smul_apply] at h
      change (o r).tangent (s v + (r : ℂ) • P r v) =
        (r : ℂ) • (τ r v + (o r).tangent (P r v))
      rw [map_add, map_smul, h, smul_add]
    have hWr : (o r).slope (s v + (r : ℂ) • P r v, (r : ℂ) • H r v) = (r : ℂ) • W₁ r := by
      simp only [LayerOps.slope, comp_apply, sub_apply, coe_fst', coe_snd', htan, map_smul, ← smul_sub]
      rfl
    have hQr : (o r).flux (s v + (r : ℂ) • P r v, (r : ℂ) • H r v) = (r : ℂ) • Q₁ r := by
      simp only [LayerOps.flux, LayerOps.gradient, comp_apply, sub_apply, coe_fst', hWr, htan,
        map_smul, ← smul_sub]
      rfl
    exact column_equations (o r) s (P r) (H r) (τ r) (a r) r (show 0 < r from hrp).ne'
      hs hPr hph hph' hτr v (g r v) (W₁ r) (Q₁ r) hWr hQr (hinv v)
  have h₁ := eq_at_zero
    (f := fun r => (o r).phase (P r v) - a r • P r v + w r)
    (g := fun r => s (d r) + (r : ℂ) • P r (d r))
    (by fun_prop) (by fun_prop) (hdiv.mono fun _ h => h.1)
  have h₂ := eq_at_zero
    (f := fun r => (o r).phase (H r v) - a r • H r v - ContinuousLinearMap.adjoint (o r).tangent (Q₁ r))
    (g := fun r => (r : ℂ) • H r (d r))
    (by fun_prop) (by fun_prop) (hdiv.mono fun _ h => h.2.1)
  have h₃ := eq_at_zero
    (f := fun r => -(ContinuousLinearMap.adjoint (τ r) (Q₁ r)))
    (g := fun r => ContinuousLinearMap.adjoint s (H r (d r)))
    (by fun_prop) (by fun_prop) (hdiv.mono fun _ h => h.2.2)
  refine ⟨W₁ 0, ?_, ?_, ?_, h₃⟩
  · change ContinuousLinearMap.adjoint (o 0).normal ((o 0).coeff (Δ 0 - (o 0).normal (W₁ 0))) = _
    rw [map_sub, map_sub]
    change ContinuousLinearMap.adjoint (o 0).normal ((o 0).coeff (Δ 0)) - (B 0) (W₁ 0) = _
    dsimp only [W₁, B]
    rw [RegLayer.block_inverse ho (by linarith), sub_sub_cancel]
  · simpa only [Complex.ofReal_zero, zero_smul, add_zero] using h₁
  · simpa only [Complex.ofReal_zero, zero_smul] using h₂

end BoundaryLayers.RegSlowBlock
